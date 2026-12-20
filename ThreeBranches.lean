import Std
set_option warningAsError true

namespace ThreeBranches

variable {T : Type} (add : T → T → T) (zero : T)

/-- Mixing two-sided neutral cancellation across three branches identifies two
directions if associativity is imposed.  No commutativity is assumed. -/
theorem endpoints_equal
    (assoc : ∀ x y z, add (add x y) z = add x (add y z))
    (zero_left : ∀ x, add zero x = x) (zero_right : ∀ x, add x zero = x)
    (a b c : T) (hab : add a b = zero) (hbc : add b c = zero) : a = c := by
  simpa only [hab, hbc, zero_left, zero_right] using (assoc a b c).symm

theorem not_associative_of_distinct
    (zero_left : ∀ x, add zero x = x) (zero_right : ∀ x, add x zero = x)
    (a b c : T) (hab : add a b = zero) (hbc : add b c = zero) (hne : a ≠ c) :
    ¬ (∀ x y z, add (add x y) z = add x (add y z)) :=
  fun h => hne (endpoints_equal add zero h zero_left zero_right a b c hab hbc)

structure Triple where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def shift (q : Triple) (k : Int) : Triple :=
  ⟨q.x + k, q.y + k, q.z + k⟩

def diff (q : Triple) : Int × Int := (q.x - q.z, q.y - q.z)

def sum (p q : Triple) : Triple := ⟨p.x + q.x, p.y + q.y, p.z + q.z⟩

/-- Two triples give the same lattice point iff they differ by a common shift. -/
theorem diff_eq_iff_shift (p q : Triple) : diff p = diff q ↔ ∃ k, shift p k = q := by
  rcases p with ⟨x,y,z⟩
  rcases q with ⟨u,v,w⟩
  constructor
  · intro h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    simp only [diff] at hx hy
    refine ⟨w-z, ?_⟩
    have a : x+(w-z) = u := by omega
    have b : y+(w-z) = v := by omega
    have c : z+(w-z) = w := by omega
    simp only [shift, a, b, c]
  · rintro ⟨k,h⟩
    change (Triple.mk (x+k) (y+k) (z+k)) = Triple.mk u v w at h
    cases h
    simp only [diff]
    congr 1 <;> omega

/-- The quotient map preserves addition. -/
theorem diff_sum (p q : Triple) :
    diff (sum p q) = ((diff p).1 + (diff q).1, (diff p).2 + (diff q).2) := by
  simp only [diff, sum]
  congr 1 <;> omega

theorem diff_surj (u v : Int) : ∃ q, diff q = (u,v) := by
  exact ⟨⟨u,v,0⟩, by simp [diff]⟩

def normal (q : Triple) : Triple := shift q (-(min q.x (min q.y q.z)))

theorem normal_diff (q : Triple) : diff (normal q) = diff q := by
  symm
  exact (diff_eq_iff_shift q (normal q)).2 ⟨_, rfl⟩

/-- Normalized triples are nonnegative and on at least one coordinate plane. -/
theorem normal_coordinates (q : Triple) :
    0 ≤ (normal q).x ∧ 0 ≤ (normal q).y ∧ 0 ≤ (normal q).z ∧
      ((normal q).x = 0 ∨ (normal q).y = 0 ∨ (normal q).z = 0) := by
  simp only [normal, shift]
  omega

theorem canonical_unique (p q : Triple) (h : diff p = diff q)
    (hp : 0 ≤ p.x ∧ 0 ≤ p.y ∧ 0 ≤ p.z ∧ (p.x=0 ∨ p.y=0 ∨ p.z=0))
    (hq : 0 ≤ q.x ∧ 0 ≤ q.y ∧ 0 ≤ q.z ∧ (q.x=0 ∨ q.y=0 ∨ q.z=0)) :
    p = q := by
  obtain ⟨k,hk⟩ := (diff_eq_iff_shift p q).1 h
  subst q
  simp only [shift] at hq
  have kz : k = 0 := by omega
  simp only [kz, shift, Int.add_zero]

theorem normalization_idempotent (q : Triple) : normal (normal q) = normal q :=
  canonical_unique _ _ (normal_diff _) (normal_coordinates _) (normal_coordinates _)

theorem normalization_sum_assoc (p q r : Triple) :
    normal (sum (normal (sum p q)) r) = normal (sum p (normal (sum q r))) := by
  apply canonical_unique
  · simp only [normal_diff, diff_sum]
    congr 1 <;> omega
  · exact normal_coordinates _
  · exact normal_coordinates _

/-- Exhaustive Boolean corner choices; each direction contributes one bit. -/
def choices : List (Bool × Bool × Bool) :=
  [false,true].flatMap fun x =>
    [false,true].flatMap fun y =>
      [false,true].map fun z => (x,y,z)

theorem eight_distinct_choices : choices.length = 8 ∧ choices.Nodup := by decide

/-!
## The three-circle Venn diagram at an interior lattice vertex

The circles X, Y, Z stand for choosing the **lower-coordinate side** on the
x, y, z axes.  Their complement in the enclosing rectangle is a region too.
A signature (x,y,z) has 1 exactly when the point lies inside that circle:

    Venn region       signature      lower-corner offset from the vertex
    outside           000            ( 0, 0, 0)
    X only            100            (-1, 0, 0)
    Y only            010            ( 0,-1, 0)
    Z only            001            ( 0, 0,-1)
    X and Y, not Z    110            (-1,-1, 0)
    X and Z, not Y    101            (-1, 0,-1)
    Y and Z, not X    011            ( 0,-1,-1)
    X and Y and Z     111            (-1,-1,-1)

Circles organize the choices, not the physical positions of the cubes.
One incident closed unit cube corresponds to each region, because its lower
corner independently chooses pᵢ−1 or pᵢ in each coordinate.  The code below
proves this local bijection, not the gcd formula for the entire diagonal.
-/

inductive VennRegion where
  | outside | xOnly | yOnly | zOnly | xyOnly | xzOnly | yzOnly | xyz
  deriving DecidableEq

inductive VennCircle where
  | x | y | z

abbrev Signature := Bool × Bool × Bool

/-- Circle memberships, listed in the geometric coordinate order X,Y,Z. -/
def vennSignature : VennRegion → Signature
  | .outside => (false,false,false)
  | .xOnly   => (true,false,false)
  | .yOnly   => (false,true,false)
  | .zOnly   => (false,false,true)
  | .xyOnly  => (true,true,false)
  | .xzOnly  => (true,false,true)
  | .yzOnly  => (false,true,true)
  | .xyz     => (true,true,true)

def vennRegionOf : Signature → VennRegion
  | (false,false,false) => .outside
  | (true,false,false)  => .xOnly
  | (false,true,false)  => .yOnly
  | (false,false,true)  => .zOnly
  | (true,true,false)   => .xyOnly
  | (true,false,true)   => .xzOnly
  | (false,true,true)   => .yzOnly
  | (true,true,true)    => .xyz

def inCircle (r : VennRegion) : VennCircle → Bool
  | .x => (vennSignature r).1
  | .y => (vennSignature r).2.1
  | .z => (vennSignature r).2.2

theorem venn_region_roundtrip (r : VennRegion) :
    vennRegionOf (vennSignature r) = r := by
  cases r <;> rfl

theorem venn_signature_roundtrip (s : Signature) :
    vennSignature (vennRegionOf s) = s := by
  rcases s with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> rfl

theorem venn_memberships_determine_region (r s : VennRegion) :
    (∀ c, inCircle r c = inCircle s c) ↔ r = s := by
  constructor
  · intro h
    have e : vennSignature r = vennSignature s :=
      Prod.ext (h .x) (Prod.ext (h .y) (h .z))
    simpa only [venn_region_roundtrip] using congrArg vennRegionOf e
  · rintro rfl c
    rfl

def lowerCoordinate (p : Int) (inside : Bool) : Int :=
  if inside then p - 1 else p

def cubeLowerCorner (p : Triple) (s : Signature) : Triple :=
  ⟨lowerCoordinate p.x s.1, lowerCoordinate p.y s.2.1, lowerCoordinate p.z s.2.2⟩

def cornerSignature (p q : Triple) : Signature :=
  (decide (q.x = p.x-1), decide (q.y = p.y-1), decide (q.z = p.z-1))

def IncidentLowerCorner (p q : Triple) : Prop :=
  (q.x = p.x-1 ∨ q.x = p.x) ∧
  (q.y = p.y-1 ∨ q.y = p.y) ∧
  (q.z = p.z-1 ∨ q.z = p.z)

private theorem coordinate_recovers_bit (p : Int) (b : Bool) :
    decide (lowerCoordinate p b = p-1) = b := by
  have ne : p ≠ p-1 := by omega
  cases b <;> simp [lowerCoordinate, ne]

private theorem bit_recovers_coordinate (p q : Int) (h : q = p-1 ∨ q = p) :
    lowerCoordinate p (decide (q = p-1)) = q := by
  have ne : p ≠ p-1 := by omega
  rcases h with rfl|rfl
  · simp [lowerCoordinate]
  · simp [lowerCoordinate, ne]

theorem corner_recovers_signature (p : Triple) (s : Signature) :
    cornerSignature p (cubeLowerCorner p s) = s := by
  rcases s with ⟨x,y,z⟩
  exact Prod.ext (coordinate_recovers_bit p.x x)
    (Prod.ext (coordinate_recovers_bit p.y y) (coordinate_recovers_bit p.z z))

theorem signature_recovers_incident_corner (p q : Triple) (h : IncidentLowerCorner p q) :
    cubeLowerCorner p (cornerSignature p q) = q := by
  rcases h with ⟨hx,hy,hz⟩
  simp only [cubeLowerCorner, cornerSignature, bit_recovers_coordinate _ _ hx,
    bit_recovers_coordinate _ _ hy, bit_recovers_coordinate _ _ hz]

private theorem lowerCoordinate_incident (p : Int) (s : Bool) :
    lowerCoordinate p s = p-1 ∨ lowerCoordinate p s = p := by
  cases s <;> simp [lowerCoordinate]

theorem venn_region_is_incident_corner (p : Triple) (r : VennRegion) :
    IncidentLowerCorner p (cubeLowerCorner p (vennSignature r)) :=
  ⟨lowerCoordinate_incident _ _, lowerCoordinate_incident _ _, lowerCoordinate_incident _ _⟩

theorem venn_cube_roundtrip (p : Triple) (r : VennRegion) :
    vennRegionOf (cornerSignature p (cubeLowerCorner p (vennSignature r))) = r := by
  rw [corner_recovers_signature, venn_region_roundtrip]

theorem venn_regions_distinct_cubes (p : Triple) (r s : VennRegion) :
    cubeLowerCorner p (vennSignature r) = cubeLowerCorner p (vennSignature s) ↔ r = s := by
  constructor
  · intro h
    simpa only [venn_cube_roundtrip] using congrArg (fun q => vennRegionOf (cornerSignature p q)) h
  · rintro rfl
    rfl

theorem venn_regions_cover_all_incident_cubes (p q : Triple) :
    IncidentLowerCorner p q ↔ ∃ r : VennRegion, cubeLowerCorner p (vennSignature r) = q := by
  constructor
  · intro h
    refine ⟨vennRegionOf (cornerSignature p q), ?_⟩
    rw [venn_signature_roundtrip, signature_recovers_incident_corner p q h]
  · rintro ⟨r, rfl⟩
    exact venn_region_is_incident_corner p r

def vennRegions : List VennRegion :=
  [.outside,.xOnly,.yOnly,.zOnly,.xyOnly,.xzOnly,.yzOnly,.xyz]

theorem eight_distinct_venn_regions : vennRegions.length = 8 ∧ vennRegions.Nodup := by
  decide

theorem all_venn_regions_listed (r : VennRegion) : r ∈ vennRegions := by
  cases r <;> decide

def vennCubes (p : Triple) : List Triple :=
  vennRegions.map (fun r => cubeLowerCorner p (vennSignature r))

theorem eight_distinct_incident_cube_choices (p : Triple) :
    (vennCubes p).length = 8 ∧ (vennCubes p).Nodup := by
  constructor
  · exact (List.length_map _).trans eight_distinct_venn_regions.1
  · exact List.Pairwise.map _ (fun r s h e => h ((venn_regions_distinct_cubes p r s).1 e))
      eight_distinct_venn_regions.2

theorem venn_cube_list_exact (p q : Triple) :
    q ∈ vennCubes p ↔ IncidentLowerCorner p q := by
  constructor
  · intro h
    rcases List.mem_map.mp h with ⟨r, _, rfl⟩
    exact venn_region_is_incident_corner p r
  · intro h
    obtain ⟨r,hr⟩ := (venn_regions_cover_all_incident_cubes p q).1 h
    exact List.mem_map.mpr ⟨r,all_venn_regions_listed r,hr⟩

#print axioms eight_distinct_incident_cube_choices
#print axioms venn_cube_list_exact
#print axioms venn_memberships_determine_region
#print axioms venn_signature_roundtrip
#print axioms venn_cube_roundtrip
#print axioms venn_regions_distinct_cubes
#print axioms venn_regions_cover_all_incident_cubes
#print axioms eight_distinct_venn_regions

#print axioms endpoints_equal
#print axioms not_associative_of_distinct
#print axioms diff_eq_iff_shift
#print axioms diff_sum
#print axioms normal_coordinates
#print axioms canonical_unique
#print axioms normalization_sum_assoc
#print axioms eight_distinct_choices

end ThreeBranches
