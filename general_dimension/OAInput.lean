import Std

/-!
  Closed grid cubes on a diagonal, dimension d > 0.
  Coordinates are one-based upper bounds. The cube labelled c has intervals
  [c i - 1, c i]. Parameter tests use exact natural numerator/denominator pairs.
  The real/rational equivalence is the interval argument given in the note.
-/
namespace CubeDiagonal
open scoped Classical
noncomputable section
abbrev Vec (d : Nat) := Fin d → Nat
abbrev Mask (d : Nat) := Fin d → Bool
abbrev Event (d : Nat) := Nat × Mask d
variable {d : Nat}
def prev (d : Nat) : Mask d := fun _ => false
def nextM (d : Nat) : Mask d := fun _ => true
def push (b : Bool) (s : Mask d) : Mask (d+1) := Fin.cases b s
def masks : (d : Nat) → List (Mask d)
  | 0 => [prev 0]
  | d+1 => (masks d).map (push false) ++ (masks d).map (push true)

theorem mem_masks (s : Mask d) : s ∈ masks d := by
  induction d with
  | zero =>
    have he : s = prev 0 := funext (fun i => Fin.elim0 i)
    simp [he, masks]
  | succ d ih =>
    let t : Mask d := fun i => s i.succ
    have he : push (s 0) t = s := by
      funext i
      cases i using Fin.cases <;> simp [push,t]
    rw [masks, List.mem_append]
    cases hc : s 0 <;> rw [hc] at he
    · exact Or.inl (List.mem_map.mpr ⟨t,ih t,he⟩)
    · exact Or.inr (List.mem_map.mpr ⟨t,ih t,he⟩)

theorem masks_len (n : Nat) : (masks n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ d ih => simp [masks, ih, Nat.pow_succ, Nat.mul_two]

theorem masks_nd (n : Nat) : (masks n).Nodup := by
  induction n with
  | zero => simp [masks]
  | succ d ih =>
    have single (b : Bool) : ((masks d).map (push b)).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ ih
      intro s t h eq
      apply h
      funext i
      simpa [push] using congrFun eq i.succ
    rw [masks, List.nodup_append]
    refine ⟨single _,single _, ?_⟩
    intro x hx y hy he
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    have := congrFun he 0
    simp [push] at this

def stages (g : Nat) (ss : List (Mask d)) : List (Event d) :=
  (List.range (g-1)).flatMap fun k => ss.map fun s => (k+1,s)
theorem stages_mem {g k : Nat} {s : Mask d} {ss : List (Mask d)} :
    (k,s) ∈ stages g ss ↔ 0 < k ∧ k < g ∧ s ∈ ss := by
  unfold stages
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨m,hm,u,hu,he,rfl⟩
    exact ⟨by omega, by omega, hu⟩
  · rintro ⟨hk,hl,hs⟩
    exact ⟨k-1,by omega,s,hs,by omega,rfl⟩

theorem stages_len (g : Nat) (ss : List (Mask d)) :
    (stages g ss).length = (g-1)*ss.length := by
  have aux (n : Nat) :
      ((List.range n).flatMap fun k => ss.map fun s => (k+1,s)).length = n*ss.length := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, ih, Nat.succ_mul]
  exact aux _

theorem stages_nd (g : Nat) {ss : List (Mask d)} (hs : ss.Nodup) : (stages g ss).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun h e => h (congrArg Prod.snd e)) hs
  · apply List.Pairwise.imp _ List.nodup_range
    intro a b h x hx y hy he
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact h (Nat.succ.inj (congrArg Prod.fst he))

variable [NeZero d]
theorem prev_ne : prev d ≠ nextM d := by
  intro h
  have := congrFun h 0
  contradiction

def mixed (d : Nat) := ((masks d).erase (prev d)).erase (nextM d)
omit [NeZero d] in
theorem mixed_mem {s : Mask d} :
    s ∈ mixed d ↔ s ≠ nextM d ∧ s ≠ prev d := by
  rw [mixed, ((masks_nd d).erase _).mem_erase_iff, (masks_nd d).mem_erase_iff]
  simp only [mem_masks, and_true]

theorem mixed_len : (mixed d).length = 2^d - 2 := by
  have h : nextM d ∈ (masks d).erase (prev d) :=
    (List.mem_erase_of_ne (Ne.symm prev_ne)).mpr (mem_masks _)
  rw [mixed, List.length_erase_of_mem h, List.length_erase_of_mem (mem_masks _), masks_len]
  omega

section Incidences
variable {g k l : Nat} {b : Vec d} {s t : Mask d}
def unitStep (b : Vec d) := ∀ i, b i = 1
def valid (g : Nat) (e : Event d) :=
  e.1 ≤ g ∧ (e.1 = 0 → e.2 = nextM d) ∧ (e.1 = g → e.2 = prev d)
def label (b : Vec d) (e : Event d) : Vec d :=
  fun i => e.1 * b i + (e.2 i).toNat

theorem overlap (hb : ∀ i, 0 < b i) (h : k < l) :
    label b (k,s) = label b (l,t) ↔
      l = k+1 ∧ unitStep b ∧ s = nextM d ∧ t = prev d := by
  constructor
  · intro he
    have aux (i : Fin d) :
        b i = 1 ∧ s i = true ∧ t i = false ∧ l = k+1 := by
      have hi : k * b i + (s i).toNat = l * b i + (t i).toNat := congrFun he i
      have hs := (s i).toNat_le
      have hbi := hb i
      have hl := Nat.mul_le_mul_right (b i) h
      rw [Nat.succ_mul] at hl
      have hu : b i = 1 := by omega
      have hm : (s i).toNat = 1 := by omega
      have hn : (t i).toNat = 0 := by omega
      rw [hu, Nat.mul_one, Nat.mul_one] at hi
      exact ⟨hu,Bool.toNat_eq_one.mp hm,Bool.toNat_eq_zero.mp hn,by omega⟩
    exact ⟨(aux 0).2.2.2,fun i => (aux i).1,funext fun i => (aux i).2.1,
      funext fun i => (aux i).2.2.1⟩
  · rintro ⟨rfl,hu,rfl,rfl⟩
    funext i
    simp [label,prev,nextM,hu i]

def raw (d g : Nat) : List (Event d) :=
  (0,nextM d) :: (stages g (masks d) ++ [(g,prev d)])
def reps (b : Vec d) (g : Nat) : List (Event d) :=
  if unitStep b then (0,nextM d) :: stages g ((masks d).erase (prev d))
  else raw d g

omit [NeZero d] in
theorem raw_mem (hg : g > 0) : (k,s) ∈ raw d g ↔ valid g (k,s) := by
  simp only [raw,List.mem_cons,List.mem_append,Prod.mk.injEq,
    stages_mem,mem_masks,and_true,valid]
  grind

theorem reps_mem (hg : g > 0) :
    (k,s) ∈ reps b g ↔ valid g (k,s) ∧ (unitStep b → s ≠ prev d) := by
  unfold reps
  split
  · rename_i h
    have hne : nextM d ≠ prev d := Ne.symm prev_ne
    simp only [List.mem_cons,Prod.mk.injEq,stages_mem,(masks_nd d).mem_erase_iff,
      mem_masks,and_true,h,true_implies,valid]
    grind
  · rename_i h
    simp [raw_mem hg,h]

omit [NeZero d] in
theorem reps_nd (hg : g > 0) (b : Vec d) : (reps b g).Nodup := by
  unfold reps
  split
  · rw [List.nodup_cons]
    exact ⟨by simp [stages_mem],stages_nd _ ((masks_nd d).erase _)⟩
  · rw [raw,List.nodup_cons,List.nodup_append]
    refine ⟨by simp [stages_mem,Nat.ne_of_lt hg], stages_nd _ (masks_nd d), by simp, ?_⟩
    rintro ⟨k,s⟩ hm y hy rfl
    rw [List.mem_singleton,Prod.mk.injEq] at hy
    have := (stages_mem.mp hm).2.1
    omega

theorem reps_inj (hg : g > 0) (hb : ∀ i, 0 < b i) {x y : Event d}
    (hx : x ∈ reps b g) (hy : y ∈ reps b g) (he : label b x = label b y) : x = y := by
  obtain ⟨k,s⟩ := x
  obtain ⟨l,t⟩ := y
  rcases Nat.lt_trichotomy k l with h|rfl|h
  · obtain ⟨_,hu,_,ht⟩ := (overlap hb h).mp he
    exact False.elim ((reps_mem hg |>.mp hy).2 hu ht)
  · refine Prod.ext rfl ?_
    change s = t
    funext i
    have hh : k * b i + (s i).toNat = k * b i + (t i).toNat := congrFun he i
    have hh' := Nat.add_left_cancel hh
    cases ha : s i <;> cases hc : t i <;> simp [ha,hc] at hh' ⊢
  · obtain ⟨_,hu,_,hs⟩ := (overlap hb h).mp he.symm
    exact False.elim ((reps_mem hg |>.mp hx).2 hu hs)

def listA (b : Vec d) (g : Nat) := (reps b g).map (label b)
def listB (b : Vec d) (g : Nat) := (stages g (mixed d)).map (label b)

theorem distinct_A (hg : g > 0) (hb : ∀ i, 0 < b i) : (listA b g).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp_of_mem (fun hx hy h e => h (reps_inj hg hb hx hy e)) (reps_nd hg b)

theorem distinct_B (hg : g > 0) (hb : ∀ i, 0 < b i) : (listB b g).Nodup := by
  have sub : ∀ e ∈ stages g (mixed d), e ∈ reps b g := by
    rintro ⟨k,s⟩ hm
    obtain ⟨hk,hl,hs⟩ := stages_mem.mp hm
    apply (reps_mem hg).mpr
    exact ⟨⟨Nat.le_of_lt hl,fun h => by simp at h; omega,fun h => by simp at h; omega⟩,
      fun _ => (mixed_mem.mp hs).2⟩
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp_of_mem (fun hx hy h e =>
    h (reps_inj hg hb (sub _ hx) (sub _ hy) e))
    (stages_nd _ (((masks_nd d).erase _).erase _))

theorem len_B (b : Vec d) (g : Nat) :
    (listB b g).length = (g-1)*(2^d-2) := by
  rw [listB,List.length_map,stages_len,mixed_len]

omit [NeZero d] in
theorem len_A (b : Vec d) (hg : g > 0) :
    (listA b g).length = 2 + (g-1)*2^d - (if unitStep b then g else 0) := by
  rw [listA,List.length_map,reps]
  split
  · rename_i hu
    rw [List.length_cons,stages_len,List.length_erase_of_mem (mem_masks _),masks_len,
      Nat.mul_sub,Nat.mul_one]
    have hm := Nat.le_mul_of_pos_right (g-1) (Nat.two_pow_pos d)
    omega
  · rename_i hn
    simp only [raw,List.length_cons,List.length_append,stages_len,masks_len,
      List.length_nil]
    omega
end Incidences

section Characterization
variable {g : Nat} {b c : Vec d}

theorem mem_A (hg : g > 0) (hb : ∀ i, 0 < b i) :
    c ∈ listA b g ↔ ∃ k s, valid g (k,s) ∧ label b (k,s) = c := by
  rw [listA,List.mem_map]
  constructor
  · rintro ⟨⟨k,s⟩,hm,he⟩
    exact ⟨k,s,((reps_mem hg).mp hm).1,he⟩
  · rintro ⟨k,s,hv,rfl⟩
    by_cases h : unitStep b ∧ s = prev d
    · obtain ⟨hu,rfl⟩ := h
      have hk : k ≠ 0 := fun he => prev_ne (hv.2.1 he)
      have hl : k ≤ g := hv.1
      refine ⟨(k-1,nextM d), (reps_mem hg).mpr ?_, (overlap hb (k:=k-1) (l:=k)
        (by omega)).mpr ⟨by omega,hu,rfl,rfl⟩⟩
      unfold valid
      simp only
      exact ⟨⟨by omega,fun _ => trivial,fun h => by omega⟩,fun _ => Ne.symm prev_ne⟩
    · exact ⟨(k,s),(reps_mem hg).mpr ⟨hv,fun hu he => h ⟨hu,he⟩⟩,rfl⟩

omit [NeZero d] in
theorem mem_B :
    c ∈ listB b g ↔ ∃ k s, valid g (k,s) ∧ label b (k,s) = c ∧
      s ≠ nextM d ∧ s ≠ prev d := by
  rw [listB,List.mem_map]
  constructor
  · rintro ⟨⟨k,s⟩,hm,he⟩
    obtain ⟨hk,hl,hs⟩ := stages_mem.mp hm
    refine ⟨k,s,?_,he,mixed_mem.mp hs⟩
    simp [valid, Nat.ne_of_gt hk, Nat.ne_of_lt hl, Nat.le_of_lt hl]
  · rintro ⟨k,s,hv,he,h1,h0⟩
    have hk : k ≠ 0 := fun he' => h1 (hv.2.1 he')
    have hl : k ≠ g := fun he' => h0 (hv.2.2 he')
    have hkg : k ≤ g := hv.1
    exact ⟨(k,s),stages_mem.mpr ⟨by omega,by omega,mixed_mem.mpr ⟨h1,h0⟩⟩,he⟩
end Characterization

section GCD
omit [NeZero d]
def gd (a : Vec d) (L : List (Fin d)) := L.foldr (fun i z => Nat.gcd (a i) z) 0
def width (a : Vec d) := gd a (List.finRange d)
theorem gd_dvd (a : Vec d) (m : Nat) (L : List (Fin d)) :
    m ∣ gd a L ↔ ∀ i ∈ L, m ∣ a i := by
  induction L with
  | nil => simp [gd]
  | cons i L ih =>
    change m ∣ Nat.gcd (a i) (gd a L) ↔ _
    rw [Nat.dvd_gcd_iff,ih]
    simp
theorem width_iff {a : Vec d} {m : Nat} :
    m ∣ width a ↔ ∀ i, m ∣ a i := by
  simp [width,gd_dvd]
theorem width_mul (r : Nat) (a : Vec d) :
    width (fun i => r * a i) = r * width a := by
  unfold width
  induction List.finRange d with
  | nil => simp [gd]
  | cons i L ih =>
    change Nat.gcd (r*a i) (gd (fun j => r*a j) L) = r * Nat.gcd (a i) (gd a L)
    rw [ih,Nat.gcd_mul_left]
def step (a : Vec d) : Vec d := fun i => a i / width a
theorem factors (a : Vec d) (i : Fin d) : width a * step a i = a i :=
  Nat.mul_div_cancel' (width_iff.mp (Nat.dvd_refl (width a)) i)
end GCD

section GCDpos
variable {a : Vec d}
theorem width_pos (ha : ∀ i, 0 < a i) : 0 < width a :=
  Nat.pos_of_dvd_of_pos (width_iff.mp (Nat.dvd_refl (width a)) 0) (ha 0)
omit [NeZero d] in
theorem step_pos (ha : ∀ i, 0 < a i) (i : Fin d) : 0 < step a i := by
  have h := ha i
  rw [← factors a i] at h
  exact Nat.pos_of_ne_zero fun he => by simp [he] at h

def equalSides (a : Vec d) := ∀ i j, a i = a j
theorem eq_iff (ha : ∀ i, 0 < a i) : unitStep (step a) ↔ equalSides a := by
  constructor
  · intro h i j
    have h1 := factors a i
    have h2 := factors a j
    rw [h i, Nat.mul_one] at h1
    rw [h j, Nat.mul_one] at h2
    exact h1.symm.trans h2
  · intro h i
    have hd : a i ∣ width a := width_iff.mpr fun j => (h i j) ▸ Nat.dvd_refl _
    have he : width a = a i := Nat.le_antisymm
      (Nat.le_of_dvd (ha i) (width_iff.mp (Nat.dvd_refl (width a)) i))
      (Nat.le_of_dvd (width_pos ha) hd)
    exact Nat.mul_left_cancel (width_pos ha) (by rw [factors,Nat.mul_one,he])
end GCDpos

section Geometry
variable {a c x : Vec d} {k : Nat}
def pt (a : Vec d) (k : Nat) : Vec d := fun i => k * step a i
def cell (a c : Vec d) := ∀ i, 1 ≤ c i ∧ c i ≤ a i
def corner (c x : Vec d) := ∀ i, x i = c i ∨ x i + 1 = c i
def onDiag (a x : Vec d) :=
  ∃ p q : Nat, 0 < q ∧ p ≤ q ∧ ∀ i, p * a i = x i * q
def hits (a c : Vec d) (p q : Nat) :=
  0 < q ∧ p ≤ q ∧ ∀ i, p * a i ≤ c i * q ∧ c i * q ≤ p * a i + q
def onlyAt (a c x : Vec d) :=
  ∀ p q, hits a c p q → ∀ i, p * a i = x i * q
def A (a c : Vec d) :=
  cell a c ∧ ∃ x, onDiag a x ∧ corner c x
def B (a c : Vec d) :=
  cell a c ∧ ∃ x, onDiag a x ∧ corner c x ∧ onlyAt a c x

theorem grid (ha : ∀ i, 0 < a i) :
    onDiag a x ↔ ∃ k ≤ width a, x = pt a k := by
  constructor
  · rintro ⟨p,q,hq,hpq,he⟩
    have hd : q ∣ width (fun i => p * a i) := by
      apply width_iff.mpr
      intro i
      exact ⟨x i, (he i).trans (Nat.mul_comm _ _)⟩
    rw [width_mul] at hd
    obtain ⟨k,hk⟩ := hd
    refine ⟨k, Nat.le_of_mul_le_mul_left (hk ▸ Nat.mul_le_mul_right (width a) hpq) hq, ?_⟩
    funext i
    have h := he i
    rw [← factors a i, ← Nat.mul_assoc, hk, Nat.mul_assoc] at h
    exact Nat.mul_left_cancel hq ((Nat.mul_comm _ _).trans h.symm)
  · rintro ⟨k,hk,rfl⟩
    refine ⟨k,width a,width_pos ha,hk,?_⟩
    intro i
    change k * a i = (k*step a i)*width a
    rw [Nat.mul_assoc, Nat.mul_comm (step a i), factors]

omit [NeZero d] in
theorem corner_event (ha : ∀ i, 0 < a i) (hk : k ≤ width a) :
    cell a c ∧ corner c (pt a k) ↔
      ∃ s, valid (width a) (k,s) ∧ label (step a) (k,s) = c := by
  constructor
  · rintro ⟨hc,hv⟩
    let s : Mask d := fun i => decide (pt a k i ≠ c i)
    have he : label (step a) (k,s) = c := by
      funext i
      change pt a k i + (s i).toNat = c i
      rcases hv i with h|h
      · simp [s,h]
      · have hn : pt a k i ≠ c i := by omega
        simpa [s,hn] using h
    refine ⟨s,⟨hk,?_,?_⟩,he⟩
    · change k = 0 → s = nextM d
      intro hz
      funext i
      have hh := (hc i).1
      simp [s,pt,hz,nextM,Nat.ne_of_lt hh]
    · change k = width a → s = prev d
      intro hz
      funext i
      have hlo := (hc i).2
      have hv' := hv i
      simp only [pt,hz,factors] at hv'
      have he' : a i = c i := by omega
      simp [s,pt,hz,factors,he',prev]
  · rintro ⟨s,hv,rfl⟩
    constructor
    · intro i
      change 1 ≤ k * step a i + (s i).toNat ∧ k * step a i + (s i).toNat ≤ a i
      constructor
      · by_cases h : k = 0
        · have h1 : s = nextM d := hv.2.1 h
          simp [h,h1,nextM]
        · have := Nat.le_mul_of_pos_right k (step_pos ha i)
          omega
      · by_cases h : k = width a
        · have h0 : s = prev d := hv.2.2 h
          simp [h,h0,prev,factors]
        · have hlt := Nat.mul_lt_mul_of_pos_right (show k < width a by omega) (step_pos ha i)
          rw [factors] at hlt
          have := (s i).toNat_le
          omega
    · intro i
      cases hi : s i <;> simp [pt,label,hi]

theorem character_A (ha : ∀ i, 0 < a i) :
    c ∈ listA (step a) (width a) ↔ A a c := by
  rw [mem_A (width_pos ha) (step_pos ha)]
  constructor
  · rintro ⟨k,s,hv,he⟩
    have hk : k ≤ width a := hv.1
    obtain ⟨hc,hh⟩ := (corner_event ha hk).mpr ⟨s,hv,he⟩
    exact ⟨hc,pt a k,(grid ha).mpr ⟨k,hk,rfl⟩,hh⟩
  · rintro ⟨hc,x,hx,hv⟩
    obtain ⟨k,hk,rfl⟩ := (grid ha).mp hx
    exact ⟨k,(corner_event ha hk).mp ⟨hc,hv⟩⟩

omit [NeZero d] in
theorem bound (a : Vec d) : ∃ M : Nat, 0 < M ∧ ∀ i, a i ≤ M := by
  have aux (L : List (Fin d)) : ∃ M : Nat, 0 < M ∧ ∀ i ∈ L, a i ≤ M := by
    induction L with
    | nil => exact ⟨1,by decide,by simp⟩
    | cons j l ih =>
      obtain ⟨m,hm,hh⟩ := ih
      refine ⟨m+a j,by omega,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|h
      · omega
      · have := hh i h
        omega
  obtain ⟨M,hM,hm⟩ := aux (List.finRange d)
  exact ⟨M,hM,fun i => hm i (List.mem_finRange _)⟩

omit [NeZero d] in
theorem scale (a : Vec d) (k M : Nat) (i : Fin d) :
    k * M * a i = pt a k i * (width a * M) := by
  unfold pt
  rw [Nat.mul_assoc k M, Nat.mul_comm M, Nat.mul_assoc k (step a i),
    ← Nat.mul_assoc (step a i), Nat.mul_comm (step a i), factors]

omit [NeZero d] in
theorem mixed_only {s : Mask d} (ha : ∀ i, 0 < a i)
    (hn : s ≠ nextM d) (hp : s ≠ prev d) :
    onlyAt a (label (step a) (k,s)) (pt a k) := by
  rintro p q ⟨_,_,hit⟩
  have cmp (i : Fin d) :
      p * a i = (p * width a) * step a i ∧
      pt a k i * q = (k * q) * step a i := by
    constructor
    · rw [Nat.mul_assoc,factors]
    · simp only [pt, Nat.mul_assoc, Nat.mul_comm q (step a i)]
  have h : p * width a = k * q := by
    rcases Nat.lt_trichotomy (p * width a) (k * q) with lt|eq|gt
    · exfalso
      apply hp
      funext i
      have hh := (hit i).2
      have hi := Nat.mul_lt_mul_of_pos_right lt (step_pos ha i)
      rw [← (cmp i).1, ← (cmp i).2] at hi
      change (pt a k i + (s i).toNat) * q ≤ p * a i + q at hh
      rw [Nat.add_mul] at hh
      change s i = false
      cases he : s i with
      | false => rfl
      | true => simp [he] at hh; omega
    · exact eq
    · exfalso
      apply hn
      funext i
      have hh := (hit i).1
      have hi := Nat.mul_lt_mul_of_pos_right gt (step_pos ha i)
      rw [← (cmp i).1, ← (cmp i).2] at hi
      change p * a i ≤ (pt a k i + (s i).toNat) * q at hh
      change s i = true
      cases he : s i with
      | true => rfl
      | false => simp [he] at hh; omega
  intro i
  rw [(cmp i).1,(cmp i).2,h]

theorem not_only_next (ha : ∀ i, 0 < a i) (hk : k < width a) :
    ¬ onlyAt a (label (step a) (k,nextM d)) (pt a k) := by
  intro h
  obtain ⟨M,hM,hm⟩ := bound a
  have hq := Nat.mul_pos (width_pos ha) hM
  have hM' := Nat.le_mul_of_pos_left M (width_pos ha)
  have ht : hits a (label (step a) (k,nextM d)) (k*M+1) (width a*M) := by
    refine ⟨hq,Nat.mul_lt_mul_of_pos_right hk hM,?_⟩
    intro i
    change (k*M+1)*a i ≤ (pt a k i + 1)*(width a*M) ∧
      (pt a k i + 1)*(width a*M) ≤ (k*M+1)*a i + width a*M
    rw [Nat.succ_mul,scale,Nat.succ_mul]
    have := hm i
    omega
  have he := h _ _ ht 0
  rw [Nat.succ_mul,scale] at he
  have := ha 0
  omega

theorem not_only_prev (ha : ∀ i, 0 < a i) (hk : 0 < k) (hl : k ≤ width a) :
    ¬ onlyAt a (label (step a) (k,prev d)) (pt a k) := by
  intro h
  obtain ⟨M,hM,hm⟩ := bound a
  have hq := Nat.mul_pos (width_pos ha) hM
  have hM' := Nat.le_mul_of_pos_left M (width_pos ha)
  have hs (i : Fin d) : (k*M-1)*a i + a i = pt a k i * (width a*M) := by
    have hkm : (k*M-1).succ = k*M := by have := Nat.mul_pos hk hM; omega
    rw [← Nat.succ_mul,hkm,scale]
  have ht : hits a (label (step a) (k,prev d)) (k*M-1) (width a*M) := by
    refine ⟨hq,Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_right _ hl),?_⟩
    intro i
    change (k*M-1)*a i ≤ pt a k i * (width a*M) ∧
      pt a k i * (width a*M) ≤ (k*M-1)*a i + width a*M
    have := hs i
    have := hm i
    omega
  have he := h _ _ ht 0
  have hx := hs 0
  have := ha 0
  omega

theorem character_B (ha : ∀ i, 0 < a i) :
    c ∈ listB (step a) (width a) ↔ B a c := by
  rw [mem_B]
  constructor
  · rintro ⟨k,s,hv,rfl,h1,h0⟩
    have hk : k ≤ width a := hv.1
    obtain ⟨hc,hh⟩ := (corner_event ha hk).mpr ⟨s,hv,rfl⟩
    exact ⟨hc,pt a k,(grid ha).mpr ⟨k,hk,rfl⟩,hh,mixed_only ha h1 h0⟩
  · rintro ⟨hc,x,hx,hv,ho⟩
    obtain ⟨k,hk,rfl⟩ := (grid ha).mp hx
    obtain ⟨s,hs,rfl⟩ := (corner_event ha hk).mp ⟨hc,hv⟩
    refine ⟨k,s,hs,rfl,?_,?_⟩
    · rintro rfl
      have h : k ≠ width a := fun he => prev_ne (hs.2.2 he).symm
      exact not_only_next ha (by omega) ho
    · rintro rfl
      have h : k ≠ 0 := fun he => prev_ne (hs.2.1 he)
      exact not_only_prev ha (by omega) hk ho

theorem count_A (a : Vec d) (ha : ∀ i, 0 < a i) :
    ∃ cs : List (Vec d), cs.Nodup ∧ (∀ c, c ∈ cs ↔ A a c) ∧
      cs.length = 2 + (width a - 1)*2^d - (if equalSides a then width a else 0) := by
  refine ⟨listA (step a) (width a),distinct_A (width_pos ha) (step_pos ha),
    fun _ => character_A ha,?_⟩
  simp only [len_A _ (width_pos ha),eq_iff ha]

theorem count_B (a : Vec d) (ha : ∀ i, 0 < a i) :
    ∃ cs : List (Vec d), cs.Nodup ∧ (∀ c, c ∈ cs ↔ B a c) ∧
      cs.length = (width a - 1)*(2^d-2) :=
  ⟨listB (step a) (width a),distinct_B (width_pos ha) (step_pos ha),
    fun _ => character_B ha,len_B _ _⟩
end Geometry
end
end CubeDiagonal
