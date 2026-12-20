import Std
namespace Boxes

variable {d : Nat}
abbrev Vec (d : Nat) := Fin d → Nat

def gcdAll (a : Vec d) := (List.ofFn a).foldr Nat.gcd 0
def step (a : Vec d) (i : Fin d) := a i / gcdAll a

theorem gcd_scale (l : List Nat) (n q : Nat) :
    q ∣ n * l.foldr Nat.gcd 0 ↔ ∀ x ∈ l, q ∣ n * x := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.foldr, ← Nat.gcd_mul_left, Nat.dvd_gcd_iff,
      ih, List.mem_cons, forall_eq_or_imp]

theorem time_iff (a : Vec d) (n q : Nat) :
    q ∣ n * gcdAll a ↔ ∀ i, q ∣ n * a i := by
  rw [gcdAll,gcd_scale]
  constructor
  · exact fun h i => h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · intro h x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact h i

structure Box (d : Nat) where
  a : Vec d
  dim : 0 < d
  pos : ∀ i, 0 < a i

namespace Box
variable (X : Box d)
abbrev g := gcdAll X.a
abbrev b := step X.a
def equi : Prop := ∀ i j, X.a i = X.a j
def base : Fin d := ⟨0,X.dim⟩

theorem dvd (i : Fin d) : X.g ∣ X.a i := by
  have h := (time_iff X.a 1 X.g).mp (by simp [g]) i
  simpa using h

theorem gp : 0 < X.g := by
  have h := X.dvd X.base
  apply Nat.pos_of_ne_zero
  intro t
  rw [t,Nat.zero_dvd] at h
  have p := X.pos X.base
  omega

theorem scaled (i : Fin d) : X.g * X.b i = X.a i := Nat.mul_div_cancel' (X.dvd i)

theorem bp (i : Fin d) : 0 < X.b i := by
  have h := X.scaled i
  have p := X.pos i
  apply Nat.pos_of_ne_zero
  intro e
  rw [e,Nat.mul_zero] at h
  omega

theorem equi_iff : X.equi ↔ ∀ i, X.b i = 1 := by
  constructor
  · intro e i
    have dv : X.a i ∣ X.g := by
      have u := (time_iff X.a 1 (X.a i)).mpr (fun j => by rw [e j i];simp)
      simpa using u
    have u := Nat.le_antisymm (Nat.le_of_dvd X.gp dv) (Nat.le_of_dvd (X.pos i) (X.dvd i))
    exact Nat.eq_of_mul_eq_mul_left X.gp (by rw [X.scaled,Nat.mul_one];exact u)
  · intro e i j
    exact (X.scaled i).symm.trans (by rw [e i,← e j]; exact X.scaled j)

/-- The closed cell in coordinate i is [c i - 1, c i]. -/
def valid (c : Vec d) := ∀ i, 0 < c i ∧ c i ≤ X.a i
def corner (c : Vec d) (n q : Nat) : Prop :=
  0 < q ∧ n ≤ q ∧ ∀ i, n * X.a i = q * c i ∨ n * X.a i + q = q * c i
def hit (c : Vec d) (n q : Nat) : Prop :=
  0 < q ∧ n ≤ q ∧ ∀ i, n * X.a i ≤ q * c i ∧ q * c i ≤ n * X.a i + q
def A (c : Vec d) := X.valid c ∧ ∃ n q, X.corner c n q
def B (c : Vec d) := X.valid c ∧ ∃ n q, X.corner c n q ∧
  ∀ u v, X.hit c u v → u * q = n * v
def atK (c : Vec d) (k : Nat) := k ≤ X.g ∧ ∀ i, c i = k * X.b i ∨ c i = k * X.b i + 1

theorem corner_index {c : Vec d} {n q : Nat} (h : X.corner c n q) :
    ∃ k, n * X.g = q * k ∧ X.atK c k := by
  obtain ⟨hq,hn,h⟩ := h
  have dv : q ∣ n * X.g := by
    apply (time_iff X.a n q).mpr
    intro i
    rcases h i with eq|eq
    · exact ⟨_,eq⟩
    · exact (Nat.dvd_add_iff_left (Nat.dvd_refl q)).mpr ⟨_,eq⟩
  obtain ⟨k,hk⟩ := dv
  refine ⟨k,hk,Nat.le_of_mul_le_mul_left (hk ▸ Nat.mul_le_mul_right X.g hn : q*k ≤ q*X.g) hq,?_⟩
  intro i
  have e : n * X.a i = q * (k * X.b i) := by
    rw [← X.scaled,← Nat.mul_assoc,hk,Nat.mul_assoc]
  rcases h i with H|H
  · exact .inl (Nat.eq_of_mul_eq_mul_left hq (H.symm.trans e))
  · exact .inr (Nat.eq_of_mul_eq_mul_left hq (by rw [← H,e,Nat.mul_succ]))

theorem indexed {c : Vec d} {k : Nat} (h : X.atK c k) : X.corner c k X.g := by
  refine ⟨X.gp,h.1,fun i => ?_⟩
  rw [← X.scaled,Nat.mul_left_comm k X.g]
  rcases h.2 i with e|e
  · exact .inl (by rw [e])
  · exact .inr (by rw [e,Nat.mul_succ])

theorem A_iff (c : Vec d) : X.A c ↔ X.valid c ∧ ∃ k, X.atK c k := by
  constructor
  · rintro ⟨v,n,q,h⟩
    obtain ⟨k,_,hk⟩ := X.corner_index h
    exact ⟨v,k,hk⟩
  · rintro ⟨v,k,hk⟩
    exact ⟨v,k,X.g,X.indexed hk⟩
end Box
end Boxes
