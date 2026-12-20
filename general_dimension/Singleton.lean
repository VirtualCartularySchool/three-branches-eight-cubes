import Corners
namespace Boxes.Box
variable {d : Nat} (X : Box d) {c : Vec d} {k : Nat}

def mixed (c : Vec d) (k : Nat) :=
  (∃ i, c i = k * X.b i) ∧ (∃ i, c i = k * X.b i + 1)

def only (c : Vec d) (k : Nat) := ∀ n q, X.hit c n q → n * X.g = q * k

theorem pin (h : X.mixed c k) : X.only c k := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := h
  intro n q t
  have u := (t.2.2 i).1
  have v := (t.2.2 j).2
  rw [hi,← X.scaled,← Nat.mul_assoc,← Nat.mul_assoc] at u
  rw [hj,Nat.mul_succ,← X.scaled,← Nat.mul_assoc,← Nat.mul_assoc] at v
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_right u (X.bp i))
    (Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right v) (X.bp j))

theorem majorant : ∃ m, 0 < m ∧ ∀ i, X.a i ≤ X.g * m := by
  have aux (l : List Nat) : ∃ m, 0 < m ∧ ∀ n ∈ l, n ≤ m := by
    induction l with
    | nil => exact ⟨1,by decide,by simp⟩
    | cons x l ih =>
      obtain ⟨m,hm,h⟩ := ih
      refine ⟨x+m,by omega,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|h'
      · omega
      · exact Nat.le_trans (h y h') (by omega)
  obtain ⟨m,hm,h⟩ := aux (List.ofFn X.a)
  exact ⟨m,hm,fun i => Nat.le_trans (h _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
    (Nat.le_mul_of_pos_left m X.gp)⟩

theorem expand (k m : Nat) (i : Fin d) :
    k*m*X.a i = X.g*m*(k*X.b i) := by
  rw [← X.scaled]
  ac_rfl

theorem both_sides (v : X.valid c) (h : X.atK c k) (s : X.only c k) : X.mixed c k := by
  obtain ⟨m,hm,M⟩ := X.majorant
  have hq := Nat.mul_pos X.gp hm
  have gp := X.gp
  constructor
  · apply Classical.byContradiction
    intro no
    have e : ∀ i, c i = k * X.b i + 1 :=
      fun i => (h.2 i).resolve_left (fun z => no ⟨i,z⟩)
    have kk : k < X.g := by
      have le := h.1
      have ee := e X.base
      have l := (v X.base).2
      rw [← X.scaled] at l
      by_cases t : k = X.g
      · rw [t] at ee
        omega
      · omega
    have t : X.hit c (k*m+1) (X.g*m) := by
      refine ⟨hq,Nat.mul_lt_mul_of_pos_right kk hm,fun i => ?_⟩
      rw [e,Nat.mul_succ,Nat.succ_mul,X.expand]
      have z := M i
      omega
    have f := s _ _ t
    rw [Nat.succ_mul,show k*m*X.g = X.g*m*k by ac_rfl] at f
    omega
  · apply Classical.byContradiction
    intro no
    have e : ∀ i, c i = k * X.b i :=
      fun i => (h.2 i).resolve_right (fun z => no ⟨i,z⟩)
    have kp : k > 0 := by
      apply Nat.pos_of_ne_zero
      intro t
      have z := (v X.base).1
      rw [e,t,Nat.zero_mul] at z
      omega
    let n := k*m-1
    have en : n+1 = k*m := Nat.sub_add_cancel (Nat.mul_pos kp hm)
    have t : X.hit c n (X.g*m) := by
      have u := Nat.mul_le_mul_right m h.1
      refine ⟨hq,by omega,fun i => ?_⟩
      have f := X.expand k m i
      rw [← en,Nat.succ_mul] at f
      rw [e]
      have z := M i
      omega
    have f := s _ _ t
    have eq : k*m*X.g = X.g*m*k := by ac_rfl
    rw [← en,Nat.succ_mul] at eq
    omega

theorem B_iff (c : Vec d) :
    X.B c ↔ X.valid c ∧ ∃ k, X.atK c k ∧ X.mixed c k := by
  constructor
  · rintro ⟨v,n,q,h,s⟩
    obtain ⟨k,e,t⟩ := X.corner_index h
    refine ⟨v,k,t,X.both_sides v t ?_⟩
    intro u w hu
    apply Nat.eq_of_mul_eq_mul_left h.1
    calc
      q * (u * X.g) = (u * q) * X.g := by ac_rfl
      _ = (n * w) * X.g := by rw [s u w hu]
      _ = w * (n * X.g) := by ac_rfl
      _ = w * (q * k) := by rw [e]
      _ = q * (w * k) := by ac_rfl
  · rintro ⟨v,k,h,t⟩
    exact ⟨v,k,X.g,X.indexed h,fun u w hu => (X.pin t u w hu).trans (Nat.mul_comm _ _)⟩
end Boxes.Box
