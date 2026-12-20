import Count

namespace Boxes.Box
variable {d : Nat}

theorem flat (X : Box d) (e : X.equi) :
    HasCount X.A (2 + 2^d * (X.g-1) - X.g) ∧
    HasCount X.B ((2^d-2)*(X.g-1)) := by
  have h := X.diagonal_counts
  rwa [ite_eq_left e] at h

theorem other (X : Box d) (e : ¬ X.equi) :
    HasCount X.A (2 + 2^d * (X.g-1)) ∧
    HasCount X.B ((2^d-2)*(X.g-1)) := by
  have h := X.diagonal_counts
  rwa [ite_eq_right e,Nat.sub_zero] at h

def allThree (d : Nat) (hd : d > 0) : Box d :=
  ⟨fun _ => 3,hd,fun _ => by decide⟩
def lastSix (d : Nat) (hd : d > 0) : Box d :=
  ⟨fun i => if i.val+1=d then 6 else 3,hd,fun _ => by split <;> decide⟩

theorem eq4 :
    let X := allThree 4 (by decide)
    HasCount X.A 31 ∧ HasCount X.B 28 := by
  let X := allThree 4 (by decide)
  have h := X.flat (fun _ _ => rfl)
  rw [show X.g = 3 by decide] at h
  exact h

theorem neq4 :
    let X := lastSix 4 (by decide)
    HasCount X.A 34 ∧ HasCount X.B 28 := by
  let X := lastSix 4 (by decide)
  have h := X.other (fun eq => (show X.a 0 ≠ X.a 3 by decide) (eq 0 3))
  rw [show X.g = 3 by decide] at h
  exact h

theorem eq8 :
    let X := allThree 8 (by decide)
    HasCount X.A 511 ∧ HasCount X.B 508 := by
  let X := allThree 8 (by decide)
  have h := X.flat (fun _ _ => rfl)
  rw [show X.g = 3 by decide] at h
  exact h

theorem neq8 :
    let X := lastSix 8 (by decide)
    HasCount X.A 514 ∧ HasCount X.B 508 := by
  let X := lastSix 8 (by decide)
  have h := X.other (fun eq => (show X.a 0 ≠ X.a 7 by decide) (eq 0 7))
  rw [show X.g = 3 by decide] at h
  exact h
end Boxes.Box
