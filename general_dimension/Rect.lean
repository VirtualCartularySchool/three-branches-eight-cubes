import Std

namespace Boxes

theorem inj_nodup {α β : Type} {l : List α} (f : α → β) (h : l.Nodup)
    (inj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro he
      obtain ⟨y, hy, heq⟩ := List.mem_map.mp he
      have e := inj y (List.mem_cons_of_mem x hy) x (List.mem_cons_self ..) heq
      exact hx (e ▸ hy)
    · exact ih hxs (fun a ha b hb =>
        inj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))

def rect (a b m n : Nat) : List (Nat × Nat) :=
  match m with
  | 0 => []
  | k + 1 => rect a b k n ++ (List.range n).map (fun j => (k + a, j + b))

theorem rect_mem {x : Nat × Nat} {a b m n : Nat} :
    x ∈ rect a b m n ↔ a ≤ x.1 ∧ x.1 < a + m ∧ b ≤ x.2 ∧ x.2 < b + n := by
  induction m with
  | zero => simp [rect]; omega
  | succ k ih =>
    rw [rect, List.mem_append, ih, List.mem_map]
    constructor
    · rintro (h | ⟨j, hj, rfl⟩)
      · omega
      · rw [List.mem_range] at hj
        simp only
        omega
    · intro h
      by_cases hk : x.1 < a + k
      · exact Or.inl (by omega)
      · exact Or.inr ⟨x.2 - b, List.mem_range.mpr (by omega), Prod.ext (by simp only; omega)
          (by simp only; omega)⟩

theorem rect_len (a b m n : Nat) : (rect a b m n).length = m * n := by
  induction m with
  | zero => simp [rect]
  | succ k ih =>
    rw [rect, List.length_append, List.length_map, List.length_range, ih, Nat.succ_mul]

theorem rect_nodup (a b m n : Nat) : (rect a b m n).Nodup := by
  induction m with
  | zero => rw [rect]; exact List.nodup_nil
  | succ k ih =>
    rw [rect, List.nodup_append]
    refine ⟨ih, inj_nodup _ List.nodup_range ?_, ?_⟩
    · intro i _ j _ h
      exact Nat.add_right_cancel (congrArg Prod.snd h)
    · intro x hx y hy e
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
      have h := (rect_mem.mp hx).2.1
      rw [e] at h
      simp only at h
      omega

end Boxes
