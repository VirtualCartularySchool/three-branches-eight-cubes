import RealBridge

namespace Boxes.Box

variable {d : Nat} (X : Box d) (c : Vec d)

/-- Only the cell with upper corner (1,...,1) contains the starting point. -/
theorem start_cell_iff :
    (X.valid c ∧ X.point 0 ∈ cube c) ↔ c = fun _ => 1 := by
  constructor
  · rintro ⟨v, h⟩
    funext i
    have lo := (h i).1
    simp only [point, zero_mul] at lo
    have hi : (c i : ℝ) ≤ 1 := by linarith
    have hn : c i ≤ 1 := by exact_mod_cast hi
    exact Nat.le_antisymm hn (v i).1
  · rintro rfl
    refine ⟨fun i => ⟨Nat.one_pos, X.pos i⟩, ?_⟩
    intro i
    norm_num [point]

/-- Only the cell with upper corner a contains the final point. -/
theorem finish_cell_iff :
    (X.valid c ∧ X.point 1 ∈ cube c) ↔ c = X.a := by
  constructor
  · rintro ⟨v, h⟩
    funext i
    have hi := (h i).2
    simp only [point, one_mul] at hi
    exact Nat.le_antisymm (v i).2 (by exact_mod_cast hi)
  · rintro rfl
    refine ⟨fun i => ⟨X.pos i, le_rfl⟩, ?_⟩
    intro i
    simp [point]

theorem start_vertex_iff :
    (X.valid c ∧ vertex c (X.point 0)) ↔ c = fun _ => 1 := by
  constructor
  · exact fun h => (X.start_cell_iff c).mp ⟨h.1, vertex_mem h.2⟩
  · rintro rfl
    exact ⟨fun i => ⟨Nat.one_pos, X.pos i⟩, fun i => Or.inr (by simp [point])⟩

theorem finish_vertex_iff :
    (X.valid c ∧ vertex c (X.point 1)) ↔ c = X.a := by
  constructor
  · exact fun h => (X.finish_cell_iff c).mp ⟨h.1, vertex_mem h.2⟩
  · rintro rfl
    exact ⟨fun i => ⟨X.pos i, le_rfl⟩, fun i => Or.inl (by simp [point])⟩

theorem endpoints_share_iff :
    (∃ c, X.valid c ∧ X.point 0 ∈ cube c ∧ X.point 1 ∈ cube c) ↔
    ∀ i, X.a i = 1 := by
  constructor
  · rintro ⟨c, v, h, k⟩
    have e := ((X.finish_cell_iff c).mp ⟨v, k⟩).symm.trans
      ((X.start_cell_iff c).mp ⟨v, h⟩)
    exact fun i => congrFun e i
  · intro ha
    obtain ⟨v, h⟩ := (X.finish_cell_iff X.a).mpr rfl
    exact ⟨X.a, v, ((X.start_cell_iff X.a).mpr (funext ha)).2, h⟩

/-- Neither of the endpoint cells can be counted by B. -/
theorem endpoint_counts_as_A_only (v : X.valid c)
    (h : X.point 0 ∈ cube c ∨ X.point 1 ∈ cube c) :
    X.realA c ∧ ¬ X.realB c := by
  constructor
  · rcases h with h | h
    · have e := (X.start_cell_iff c).mp ⟨v, h⟩
      exact ⟨v, X.point 0, ⟨0, by norm_num, rfl⟩, ((X.start_vertex_iff c).mpr e).2⟩
    · have e := (X.finish_cell_iff c).mp ⟨v, h⟩
      exact ⟨v, X.point 1, ⟨1, by norm_num, rfl⟩, ((X.finish_vertex_iff c).mpr e).2⟩
  · intro hb
    obtain ⟨_, k, _, ⟨i, hi⟩, ⟨j, hj⟩⟩ := (X.B_iff c).mp ((X.realB_iff c).mp hb)
    rcases h with h | h
    · have e := (X.start_cell_iff c).mp ⟨v, h⟩
      rw [e] at hi hj
      by_cases z : k = 0
      · simp [z] at hi
      · have p := Nat.mul_pos (Nat.pos_of_ne_zero z) (X.bp j)
        exact (Nat.ne_of_gt p) (Nat.add_right_cancel (show 0 + 1 = k * X.b j + 1 from hj)).symm
    · have e := (X.finish_cell_iff c).mp ⟨v, h⟩
      rw [e, ← X.scaled] at hi hj
      have eq := Nat.eq_of_mul_eq_mul_right (X.bp i) hi
      rw [eq] at hj
      omega

/-- A singleton intersection by itself does not qualify. -/
theorem nonvertex_singleton_excluded {x : Point d}
    (hs : X.diag ∩ cube c = {x}) (hn : ¬ vertex c x) : ¬ X.realA c ∧ ¬ X.realB c := by
  have uniq : ∀ y ∈ X.diag ∩ cube c, ¬ vertex c y := by
    intro y hy
    rw [hs, Set.mem_singleton_iff] at hy
    exact hy.symm ▸ hn
  constructor
  · rintro ⟨_, y, hy, hv⟩
    exact uniq y ⟨hy, vertex_mem hv⟩ hv
  · rintro ⟨_, y, hv, he⟩
    exact uniq y (by rw [he]; exact Set.mem_singleton _) hv

/-- The diagonal of the 2 by 2 by 1 box touches an edge at its midpoint. -/
def edgeDemo : Box 3 :=
  ⟨fun i => if i.val < 2 then 2 else 1, by decide, fun i => by split <;> decide⟩

def edgeCell : Vec 3 := fun i => if i.val = 1 then 2 else 1

theorem nonvertex_example :
    edgeDemo.valid edgeCell ∧
    edgeDemo.diag ∩ cube edgeCell = {edgeDemo.point (1 / 2)} ∧
    ¬ vertex edgeCell (edgeDemo.point (1 / 2)) ∧
    ¬ edgeDemo.realA edgeCell ∧ ¬ edgeDemo.realB edgeCell := by
  have hs : edgeDemo.diag ∩ cube edgeCell = {edgeDemo.point (1 / 2)} := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨⟨t, _, rfl⟩, hit⟩
      have hi := (hit 0).2
      have lo := (hit 1).1
      norm_num [point, edgeDemo, edgeCell] at hi lo
      have ht : t = (1 : ℝ) / 2 := by linarith
      rw [ht]
      exact Set.mem_singleton _
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      refine ⟨⟨1 / 2, by norm_num, rfl⟩, ?_⟩
      intro i
      have e : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases e with rfl | rfl | rfl <;> norm_num [point, edgeDemo, edgeCell]
  have hn : ¬ vertex edgeCell (edgeDemo.point (1 / 2)) := by
    intro h
    have h2 := h 2
    norm_num [point, edgeDemo, edgeCell] at h2
  refine ⟨?_, hs, hn, edgeDemo.nonvertex_singleton_excluded edgeCell hs hn⟩
  intro i
  have e : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases e with rfl | rfl | rfl <;> norm_num [edgeDemo, edgeCell]

end Boxes.Box
