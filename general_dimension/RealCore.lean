import Examples
import RealImports

/-! Geometric objects in real coordinate space. Cell coordinates are the upper endpoints. -/
namespace Boxes.Box
noncomputable section
variable {d : Nat} (X : Box d) {c : Vec d}

abbrev Point (d : Nat) := Fin d → ℝ

def point (t : ℝ) : Point d := fun i => t * (X.a i : ℝ)
def diag : Set (Point d) := X.point '' Set.Icc (0 : ℝ) 1
def cube (c : Vec d) : Set (Point d) :=
  {x | ∀ i, x i ∈ Set.Icc ((c i : ℝ) - 1) (c i : ℝ)}
def vertex (c : Vec d) (x : Point d) : Prop :=
  ∀ i, x i = (c i : ℝ) ∨ x i = (c i : ℝ) - 1
def realA (c : Vec d) := X.valid c ∧ ∃ x ∈ X.diag, vertex c x
def realB (c : Vec d) := X.valid c ∧ ∃ x, vertex c x ∧ X.diag ∩ cube c = {x}

theorem diag_segment :
    X.diag = segment ℝ (0 : Point d) (fun i => (X.a i : ℝ)) := by
  rw [segment_eq_image]
  simp only [smul_zero, zero_add]
  rfl

theorem vertex_mem {x : Point d} (h : vertex c x) : x ∈ cube c := by
  intro i
  rcases h i with e | e <;> rw [e] <;> constructor <;> linarith

theorem top_mem (c : Vec d) : (fun i => (c i : ℝ)) ∈ cube c :=
  vertex_mem (fun _ => Or.inl rfl)

theorem cube_injective : Function.Injective (@cube d) := by
  intro c e h
  have h₁ : (fun i => (c i : ℝ)) ∈ cube e := h ▸ top_mem c
  have h₂ : (fun i => (e i : ℝ)) ∈ cube c := h.symm ▸ top_mem e
  funext i
  have eq : (c i : ℝ) = (e i : ℝ) := le_antisymm (h₁ i).2 (h₂ i).2
  exact_mod_cast eq

theorem scale_pos (i : Fin d) : (0 : ℝ) < X.a i := by exact_mod_cast X.pos i

theorem point_injective : Function.Injective X.point := by
  intro s t e
  exact mul_right_cancel₀ (X.scale_pos X.base).ne' (congrFun e X.base)

def ratio (n q : Nat) : ℝ := (n : ℝ) / (q : ℝ)

theorem ratio_mem {n q : Nat} (p : 0 < q) (l : n ≤ q) :
    ratio n q ∈ Set.Icc (0 : ℝ) 1 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast p
  refine ⟨div_nonneg (Nat.cast_nonneg _) hq.le, (div_le_iff₀ hq).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast l

theorem ratio_eq {n q u v : Nat} (hq : 0 < q) (hv : 0 < v) :
    ratio n q = ratio u v ↔ n * v = u * q := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast hq
  have v0 : (0 : ℝ) < v := by exact_mod_cast hv
  rw [ratio, ratio, div_eq_div_iff q0.ne' v0.ne']
  norm_cast

theorem corner_real {n q : Nat} (p : 0 < q) (l : n ≤ q) :
    X.corner c n q ↔ vertex c (X.point (ratio n q)) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast p
  simp only [corner, p, l, true_and, vertex, point, ratio, div_mul_eq_mul_div,
    div_eq_iff hq.ne']
  apply forall_congr'
  intro i
  rw [mul_comm (c i : ℝ) _, sub_mul, one_mul, eq_sub_iff_add_eq, mul_comm (c i : ℝ) _]
  norm_cast

theorem hit_real {n q : Nat} (p : 0 < q) (l : n ≤ q) :
    X.hit c n q ↔ X.point (ratio n q) ∈ cube c := by
  have hq : (0 : ℝ) < q := by exact_mod_cast p
  simp only [hit, p, l, true_and, cube, Set.mem_ofPred_eq, Set.mem_Icc, point, ratio,
    div_mul_eq_mul_div, le_div_iff₀ hq, div_le_iff₀ hq]
  apply forall_congr'
  intro i
  rw [sub_mul, one_mul, sub_le_iff_le_add, mul_comm (c i : ℝ) _, and_comm]
  norm_cast

theorem rational_vertex (v : X.valid c) {t : ℝ} (h : vertex c (X.point t)) :
    ∃ n q, X.corner c n q ∧ t = ratio n q := by
  let i := X.base
  have ht : ∃ n : Nat, n ≤ X.a i ∧ t * (X.a i : ℝ) = (n : ℝ) := by
    rcases h i with e | e
    · exact ⟨c i, (v i).2, e⟩
    · refine ⟨c i - 1, Nat.le_trans (Nat.sub_le _ _) (v i).2, ?_⟩
      rw [Nat.cast_sub (v i).1, Nat.cast_one]
      exact e
  obtain ⟨n, hn, he⟩ := ht
  have et : t = ratio n (X.a i) := (eq_div_iff (X.scale_pos i).ne').mpr he
  exact ⟨n, X.a i, (X.corner_real (X.pos i) hn).mpr (et ▸ h), et⟩

theorem vertex_grid (v : X.valid c) {t : ℝ} :
    vertex c (X.point t) ↔ ∃ k, X.atK c k ∧ t = ratio k X.g := by
  constructor
  · intro h
    obtain ⟨n,q,hc,rfl⟩ := X.rational_vertex v h
    obtain ⟨k,eq,ha⟩ := X.corner_index hc
    exact ⟨k,ha,(ratio_eq hc.1 X.gp).mpr (eq.trans (Nat.mul_comm _ _))⟩
  · rintro ⟨k,h,rfl⟩
    exact (X.corner_real X.gp h.1).mp (X.indexed h)

end
end Boxes.Box
