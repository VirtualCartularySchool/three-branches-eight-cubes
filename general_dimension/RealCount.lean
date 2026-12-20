import RealBridge

/-! Count sets of real points, not incidences, labels, or a multiset of times. -/
namespace Boxes.Box
noncomputable section
open Classical
variable {d : Nat} (X : Box d)

def delta : Nat := if X.equi then 1 else 0
def familyA : Set (Set (Point d)) := cube '' {c | X.realA c}
def familyB : Set (Set (Point d)) := cube '' {c | X.realB c}

theorem member_A (c : Vec d) : cube c ∈ X.familyA ↔ X.realA c := by
  constructor
  · rintro ⟨e,he,h⟩
    exact cube_injective h ▸ (show X.realA e from he)
  · exact fun h => ⟨c,h,rfl⟩

theorem member_B (c : Vec d) : cube c ∈ X.familyB ↔ X.realB c := by
  constructor
  · rintro ⟨e,he,h⟩
    exact cube_injective h ▸ (show X.realB e from he)
  · exact fun h => ⟨c,h,rfl⟩

theorem count_cubes {P : Vec d → Prop} {n : Nat} (h : HasCount P n) :
    (cube '' {c | P c}).Finite ∧ (cube '' {c | P c}).ncard = n := by
  obtain ⟨l,nd,ex,len⟩ := h
  have nd' : (l.map cube).Nodup := inj_nodup _ nd (fun _ _ _ _ e => cube_injective e)
  have e : cube '' {c | P c} = ((l.map cube).toFinset : Set (Set (Point d))) := by
    ext Q
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset,
      List.mem_map, ex]
  rw [e, Set.ncard_coe_finset, List.toFinset_card_of_nodup nd', List.length_map]
  exact ⟨Finset.finite_toSet _, len⟩

theorem label_counts :
    HasCount X.realA (2 + 2^d * (X.g-1) - X.delta * X.g) ∧
    HasCount X.realB ((2^d-2)*(X.g-1)) := by
  have da : X.delta * X.g = if X.equi then X.g else 0 := by
    unfold delta
    split <;> simp
  rw [da]
  exact ⟨⟨X.cellsA,X.distinctA,fun c => (X.exactA c).trans (X.realA_iff c).symm,X.countA⟩,
    ⟨X.cellsB,X.distinctB,fun c => (X.exactB c).trans (X.realB_iff c).symm,X.countB⟩⟩

theorem families_finite : X.familyA.Finite ∧ X.familyB.Finite :=
  ⟨(count_cubes X.label_counts.1).1,(count_cubes X.label_counts.2).1⟩

theorem real_counts :
    X.familyA.ncard = 2 + 2^d * (X.g-1) - X.delta * X.g ∧
    X.familyB.ncard = (2^d-2)*(X.g-1) :=
  ⟨(count_cubes X.label_counts.1).2,(count_cubes X.label_counts.2).2⟩

/-- A valid cell incident to the diagonal at two distinct vertex times. -/
def twice (c : Vec d) : Prop :=
  X.valid c ∧ ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
    s < t ∧ vertex c (X.point s) ∧ vertex c (X.point t)

theorem ratio_lt {k l : Nat} : ratio k X.g < ratio l X.g ↔ k < l := by
  have hp : (0 : ℝ) < X.g := by exact_mod_cast X.gp
  rw [ratio,ratio,div_lt_div_iff_of_pos_right hp]
  norm_cast

theorem ordered_vertices {c : Vec d} (v : X.valid c) {s t : ℝ} (lt : s < t)
    (hs : vertex c (X.point s)) (ht : vertex c (X.point t)) :
    X.equi ∧ ∃ k < X.g, s = ratio k X.g ∧ t = ratio (k+1) X.g ∧
      X.cell k (mask d) = c := by
  obtain ⟨k,hk,rfl⟩ := (X.vertex_grid v).mp hs
  obtain ⟨l,hl,rfl⟩ := (X.vertex_grid v).mp ht
  obtain ⟨u,hu,eu⟩ := X.encode hk
  obtain ⟨w,hw,ew⟩ := X.encode hl
  have kl := X.ratio_lt.mp lt
  obtain ⟨same,rfl,rfl,_⟩ := X.overlap kl hu hw (eu.trans ew.symm)
  exact ⟨same,k,hl.1,rfl,rfl,eu⟩

theorem no_three {c : Vec d} (v : X.valid c) {r s t : ℝ} (rs : r < s) (st : s < t)
    (hr : vertex c (X.point r)) (hs : vertex c (X.point s)) (ht : vertex c (X.point t)) :
    False := by
  obtain ⟨_,k,_,hrk,hsk,_⟩ := X.ordered_vertices v rs hr hs
  obtain ⟨_,l,_,hrl,htl,_⟩ := X.ordered_vertices v (rs.trans st) hr ht
  have e : k = l := by
    have z := (ratio_eq X.gp X.gp).mp (hrk.symm.trans hrl)
    exact Nat.eq_of_mul_eq_mul_right X.gp z
  subst l
  exact st.ne (hsk.trans htl.symm)

theorem twice_iff (c : Vec d) :
    X.twice c ↔ X.equi ∧ ∃ k < X.g, X.cell k (mask d) = c := by
  constructor
  · rintro ⟨v,_,_,_,_,lt,hs,ht⟩
    obtain ⟨e,k,hk,_,_,hc⟩ := X.ordered_vertices v lt hs ht
    exact ⟨e,k,hk,hc⟩
  · rintro ⟨e,k,hk,rfl⟩
    have v := (X.valid_iff hk.le (Nat.le_refl (mask d))).mpr
      ⟨fun _ => rfl,fun eq => (hk.ne eq).elim⟩
    refine ⟨v,_,ratio_mem X.gp hk.le,_,ratio_mem X.gp (show k+1 ≤ X.g from hk),
      X.ratio_lt.mpr (Nat.lt_succ_self k), (X.vertex_grid v).mpr ⟨k,X.at_code hk.le _,rfl⟩,
      (X.vertex_grid v).mpr ⟨k+1,?_,rfl⟩⟩
    rw [X.collision e]
    exact X.at_code hk _

theorem double_count :
    (cube '' {c | X.twice c}).Finite ∧ (cube '' {c | X.twice c}).ncard = X.delta * X.g := by
  apply count_cubes
  by_cases e : X.equi
  · refine ⟨(List.range X.g).map (fun k => X.cell k (mask d)), ?_, ?_, ?_⟩
    · apply inj_nodup _ List.nodup_range
      intro k _ l _ h
      have eq := congrFun h X.base
      simp only [pure_one] at eq
      exact Nat.eq_of_mul_eq_mul_right (X.bp _) (Nat.add_right_cancel eq)
    · intro c
      simp only [List.mem_map,List.mem_range,X.twice_iff,e,true_and]
    · simp [delta,e]
  · exact ⟨[],List.nodup_nil,fun c => by simp [X.twice_iff,e],by simp [delta,e]⟩

theorem one_dimensional (Y : Box 1) :
    Y.g = Y.a 0 ∧ Y.delta = 1 ∧ Y.familyA.ncard = Y.a 0 ∧ Y.familyB.ncard = 0 := by
  have same : Y.equi := fun i j => congrArg Y.a (Subsingleton.elim i j)
  have g1 : Y.g = Y.a 0 := by
    have h := Y.scaled 0
    rwa [Y.equi_iff.mp same 0, Nat.mul_one] at h
  have de : Y.delta = 1 := ite_eq_left same
  obtain ⟨a,b⟩ := Y.real_counts
  rw [de,pow_one] at a
  have p := Y.gp
  refine ⟨g1,de,by omega,?_⟩
  simpa using b

theorem all_ones (h : ∀ i, X.a i = 1) : X.familyA.ncard = 1 ∧ X.familyB.ncard = 0 := by
  have same : X.equi := fun i j => (h i).trans (h j).symm
  have h1 := X.scaled X.base
  rw [X.equi_iff.mp same X.base, Nat.mul_one, h] at h1
  simpa [delta, same, h1] using X.real_counts

end
end Boxes.Box
