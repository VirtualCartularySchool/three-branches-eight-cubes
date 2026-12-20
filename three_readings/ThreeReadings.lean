module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Abel

/-! Three fixed differences on ordered triples, modulo a common translation. -/
public section

namespace ThreeReadings

inductive Branch where
  | p | q | r
  deriving DecidableEq

open Branch
abbrev Axes (K : Type*) := K × K × K
variable {K : Type*} [Field K]

def observe (i : Branch) (x : Axes K) : K :=
  match i with
  | p => x.1 - x.2.1
  | q => x.2.1 - x.2.2
  | r => x.2.2 - x.1

theorem observe_linear (i : Branch) (s t : K) (x y : Axes K) :
    observe i (s • x + t • y) = s * observe i x + t * observe i y := by
  cases i <;> simp only [observe, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, mul_sub] <;> abel

def CommonShift (x y : Axes K) : Prop :=
  ∃ t : K, y = (x.1 + t, x.2.1 + t, x.2.2 + t)

theorem three_iff (x y : Axes K) :
    (∀ i, observe i x = observe i y) ↔ CommonShift x y := by
  constructor
  · intro h
    have hb : y.2.1 = x.2.1 + (y.2.2 - x.2.2) := by
      calc
        _ = observe q y + y.2.2 := (sub_add_cancel _ _).symm
        _ = _ := by rw [← h q]; simp only [observe]; abel
    refine ⟨y.2.2 - x.2.2, Prod.ext ?_ (Prod.ext hb ?_)⟩
    · change y.1 = x.1 + (y.2.2 - x.2.2)
      calc
        _ = observe p y + y.2.1 := (sub_add_cancel _ _).symm
        _ = _ := by rw [← h p, hb]; simp only [observe]; abel
    · change y.2.2 = x.2.2 + (y.2.2 - x.2.2)
      abel
  · rintro ⟨t, rfl⟩ i
    cases i <;> simp [observe]

def shifts (K : Type*) [Field K] : Setoid (Axes K) where
  r := CommonShift
  iseqv := by
    constructor
    · exact fun x => (three_iff x x).mp (fun _ => rfl)
    · intro x y h
      exact (three_iff y x).mp fun i => ((three_iff x y).mpr h i).symm
    · intro x y z h g
      exact (three_iff x z).mp fun i =>
        ((three_iff x y).mpr h i).trans ((three_iff y z).mpr g i)

abbrev State (K : Type*) [Field K] := Quotient (shifts K)

def read (i : Branch) : State K → K :=
  Quotient.lift (observe i) fun x y h => (three_iff x y).mpr h i

variable {i j k : Branch}

/-- The three labels are quantified in order. No cyclic-order restriction. -/
theorem third (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : State K) :
    read k x = -(read i x + read j x) := by
  induction x using Quotient.inductionOn with
  | _ a =>
    change observe k a = -(observe i a + observe j a)
    cases i <;> cases j <;> cases k <;> first | contradiction | (simp only [observe]; abel)

theorem two_determine (hij : i ≠ j) (x y : State K) :
    (read i x = read i y ∧ read j x = read j y) ↔ x = y := by
  refine ⟨fun ⟨hi, hj⟩ => ?_, by rintro rfl; exact ⟨rfl, rfl⟩⟩
  have hall : ∀ k, read k x = read k y := by
    intro k
    by_cases hik : i = k
    · exact hik ▸ hi
    by_cases hjk : j = k
    · exact hjk ▸ hj
    rw [third hij hik hjk x, third hij hik hjk y, hi, hj]
  clear hi hj
  induction x, y using Quotient.inductionOn₂ with
  | _ a b => exact Quotient.sound ((three_iff a b).mp hall)

theorem two_iff (hij : i ≠ j) (x y : Axes K) :
    (observe i x = observe i y ∧ observe j x = observe j y) ↔ CommonShift x y :=
  (two_determine hij (Quotient.mk (shifts K) x) (Quotient.mk (shifts K) y)).trans Quotient.eq

/-- A representative with c = 0 for each compatible list of differences. -/
theorem reconstruct (f : Branch → K) (h : f p + f q + f r = 0) :
    ∀ i, observe i (f p + f q, f q, 0) = f i := by
  intro i
  cases i <;> simp [observe, eq_neg_of_add_eq_zero_right h]

theorem pair_unique (hij : i ≠ j) (u v : K) :
    ∃! x : State K, read i x = u ∧ read j x = v := by
  let f (b : Branch) := if b = i then u else if b = j then v else -(u + v)
  have hs : f p + f q + f r = 0 := by
    cases i <;> cases j <;> simp_all [f]
    abel
  let x : State K := Quotient.mk (shifts K) (f p + f q, f q, 0)
  have hx : ∀ b, read b x = f b := reconstruct f hs
  have hi : read i x = u := by simp [hx, f]
  have hj : read j x = v := by simp [hx, f, Ne.symm hij]
  refine ⟨x, ⟨hi, hj⟩, ?_⟩
  rintro y ⟨yi, yj⟩
  exact (two_determine hij y x).mp ⟨yi.trans hi.symm, yj.trans hj.symm⟩

/-- Every value of a single reading occurs on at least two distinct classes. -/
theorem one_insufficient (i : Branch) (u : K) :
    ∃ x y : State K, read i x = u ∧ read i y = u ∧ x ≠ y := by
  obtain ⟨j, hij⟩ : ∃ j, i ≠ j := by
    cases i
    · exact ⟨q, by decide⟩
    · exact ⟨r, by decide⟩
    · exact ⟨p, by decide⟩
  obtain ⟨x, ⟨xi, xj⟩, _⟩ := pair_unique hij u 0
  obtain ⟨y, ⟨yi, yj⟩, _⟩ := pair_unique hij u 1
  exact ⟨x, y, xi, yi, fun e => zero_ne_one (xj.symm.trans ((congrArg (read j) e).trans yj))⟩

/-- Exact successive ranges for any of the six reading orders. -/
theorem increments_110 (K : Type*) [Field K] (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∀ u : K, ∃ x : State K, read i x = u) ∧
    (∀ u v : K, ∃! x : State K, read i x = u ∧ read j x = v) ∧
    (∀ u v w : K, (∃ x : State K, read i x = u ∧ read j x = v ∧ read k x = w) ↔
      w = -(u + v)) := by
  refine ⟨fun u => ?_, pair_unique hij, fun u v w => ?_⟩
  · obtain ⟨x, _, hx, _⟩ := one_insufficient i u
    exact ⟨x, hx⟩
  · constructor
    · rintro ⟨x, hi, hj, hk⟩
      rw [← hk, third hij hik hjk x, hi, hj]
    · rintro rfl
      obtain ⟨x, ⟨hi, hj⟩, _⟩ := pair_unique hij u v
      exact ⟨x, hi, hj, by rw [third hij hik hjk x, hi, hj]⟩

end ThreeReadings
