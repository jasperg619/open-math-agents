import OMAReductions.R_mse_3040258_R1
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.Order.Field

open Filter Topology
open scoped BigOperators

namespace SeparableSumH1

def Representable (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ (g h : ℕ → ℝ → ℝ), ∀ x y : ℝ,
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, g n x * h n y)
      atTop (𝓝 (f x y))

/-- Every function of x alone belongs to the representable class. -/
theorem first_coordinate (φ : ℝ → ℝ) : Representable (fun x _ => φ x) := by
  refine ⟨fun n x => if n = 0 then φ x else 0, fun _ _ => 1, ?_⟩
  intro x y
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  simp only [mul_one]
  symm
  rw [Finset.sum_eq_single 0]
  · simp
  · intro n _ hn
    simp [hn]
  · intro h
    exact (h (Finset.mem_range.mpr (lt_of_lt_of_le (by decide : 0 < (1 : ℕ)) hN))).elim

noncomputable def embedPowerSet : Set ℝ ↪ {f : ℝ → ℝ → ℝ // Representable f} := by
  classical
  let indicator (s : Set ℝ) (x : ℝ) : ℝ := if x ∈ s then 1 else 0
  refine ⟨fun s => ⟨fun x _ => indicator s x, first_coordinate (indicator s)⟩, ?_⟩
  intro s t heq
  ext x
  have h := congrArg (fun (f : {f : ℝ → ℝ → ℝ // Representable f}) => f.val x 0) heq
  change indicator s x = indicator t x at h
  by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;> simp_all [indicator]

/-- Refutes the cardinality premise in public reduction mse-3040258.R1.H1,
    not the parent problem about existence of a non-representable function. -/
theorem not_small : ¬ Cardinal.mk {f : ℝ → ℝ → ℝ // Representable f} ≤ Cardinal.mk ℝ := by
  intro hs
  have hi := Cardinal.mk_le_of_injective embedPowerSet.injective
  have hc : Cardinal.mk ℝ < Cardinal.mk (Set ℝ) := by
    rw [Cardinal.mk_set]
    exact Cardinal.cantor _
  exact (not_le_of_gt hc) (hi.trans hs)

end SeparableSumH1


theorem OMA.disproof : ¬ OMA.R_mse_3040258_R1.H1 :=
  SeparableSumH1.not_small
