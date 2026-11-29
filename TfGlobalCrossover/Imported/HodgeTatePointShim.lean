module

public import Mathlib
public import Development.AbelianVarietyTheory.Definitions.Divisors.HodgeTateLatticePointFinrankTateModule

/-!
# A small Hodge–Tate `Point` shim

The upstream `HodgeTateLatticePointFinrankTateModule` module exposes the
Tate pairing, the Hodge–Tate map `alC`, and the dual Lie embedding `bLie`, but
not the kernel `W = ker alC` used by the annihilator statement.  This file
restores the few declarations which the pruned annihilator proof needs.
-/

@[expose] public section

noncomputable section

open GlobalTheory.HTLat

namespace GlobalTheory.HTLat.Point

variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C NNReal}
  {O : Type} [CommRing O] [Algebra O C] {Λ : Type} [CommRing Λ] [StarRing Λ]
  [Algebra ℤ_[p] C]

section Pairing

variable [IsAlgClosed C] [CharZero C] (P : Point p v O Λ)

/-- The Tate pairing on the Hodge–Tate module is alternating. -/
theorem pairV_swap (x y : P.V) : P.pairV x y = -P.pairV y x := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', neg_add]
  | tmul c s =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy', neg_add]
    | tmul d t =>
      rw [Point.pairV_tmul, Point.pairV_tmul, ← (isAlt_pairT P.A P.eps).neg_eq t s, neg_smul,
        mul_comm]

theorem isAlt_pairV (x : P.V) : P.pairV x x = 0 := by
  have h := P.pairV_swap x x
  exact self_eq_neg.1 h

theorem finrank_V : Module.finrank C P.V = 2 * P.A.g := by
  rw [Module.finrank_baseChange, hodgeTateLatticePoint_finrank_tateModule]

end Pairing

variable [IsAlgClosed C] [CharZero C] [Algebra ℤ_[p] O] [IsScalarTower ℤ_[p] O C]
  [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (P : Point p v O Λ)

/-- The kernel of the Hodge–Tate map, the "blind spot" of the continuous
representation. -/
def W : Submodule C P.V := LinearMap.ker P.alC

end GlobalTheory.HTLat.Point
