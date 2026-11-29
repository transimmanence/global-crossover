module

public import Mathlib
public import Development.AbelianVarietyTheory.Definitions.Divisors.IotaScalarOne

/-!
# Determinant elements and their orders

The upstream `IotaScalarOne` module was pruned when the `Ainf`-frame package
was reorganised, but the `IsDetElt` predicate and its companions are still
used by the Hodge–Tate kernel chain.  This file restores the small amount of
notation needed by that chain, while leaving the (unused) frame machinery out.
-/

@[expose] public section

noncomputable section

open WittVector Ideal Matrix GlobalTheory.Sandwich TensorProduct

namespace GlobalTheory.DetInv

variable (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]

/-- The `ℤ_[p]`-algebra structure on `Ainf p O` used to form the tensor
product `RL`. -/
scoped instance algA : Algebra ℤ_[p] (Ainf p O) := (ofPadic p O).toAlgebra

variable (Λ : Type) [CommRing Λ] [Algebra ℤ_[p] Λ]

/-- The ring in which determinant elements live. -/
abbrev RL : Type := Ainf p O ⊗[ℤ_[p]] Λ

variable {p O Λ}

/-- The natural map from `Ainf p O` into `RL p O Λ`. -/
abbrev inA (a : Ainf p O) : RL p O Λ := algebraMap (Ainf p O) (RL p O Λ) a

/-- A character `f : RL p O Λ →+* O` is a theta-character when it is the
product of the Fontaine theta map on `Ainf p O` and a ring homomorphism on
`Λ`. -/
def IsTheta (σ : Λ →+* O) (f : RL p O Λ →+* O) : Prop :=
  ∀ (a : Ainf p O) (l : Λ), f (a ⊗ₜ l) = fontaineTheta O p a * σ l

/-- The leading-term relation: `r` has the same leading term as `ξ ^ n`,
up to the auxiliary unit `s`, when evaluated through `f`. -/
def Lead {R C : Type} [CommRing R] [Field C] (f : R →+* C) (ξ r : R) (n : ℕ) (c : C) : Prop :=
  ∃ s t : R, f s ≠ 0 ∧ s * r = ξ ^ n * t ∧ f t = c * f s

/-- A determinant element with the two divisibility properties used in the
proof of the Hodge–Tate annihilator theorem. -/
def IsDetElt (ε : PreTilt O p) (ψ : RL p O Λ →+* RL p O Λ) (N : ℕ) (Δ : RL p O Λ) : Prop :=
  Δ ∣ (inA (mu ε) : RL p O Λ) ^ N ∧
    ∃ g, Δ = g * ψ Δ ∧ g ∣ (inA (xi ε) : RL p O Λ) ^ N

/-- The order conditions on a determinant element at all theta characters. -/
def HasOrders (C : Type) [Field C] [Algebra O C] (ε : PreTilt O p) (N : ℕ)
    (Δ : RL p O Λ) (a : (Λ →+* O) → ℕ) (c : (Λ →+* O) → C) : Prop :=
  ∀ σ f, IsTheta σ f →
    a σ ≤ N ∧ c σ ≠ 0 ∧ Lead ((algebraMap O C).comp f) (inA (xi ε)) Δ (a σ) (c σ)

/-- An automorphism of `O` which is induced by an automorphism of `C` that
preserves the valuation. -/
def IsIsom (C : Type) [Field C] [Algebra O C] (v : Valuation C NNReal)
    (γ : O ≃+* O) : Prop :=
  ∃ γC : C ≃+* C, (∀ x, γC (algebraMap O C x) = algebraMap O C (γ x)) ∧ ∀ z, v (γC z) = v z

end GlobalTheory.DetInv
