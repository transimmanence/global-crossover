# TF Global Crossover

A Lean 4 + Mathlib library that formalises a structural pattern called the
**Global Crossover Principle**.

## The Global Crossover Principle

The guiding heuristic of the project is:

> Distinct domains need not preserve their complete informational content
> under cross-domain representation. They must, however, remain subject to
> constraints that permit global coherence. The relationship between local
> representations and global invariants may be reciprocal: local structures
> contribute to the establishment or expression of global invariants, while
> those invariants constrain the admissible configurations of the local
> structures. The Gap mediates this relationship by constraining the
> aggregate behaviour of otherwise non-equivalent local representations,
> without requiring the participating structures to become equivalent.

The key is that crossover does not mean equivalence. It means mutual
constraint under controlled representation. A discrete structure and
a continuous structure need not be isomorphic, nor must either be fully
reconstructible from the other.

What is necessary is a mediating construction that:

1. Allows each domain to contribute its own structural information.
2. Preserves a specified invariant across transformations.
3. Accounts for information lost or altered at each intermediate representation.
4. Maintains global consistency under recursive transformations.
5. Produces a result that can be evaluated within both domains.

The Lean development across the mathematical modules treats "The Gap" as a
**structural analogy**, not as an object with an independent definition. A
`GapMediation` is a mechanism that turns domain-specific evidence into an
equality of selected invariants (such as a norm identity, product formula,
identity theorem for analytic functions, or Poisson summation), while the
more general `RelationalCrossover` interface accommodates compatibility via
order relations (`HeterogeneousConstraintCrossover`), exactness
(`ExactnessCrossover`), mutual orthogonal annihilation
(`AnnihilatorPairingCrossover`), or base-change localisation
(`SandwichMediation`).

### Structural Bridge to `AppendixAF`

The repository also carries a local copy of `AppendixAF` (TF's pre-linear,
constructive Level 0 syntax) together with a taxonomic bridge mapping its
constructions onto the polymorphic interfaces (`LossyInvariantCertificate`,
`HeterogeneousConstraintCrossover`, `AdmissibleCrossover`, `MetaCrossover`,
and strict `RelationalCrossover _ _ Nat (· < ·)`). The bridge deliberately
respects the distinction between the two uses of "Gap": `GapMediation` closes
compatible invariants into `Eq`, whereas `AppendixAF`'s context-indexed
`GapIndex` models non-collapsing mediation (`τ ↔ ¬`, committed cell traces)
via strict `· < ·` order without forcing `Eq`-closure or linear-algebraic
structure onto Level 0.

### Finite marks, L1 substitution, and closure-fiats

`HFSCrossover.lean` records the small finite-mark reading of the `L0 ↔ L1`
seam:

- `HFCode` is a minimal nested-mark tree. Membership is well founded by
  structural size, giving `HFCode.mem_irrefl` and the finite `K13` statement
  `HFCode.no_total_holder`: no finite mark tree contains itself, and none
  contains every mark tree.
- `extensionalMarkTree` forgets `GapIndex` provenance and the continuous `~`
  layer while retaining the nested mark shape. `extensionalityCertificate`
  packages this as a `LossyInvariantCertificate`, the finite-set analogue of
  `discreteSkeleton_lossy`.
- `ApproxInterface` exposes an `UnboundedTrajectory` as a finite-precision
  query `query n`. `no_finite_discharge_captures` says that every single
  `FiniteDischarge` is eventually outrun by some finite query; the completed
  stream is never held as one Level 0 value.

This is an LSP-facing statement about finite query interfaces, not a
model-theoretic derivation of full ZFC inside Level 0. A full ZFC/`ω`/`𝒫(ω)`
wrapper would remain a local Level 1 closure-fiat: Gödel's second theorem rules
out a finitary Level 0 certificate of its consistency, which is exactly the
kind of unguaranteed stipulation the `AppendixAF` account already treats as a
`CTN`-indexed discharge rather than an external foundation.

### Equality versus compatibility

The central conceptual distinction is:

- **equality** demands that two local representations have the same value;
- **compatibility** demands only that they satisfy a relation preserving a
  shared invariant.

The number-field example exhibits the second:

$$
\sigma_+(a) \neq \sigma_-(a),
\qquad
\sigma_+(a)\,\sigma_-(a) = 1.
$$

The two real embeddings of $a = 3 + 2\sqrt2$ are unequal, but their product
is the absolute field norm, so they remain globally coherent. More generally,

$$
A_K(a) = |N_{K/\mathbb{Q}}(a)|,
\qquad
F_K(a) = |N_{K/\mathbb{Q}}(a)|^{-1},
\qquad
A_K(a)F_K(a) = 1,
$$

where $A_K$ is the Archimedean aggregate and $F_K$ the finite-place
aggregate. Global coherence does not require local equivalence; it can arise
through reciprocal constraint.

### Information loss and surviving invariants

The abstract layer separates two questions that are easy to conflate:

- is a selected invariant preserved by a representation map?
- is the representation genuinely lossy?

`InvariantSurvivesLoss` records a factorisation $I = R \circ C$: the invariant
$I$ is recoverable from the compressed output $C(x)$. `HasInformationLoss`
and `LossyInvariantCertificate` add an explicit witness that $C$ identifies
two distinct inputs. The resulting principle is

$$
C(x_1) = C(x_2) \implies I(x_1) = I(x_2),
$$

even when $x_1 \neq x_2$. `HeterogeneousInvariantCrossover` covers the
related case where two possibly different domains become admissible only when
they agree in a common invariant space.

The library also provides two further structural interfaces that are not
lossy-invariant statements:

- `CrossPairing` and `AnnihilatorPairingCrossover` pair two possibly different
  modules and express the blind spots of two representations as mutual
  annihilators;
- `SandwichMediation` records two integral lattices separated by a scaling
  defect, together with their equality after the defect is inverted.

---

## Worked examples

### 1. Number fields and $\mathbb{Q}(\sqrt2)$

The field $K = \mathbb{Q}(\sqrt2)$ is constructed as an adjoined root of
$X^2 - 2$. The development proves:

- the polynomial is irreducible and the field has degree two;
- there are exactly two real infinite places, both explicitly constructed,
  and no complex places;
- for the unit $a = 3 + 2\sqrt2$, $\sigma_+(a) = 3 + 2\sqrt2$ and
  $\sigma_-(a) = 3 - 2\sqrt2$, with distinct local contributions whose
  product is $1$;
- the algebraic and absolute norms of the unit are $1$, and both global
  aggregates equal $1$;
- the finite-place aggregate is the inverse of the absolute norm, and the
  global product formula holds.

The unit case is elegant but slightly misleading, because both global
aggregates are individually $1$. The sharper example is the **non-unit**

$$
a = 2 + \sqrt2,
\qquad
N(a) = 2.
$$

Here

$$
A_K(a) = 2,
\qquad
F_K(a) = \tfrac12,
\qquad
A_K(a)F_K(a) = 1,
$$

so neither aggregate is $1$, and the reciprocal compensation is visible.
The general element $a + b\sqrt2$ is also handled: its norm is
$a^2 - 2b^2$, the two real contributions multiply to the absolute norm, and
units with $a^2 - 2b^2 = \pm 1$ are recovered as a special case.

These results are packaged as `SqrtTwoCrossoverCertificate` and
`SqrtTwoNonUnitCrossoverCertificate`, and abstracted by
`ReciprocalCrossoverPattern`.

### 2. Zeta and theta

The zeta/theta example compares two representations of the completed Riemann
zeta function:

- the arithmetic side: the Dirichlet series, multiplied by the real Gamma
  factor;
- the continuous side: the Mellin transform of the normalized Jacobi theta
  kernel.

The development proves the Mellin–Dirichlet identity on the convergence
half-plane $\mathrm{Re} s > 1$, constructs the Jacobi theta
functional-equation pair, identifies its regularized Mellin continuation with
Mathlib's regularized completed zeta function, and obtains agreement of the
two completed-zeta profiles on the open critical strip.

A `GapMediation` instance records the local-to-global step explicitly: the
two entire continuations agree on a nonempty open region, so the identity
theorem forces global agreement. On the critical strip, away from the poles,
the unregularized completed functions agree.

The library also proves that the two representations have the same zero set
in the critical strip, that this zero set is exactly the nontrivial zeta-zero
set, and that the critical-strip Riemann hypothesis can be transported
between the two representations. **RH is only ever a hypothesis**; it is not
proved.

### 3. Poisson and Fourier

For a Schwartz function $f$ and translation parameter $x$, Poisson
summation identifies:

- the lattice periodization $\sum_{n \in \mathbb{Z}} f(x+n)$;
- the Fourier-side periodization over the dual lattice.

The library packages this equality as a `GlobalCrossover`, as a two-stage
mediation/aggregation construction, and as an admissibility certificate. Two
aggregations are compared: identity aggregation, which retains the full
complex value, and real-part aggregation, which is explicitly lossy and has a
concrete collision witness.

### 4. Lossy invariant crossovers

The three principal examples also instantiate the lossy-invariant interfaces:

- **Poisson periodisation.** The map $f \mapsto P(f)$ is non-injective:
  translating a Schwartz function by one leaves its periodisation unchanged.
  A compactly supported bump centred at zero supplies the explicit witness.
- **Number-field finite-place compression.** The finite-place product
  determines the absolute field norm by inversion, but it identifies the
  distinct elements $1$ and $-1$.
- **Zeta–theta zero-set extraction.** A completed-value profile determines its
  zero set, but the constant profiles $1$ and $2$ have the same empty zero
  set.

These are bundled by `threeLossyInvariantCrossoverCertificate`; the
non-injectivity of all three compressions is recorded by
`allThreeLossyCompressionsAreNoninjective`. The formal statement is about the
chosen compressions, not about non-injectivity of the Mellin transform or the
completed-zeta construction itself.

### 5. Hodge–Tate: annihilators and lattice sandwiches

Two additional abstract interfaces are exercised by Hodge–Tate:

- `AnnihilatorPairingCrossover`: the kernel of the Hodge–Tate map is the
  orthogonal complement, under the Tate pairing, of the span of the dual Lie
  lattice. Both quotient representations are genuinely lossy, and their blind
  spots annihilate each other.
- `SandwichMediation`: the Hodge–Tate lattice and the de Rham lattice satisfy
  $N \cdot \mathrm{omLat} \le \mathrm{htLat} \le \mathrm{omLat}$. After
  inverting the level $N$, or after base change to any ring in which $N$
  is a unit, the two lattices agree.

### 6. Further exactness and inequality examples

- `BrauerHasseNoetherCrossover.lean` packages the localisation sequence for
  Brauer groups as an `ExactnessCrossover`: localisation is injective, its
  range is the kernel of the sum of local invariants, and the obstruction map
  is surjective.
- `HarderNarasimhanCrossover.lean` packages the slope profile, polygon
  envelope, threshold subobject, and shift covariance of the
  Harder–Narasimhan theorem.
- `SuccessiveMinimaCrossover.lean` packages Minkowski's second theorem as a
  `HeterogeneousConstraintCrossover` between local and global geometric views.

---

## Reading the structural echoes

The lossy-invariant examples share a common Lean bookkeeping pattern, but they
do not establish that their underlying mechanisms are the same:

| Example | Why compression identifies inputs |
| --- | --- |
| Poisson periodisation | Unit translation leaves the periodised profile unchanged. |
| Number-field product formula | Different elements can have the same norm information. |
| Zeta–theta zero sets | Observation retains vanishing loci, not all profile values. |

The reasons for information loss therefore differ: symmetry in the Poisson
example, local-global compatibility in the number-field example, and deliberate
coarsening in zero-set extraction. `LossyInvariantCrossover` is an abstraction
over these examples, not evidence of a deeper identity between them.

The principal examples should also not be treated as independent lineages.
Tate's thesis relates adelic Poisson summation, local zeta integrals, and
global functional equations in a shared harmonic-analytic framework, while the
zeta–theta relationship is closely connected to Fourier/Mellin machinery and
the number-field product formula has a fundamental adelic interpretation. This
common lineage makes cross-example comparison useful, but it weakens claims
that the examples confirm one pattern through unrelated foundations.

Promising future examples are those that introduce a genuinely different
cross-representation relation, while remaining explicit about lineage and
mechanism. For example, Weil explicit formulas could relate arithmetic data
with zero/pole data, trace formulas could relate spectral and geometric data,
and Pontryagin duality could examine an exchange between a group and its
characters. These are research directions, not results formalised here.

For a candidate crossover, ask:

- does it arise from essentially the same harmonic-analytic or adelic
  architecture as an existing example?
- what two genuinely different descriptions or representations does it relate?
- what relation connects them?
- what information is lost in passing between them?
- what remains invariant, and is that loss forced by symmetry, compatibility,
  duality, or the chosen observation?
- would the example remain interesting if it did not fit the existing
  `LossyInvariantCrossover` abstraction?

The Lean library is a repository of precise mathematical observations and
comparisons, not a formal model of the TLO's Gap. It is most disciplined when
it formalises the mathematics accurately, distinguishes each mechanism, and
records common structure without assuming common origin or treating
cross-domain correspondence as validation of the TLO's axioms.

---

## Architecture

The abstraction is built in layers. Each layer adds a requirement that a
crossover must satisfy.

| Layer | Main structures | Purpose |
| --- | --- | --- |
| Product formula | `archimedeanFactor`, `finitePlaceFactor`, `globalProductFormula` | Split the number-field product formula into local factors. |
| Reciprocal pattern | `ReciprocalCrossoverPattern` | A shared nonzero invariant with reciprocal local and global aggregates; compatibility $A \cdot F = 1$ is derived, not assumed. |
| Invariant interface | `GlobalCrossover`, `InverseGlobalCrossover`, `HeterogeneousInvariantCrossover` | Two possibly different domains, selected maps into a common invariant, and coherence of those invariants. No isomorphism is required. |
| Pairing and annihilators | `CrossPairing`, `AnnihilatorPairingCrossover` | Pair two possibly different modules and certify that the blind spots of two representations are mutual annihilators. |
| Lattice sandwich | `SandwichMediation` | Two integral lattices with `scale • continuous ≤ discrete ≤ continuous`; they agree after inverting the scale or after suitable base change. |
| Invariant preservation and loss | `LossyInvariantCrossover`, `InvariantSurvivesLoss`, `HasInformationLoss`, `LossyInvariantCertificate`, `AggregationWitness` | Separate invariant preservation from injectivity, and require an explicit collision witness for genuine loss. |
| Meta-crossover | `RelationalCrossover`, `MetaCrossover` | Compare crossover certificates through a common meta-invariant; compatibility may be equality, order, orthogonality, exactness, or base-change equality. |
| Gap mediation | `CrossoverCandidate`, `GapRule`, `GapMediation` | A candidate is coherent only after a mechanism-specific rule acts on evidence. |
| Two-stage Gap | `RepresentationMediation`, `AggregationStage`, `TwoStageGap` | Mediate first into a common space, then aggregate to a selected invariant. Aggregation may be lossy. |
| Admissibility | `CertifiedRepresentationMediation`, `RepresentationAdmissibility`, `AggregationControl`, `AdmissibleCrossover` | Require evidence-backed mediation, nontrivial representation fidelity, and a controlled (lossless or explicitly lossy) aggregation. |
| Domain contrast | `DomainSignature`, `CrossDomainContrast`, `DomainAdmissibleCrossover` | Record that the two sides carry distinct declared native aspects, while preserving their selected observations. |
| Primitive realization | `PrimitiveRealizedMediation` | Keep the actual primitive data (field element, Dirichlet series, theta kernel, Schwartz function) visible beneath the mediator. |

A useful summary theorem is
`any_observable_preserves_mediated_equality`: once two representations agree
in a mediator, every deterministic observation of the aggregate agrees, with
no injectivity assumption.

The three concrete examples all satisfy the admissibility and domain-contrast
interfaces:

- `three_crossover_admissibility_certificates`
- `three_aggregation_behaviours`
- `three_domainAdmissibility_certificates`

The lossy-invariant layer is summarised by:

- `threeInvariantCrossoverCertificates`
- `threeLossyInvariantCrossoverCertificate`
- `allThreeLossyCompressionsAreNoninjective`

The Hodge–Tate examples are exposed as `HodgeTate.annihilatorCrossover` and
`hodgeTateSandwich`, with their base-change and localisation theorems.

---

## Module map

### Root

- `TfGlobalCrossover.lean` — imports the main library modules; the default
  `lake build` target.

### Product formula and local/global invariants

- `ProductFormula.lean` — Archimedean and finite-place factors, global product
  formula, finite-place norm identity.
- `LocalGlobalNorm.lean` — derives both factors from the absolute field norm;
  logarithmic balance.
- `LogarithmicBalance.lean` — signed local logarithmic conservation.
- `InformationLoss.lean` — distinct local profiles with the same global
  aggregate; the rational $2/3$ witness.
- `GlobalCompatibility.lean` — finite-profile aggregation and a zero-sum
  compatibility predicate.
- `AutomorphicPeriods.lean` — scalar period-value interface; any nonzero value
  satisfies the product formula. This is not a formalisation of automorphic
  forms.

### Abstract crossover and Gap architecture

- `AbstractCrossover.lean` — the pure abstract interfaces: `GlobalCrossover`,
  `InverseGlobalCrossover`, `CrossPairing`, `AnnihilatorPairingCrossover`,
  `SandwichMediation`, `HeterogeneousConstraintCrossover`,
  `ExactnessCrossover`, `HeterogeneousInvariantCrossover`,
  `LossyInvariantCrossover`, `InvariantSurvivesLoss`,
  `LossyInvariantCertificate`, `ReciprocalCrossoverPattern`, Gap mediation,
  two-stage mediation/aggregation, admissibility, domain contrast, and
  primitive realization.
- `InvariantSurvivesLoss.lean` — generic theorem that equal compressed outputs
  force equal selected invariants.
- `MetaCrossover.lean` — relation-parameterised meta-crossovers, canonical
  meta-invariants for the abstract certificate types, conversions from those
  types to the relational interface, and a generic pairing/sandwich coherence
  bridge.
- `GlobalCrossover.lean` — the number-field common-invariant example and
  generic aggregation witnesses.
- `GlobalGap.lean` — number-field and zeta/theta instances of the Gap
  interface.
- `GapAggregation.lean` — generic information loss and number-field and
  zero-set examples built on the two-stage interface.
- `MediationComparison.lean` — concrete evidence-backed mediations for the
  three examples.
- `InvariantCrossover.lean` — number-field, zeta/theta, and Poisson instances
  of heterogeneous invariant and lossy invariant crossovers, bundled with
  factorisation and non-injectivity certificates.
- `CrossoverAdmissibility.lean` — concrete fidelity witnesses and admissible
  crossovers.
- `DomainContrast.lean` — concrete domain signatures and structure-preserving
  examples for the number-field, zeta/theta, Poisson, Brauer–Hasse–Noether,
  Harder–Narasimhan, and successive-minima crossovers.
- `PrimitiveRealization.lean` — primitive data beneath each representation.

### Transimmanence Level 0 bridge

- `AppendixAF.lean` and `AppendixAF/` — the constructive Level 0 syntax, its
  finite discharge calculus, and the representational-closure metatheory,
  split into topical submodules under `AppendixAF/`; `AppendixAF.lean` is the
  umbrella module and preserves the original import path.
- `TransimmanenceBridge.lean` — instantiates the abstract crossover interfaces
  with Appendix AF: representational closure as a lossy invariant certificate
  and a meta-crossover, uncommitted evaluation as a lossy invariant,
  `ExpandsStar` as a heterogeneous constraint crossover, syntactic joints and
  distinction-cell traces as strict relational crossovers, and chiral polar
  folding as a primitive-realized admissible crossover. The linear-algebraic
  interfaces (`ExactnessCrossover`, `AnnihilatorPairingCrossover`,
  `SandwichMediation`) are deliberately not imposed on the pre-linear syntax.

### Lossy invariant crossovers

- `NumberFieldLossyInvariant.lean` — finite-place compression, recoverable
  absolute norm, and the `1`/`-1` collision.
- `PoissonLossyInvariant.lean` — forgetting the Fourier-side coordinate while
  retaining the lattice-side invariant; explicit lossy certificate.
- `PoissonPeriodizationNoninjective.lean` — translation invariance of the
  periodisation profile and a bump-function witness of non-injectivity.
- `ZetaThetaLossyInvariant.lean` — zero-set compression of completed-value
  profiles and its non-injectivity.
- `ZetaThetaZeroSetCompression.lean` — standalone zero-set compression module;
  it is not imported by the root because `ZetaThetaLossyInvariant.lean`
  provides the same compression for the lossy-invariant bundle.

### Number fields and $\mathbb{Q}(\sqrt2)$

- `NumberFieldLocalVariation.lean` — individual infinite-place contributions.
- `NumberFieldRealPlaceVariation.lean` — real-place contributions as absolute
  values of embeddings.
- `NumberFieldSqrtTwo.lean` — construction of $\mathbb{Q}(\sqrt2)$, the root
  $\sqrt2$, and the unit $3 + 2\sqrt2$.
- `NumberFieldSqrtTwoEmbeddings.lean` — the two real embeddings and the unit
  product.
- `NumberFieldSqrtTwoPlaces.lean` — infinite places, their reality, their
  distinctness, and local contribution values.
- `NumberFieldSqrtTwoNorm.lean` — power basis, multiplication matrix, norms,
  aggregates, and place counting.
- `NumberFieldSqrtTwoPlaceClassification.lean` — the two real places exhaust
  all real places.
- `NumberFieldSqrtTwoCrossover.lean` — the consolidated unit certificate.
- `NumberFieldSqrtTwoGeneralElement.lean` — general $a + b\sqrt2$.
- `NumberFieldSqrtTwoNonUnit.lean` — the non-unit $2 + \sqrt2$ and its
  reciprocal compensation.
- `NumberFieldInvariantDirections.lean` — aggregate-first and
  invariant-first readings.
- `NumberFieldCompatibilityWithoutEquality.lean` — reciprocal compatibility
  without local equality.
- `ReciprocalCrossoverPattern.lean` — reusable reciprocal pattern; compatibility
  is derived rather than assumed.

### Zeta, theta, and Mellin

- `ZetaSymmetry.lean` — Dirichlet series, completed zeta, reflection symmetry,
  centered evenness.
- `GaussianTheta.lean` — Gaussian Poisson summation and Jacobi theta on the
  imaginary axis.
- `ReciprocalConstraint.lean` — reciprocal-parameter Gaussian theta
  constraints and their involution.
- `MellinZeta.lean` — the Mellin–Dirichlet bridge and the completed-zeta
  identification on $\mathrm{Re} s > 1$.
- `ThetaFunctionalEquation.lean` — modular split of the theta kernel and the
  symmetric tail expression. The integral-splitting theorem is not yet
  proved here.
- `ThetaFEPair.lean` — Jacobi theta as a Mathlib `WeakFEPair`, with reflection
  symmetry of the Mellin continuation.
- `ThetaZetaIdentification.lean` — global identification of the regularized
  theta continuation with `completedRiemannZeta₀` by analytic uniqueness.
- `ThetaZeroBridge.lean` — zero correspondence in the critical strip and the
  RH change-of-representation.
- `ZetaThetaGlobalCrossover.lean` — the zeta/theta `GlobalCrossover`, zero
  sets, and RH transport.
- `GapMediation.lean` — `AnalyticGapMediation` and the identity-theorem
  mediation step.
- `ZetaThetaRepresentationBridge.lean` — primitive Dirichlet/theta
  faithfulness on the convergence half-plane.

### Poisson and Fourier

- `PoissonCrossover.lean` — lattice and Fourier periodizations and their
  `GlobalCrossover`.
- `PoissonGapAggregation.lean` — identity and real-part aggregations, with an
  explicit collision witness.
- `PoissonRepresentationalReciprocity.lean` — both orientations of the
  representation relation and observation agreement.

### Hodge–Tate annihilators and lattice sandwiches

- `HodgeTateAnnihilatorCrossover.lean` — Tate pairing, left and right
  orthogonal complements, and the Hodge–Tate annihilator crossover.
- `HodgeTateSandwichCrossover.lean` — Hodge–Tate and de Rham lattices as a
  `SandwichMediation`, with base-change and localisation equality.
- `Imported/HodgeTateKernelAnnihilator.lean` — adapted upstream
  kernel-annihilator theorem.
- `Imported/HodgeTatePointShim.lean` — the `Point.W` kernel and pairing facts
  needed by the annihilator proof.
- `Imported/EqZeroOfForallDual.lean` — dual-separation lemma and membership
  criterion for the Hodge–Tate kernel.
- `Imported/OmegaFreeFiniteBijectiveOfSmooth.lean` — finiteness, freeness, and
  duality of invariant differentials for smooth group schemes.
- `Imported/IsDetEltOne.lean` — determinant-element notation restored for the
  Hodge–Tate kernel chain.

### Exactness, Harder–Narasimhan, and successive minima

- `BrauerHasseNoetherCrossover.lean` — the Brauer–Hasse–Noether exact sequence
  as an `ExactnessCrossover`.
- `HarderNarasimhanCrossover.lean` — the slope-profile/polygon adapter,
  threshold crossover, and shift covariance.
- `SuccessiveMinimaCrossover.lean` — Minkowski's second theorem as a
  heterogeneous constraint crossover between local and global views.

---

## Building

```sh
git submodule init
git submodule update
lake build
```

The checked build completes successfully with all modules imported by the
root target.

---

## Scope and limitations

This library is deliberately explicit about what it does and does not claim.

- "The Gap" is used as a structural analogy. The product formula, analytic
  continuation, and Poisson summation are mathematical mechanisms that exhibit
  a Gap-like mediating role; they are not identified with an ontological Gap.
- The zeta/theta development formalises the comparison of two representations
  of completed zeta. It does not give a new proof of the functional equation.
  `ThetaFunctionalEquation.lean` records the modular split and tail symmetry,
  but not yet the improper-integral splitting that would connect the tail
  expression to the Mellin continuation.
- `AutomorphicPeriods.lean` is a scalar interface, not a formalisation of
  automorphic forms, theta lifts, Petersson norms, lattices, or
  Galois-cohomological bounds.
- Domain contrast is relative to explicitly declared native aspects. It does
  not assert that the underlying carrier types are non-isomorphic; indeed the
  number-field example uses two copies of $\mathbb{R}$.
- The Poisson example is one-dimensional, for Schwartz functions on
  $\mathbb{R}$.
- The lossy-invariant examples establish non-injectivity of the chosen
  compression maps (periodisation, finite-place product, and zero-set
  extraction), not of the underlying Mellin transform, completed-zeta
  construction, or Fourier transform.
- The Hodge–Tate, Brauer–Hasse–Noether, Harder–Narasimhan, and
  successive-minima modules are TF-facing adapters around imported upstream
  formalisations. The mathematical content is supplied by those sources; the
  TF modules package it in the abstract crossover interfaces.
- The reciprocal crossover pattern derives $A \cdot F = 1$ from relations to
  a shared invariant, rather than assuming the product equation directly.
  Those relations themselves remain hypotheses of the pattern.
