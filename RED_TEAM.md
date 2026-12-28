# Red-team results and LeanPool assessment

- Scope. The general bound is for normalized finite modal states of the
  centered characteristic map. The lattice witnesses establish its
  realization on one periodic free tangent and an independent exact
  finite-amplitude solution. No arbitrary nonlinear Hamiltonian bound or
  external-clock claim is made.
- Phase and units. The update eigenphases determine the spectral frequencies.
  Both witness steps are strictly interior to the stability interval. The
  positive-imaginary Core convention is used throughout. Conjugating the
  convention preserves a zero overlap.
- Nonvacuity. Each component carries half the normalized matter intensity.
  The periodic spatial character has unit magnitude at each site. The
  existence proof brackets a positive gap and puts the step in an open
  interval. The strict no-earlier-zero result follows from the same bound.
  The chosen tick 128 is the first for each witness at its selected step.
  This is no minimization over all stable steps.
- Dynamics. The free matter and regulator readouts differentiate the same
  exact simultaneous update. The occupied witness advances the complete
  nonlinear state at every layer and retains the reciprocal χ phase load.
- Prior formalization. Eduardo Nava-Hernandez's Physlib development proves
  a related energy–position/current inequality on an open tight-binding
  chain and studies its tightness on chains and cubes. The result here
  concerns first zero overlap for the C19 centered recurrence and matches
  site-level C19 state components. [Physlib comparison](https://github.com/leanprover-community/physlib/blob/f79323bc21514ec27a5cb6aaebcf93b1109a7286/PhyslibAlpha/CondensedMatter/TightBindingChain/Current/MandelstamTamm.lean).
## Expanded periodic proof

- Coverage. The Fourier characters form a basis for each transverse component.
  Parseval derives the lattice-averaged overlap from the actual components.
  The centered recurrence is the one-step derivative of the full native action
  update about the axial equilibrium. The exact launch update keeps the
  inactive matter component zero. The regulator is present in the update and
  has zero first variation for the prepared transverse perturbations.
- Sharpness. The C19 symbol is between 0 and 64 and attains both bounds on
  the period-four lattice. At every positive step strictly stable over the
  full free band, all phases accumulated through tick three lie inside an
  open semicircle after a common phase rotation. The normalized overlap has
  positive real part in that frame. The endpoint gap brackets the four-tick
  target and supplies an interior step. Parseval and the two endpoint weights
  identify the variance in the equality theorem with that of the actual
  endpoint packet. The singular double-root stability endpoint is used only
  for bracketing, and the existence statement gives a native coordinate step.
- Fixed steps. The exact phase condition and equal-weight requirement are
  necessary and sufficient for zero overlap of a pair. The reduced-fraction
  result identifies eligible ticks without a search. The imbalance bound
  quantifies the residual survival amplitude even at the best relative phase.
- Finite angles. A quadratic lower support for cosine at any angle in the
  first quadrant supplies the full projective-angle bound, including the
  zero-overlap endpoint and degenerate frequency spread. The same native
  overlap is used in the general theorem and the witness.
- Scope. Four ticks is a global minimum in the chosen positive-frequency
  periodic free transverse sector across stable step choices. It is a tick
  count, with coordinate time and spectral phase variance fixed by this
  formulation. The full nonlinear action has the separately proved
  finite-amplitude 128-tick witness, with χ phase evolving. No numerical
  trajectory was replayed.

## LeanPool

The downstream draft uses the existing LeanPool C19 geometry, action and
Fourier imports. The accepted C19Core production files are outside its diff.
The original 689 imported lines were below LeanPool's normal 1,000-line
submission threshold. The expanded branch has 1,890 imported Lean lines, a net gain of 1,201.
That count excludes the owner audit, port scaffolding and all dependency
source. The owner build and complete declaration audit passed using only
Lean's three standard axioms.
[Submission rules](https://github.com/LeanPool/lean-pool/blob/main/CONTRIBUTING.md).
