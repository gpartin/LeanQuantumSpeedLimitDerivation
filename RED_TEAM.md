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
- Port fit. LeanPool's official base `a879220b5004d95aebe041948b493dca9e623472`
  already includes the Core `OperationalOrbit` bridge. A downstream port
  can use that import without adding another copy of the native action.
  The project has 689 lines of imported Lean source and is under LeanPool's
  ordinary 1,000-line bar. Its argument for
  an exception would be exact native realization and first-tick sharpness.
  No LeanPool port, precheck, or upstream submission was run for this
  assessment. [Current submission rules](https://github.com/LeanPool/lean-pool/blob/a879220b5004d95aebe041948b493dca9e623472/CONTRIBUTING.md).
