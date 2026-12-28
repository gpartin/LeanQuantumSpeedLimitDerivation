module

import LeanQuantumSpeedLimitDerivation
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    if Name.isPrefixOf `LeanQuantumSpeedLimitDerivation mod then
      logInfo m!"AUDITED_MODULE {mod}"
      for decl in env.header.moduleData[i]!.constNames do
        let some info := env.find? decl | throwError "Missing declaration {decl}"
        if info.isUnsafe then throwError "Unsafe production declaration {decl}"
        for ax in ← Lean.collectAxioms decl do
          unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
            throwError "Unexpected axiom {ax} in {decl}"
  logInfo "C19_SPEED_LIMIT_AUDIT_PASS"

#check C19Core.CoarseGraining.harmonicPhaseStep_laws
#check C19Core.CoarseGraining.native_vector_step
#check C19Core.CoarseGraining.calibration_vector_force
#check C19Core.CoarseGraining.axisWave_stencil
#check C19Core.CoarseGraining.calibration_exact

#print axioms C19SpeedLimit.mandelstam_tamm
#print axioms C19SpeedLimit.centered_mandelstam_tamm
#print axioms C19SpeedLimit.free_first_saturating_tick
#print axioms C19SpeedLimit.occupied_first_saturating_tick
