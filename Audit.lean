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

#check C19SpeedLimit.synthesis_parseval
#check C19SpeedLimit.synthesis_surjective
#check C19SpeedLimit.packet_native_step
#check C19SpeedLimit.transverse_native_inactive_zero

#print axioms C19SpeedLimit.no_native_orthogonality_before_four
#print axioms C19SpeedLimit.four_tick_native_witness
#print axioms C19SpeedLimit.native_packet_angle
#print axioms C19SpeedLimit.mandelstam_tamm_survival
#print axioms C19SpeedLimit.fixed_tick_pair_zero_iff
#print axioms C19SpeedLimit.reduced_fraction_ticks

#print axioms C19SpeedLimit.native_phase_fubiniStudy_variance
#print axioms C19SpeedLimit.native_packet_fubiniStudy_angle
#print axioms C19SpeedLimit.four_tick_fubiniStudy_witness

#print axioms C19SpeedLimit.modal_interpolation_tangent
#print axioms C19SpeedLimit.modal_interpolation_native_tick
#print axioms C19SpeedLimit.modal_phase_projection
