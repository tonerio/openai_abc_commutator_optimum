module
import all Formulas
import all CommutatorAndRank
import all SharpBudget
import all Staircase
import all SimplexMoment
import all VandermondeValuation
meta import Lean

#print axioms SignCommutator.ABC.joint_square
#print axioms SignCommutator.ABC.budget
#print axioms SignCommutator.ABC.positive
#print axioms SignCommutator.ABC.rational_endpoint
#print axioms SignCommutator.ABC.sign_commutator
#print axioms SignCommutator.ABC.scalar_endpoint
#print axioms SignCommutator.ABC.Sharp.moments
#print axioms SignCommutator.ABC.Sharp.three_orbits
#print axioms SignCommutator.ABC.Sharp.concrete
#print axioms SignCommutator.ABC.Sharp.above
#print axioms SignCommutator.ABC.Sharp.threshold
#print axioms SignCommutator.ABC.Sharp.optimal
#print axioms SignCommutator.Moment.fourth_identity
#print axioms SignCommutator.Moment.centering
#print axioms SignCommutator.Moment.harmonic_bounds
#print axioms SignCommutator.Moment.continuous_bound
#print axioms SignCommutator.Moment.grid_step
#print axioms SignCommutator.ERH.radial_antitone
#print axioms SignCommutator.ERH.radial_limit
#print axioms SignCommutator.ERH.radial_quartic
#print axioms SignCommutator.ERH.radial_sharp
#print axioms SignCommutator.ERH.radial_best
#print axioms SignCommutator.Vandermonde.bound
#print axioms SignCommutator.Vandermonde.attained
#print axioms SignCommutator.Vandermonde.least
#print axioms SignCommutator.Vandermonde.gain
#print axioms SignCommutator.Vandermonde.strict_iff
#print axioms SignCommutator.Tate.tensor_injective
#print axioms SignCommutator.Tate.tensor_onto
#print axioms SignCommutator.Tate.tensor_dimension
#print axioms SignCommutator.Tate.tensor_rank
#print axioms SignCommutator.Tate.common_kernel
#print axioms SignCommutator.Tate.common_kernel_sum
#print axioms SignCommutator.Tate.common_kernel_attained
#print axioms SignCommutator.Tate.rank_fraction
#print axioms SignCommutator.Tate.common_fraction
#print axioms SignCommutator.Tate.amplify
#print axioms SignCommutator.Tate.loss_le
#print axioms SignCommutator.Tate.loss_saving
#print axioms SignCommutator.Tate.loss_two
#print axioms SignCommutator.Tate.rank_add
#print axioms SignCommutator.Tate.rho_add
#print axioms SignCommutator.Tate.rho_triangle
#print axioms SignCommutator.Tate.rho_mul_left
#print axioms SignCommutator.Tate.rho_mul_right
#print axioms SignCommutator.Tate.rho_telescope
#print axioms SignCommutator.Tate.completion
#print axioms SignCommutator.Tate.rho_completion
#print axioms SignCommutator.Tate.rho_zero
#print axioms SignCommutator.Tate.rho_sum
#print axioms SignCommutator.Tate.ordered_packet
#print axioms SignCommutator.Tate.template_cost
#print axioms SignCommutator.Tate.joint_le
#print axioms SignCommutator.Tate.joint_inverse
#print axioms SignCommutator.Tate.manuscript_bound
#print axioms SignCommutator.Tate.factor_two_sharp
#print axioms SignCommutator.Sym.spread
#print axioms SignCommutator.Sym.unit_root
#print axioms SignCommutator.Sym.middle
#print axioms SignCommutator.Sym.paper_bound
#print axioms SignCommutator.Sym.integer_gap
#print axioms SignCommutator.Sym.discriminant_deficit
#print axioms SignCommutator.Sym.good_prime
#print axioms SignCommutator.Sym.punctured
#print axioms SignCommutator.Sym.sharp
#print axioms SignCommutator.Staircase.decreasing
#print axioms SignCommutator.Staircase.nonnegative
#print axioms SignCommutator.Staircase.count_iff
#print axioms SignCommutator.Staircase.stable
#print axioms SignCommutator.Staircase.sandwich
#print axioms SignCommutator.Staircase.total_charge
#print axioms SignCommutator.Staircase.subadditive
#print axioms SignCommutator.Staircase.Polygon.step
#print axioms SignCommutator.Staircase.Polygon.supporting
#print axioms SignCommutator.Staircase.Polygon.excess
#print axioms SignCommutator.Staircase.Polygon.reversed
#print axioms SignCommutator.Staircase.maximum

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut total : Nat := 0
  for mod in #[`Formulas, `CommutatorAndRank, `SharpBudget, `Staircase, `SimplexMoment, `VandermondeValuation] do
    let mut count : Nat := 0
    for name in env.header.moduleNames, data in env.header.moduleData do
      if name == mod then
        for decl in data.constNames do
          let unexpected := (← collectAxioms decl).filter fun a => !allowed.contains a
          unless unexpected.isEmpty do throwError "{decl} uses {unexpected}"
          count := count + 1
    if count == 0 then throwError "No declarations in {mod}"
    logInfo m!"{mod}: {count}"
    total := total + count
  logInfo m!"Checked {total} declarations against {allowed}"
