-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import EffectiveQUE

/-!
# Axiom Footprint Audit for `EffectiveQUE`

Prints the kernel axiom dependencies of all 4 compared real-object main theorems,
all 8 structural targets, both consistency witnesses, and key analytic bridge theorems.
-/

-- Four compared main theorems (matching `RegistryChallenge.lean`)
#check @EffectiveQUE.RealObjects.theorem_1_1_maass_phase_space_que
#print axioms EffectiveQUE.RealObjects.theorem_1_1_maass_phase_space_que

#check @EffectiveQUE.RealObjects.theorem_1_2_microlocal_lifts_and_wigner
#print axioms EffectiveQUE.RealObjects.theorem_1_2_microlocal_lifts_and_wigner

#check @EffectiveQUE.RealObjects.corollary_1_3_shrinking_balls
#print axioms EffectiveQUE.RealObjects.corollary_1_3_shrinking_balls

#check @EffectiveQUE.RealObjects.theorem_1_4_holo_discrete_series_que
#print axioms EffectiveQUE.RealObjects.theorem_1_4_holo_discrete_series_que

-- Unconditional structural targets and analytic bridge theorems
#check @EffectiveQUE.target1_casimir_recurrence_decay
#print axioms EffectiveQUE.target1_casimir_recurrence_decay

#check @EffectiveQUE.target2_unipotent_divergence_unfolding
#print axioms EffectiveQUE.target2_unipotent_divergence_unfolding

#check @EffectiveQUE.target3_kirillov_whittaker_strip_bounds
#print axioms EffectiveQUE.target3_kirillov_whittaker_strip_bounds

#check @EffectiveQUE.target4_selberg_smooth_pair_sieve
#print axioms EffectiveQUE.target4_selberg_smooth_pair_sieve

#check @EffectiveQUE.target5_laguerre_exact_moments
#print axioms EffectiveQUE.target5_laguerre_exact_moments

#check @EffectiveQUE.target6_hilbert_weighted_shift_and_conductors
#print axioms EffectiveQUE.target6_hilbert_weighted_shift_and_conductors

#check @EffectiveQUE.target7_maass_phase_space_que_assembly
#print axioms EffectiveQUE.target7_maass_phase_space_que_assembly

#check @EffectiveQUE.target8_holo_discrete_series_que_assembly
#print axioms EffectiveQUE.target8_holo_discrete_series_que_assembly

#check @EffectiveQUE.nonempty_maass_phase_space_family
#print axioms EffectiveQUE.nonempty_maass_phase_space_family

#check @EffectiveQUE.nonempty_holo_discrete_series_family
#print axioms EffectiveQUE.nonempty_holo_discrete_series_family

#check @EffectiveQUE.Kirillov.high_frequency_tail
#print axioms EffectiveQUE.Kirillov.high_frequency_tail

#check @EffectiveQUE.RealObjects.RealHaarMeasure.casimir_ibp_obs
#print axioms EffectiveQUE.RealObjects.RealHaarMeasure.casimir_ibp_obs

#check @EffectiveQUE.RealObjects.RealPropLift.unipotent_collapse_box
#print axioms EffectiveQUE.RealObjects.RealPropLift.unipotent_collapse_box

#check @EffectiveQUE.RealObjects.RealPropLift.prop_4_1_lift
#print axioms EffectiveQUE.RealObjects.RealPropLift.prop_4_1_lift
