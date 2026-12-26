-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import EffectiveQUE.ChallengeDefs
public import EffectiveQUE.Core
public import EffectiveQUE.Mertens
public import EffectiveQUE.CasimirRecurrence
public import EffectiveQUE.UnipotentUnfolding
public import EffectiveQUE.KirillovPhase
public import EffectiveQUE.KirillovOscillation
public import EffectiveQUE.KirillovBands
public import EffectiveQUE.KirillovHigh
public import EffectiveQUE.KirillovWhittaker
public import EffectiveQUE.SieveMass
public import EffectiveQUE.SievePeriods
public import EffectiveQUE.SelbergSieve
public import EffectiveQUE.LaguerreMoments
public import EffectiveQUE.HilbertShiftConductors
public import EffectiveQUE.MaassAssembly
public import EffectiveQUE.HoloAssembly
public import EffectiveQUE.ConsistencyWitnesses
public import EffectiveQUE.RealDefs
public import EffectiveQUE.RealStatements
public import EffectiveQUE.RealPhaseSpace
public import EffectiveQUE.RealSpectral
public import EffectiveQUE.RealBalls
public import EffectiveQUE.MaassSieveEngine
public import EffectiveQUE.HoloSieveEngine
public import EffectiveQUE.RealOperators
public import EffectiveQUE.RealCasimirBridge
public import EffectiveQUE.RealSpectralBridge
public import EffectiveQUE.RealHaarMeasure
public import EffectiveQUE.RealCuspIBP
public import EffectiveQUE.RealBaseFourier
public import EffectiveQUE.RealFourierExpansions
public import EffectiveQUE.RealParsevalBridge
public import EffectiveQUE.RealKirillovBridge
public import EffectiveQUE.RealHoloUnfolding
public import EffectiveQUE.RealPropLift
public import EffectiveQUE.RealProp41
public import EffectiveQUE.RealUnfoldingBridge
public import EffectiveQUE.RealAssemblyCore
public import EffectiveQUE.RealAssembly

/-!
# `EffectiveQUE` Root Module

Exports all 4 real-object main theorems (`theorem_1_1_maass_phase_space_que`,
`theorem_1_2_microlocal_lifts_and_wigner`, `corollary_1_3_shrinking_balls`, and
`theorem_1_4_holo_discrete_series_que`), all 8 structural engine targets, and the
constructive non-vacuity witnesses for
*Unconditional Effective Arithmetic Quantum Unique Ergodicity Holds Uniformly Across the Full
Modular Phase Space*.
-/
