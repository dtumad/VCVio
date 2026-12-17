/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import VCVioTest.ProgramLogic.NorthStar.Structure
public import VCVioTest.ProgramLogic.NorthStar.OneSample
public import VCVioTest.ProgramLogic.NorthStar.Expectation
public import VCVioTest.ProgramLogic.NorthStar.Calculation
public import VCVioTest.ProgramLogic.NorthStar.StatefulOracle
public import VCVioTest.ProgramLogic.NorthStar.GameHop
public import VCVioTest.ProgramLogic.NorthStar.Protocol
public import VCVioTest.ProgramLogic.NorthStar.Independence

/-!
# Program logic examples grouped by proof task

The eight tiers cover program structure, individual draws, expectation laws, calculations,
handler runs, game hops, protocols and independence. Their 81 statements include both direct
uses of core specifications and calculations by the exact equations. Each example includes
its complete proof. A negative control checks the stated tactic on that particular input.
Failure of a generator to solve a calculation says nothing about the availability of a
direct probability lemma or simplification rule.
-/
