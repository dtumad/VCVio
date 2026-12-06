/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public meta import HashSigTest.SLHDSA.Refactor.Capture

/-!
# Controls for the lawful `prEvent` recovery

`recoverLawfulPrEvent` accepts the reviewed site of the frozen R0 contract and rejects a moved
site, a changed recorded instance, a monad instance that does not occur in the recorded type, an
open inserted argument, and an unlisted or extra occurrence of `prEvent`.
-/

open Lean Elab Command SLHDSA.Refactor.R0

run_cmd do
  let store := "r0/kernel-types.json"
  let source := "SLHDSA.Security.shakeStrongAdvantage_pure_le_securityBound_of_prEvent_optRand_le"
  let (_, encoded) ←
    readEncodedContract "docs/design/slh-dsa-reuse-evidence/r0/kernel-types.json" source
  let sites ← readLawfulPrEventSites
  let some site := sites.find? fun site =>
      (site.getObjValAs? String "store").toOption == some store
    | throwError "The R0 site is missing"
  let accepts (sites : Array Json) (encoded : Json) : Bool :=
    (recoverLawfulPrEvent sites store source encoded).toOption.isSome
  unless accepts sites encoded do throwError "The reviewed site is rejected"
  let path ← ofExcept (site.getObjValAs? (Array Nat) "path")
  let monad ← ofExcept (site.getObjVal? "monad")
  let some changedRecord := jsonSet? encoded (path.toList ++ [2]) monad
    | throwError "The recorded instance is missing"
  let prEventConst := node "const" [encodeName `prEvent, .arr #[]]
  let controls : List (String × Array Json × Json) :=
    [("moved site", #[site.setObjVal! "path" (toJson path.pop)], encoded),
     ("changed recorded instance", sites, changedRecord),
     ("foreign monad instance",
       #[site.setObjVal! "monad" (node "const" [encodeName `Id.instMonad, .arr #[]])], encoded),
     ("open inserted argument", #[site.setObjVal! "lawfulMonad" (node "bvar" [toJson 0])],
       encoded),
     ("unlisted occurrence", #[], encoded),
     ("extra occurrence", sites, node "app" [encoded, prEventConst])]
  for (label, sites, encoded) in controls do
    if accepts sites encoded then throwError "Control accepted: {label}"
