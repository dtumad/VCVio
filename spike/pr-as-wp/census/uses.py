#!/usr/bin/env python3
import os, re, subprocess
from collections import Counter, defaultdict
TOWP = ["prEvent_eq_wp", "prEvent_eq_wp_propInd", "prEvent_eq_wp_indicator",
        "triple_propInd_iff_prEvent_eq_one", "triple_propInd_iff_le_prEvent",
        "triple_propInd_self_iff_prEvent_eq_one", "triple_propInd_self_iff_le_prEvent",
        "le_prEvent_iff_triple_indicator", "triple_prEvent_indicator", "triple_prEvent_eq_one",
        "evalDistEq_iff_forall_wp_eq", "prEvent_OptionT_eq_wp"]
TOMEAS = ["prEvent_def", "evalDist_singleton_true", "prEvent_eq_evalDist_map", "prEvent_eq_evalDist",
          "prEvent_eq_evalDist_of_discrete", "prEvent_eq_evalDist_singleton",
          "prEvent_eq_evalDist_decide", "prEvent_true_eq_evalDist_apply_univ",
          "prEvent_bind_eq_lintegral", "prEvent_bind_eq_lintegral_of_discrete"]
TAC = ["pvcgen", "vcstep", "vcgen", "rvcgen", "rvcstep"]
def grep(repo, roots, word):
    out = subprocess.run(["git", "-C", repo, "grep", "-cw", word, "upstream/main", "--"] + roots,
                         capture_output=True, text=True).stdout
    tot = 0; files = 0
    for l in out.splitlines():
        tot += int(l.rsplit(":", 1)[1]); files += 1
    return tot, files
repos = {"PolyFun": (os.path.expanduser("~/Documents/PolyFun"), ["PolyFun", "PolyFunTest", "Examples"]),
         "VCVio": (os.path.expanduser("~/Documents/VCVio"), ["VCVio", "VCVioTest", "ToMathlib", "LatticeCrypto",
                   "HashSig", "Examples", "LatticeCryptoTest", "HashSigTest"]),
         "ArkLib": (os.path.expanduser("~/Documents/ArkLib"), ["ArkLib", "ArkLibTest"])}
for name, (repo, roots) in repos.items():
    print(f"== {name}")
    for grp, words in [("to wp", TOWP), ("to measure", TOMEAS), ("tactics", TAC)]:
        tot = 0; per = {}
        for w in words:
            t, f = grep(repo, roots, w)
            if t: per[w] = t
            tot += t
        print(f"  {grp}: {tot}  {per}")
