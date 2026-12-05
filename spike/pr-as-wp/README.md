# Evidence for the event-probability roadmap

These scripts produced the counts and timings in the roadmap "Event probabilities as weakest
preconditions". Results here are from upstream `main` of PolyFun `46d8702f`, VCVio `9675da083`
and ArkLib `985998d8d` (2026-12-05). The folder belongs to this spike branch and is not meant for
upstream.

## census/

- `decls.py <repo> <ref> <root>...` lists declarations whose statement mentions an event
  (`prEvent` or `Pr{`), one JSON line each, read from the blobs at `<ref>`.
- `classify.py` sorts them by repository, area (core or application) and kind (`wp` bridge,
  measure bridge, structural law, other) into `classified.json`, one row
  `[repo, area, kind, class, name, file]` per declaration. Its `wp-bridge` class holds every
  event declaration whose statement also mentions `wp`, a triple or an indicator: 24 in VCVio,
  of which 10 are bridges proper (`prEvent_eq_wp`, `prEvent_eq_wp_propInd`,
  `prEvent_eq_wp_indicator`, `triple_prEvent_indicator`, `le_prEvent_iff_triple_indicator`,
  `triple_prEvent_eq_one` and the four `triple_propInd_…` lemmas); the rest state facts that mix
  events and expectations. ArkLib has none.
- `uses.py` counts words at `upstream/main` of each clone under `~/Documents`: the core names
  that cross from events to `wp`, the measure equations of `prEvent`, and the tactic names. The
  counts include declarations and docstrings, so they bound uses rather than count proof steps.
- `wpnames.txt` lists `wp` law names, for matching event laws with a `wp` twin of the same name.

## timing/

- `timeit.py <out.tsv> <module>...` counts heartbeats of every example in each module twice: as
  written, and with `Pr{` replaced by `PrW{`. Run it from the package root after building the
  modules and `VCVio.ProgramLogic.Unary.WP.PrWP`; it writes its variants to `.lake/spike/variants`.
- `analyze.py` joins `.lake/spike/timing.tsv` with each example's tactic and event.
- `modules.txt` lists the 12 modules timed, and `timing.tsv` is the result on this branch.
