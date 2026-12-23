# Paper B v4.3 · Online Resource 1

`online-resource-1/` is the unpacked Online Resource 1 (ESM_1.zip, sha256
10cf2264c481cd988d9ab318fd0d90d5e4c6ddfb609e18dfcf1cb7333885803b) for
"Contact deficits in finite sphere packings in three dimensions", version 4.3:
the tables, the interval programs, the drivers and the expected transcripts for
the finite comparisons of Theorems 1.1–1.4 (5.261, liminf ≥ 5.321558…, 6.136,
liminf ≥ (144π)^(1/3)/1.23405740 = 6.220645…).

Reproduce from `online-resource-1/` with CPython 3.12 or later:

    python -B checkfiles.py
    python -B certificates/run.py

The five interval programs are byte-identical to `four/verifier/` used by the
Lean companion. The older `certificates/` directory at the top level belongs
to the earlier 4.0610 result.
