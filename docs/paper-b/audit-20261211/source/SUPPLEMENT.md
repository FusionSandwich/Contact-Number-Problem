# Additional substring and hidden-mechanism checks

The built-in-only Node script `supplement.mjs` was executed after the primary standard-library Python audit. It records every raw substring hit, including comments, diagnostic commands and longer identifiers, in `substring_hits.json` and `substring_hits.txt`. There are 1,634 matching source lines: 1,590 `#print axioms` diagnostic lines and 44 comment/identifier/reference lines. The 44 were inspected; the five standalone forbidden-word hits are the comments already listed in the main report. Identifiers containing `admitted` and prose containing `external` do not invoke `admit` or `extern`.

An extra adversarial scan for `sorryAx`, `admitAx`, `skipKernel`, `trustCompiler`, `ofReduceBool`, `ofReduceNat`, macro and elaborator declarations found zero hits; its full result is `supplement_hidden_mechanisms.json`. This supports the static inspection only, with the same elaboration/dependency limitations as the primary audit.

Reproduce with `node supplement.mjs` from this directory. No packages or external libraries are used.
