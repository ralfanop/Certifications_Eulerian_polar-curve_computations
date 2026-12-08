# M12 numerical crosswalk — partial, not a final acceptance record

Authoritative source: Manuscript_12_20261202_EQSPACING13.tex. The stable labels below were checked against the 2 December source, rather than using the older equation numbers in certificate scripts. The existing run 47688139224, job 146204265719, authenticated the archived numerical inputs before the final crosswalk gate failed. No new Arb calculation and no change to acceptance criteria are claimed.

| Source label / location | Numerical quantity | Archived run | Artifact |
|---|---|---:|---:|
| eq:rabotnov-pi | 2π sinh(π/2) | 44482708756 | 14508409529 |
| eq:rabotnov-negpi | −2π | 44482708756 | 14508409529 |
| eq:rabotnov-ratio | sinh(π/2), 2 sinh(π/2)/π | 44482708756 | 14508409529 |
| eq:rabotnov-eulerian | π² specialization parameter | 44482708756 | 14508409529 |
| eq:cross-Qzero | critical correlation coefficient | 45779105242 | 15097309262 |
| eq:ul-krein-angular; remark after curvature | log(1+√2), log 3, √2−1; exact 1/2 | 45865543674 | 15139623036 |
| eq:ul-krein-radius | 1+√2; exact 3 | 45865543674 | 15139623036 |
| tab:ul-beta | 25 table cells; 70,000 digit archive | 45778750368 | 15125570230 |
| eq:lem-stieltjes-A and subsequent identities | lemniscatic period and seven quartic/Stieltjes records, exact individual labels still to reconcile | 46179091196 | 15276339991 |

The table archive uses a different precision from the million-digit scalar runs. The Stieltjes archive uses truncation toward zero, not nearest rounding. Those distinctions must be preserved. Existing certificate script paths and SHA-256 values are pinned in scripts/m12_seven_ci/targets.json. This partial inventory is not the final machine-readable crosswalk; unresolved scalar and printed table cells require individual payload/rounding-cell reconciliation, as does the full source inventory.
