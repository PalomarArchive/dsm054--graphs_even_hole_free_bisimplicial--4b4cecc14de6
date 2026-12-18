# Technique attribution and mathematical provenance

This note records established precedents and related results for the
current manuscript. A precedent may concern a hypothesis, a local
obstruction, a construction or a proof strategy; it need not imply
the result used here. The citations are expository, not additional
dependencies of the formal proof. No novelty claim follows from an
unlocated precedent.

## Principal sources and historical context

The principal comparisons use the revised author manuscripts:

- Addario-Berry, Chudnovsky, Havet, Reed and Seymour (2008),
  [December 18, 2007 revision](https://web.math.princeton.edu/~mchudnov/evenholes.pdf),
  DOI 10.1016/j.jctb.2007.12.006.
- Their corrigendum (2020), DOI 10.1016/j.jctb.2020.02.001,
  identifies the invalid neighbourhood-cover lifting inference.
- Chudnovsky and Seymour (2023),
  [June 26, 2024 revision](https://web.math.princeton.edu/~pds/papers/bisimplicial2/paper.pdf),
  DOI 10.1016/j.jctb.2023.02.009.

Page numbers below refer to printed pages of these author manuscripts
where specified. Claim numbers are local to the indicated theorem.

Reed's conjecture is recorded in Hayward and Reed, *Forbidding holes
and antiholes* (2001), pp. 113–137, specifically p. 130 according to
the 2008 paper and corrigendum. The chapter page was not directly
accessible in the literature review. Attribution varies: the AIM
problem list credits Hayward and Reed, while the 2008 paper calls it
Reed's conjecture. The manuscript follows the latter terminology
and cites both chapter authors.

Dirac (1961), DOI 10.1007/BF02992776, supplies the chordal-graph
analogue; Markossian–Gasparian–Reed (1996), DOI
10.1006/j.jctb.1996.0030, supplies greedy-colouring context.
Da Silva–Vušković (2007), DOI 10.1016/j.disc.2006.07.027,
is the precursor concerning chordal neighbourhoods.

The decomposition results of Conforti–Cornuéjols–Kapoor–Vušković
(2002), DOI 10.1002/jgt.10006, and da Silva–Vušković (2013),
DOI 10.1016/j.jctb.2012.10.001, and Vušković's 2010 survey
provide structural background. Neither decomposition theorem is used.
Tarjan (1985), DOI 10.1016/0012-365X(85)90051-2, supplies the general
clique-separator context; Vušković (2013), DOI
10.1017/CBO9781139506748.008, supplies Truemper-configuration context.

## Foundational reductions and restoration

- **Localization and effectiveness:** 2008 Section 1 describes useful
  cutsets and lifting; claim (1) of each of Theorems 3.1 and 5.1
  supplies the elementary counterexample reductions. Theorem 3.1
  claim (6) supplies change of protector. Lemma 2.4 supplies the
  singleton/empty-clique reduction, used in reverse order here.
- **Claw and five-wheel obstruction:** 2008 Theorem 5.1 claim (28),
  pp. 40–41, and 2023 Theorem 7.5, pp. 40–41, use the odd-antihole
  observation. Our direct two-clique-cover proof avoids that route.
- **Five-wheel contacts:** 2008 Theorem 5.1 claim (27), p. 40,
  excludes a connected exterior contacting three consecutive rim
  vertices, implying our weaker four-contact exclusion. The 2023
  Theorem 7.5 proof uses a minimal connected exterior, non-cut
  vertices and private contacts; our closing contradictions use
  hole parity instead of its final prism/theta certificates.
- **Deletion witnesses:** 2008 Theorem 5.1 claim (8), p. 28,
  obtains a bisimplicial residual neighbour of a deleted vertex.
  Our argument additionally obtains a centred claw using that
  vertex, via extremal selection and five-wheel descent.
- **Safe join and shortening:** 2008 Lemma 2.3, pp. 4–5, deletes
  a connected region and adds edges certified by odd paths through
  it. Our retained-side parity conditions and omitted-side
  certificates separate these mechanisms; neither formulation is
  claimed to strictly generalize the other. Claim (20) of Theorem
  5.1, p. 35, already checks neighbourhood retention and avoidance
  of simultaneous contact with the join classes. Our safe-join
  condition explicitly protects the induced neighbourhood of the
  witness, addressing the lifting issue in the corrigendum.
- **Anchored restoration:** Kozlov (2006), *A simple proof for folds
  on both sides in complexes of graph homomorphisms*, DOI
  10.1090/S0002-9939-05-08105-0, arXiv:math/0408262v2,
  Definition 3.1. In the complement of the witness neighbourhood,
  the anchor condition is open-neighbourhood containment, and the
  omitted clique becomes independent. Folding omitted vertices
  into retained anchors gives a homomorphism retract, transferring
  bipartiteness back to the original complement. This is a standard
  fold, not an attribution of the structural pivot lemma to Kozlov.

## Connector geometry and parity

The domination of exclusive connectors follows from the dominating
holes through the protecting edge in 2008 Theorem 5.1 claim (2),
p. 25.

Corneil–Olariu–Stewart (1997), *Asteroidal triple-free graphs*,
DOI 10.1137/S0895480193250125, defines a dominating pair as two
vertices for which every joining path dominates the graph.
The fixed-endpoint connector domination hypothesis is precisely
this property on the induced graph of the residual and endpoints:
every joining path contains an induced joining path.

Everett et al. (1997), *Path parity and perfection*, DOI
10.1016/S0012-365X(96)00174-4, supplies the even/odd-pair notion
for uniform induced-path parity on the same graph. Neither this
nor the dominating-pair literature establishes our contact-convexity
conclusion merely by identifying its hypotheses.

Trotignon–Vušković (2011), *On Roussel–Rubio-type lemmas and their
consequences*, DOI 10.1016/j.disc.2011.01.013, Lemmas 2.2–2.3,
provides analogues in Meyniel and weakly chordal graphs:
path contacts and completeness to an anticonnected set are forced
by structural hypotheses. Our gate propagation instead uses
domination, uniform parity, square exclusion and an external
common neighbour. These are analogies, not implications; the
Berge-graph Roussel–Rubio lemma is not applicable to general
even-hole-free graphs.

## Protected-hole argument

- **Attachment geometry:** 2008 Lemmas 2.1–2.2 and Section 2
  supply the obstruction and attachment terminology. Theorem 3.1
  claim (2) supplies the shared-rim-contact theta, here applied to
  all large attachments. Claims (4), (5), (7), (10), (11) supply
  base restrictions. Claims (8) and (12) use path selection and
  square exclusion to avoid the unselected attachment. Claim (12)
  supplies large-attachment cliqueness; our proof uses direct
  parity and replacement protection for the remaining cases.
- **Rim parity and completion:** the parity types before claim
  (12) and the final reduction of 2008 Theorem 3.1 motivate our
  classification and hat-to-large-class join. We do not identify
  the two parity partitions. The present formulation uses explicit
  base-avoiding rim routes and a uniform two-marker completion.
- **Adjacent markers:** Trotignon–Vušković (2012), *Combinatorial
  optimization with 2-joins*, arXiv:1309.1547, Section 3, supplies
  the analogy of parity-preserving marker paths. The closer
  precedent is 2023 Theorem 7.1, p. 37: two new adjacent vertices
  with common retained neighbours and odd/even backdoor
  certificates, followed by induction protecting their edge.
  Our sufficient parity test does not invoke strip decomposition.
- **Minimum-hat pivot:** 2023 Theorem 7.6, p. 42, minimizes
  neighbours complete to the protecting clique, then degree.
  Our choice minimizes hat neighbours among bisimplicial vertices
  in the completion, with inclusion-minimal closed neighbourhood
  as tie-breaker. Their contradiction deletes a twin; ours uses
  further restriction and anchored restoration.

## Protected-edge argument

- **One-sided common attachments:** 2008 Theorem 5.1 claim (3),
  pp. 25–26, proves this without assuming exclusive sides are
  cliques. Our restricted case uses support containment and
  deletion witnesses.
- **Common nonedges:** claims (13)–(15), pp. 30–32, give the
  missing-exclusive-sides and length-three connector geometry.
  Claim (26), p. 39, establishes complete support adjacency in
  the length-seven case. The length-three assertion alone does
  not immediately imply universal support adjacency.
- **Overlap covering:** Cameron–Chaplick–Hoàng (2018),
  *On the structure of (pan, even hole)-free graphs*, DOI
  10.1002/jgt.22146, arXiv:1508.03062, Observation 3.6, uses
  the same square obstruction to compare neighbourhoods of
  adjacent vertices in a clique bag into another clique bag.
  Our argument minimizes one exclusive-side neighbourhood and
  uses domination by a two-edge connector to force adjacency
  to a hypothetical uncovered residual vertex. Observation 3.9's
  synchronization of two orders via odd buoy parity is not needed.
- **Clique-contact covering:** 2008 Theorem 5.1 claim (21),
  p. 35, uses maximal neighbourhoods and square exclusion to
  obtain a vertex complete to an adjacent clique layer, followed
  by two-sided covering. Our chain argument uses nested contact
  sets, derived using the common-nonedge geometry and six-hole
  exclusion.
- **Final separator and shortening:** claim (25), p. 38, already
  uses odd-path completion of a separator and a new protecting
  edge covering boundary contacts. Its separator comes from
  shortest-hole layers, and a surviving claw excludes candidates
  with changed neighbourhood graphs. Our separator comes from
  support geometry, and the safe join preserves eligible induced
  neighbourhoods.

## Related results not used in the final proof

**Two-coordinate covering.** Sands–Sauer–Woodrow (1982),
DOI 10.1016/0095-8956(82)90047-8, Corollary 2, implies that
a finite nonempty family of pairs of sets, comparable in at least
one coordinate for each pair, has an index whose set is contained
in the corresponding set of every other index in at least one
coordinate. Orient a tournament by coordinate inclusion, colour
by the chosen coordinate, and apply the theorem to its reversal;
transitivity gives the conclusion. The earlier opposite-strict-
inclusion hypothesis was unnecessary. The manuscript no longer
uses this general theorem: the direct overlap-covering argument
above suffices. Broader context is Bousquet–Lochet–Thomassé (2019),
DOI 10.1016/j.jctb.2018.11.005, and Pálvölgyi–Gyárfás,
DOI 10.1016/j.jctb.2014.02.001.

**Representative compression.** Alecu–Chudnovsky–Hajebi–Spirkl,
arXiv:2309.04390v3, Theorem 3.1 (also arXiv:2401.01299v6,
Theorem 5.4), gives an even-hole-free edge contraption under
stable common-neighbourhood and degree hypotheses. The earlier
representative compression criterion instead required a local
representative for every potential nonadjacent pair of new
neighbours, with arbitrary deleted sets and no degree bound.
Neither operation is asserted to subsume the other. The general
compression preservation theorem is not used in production.

## Citation coverage and limits

The current manuscript contains inline citations for the specific
production-technique precedents above, as well as historical context.
The original clique-size-three sharpness example is credited to
2008 Section 1; the graph6 encoding cites McKay. Lean and mathlib
are credited as formalization infrastructure.

No exact precedent was established for the contact-convexity
conclusion, the specific gate activation mechanism or the earlier
representative criterion. This is a limit of the literature comparison,
not a priority or novelty claim. The full search history, superseded
proofs and bibliographic checks are preserved in Git.
