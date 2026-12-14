# What Do We Mean by a Human-Readable Mathematical Proof?

### Explainability, Mathematical Understanding, and the Value of Reusable Formal Mathematics

*Park Junhu · Seoul National University*  
*13 December 2026; revised 14 December 2026*

## 1. Introduction

First of all, I would like to express my sincere gratitude to everyone who has taken an interest in my recent mathematical work.

I recognize the growing burden that the volume of AI-assisted mathematical claims places on the research community, particularly when those claims concern longstanding open problems. Evaluating such work requires time, expertise, and close attention to the actual mathematics. I understand why researchers approach these claims cautiously.

My confidence in an argument is not a substitute for independent mathematical examination. Nor does a successful formal verification run, considered in isolation, settle whether the formal statements faithfully represent every assertion in a conventional manuscript. Those are distinct questions, and they deserve to be treated separately.

I want to explain what I mean by *human-readable* and *explainable* mathematics, and to describe a recent experiment that gave me a particularly concrete reason to think about those terms. In my manuscript, part of an argument is presented using Fontaine–Laffaille theory, while the originally released Lean formalization uses a Kummer-chart route at the corresponding point. I subsequently undertook a direct formalization of the Fontaine–Laffaille argument. The resulting implementation has now been incorporated into the published proof tree of the GRH development, where it passed an end-to-end verification in place.

The experience reinforced my view that the cost of formalizing a mathematical argument depends heavily on the mathematical infrastructure already available to a proof assistant. It also gave me something more personal to be pleased about: the theorems developed along the way may become useful foundations for other proofs intended to be understood by human mathematicians.

## 2. Different Levels of Mathematical Understanding

Consider a familiar example from elementary calculus: L’Hôpital’s rule.

A person can correctly apply L’Hôpital’s rule without knowing its proof through Cauchy’s mean value theorem. Provided that the person understands the statement of the theorem, its hypotheses, and the conditions under which it applies, the absence of a detailed understanding of its underlying proof does not prevent its legitimate use.

However, knowing how to apply L’Hôpital’s rule, understanding why it is true, and understanding the foundational results upon which its proof depends represent different levels of mathematical understanding.

One may understand the theorem operationally without understanding its proof. One may understand its proof without reconstructing the foundations of real analysis. One may also investigate those foundations without reconstructing the entire logical system in which they are expressed.

This distinction becomes particularly apparent in the foundational work of Alfred North Whitehead and Bertrand Russell.

In *Principia Mathematica*, establishing the logical framework necessary to derive the familiar proposition \(1+1=2\) required an extensive foundational development.

Yet we do not ordinarily reconstruct that development whenever we perform elementary arithmetic. We use \(1+1=2\) as an established mathematical fact.

The extensive logical development behind that proposition does not make elementary arithmetic inaccessible, nor does the simplicity of its everyday use diminish the significance of the foundational work.

These are different levels of mathematical representation and understanding.

I believe that a similar distinction applies to advanced mathematical research.

Mathematics is cumulative. Its development depends on our ability to use established results without reconstructing the entirety of their foundations on every occasion.

What matters is that those results are correctly stated, that their hypotheses are satisfied, and that their application within a new argument is mathematically justified.

Understanding mathematics therefore does not necessarily mean being able to reproduce every underlying theorem from first principles. It also involves understanding what a theorem accomplishes, when it applies, why it is relevant, and how it interacts with other mathematical structures.

## 3. Correctness, Explainability, and Human Readability

I believe that several distinct properties should be considered when discussing a mathematical proof.

**Mathematical correctness** concerns whether the argument is actually valid.

**Verifiability** concerns whether its statements and logical derivations can be checked against precisely specified assumptions and rules of inference.

**Explainability** concerns whether the mathematical choices underlying the argument can be articulated: why particular structures are introduced, what they accomplish, and why they are appropriate for the problem.

**Human readability** concerns whether a suitably prepared reader can follow the mathematical architecture of the argument, examine its assumptions, and understand the relationships between its components.

**Pedagogical accessibility** concerns the extent to which the mathematics can be communicated to readers who do not already possess the necessary background.

These properties are related, but they are not identical.

An argument can be explained clearly and still be mathematically incorrect. A formally verified argument can be difficult for a human reader to understand. A mathematically rigorous research manuscript can require substantial preparation before its contents become accessible to a particular reader.

In particular, my belief that I understand an argument and can explain it does not establish that my understanding is correct or that my explanation is mathematically sound.

That remains a question for mathematical examination.

Even if we provisionally assume that every argument in my recent manuscript is correct, transforming its contents into a systematic educational curriculum might conceivably require several years of instruction.

The relevant background spans multiple mathematical disciplines, each with its own foundational theories, definitions, technical results, and methods of reasoning.

A complete educational treatment would need to introduce these subjects, explain their relationships, develop the necessary mathematical intuition, and eventually reconstruct the argument within that broader framework.

However, a research manuscript is not necessarily a textbook, and a human-readable mathematical proof is not necessarily a proof that can be understood by every reader without prior preparation.

The purpose of a research manuscript is to communicate a mathematical argument to an appropriately prepared audience, while making its assumptions, dependencies, and essential reasoning sufficiently explicit for examination.

When I describe my manuscript as human-readable, this is what I intend.

I do not mean that its correctness should be accepted without examination, that its contents require no specialized mathematical background, or that every reader should be able to reconstruct the entire argument immediately.

Rather, I mean that I have attempted to present its mathematical architecture in a form that can be followed, examined, criticized, and understood by human readers with the relevant preparation.

## 4. Human-Readable Proofs and Machine-Verified Proofs

The distinction between different levels of mathematical understanding also has practical consequences for formal verification.

A proof that is economical for a human reader is not necessarily economical for a machine.

A human mathematician can invoke an established theory in a few paragraphs, provided that its applicability is justified and its relevant results are properly identified.

A proof assistant can similarly invoke an established formal theorem. However, that theorem, together with the necessary definitions and mathematical infrastructure, must already exist within its formal environment.

When such infrastructure is unavailable, it must first be constructed.

Consequently, a mathematical argument that occupies only a few pages in a conventional manuscript may require tens of thousands of lines of formal development.

Much of that development may concern mathematics that is already well established rather than mathematics that is specific to the new argument.

The same mathematical proof might therefore require extensive formalization today and considerably less formalization in the future, once the relevant libraries have been developed.

Its mathematical content would remain unchanged.

This suggests that the length of a formal proof depends not only on the mathematical argument itself, but also on the state of the formal environment in which that argument is represented.

Returning to the example of L’Hôpital’s rule, applying an existing formal theorem may require only a few lines of code. Formalizing the theorem in an environment without the necessary foundations of real analysis would be a substantially different undertaking.

The mathematical conclusion would be the same, but the implementation costs would be very different.

I believe that this distinction is particularly important when assessing the relationship between conventional mathematical manuscripts and machine-verified formalizations.

## 5. Why the Manuscript and the Original Lean Formalization Used Different Routes

In the relevant local argument of my manuscript, I used Fontaine–Laffaille theory because it provided the structural language in which I wished to explain the mathematics. In the originally released Lean implementation, I used existing Kummer-chart machinery instead. This difference was explicitly disclosed in the manuscript.

That was a practical choice about formal representation, not a claim that the intermediate constructions in the two theories were automatically interchangeable. Verifying one route does not, by itself, verify every intermediate step in the other. Establishing a faithful correspondence requires checking the actual hypotheses, intermediate theorems, and conclusions.

The reason for that choice was economic, not a judgement of mathematical merit. When the original formalization was released, the Kummer-chart machinery already existed in the library, because the other local cases need it in any event. Measured on the v1.1.0 source tree, the chart modules and the modules that exist only to serve them come to **22 files, 16,617 physical lines and 10,361 code lines**. That is every module of `Lib/PadicHodge/Kisin`, the five modules that carry the chart estimates, and every further project module imported by nothing outside that set. All of this had to be written for the four Kummer-chart cases whatever was done at \(p\nmid MJ\). The integrated tree confirms this: after the integration the public theorems still reach these modules, 2,081 constants against 2,080 in v1.1.0. Twenty-one of the 22 modules contribute exactly the same number as before; the one additional constant is in `Lib.ClassField.LocalDuality.CrystallineDuality` (114 against 113). The marginal cost of proving that case through the chart as well was therefore small. A Fontaine–Laffaille proof, by contrast, needed a theory that the library did not contain: as Section 6 shows, about 106,000 lines of code. A mathematician explaining the argument and a proof assistant checking it face different costs. In the manuscript I chose the explanation I considered most natural; in the first formalization I took the route that was cheapest to check. The new library now makes it possible to align the two, and to reuse the theory elsewhere.

The distinction is also narrower than the phrase “replace Kummer charts with Fontaine–Laffaille” might suggest. A subsequent manuscript audit found that the Fontaine–Laffaille exposition concerns the local **\(p\nmid MJ\)** case, corresponding in this development to **\(p>2b\)** and the relevant zero-defect branch. The manuscript's other four branches use Kummer-chart arguments. Several of those branches prove positive estimates rather than a vanishing statement. Replacing them with Fontaine–Laffaille arguments would require additional mathematics not supplied in the present manuscript.

My direct formalization experiment therefore has a precise immediate objective: to formalize the Fontaine–Laffaille argument actually written in the manuscript and connect it to the existing RH and Dirichlet-GRH formal statements, while preserving the other verified branches.

## 6. The Direct Fontaine–Laffaille Formalization

The direct route required much more than translating the few paragraphs in which the manuscript invokes Fontaine–Laffaille theory. To express the same mathematical mechanisms within Lean, I needed a substantial body of supporting formal mathematics: filtered Frobenius structures, exactness and strictness, extension and subquotient arguments, truncated and unramified coefficient systems, Galois descent, crystalline comparison, integral realization, lattice transport, filtration jumps, and graded projectivity. The eventual local integration also required care with the exact hypotheses and the behavior of definitions imported into the surrounding proof.

**In the published source tree, the dedicated Fontaine–Laffaille source directory contains 89 Lean files and 119,805 physical lines.** This is a direct count of the `*.lean` files in `src/New/Congruences/FontaineLaffaille/` in this repository. Physical lines include whitespace and comments; they are not all individual theorem statements, and the count should not be interpreted as a measure of mathematical novelty. It also does not include all imported Lean and Mathlib dependencies, nor all repository-level verification scripts and receipts.

What do those lines consist of? I sorted the 89 files into three groups. Group **(A)** is classical, reusable theory: \(A_{\mathrm{cris}}\), Fontaine–Laffaille modules and strictness, full faithfulness and \(\mathrm{Ext}^1\), strongly divisible lattices, the essential image, the crystalline comparison and Lubin–Tate characters. Group **(B)** is the argument specific to the manuscript's paragraph: reading the letter, the lattices of the class and their duals, the weight spread, the three-step extension and its cup product, the retraction of coefficients, and the zero defect. Group **(C)** consists of bridges to the existing library and to the local lemma, together with tests. Every section that serves as a test or example was counted in (C), whichever file it sits in. "Code lines" are lines containing anything outside comments. "Reached" counts the constants used by the two public theorems; that receipt is kept per module, so its column follows the whole-file classification.

| Group | Files | Physical lines | Code lines | Code share | Reached |
| --- | ---: | ---: | ---: | ---: | ---: |
| (A) classical theory | 65 | 100,018 | 89,203 | 84.3% | 6,040 |
| (B) manuscript's argument | 13 | 11,929 | 10,076 | 9.5% | 857 |
| (C) bridges and tests | 11 | 7,858 | 6,599 | 6.2% | 162 |
| Total | 89 | 119,805 | 105,878 | 100% | 7,059 |

The classification is mine and it is not unique. Five files placed in (B) are general algebra written for this cup product. Moved to (A), they would bring (B) down to 7.5%. The fifteen files on extensions of cyclic objects contain classical results in formulations made for this proof. Counted as specific, they would raise (B) to 31.2% and lower (A) to 62.6%. Either way, most of the code formalizes established theory that the library lacked. Earlier figures circulated for intermediate states of the directory were not measurements of this final one.

The central lesson of the experiment is not that one mathematical approach is intrinsically more complicated than another. Rather, a theory that a mathematician can invoke fluently in a manuscript may require an extensive formal library before a proof assistant can use it in the same way. The amount of code measures, in part, the absence of previously available infrastructure.

This effort also produced formal results with a life beyond the immediate local estimate. They concern mathematical structures—particularly coefficient changes, extension theory, exactness, crystalline comparison, and integral lattices—that may be useful in other formalizations. Their precise reuse will have to be demonstrated in future applications, but their potential is one of the most meaningful outcomes of this work for me.

## 7. Direct Verification and Its Precise Scope

The resulting Fontaine–Laffaille implementation was first tested by integrating its local zero-defect argument into **an isolated copy of the existing GRH formalization**. The same integration has since been incorporated into the released source tree and verified there in place; one previously published proof file was changed, and the theorem statements were not.

The current independent and compiler checks report the following results:

| Verification or source measure | Result |
| --- | ---: |
| Fontaine–Laffaille directory | 89 Lean files; 119,805 physical lines; 105,878 code lines |
| Complete GRH build of the integrated source tree | 10,386 Lake jobs; successful exit |
| RH and Dirichlet-GRH statement comparison | Identical public statement output; unchanged definitional statement closure |
| Dependency closure of the two theorem roots | 229,785 constants; zero unsafe declarations |
| Difference from the root closure of the original release | 7,220 additional constants; none removed |
| Independent `con-ron --verified` replay of the integrated two roots | 226,313 declarations accepted |
| Independent checker (`leanchecker`) | Release invocation and affected modules passed |
| Axiom audit | Only `propext`, `Classical.choice`, and `Quot.sound` |
| Additional Fontaine–Laffaille modules in the GRH import closure | 89 modules |

A separate replay in the development tree also accepted **88,080 declarations** in the dependencies of 24 selected theorem roots. An audit of 75 declarations reported the same three standard Lean axioms, while term-dependency checks identified **57 theorem roots** whose closures contain no constants from the designated Kummer-chart modules. These results characterize different scopes of verification and should not be added together as if they were disjoint sets of declarations.

The theorem statements were checked for consistency with those of the originally released formalization: the comparison of `RiemannHypothesis` and `DirichletLZerosOnLine` found the same definitional statement closure, comprising 53,310 constants. The integrated build's two-root closure has 229,785 constants, compared with 222,565 in the original release. The independent replay accepted 226,313 declarations in the integrated tree, compared with 219,149 in the original release. Those are direct, like-for-like comparisons of the respective root-level checks—not estimates extrapolated from an earlier development phase.

These results support a specific conclusion: **the Fontaine–Laffaille argument used in the manuscript's relevant local case can be represented directly within Lean and incorporated into the GRH formalization without changing the RH or Dirichlet-GRH statements being checked.** The successful independent kernel replay validates the resulting formal declarations under their audited assumptions.

They do **not** show that all Kummer-chart mathematics has disappeared from the formalized proof. The five designated Kummer-chart modules remain in the dependency closure, with their recorded contribution unchanged. The manuscript itself uses Kummer-chart arguments for four other cases, and those branches are not replaced by this local Fontaine–Laffaille integration. Nor does the kernel check, by itself, resolve the wider question of whether every mathematical claim and interpretation in the human-readable manuscript is justified. That question still requires independent mathematical examination.

There is a final practical distinction between **having verified an implementation** and **having published it as the authoritative implementation**. The new integration imports 89 Fontaine–Laffaille modules that were absent from the provenance and checksum manifests of the original release. For the integrated GRH source tree, those manifests, the full release-integrity procedure, and the manuscript-to-formalization documentation were updated and audited, and the complete verification was repeated on the integrated tree. The updated implementation is prepared for publication in the existing GRH repository; the external continuous-integration workflows have not yet been run on this integrated source tree.

## 8. What the Experiment Says About Mathematical Originality

The size of a formal proof is not a reliable proxy for the originality of the mathematics it expresses. A new theorem may be short to formalize when the required foundations exist. Conversely, established mathematics may require extensive formal development when that infrastructure is absent.

The Fontaine–Laffaille work makes this difference tangible. It involved implementing and checking a substantial body of mathematical prerequisites to connect a specific local manuscript argument to Lean. That effort should not be confused with a claim to have invented all the underlying classical theory. The relevant contribution is to assemble, extend, and formalize the pieces needed for a precise proof context, with explicit definitions, assumptions, and verified dependencies.

My research also builds on existing mathematical work, including the theta-chain architecture and arithmetic-geometric setup associated with Alpöge's work. I want to acknowledge those foundations clearly. Relying substantially on that structure, and on formal infrastructure written before me, is not in itself a weakness: mathematics is cumulative, and sound reuse lets new work concentrate on the mechanisms it actually adds. Several questions have to be kept apart here. *Reuse* is the question of what is taken over. *Attribution* is the question of whether its sources are named. *Originality* is the question of what is new. The *exact statements* are what is claimed and proved, and *verifiability* is how those claims can be checked. Reuse does not need excusing, but it must always be attributed. My reconstruction does not replace all of Alpöge's mathematics, and its originality has to be judged by examining which structures and arguments are retained, which are replaced, and what new mechanisms are established—not by counting source-code lines.

The Fontaine–Laffaille experiment shows why line counts mislead in both directions. About 84% of its code formalizes classical theory, and that work was needed here only because the library did not yet contain it. Writing it gives me no claim to having discovered Fontaine–Laffaille theory. By the same measure, re-deriving established arguments from scratch merely to raise the proportion of "new" code would add cost and no mathematics. Where the established work already exists, the sensible course is to use it, cite it exactly, and state precisely what is new.

But I am increasingly convinced that building reusable mathematical infrastructure deserves recognition in its own right. A theorem formalized for one project may remove an obstacle for another. It may allow a later researcher to present a more direct, natural proof rather than choosing an alternative construction primarily because the formal library happens to support it.

## 9. The Role of AI

AI played a substantial role in this research, including the construction and examination of Lean code. I acknowledge that openly. It made it possible for me to pursue formal development across several specialized areas at a scale that would have been difficult for me to manage otherwise.

At the same time, generated code and generated explanations are not inherently reliable. They need type checking, precise statement inspection, dependency and axiom audits, independent kernel replay where possible, and, above all, mathematical interpretation. An apparent success can conceal a weaker theorem, an added hypothesis, or a change of mathematical subject.

The experiment therefore reinforced the importance of keeping separate records of what is formally established, what is only conditionally established, what remains conjectural, and what has not yet been integrated. I remain responsible for the mathematical claims and for acknowledging both the assistance received and the limitations of the evidence.

I do not view AI, proof assistants, and human examination as competitors. I view them as complementary tools with different strengths and different failure modes.

## 10. Why Human-Readable Mathematics Still Matters to Me

My original research motivation was the Yang–Mills mass gap problem. Investigating the Riemann Hypothesis grew partly out of my interest in whether mathematical structures developed in one area could illuminate another. The frameworks I have pursued—including SingleOrbit, SPADES, FINER, HODGEHEG, and SCC—reflect that broader concern with reusable mathematical mechanisms.

A long formal derivation can provide exact verification without making its governing ideas apparent. A short conceptual exposition can make those ideas apparent while concealing difficult technical assumptions. I want to work toward both: the complete, inspectable technical argument and the much shorter structural explanation of *why* its key steps fit together.

My longer-term ambition remains to explain the essential architecture of the manuscript in fewer than twenty pages, without pretending that such an exposition replaces the full mathematical and formal record.

The Fontaine–Laffaille experiment has added another reason for me to value this approach. I did not set out merely to increase the number of Lean files. I wanted to see whether the mathematics I had chosen for the human-readable presentation could also be followed directly by the machine. The successful integrated verification provides concrete evidence that, for the relevant local argument, the direct route is now possible within the stated verification boundaries.

And I am genuinely proud of the theorems built during that effort. Many were developed to solve specific formalization obstacles, but they need not remain tied to this one manuscript. **They may become the foundations of other human-readable proofs—proofs whose authors can choose the mathematical explanation they consider most illuminating without being forced to follow whichever formal shortcut was already available.** That possibility makes the extensive foundational work feel worthwhile to me in its own right.

It would be premature to promise particular future applications. But making more mathematics available as reusable, precisely checked infrastructure increases the range of arguments that can be both explained naturally and verified formally. I find that prospect deeply satisfying.

## 11. Closing Remarks

I thank everyone who has devoted time to reading, questioning, and examining this work. The need for skepticism is real, particularly when AI-assisted manuscripts concern famous unresolved problems. I welcome constructive criticism and independent verification.

The verified local integration is a significant result of the experiment, not a declaration that every mathematical question about the wider manuscript has been settled. It also does not remove Kummer-chart arguments from the entire proof. What it does show, within the reported checks, is that the manuscript's Fontaine–Laffaille local route can be implemented and kernel-checked in the GRH development rather than merely replaced by a different route in the machine formalization.

The experiment also leaves behind something potentially more durable than a single integration patch: a growing collection of formalized mathematical constructions and lemmas that other arguments may be able to use.

For me, mathematics is not only about whether a statement can be established. It is also about understanding why an argument works, what structures make it possible, and what new questions those structures allow us to ask.

If the foundational work from this experiment makes a future human-readable proof easier to formulate, explain, and verify, I will consider that a particularly rewarding outcome.

Thank you again for your interest, your time, and your consideration.

— **Park Junhu**
