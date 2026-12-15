# A reader’s guide to the notation

*The Mathematics of Relational Organisation*

Begin by asking what may vary between two descriptions of the same observation. A history may change while its ending stays fixed. A state may change while two measured probabilities stay fixed. Different encounters may give the same readings to a receiver. In each case there is a domain, a report and a question.

## One comparison, three uses

Let $X$ be the admitted descriptions, let $O:X\to Y$ report what is available and let $Q:X\to Z$ give the answer sought. We write

$$
O\succeq Q
\quad\Longleftrightarrow\quad
\forall x,x'\in X,\quad O(x)=O(x')\ \Longrightarrow\ Q(x)=Q(x').
$$

For each realised $y$, write $X_y=\{x\in X:O(x)=y\}$. The possible answers form $Q(X_y)$. A single answer throughout each such set defines a unique decoder on $O(X)$. Nothing in the argument specifies an answer outside that image.

| Setting | What can vary? | What is retained? | What is asked? |
|---|---|---|---|
| Volume I, Theorem 8.2 | Earlier and next route choices within a known pair | The same complete present and directed counts | Was this a return? Which form is held after one more attempt? |
| Volume II, Proposition 6.27 | States consistent with a record | Results for specified effects | Is a conditional probability fixed on its positive domain? |
| Volume III, Theorem 6.1 | The next permitted act | The current density and realised history | Is the next expectation of a fixed reading determined? |

A counterexample needs two **admissible** descriptions with identical reports and distinct answers. An exclusion of every description is an incompatibility with the data. It cannot supply a prediction.

## Inputs and their scope

| Label | Mathematical role | First use |
|---|---|---|
| A0 | A witness to $\exists x\in X\,E(x)$ for a specified actuality predicate | Volume I, §1 |
| A1 | A finite unital complex matrix algebra closed under adjoints | Volume II, §1.4 |
| A2 | A positive normalised complex-linear state on that stage | Volume II, §1.4 |
| Experimental data | Specified families, encounters, extents, allowed controls and records, as needed in each problem | Volume III, §§1–2 and the local construction |

A0 alone supplies no scalar field, probabilities, clock or ordering of contacts. A1 and A2 are an independent starting point. The numerical order of the labels is for reference. The Lean developments express the mathematical inputs through definitions, parameters and hypotheses.

## Moving between the volumes

The same letter can denote different objects in separate arguments. Use the **domain and codomain** to identify it. The following translations are needed in this edition.

| Object | Notation and reading |
|---|---|
| A question | $Q$ in comparisons across the series, often $q$ for a single question in Volume I. The observation map $O$ need not return the full state. |
| Admitted histories | $H$ in Volume I, §2.2 is a domain. $H$ in a conditional probability is an effect on the stage. |
| Reported steps | $T_i$ is an actual move and $a(i)$ its reported label. For $w=i_1\cdots i_n$, $T_w=T_{i_n}\cdots T_{i_1}$. The empty word acts as the identity. Check which words are permitted. |
| Future profile | $\rho(x)(w)=q(T_w x)$ in Volume I, Theorem 2.3. A stored record may contain less information than the full profile. |
| Stage and state | $\mathcal M$ and $\omega$. A matrix $\Omega$ can represent the functional by an ambient trace. On a proper subalgebra the representing ambient matrix may be nonunique. |
| Family | $S$ has algebra $\mathcal A_S$, own trace $\operatorname{tr}_S$ and capacity $n_S=\operatorname{tr}_S(I)$. Each minimal projection has own trace one. Ambient $\operatorname{Tr}$ counts representation multiplicities. |
| Own density | Volume II writes $h_S$ and Volume III writes $\rho_S$. They represent the same restriction when the state, algebra and trace agree. They have unit own trace. |
| BKM form | Proposition 1.6 uses the full relative-entropy Hessian. It is twice the quadratic coefficient in Volume II, equation (5.1). |
| Own blank and cost | $\beta_S=I/n_S$ and $c_S=D_S(\rho_S\Vert\beta_S)=\log n_S-H_S$. Use natural logarithms unless a different unit is declared. |
| Conditional reading | For effects $0\le A\le H\le I$, the ratio $\omega(A)/\omega(H)$ is defined only when $\omega(H)>0$. A zero numerator and an impossible conditioning event have different meanings. |
| Support | Record a support restriction before using an inverse or a logarithm. A zero extension of the logarithm on the kernel is a specified convention. It does not remove a support condition for finite relative entropy. |

An **own trace** on a smaller algebra and a trace **inherited** from a larger one can differ. Compare the normalisation before transferring a density or a cost. Volume II, Definition 2.3 and Volume III, §1.2 give the local conventions.

In §6.1 the density $\rho_x$ belongs to the stage $\mathcal M$ with its own trace. For a block of multiplicity $m$, the block $\rho_j$ represents the same state as $\rho_j\otimes I_m/m$ under the ambient trace. Thus $\operatorname{tr}_{\mathcal M}(\rho_x Q)=\operatorname{Tr}(\Omega_x Q)$ for every stage reader $Q$. The example after Theorem 6.1 shows what goes wrong if one omits the division by $m$.

## Reading a claim

At a live visit, a *return* means that the current form equals the form held immediately before the preceding actual change. Silent visits count as attempts. They leave the held form unchanged. A *prediction* specifies a later answer for all admissible continuations under the stated reports. *Renewal* asks whether a record can be updated from the data that arrive. *Execution* asks what makes the next interaction take place. Each is a separate question.

In Volume I, Theorem 8.2 the permitted pair changes between cases. Within a case either route may be chosen at every visit without reporting the choice. The four cases concern one attempted delivery. Corollary 8.4 asks for agreement on the full held form at every horizon under arbitrary switching.

A law of readings is weaker than a specified hidden trajectory. An exact probability, one finite sample and a register retained by an internal participant also supply different information. When a calculation refers to a joint state, check which participant can actually access the test.

Cite a result by volume, kind, printed number and optional part, for example **Volume III, Theorem 2.2** or **Volume II, Proposition 6.27(d)**. In Volume III a parenthesised number denotes an equation. The [result table](proofs/addresses.tsv) and [equation table](proofs/equations.tsv) connect older references to the current numbering. Page and line numbers are edition-specific. The [result index](results.csv) and [section directory](sections.csv) give the current locations. The [proof guide](proofs/README.md) gives the formal scope.
