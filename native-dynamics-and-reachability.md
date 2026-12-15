# Native Dynamics and Reachability

*From a specified act to the limits of selection*

**Serdar Yaman** · [ORCID 0009-0005-8060-5126](https://orcid.org/0009-0005-8060-5126)

The Mathematics of Relational Organisation · Volume III · Review edition · December 2026

© 2026 Serdar Yaman. All rights reserved.

Manuscript DOI [10.5281/zenodo.25219003](https://doi.org/10.5281/zenodo.25219003)

## Abstract

A family of tests acts through the logarithm of its own density. For a finite list of families with fixed real weights we prove that the joint flow exists uniquely for all extents, even when a marginal changes rank. We give conditions under which local response rates identify pair exchange. When every family on a full matrix stage is available, finite sequences of acts reach the whole unitary orbit. On that same stage, the infimum of the accumulated absolute extent between two pure rays is their projective angle divided by the maximum native projective speed. No finite sequence attains this infimum for distinct rays. Finally, we determine which readings agree across alternative continuations.

## Question and prerequisites

A state gives probabilities for the tests we can make now. To predict a later probability, we must also say which families of tests may act. Fix one family. Its own readings stay constant, but the state can move. Fix a weighted list instead. Each family can now change the state seen by another. What happens to the motion if one of those restrictions acquires a zero eigenvalue?

The difficulty comes from the logarithm in the generator. Chapter 2 resolves it by following a matrix whose square is the density. Chapter 3 asks what a cost or a set of measured expectations can tell us about that motion. Chapter 4 asks which rates identify the acting families. Chapters 5 and 6 let the choice of acts vary. Reaching a prescribed endpoint, paying the least possible extent and predicting a particular reading then become three separate questions.

We use the recovery test of Volume I [1, Theorem 2.3] and the finite calculus of Volume II [2]. Readers familiar with both can start at §2.1. Throughout, a word lists acts in execution order. We recalculate the slope at the start of each act. Extent is the parameter of that action and has no prescribed physical unit.

**A route through Chapter 1.** For the joint equation, start with the trace and support conventions in §1.2 and the action in §1.6. The two-level example follows this route. For questions about what a report determines, begin with §1.1. The interface calculation in §1.3 and the tensor balance in §1.5 enter the cost accounts in Chapter 3. Section 4.9 uses the comparison maps of §1.4. Even when the maps are mutual inverses and the endpoint costs agree, a fixed test can give different probabilities.

## 1. Foundations and standing results

One example will connect the definitions. On a two-level stage suppose the report gives only the probabilities of the two signs of $Z$. What does that report fix about the cost of this family? If the same family acts, what will a different test $Y$ read? The first question concerns restriction of a state. The second requires a rule for changing it.

### 1.1 Which questions does a record answer?

**Theorem 1.1 (Recovery and renewal).** Let $O$ be the available report on a set $H$ of possibilities, and let $q$ be the question. Write $O\succeq q$ when equal reports give equal answers. A decoder on $O(H)$ exists exactly in this case. One pair with the same report and different answers defeats every such decoder.

For total steps $T_i:H\to H$ with reported labels $a(i)$, allow all finite words and put $P(x)(w)=q(T_wx)$, including the empty word. A record initialised from $O$ can track $q$ using only the labels if and only if
$$
 O\succeq P,\qquad a(i)=a(j)\ \Longrightarrow\ P(T_ix)=P(T_jx)\quad(x\in H).
$$
The profile $P$ itself works and every tracking record determines it [1, Theorem 2.3]. Prefixing the next step to each possible suffix explains the second condition. With partial steps we must specify feasibility or compare compatible continuations. When several models use different state spaces, take their disjoint union before testing agreement.

A useful application runs through this book. If the report specifies the complete state and a cost, then the unreported choice may still be the acting family. A single fixed test can distinguish two such choices even when all reported scalars agree.

### 1.2 Finite stages, restrictions and cost

**Definition 1.2 (Finite configuration and local reference).** A stage $\mathcal M\subseteq M_d(\mathbb C)$ is a unital complex $^*$-algebra. Its state $\omega$ is a positive complex-linear functional with $\omega(I)=1$ (Volume II, A1–A2). A projection $P$ is a binary test with signed distinction $2P-I$. A family $S$ specifies a unital $^*$-subalgebra $\mathcal A_S$ of the stage. Two anticommuting signed involutions generate a cell, a copy of $M_2$. The available families, their embeddings and any chosen reader are part of the problem.

In a block representation $\mathcal A_S=\bigoplus_c(M_{k_c}\otimes I_{m_c})$ we count each minimal projection once. By [2, Theorem 2.2] and [2, Definition 2.3], the own trace, capacity, blank and density satisfy
$$
\operatorname{tr}_S=\sum_c\operatorname{Tr}_{k_c},\quad
n_S=\sum_c k_c,\quad \beta_S=I/n_S,\qquad
\operatorname{tr}_S(\rho_S A)=\omega(A)\quad(A\in\mathcal A_S).
$$
Thus $\rho_S$ denotes the density written $h_S$ in Volume II. In the whole stage, if the own density has blocks $\rho_c\otimes I_{m_c}$, the representative $\Omega$ inside the stage for ambient trace $\operatorname{Tr}$ has blocks $(\rho_c/m_c)\otimes I_{m_c}$. Changing an extension outside the stage leaves its readings fixed. A pure state is extreme on its specified algebra. On $M_d$ its density is a rank-one projection.

Write $p_S=\operatorname{supp}\rho_S$, $r_S=\operatorname{tr}_S p_S$ and $K_S=\log_+\rho_S$, the logarithm on the support extended by zero. We use natural logarithms and $0\log0=0$. For densities on the same algebra, $D_S(\rho\Vert\sigma)=\operatorname{tr}_S\rho(\log_+\rho-\log_+\sigma)$ when $\operatorname{supp}\rho\le\operatorname{supp}\sigma$, and $+\infty$ otherwise. In particular,
$$
 H_S=-\operatorname{tr}_S(\rho_SK_S),\qquad
 c_S=D_S(\rho_S\Vert\beta_S)=\log n_S-H_S.
$$

For the opening example take the usual Pauli matrices $X,Y,Z$ and the state $\rho=(I+xX+zZ)/2$, where $x^2+z^2\le1$. The family $\mathcal A_S=\operatorname{alg}(I,Z)$ has own weights $(1+z)/2,(1-z)/2$. Its cost is determined by the report. Both signs of $x$ give that same report and the same full-stage cost, since the full spectrum depends only on $x^2+z^2$.

**Theorem 1.3 (Cost, bounds and covariance).** The own density exists uniquely. Its cost lies between $\log(n_S/r_S)$ and $\log n_S$, with equality at $p_S/r_S$ and at minimal projections respectively. Only the blank has cost zero. Transporting state and family together by a unitary or by entrywise conjugation preserves the weights and cost [2, Proposition 2.5]. Counting each minimal projection once fixes the trace convention.

For a symmetric cost on probability lists, require that flattening each group within a partition reduces cost by the sum of the within-group costs weighted by group mass, omitting zero masses. Continuity on the binary simplex then gives a real multiple of $\log n-H$. Setting the cost of a certain binary outcome to $\log 2$ fixes that multiple at one [2, Theorem 2.6].

**Lemma 1.4 (Positive support calculus).** For positive $\rho,A$, zero expectation is equivalent to $A^{1/2}\rho^{1/2}=0$, by the squared Hilbert–Schmidt norm. Hence $\operatorname{tr}(\rho L^*L)=0$ exactly when $L\operatorname{supp}\rho=0$, and $\ker\sum_j L_j^*L_j=\bigcap_j\ker L_j$. A joint density is supported on the product of its marginal supports. A rank-one marginal therefore forces a product [2, Proposition 6.27].

**Lemma 1.5 (Three-state logarithmic pairing).** On nested supports $\operatorname{supp}\rho\le\operatorname{supp}\sigma\le\operatorname{supp}\tau$, expansion gives
$$
D(\rho\Vert\tau)=D(\rho\Vert\sigma)+D(\sigma\Vert\tau)
+\operatorname{tr}[(\rho-\sigma)(\log_+\sigma-\log_+\tau)].
$$
All terms are finite. In particular negative entropy is strictly convex since its convexity gap for a mixture $\bar\rho=\sum_j a_j\rho_j$ is $\sum_j a_jD(\rho_j\Vert\bar\rho)$, zero only for equal positive-weight inputs.

We use the finite channel conventions of [3]. A completely positive trace-preserving map contracts relative entropy [4, Theorem 1], [5]. For own traces, take one copy of each matrix block and pinch the input to its central blocks first. This extends the map to full matrices and leaves the divergences of the given states unchanged.

**Proposition 1.6 (Cost differential and Hessian).** For faithful $\rho$ and a traceless Hermitian tangent $f$ in the same algebra,
$$
dc_\rho(f)=\operatorname{tr}_S(f\log\rho),\qquad
g_{\mathrm{BKM},\rho}(f,f)=\operatorname{tr}_S(fD_\rho\log(f)),
$$
$$
 D_\rho\log(f)=\int_0^\infty(\rho+sI)^{-1}f(\rho+sI)^{-1}\,ds.
$$
The Bogoliubov–Kubo–Mori form here is the **full Hessian**, twice the form in Volume II, equation (5.1). For $\rho_t=\rho+tf+o(t)$,
$$
D_S(\rho_t\Vert\rho)=\tfrac12 t^2g_{\mathrm{BKM},\rho}(f,f)+o(t^2).
$$
The integral gives strict positivity for $f\ne0$. For commuting tangents the form is $\sum_i f_i^2/\lambda_i$ in a common eigenbasis. At the blank it is $n_S\operatorname{tr}_S(f^2)$ [2, Theorem 5.2].

**Proposition 1.7 (Distinguishability bounds cost change).** Put $T=\tfrac12\operatorname{tr}_S|\rho-\sigma|$. The sign of the difference, with either sign on the kernel, maximises $\tfrac12|\operatorname{tr}_S((\rho-\sigma)G)|$ over Hermitian involutions $G$, giving $T$. For $n_S\ge2$,
$$
 |c_S(\rho)-c_S(\sigma)|\le T\log(n_S-1)+H_{\rm bin}(T),
$$
where $H_{\rm bin}$ is binary entropy [2, Proposition 3.8], [6, Theorem 1].

**Lemma 1.8 (Trace discrimination and entropy bound).** The positive spectral projection of $\rho-\sigma$ attains $T=\max_{0\le E\le I}|\operatorname{tr}_S((\rho-\sigma)E)|$. An adjoint channel preserves effects, so channels contract $T$. Measuring this projection gives $D_S(\rho\Vert\sigma)\ge2T^2$ by data processing. Indeed binary divergence in its first probability has second derivative $1/[p(1-p)]\ge4$ and vanishing value and slope at the second probability. Endpoints follow by limits.

### 1.3 Which trace does an interface use?

When a reader retains fewer tests, two operations enter the cost comparison. First impose agreement with the smaller set of readings while keeping the original trace. Then express that restriction in the smaller algebra's own trace. The second operation can change the reference even for a blank input.

**Definition 1.9 (Rooms and retention).** For a unital inclusion $\mathcal I\subseteq\mathcal A_S$, let $E_{\mathcal I}^S$ be the orthogonal projection for the parent trace onto $\mathcal I$. In each central block $e_a$ of $\mathcal I$ the room $\mu_a$ is the parent trace of one minimal projection of that block. Write $\mu=\sum_a\mu_a e_a$ and $k=E_{\mathcal I}^S\rho_S$. Define
$$
\delta_S(\mathcal I)=D_S(\rho_S\Vert k),\qquad
r_{S\mid\mathcal I}=\log(n_S/n_{\mathcal I})-\sum_a\omega(e_a)\log\mu_a.
$$

**Theorem 1.10 (Lift and interface decomposition).** The interface density is $\rho_{\mathcal I}=\mu k$. Among the parent densities with this restriction, $k$ is the unique cost minimiser and
$$
 c_S=D_S(k\Vert\beta_S)+\delta_S(\mathcal I)
 =c_{\mathcal I}+r_{S\mid\mathcal I}+\delta_S(\mathcal I).
$$
The retention $\delta_S$ vanishes exactly when $\rho_S\in\mathcal I$ [2, Theorem 3.3]. In $M_3$ the blank gives weights $(1/3,2/3)$ on a binary interface with rooms one and two. Its interface cost is positive. The signed room term offsets it exactly.

**Theorem 1.11 (Nested balance and room criteria).** For $\mathcal I\subseteq\mathcal J\subseteq\mathcal A_S$,
$$
 \delta_S(\mathcal I)-\delta_S(\mathcal J)-\delta_{\mathcal J}(\mathcal I)
 =r_{S\mid\mathcal J}+r_{\mathcal J\mid\mathcal I}-r_{S\mid\mathcal I}.
$$
This vanishes for every state precisely when the rooms of $\mathcal J$ in $S$ are constant on each component of the inclusion graph for $\mathcal I\subseteq\mathcal J$ [2, Theorem 3.4]. Here the graph joins a block at one level to each block in which it occurs at the next. For a single inclusion, constancy of its rooms on each component is equivalent to unitary invariance of the room term, or to interface cost never increasing under internal unitaries from zero-retention inputs [2, Theorem 3.6].

**Proposition 1.12 (One trace along a tower).** Keeping the same parent trace instead gives $E_{\mathcal I}^SE_{\mathcal J}^S=E_{\mathcal I}^S$ and
$$
 D_S(\rho\Vert E_{\mathcal I}^S\rho)
 =D_S(\rho\Vert E_{\mathcal J}^S\rho)
 +D_S(E_{\mathcal J}^S\rho\Vert E_{\mathcal I}^S\rho).
\tag{1.1}
$$
The kernel projection of each rendered state already has zero expectation in the preceding state. Lemma 1.4 therefore gives the nested supports. The last pairing in Lemma 1.5 vanishes by orthogonality to $\mathcal J$.

### 1.4 Registration and supported comparison

Fixing a receiving test is essential. If we rotate it along with the state, its probability may stay unchanged even when a stationary reader could detect motion. We first specify which tests the initial density singles out. We then ask what extra comparisons become possible with a second family.

**Definition 1.13 (Density boundary).** At a fixed reference state set
$$
 B_S=\operatorname{alg}(I,\rho_S),\qquad
 \mathcal R_S=\{\rho_S\}'\cap\mathcal A_S,\qquad
 \mathcal B_S=Z(\mathcal R_S).
$$
The boundary $\mathcal B_S$ is the common fixed algebra in $\mathcal A_S$ under conjugation by all its unitaries preserving $\rho_S$ [2, Theorem 6.3]. It resolves the spectral projections separately in each central block. The spectral-value algebra $B_S$ can merge equal values in different blocks.

**Proposition 1.14 (Registration and self-invariance).** Two states register on a fixed algebra if their restrictions differ, equivalently if some projection there has different probabilities. On a fixed boundary it suffices to test the atoms. During its own native action a family keeps its restriction fixed [2, Theorem 6.5], [2, Proposition 6.13]. To compare later probabilities, keep the receiving test fixed at its original value.

**Definition 1.15 (Slices and attention).** For commuting $S,U$, pull the state back along $A\otimes B\mapsto AB$ to obtain the joint density $\widehat\rho_{SU}$ with product own trace. Killed sectors have zero weight. Write $I(S:U)=D(\widehat\rho_{SU}\Vert\rho_S\otimes\rho_U)$ and define
$$
 \operatorname{tr}_S(s_B A)=\omega(AB)=\operatorname{tr}_U(s'_A B),\qquad
 \operatorname{Att}(S\mid U)=\operatorname{alg}(I,\{s_B\}_B).
$$
We call $U$ far from $S$ when this algebra equals $B_S$ [2, Definition 4.1].

**Theorem 1.16 (Attention and retained correlation).** Attention is the least subalgebra whose parent-trace rendering preserves all joint readings with $U$. It contains $B_S$ and grows with $U$. For one-block pairs, let $E_0$ render onto $B_S$ and put $m=I(B_S:U)$. Then
$$
 \nu=I(S:U)-m=D(\rho_{SU}\Vert(E_0\otimes\mathrm{id})\rho_{SU})\ge0.
$$
Equality means $U$ is far from $S$. With spectral outcomes of probabilities $p_a$ and conditional densities $\rho_U^{(a)}=s'_{\Pi_a}/p_a$ for $p_a>0$, one has $m=H_U-\sum_a p_a H(\rho_U^{(a)})\le\min\{H(p),H_U\}$. Equality with $H(p)$ requires and suffices for orthogonal conditional supports. Writing $J$ for the mutual information of the two spectral outcomes gives $J\le m\le I$, with $J=I$ exactly for mutual farness. Both $m$ and $\nu$ are monotone under one-block enlargement of the partner. For a commuting one-block third family $V$, $I(S:UV)=I(S:U)$ implies $m(S\mid V)\le m(S\mid U)$ and $I(S:V)\le I(S:U)$ [2, Proposition 4.2].

**Theorem 1.17 (Least mutually sufficient interfaces).** The two attention algebras form the componentwise least pair preserving every joint reading. For their original-trace renderings,
$$
 \omega(E_S(A)E_U(B))=\omega(AB),\quad
 s_{E_U(B)}=s_B,\quad s'_{E_S(A)}=s'_A.
$$
With the restricted original traces the next pass returns the same pair [2, Corollary 4.3].

**Definition 1.18 (Supported comparison).** On $p_S\mathcal A_Sp_S$ use the Kubo–Martin–Schwinger (KMS) pairing $\langle A,B\rangle_S=\operatorname{tr}_S(\rho_S^{1/2}A^*\rho_S^{1/2}B)$. Set
$$
 \Phi_{S\leftarrow U}(B)=\rho_S^{-1/2}s_B\rho_S^{-1/2},\quad
 M_{S\mid U}=\Phi_{S\leftarrow U}\Phi_{U\leftarrow S},\quad
 \mathcal F_{S\mid U}=\ker(M_{S\mid U}-\mathrm{id}).
$$
Inverses vanish on kernels. Put $\eta(S:U)=\operatorname{Tr}_{p_S\mathcal A_Sp_S}M_{S\mid U}-1$ and $\sigma_{S\mid U}=s_{\rho_U^+}/r_U$ using the supported inverse [2, Definition 4.5].

**Theorem 1.19 (Comparison maps and their round trip).** The two maps are completely copositive, unital on their supports and expectation preserving. They are KMS adjoints uniquely specified there by $\langle A,\Phi_{S\leftarrow U}(B)\rangle_S=\omega(A^*B)$. The pairing and normalised maps are unchanged by faithful trace reweighting with state and algebras fixed [2, Theorem 4.6], [2, Corollary 4.7].

The round trip is positive semidefinite in the KMS pairing, with spectrum in $[0,1]$. It is also completely positive. Indeed, for blockwise transpose $\mathsf T_U$ on the supported corner, both factors in
$$
 M_{S\mid U}=(\Phi_{S\leftarrow U}\circ\mathsf T_U)
               (\mathsf T_U\circ\Phi_{U\leftarrow S})
$$
are completely positive. Transposing both input and output of a completely positive map conjugates its Kraus matrices. Thus either placement of the transpose gives the required factorisation.

To see the order reversal on fixed elements, write $L=\Phi_{U\leftarrow S}$ and $L^\sharp=\Phi_{S\leftarrow U}$ for its KMS adjoint. Put $M=L^\sharp L$. The opposite Schwarz inequality and its equality clause are
$$
 L(XX^*)\ge L(X)^*L(X),
 \tag{1.2}
$$
$$
 L(XX^*)=L(X)^*L(X)\quad\Longrightarrow\quad
 L(YX^*)=L(X)^*L(Y)\quad\text{for every }Y.
 \tag{1.3}
$$
The clause follows by applying (1.2) to $X+zY$ and varying the phase of $z$. If $M(A)=A$, the two inequalities give $M(AA^*)\ge L^\sharp(L(A)^*L(A))\ge AA^*$. Faithfulness of the supported states and preservation of expectations give equality throughout, including in (1.2) for $A$ and $A^*$. Taking $X=A^*$ in (1.3) gives $L(BA)=L(A)L(B)$. For fixed $A,B$, the same rule for the reverse map gives $M(BA)=BA$. Thus the fixed spaces are algebras, and the maps between them are inverse $^*$-anti-isomorphisms. For a pure state on a full matrix stage and a one-block factor paired with its full commutant, each map is transpose in paired Schmidt bases. Their composition is the identity on the supported algebra, with $\eta=r_S^2-1$, even though transpose in rank greater than one fails complete positivity.

For example, take $(|00\rangle+|11\rangle)/\sqrt2$. Both marginals are blank. The local density alone singles out no axis, yet each comparison sends $X$ to $X$, $Y$ to $-Y$ and $Z$ to $Z$ in the paired bases. The round trip fixes all four basis matrices, including $I$, and gives $\eta=3$.

**Theorem 1.20 (Correlation order and pulled reference).** With $Z=(\rho_S^{-1/4}\otimes\rho_U^{-1/4})\widehat\rho_{SU}(\rho_S^{-1/4}\otimes\rho_U^{-1/4})$, one has $1+\eta=(\operatorname{tr}_S\otimes\operatorname{tr}_U)(Z^2)$. Thus $\eta$ is symmetric, smooth along smooth paths of fixed marginal ranks and nonnegative, vanishing exactly at independence. For $\mathcal A_U\subseteq\mathcal A_{U'}\subseteq\mathcal A_S'$,
$$
 0\le M_{S\mid U}\le M_{S\mid U'},\quad \eta(S:U)\le\eta(S:U').
$$
The order here is the quadratic-form order for the KMS pairing. The pulled reference has support $p_S$ and $D_S(\rho_S\Vert\sigma_{S\mid U})\le\log r_U-H_U\le c_U$ [2, Theorem 4.8], [2, Theorem 4.9].

### 1.5 Correlation on a specified cut

**Theorem 1.21 (General commuting-family account).** For a finite nonempty list $\mathcal L$ of pairwise commuting families generating $S$, put $C_{\mathcal L}=\sum_i H_i-H_S$ and $q_{\mathcal L}=\log(n_S/\prod_i n_i)$. Then
$$
 c_S=\sum_i c_i+C_{\mathcal L}+q_{\mathcal L},\qquad C_{\mathcal L}\ge0,\qquad q_{\mathcal L}\le0.
$$
Correlation vanishes exactly when all joint product readings factor [2, Theorem 7.2]. For example, two bits admitting only $00,01,10$ have $q_{\mathcal L}=\log(3/4)$. At equal weights the joint cost is zero, yet the product of marginal laws assigns the excluded word probability $1/9$.

**Definition 1.22 (Tensor cut).** A cut $\pi$ of a one-block family $S$ consists of commuting one-block constituents of capacities at least two generating $\mathcal A_S\cong\bigotimes_i M_{n_i}$. Write $C_\pi=\sum_i H_i-H_S$ and $R_\pi=K_S-\sum_i K_i$ for its correlation cost and operator.

**Theorem 1.23 (Universal preservation on a cut).** Here $q_{\mathcal L}=0$ and
$$
 c_S=\sum_i c_i+C_\pi,\qquad C_\pi=D_S(\rho_S\Vert\textstyle\bigotimes_i\rho_i)=\omega(R_\pi).
$$
At faithful $\rho_S$ the differential on a traceless tangent $f$ is $\operatorname{tr}_S(fR_\pi)$ by Proposition 1.6. Internal unitaries preserve the joint spectrum, hence $\sum_i\Delta c_i+\Delta C_\pi=0$. This is the universal preservation rule (UPR) [2, Theorem 7.2]. At a singular product $R_\pi$ may be nonzero off the occupied support even though $C_\pi=0$.

### 1.6 One specified act

**Definition 1.24 (Native action and exchange rate).** Let $v_t^S=e^{itK_S}$ and $\omega_t(A)=\omega((v_t^S)^*Av_t^S)$. The act is active if some stage reading changes. We write
$$
 X(U\mid S)=i\omega([K_U,K_S]),\qquad
 W_0=\operatorname{tr}_S((\rho_1-\rho_0)\log_+\rho_0)
$$
for the instantaneous exchange rate and the work of a finite displacement against a reference slope.

**Proposition 1.25 (Differential and single-family flow).** Extend restriction linearly by $\operatorname{tr}_S(\rho_S(Y)A)=\operatorname{tr}_{\mathcal M}(YA)$ for $A\in\mathcal A_S$. At faithful $\rho_S$ the representatives of the cost differential on all traceless Hermitian stage tangents are exactly $K_S+aI$ for real $a$. Even at singular states the supported rule gives a unique global solution
$$
 \dot\omega_t(A)=i\omega_t([A,K_S(\omega_t)]),\qquad
 \rho_{\mathcal M}(t)=v_t^S\rho_{\mathcal M}(0)(v_t^S)^*,
$$
where $v_t^S$ uses the initial slope. The restriction to $S$ stays fixed, so extents add and both family and stage costs stay fixed. Ambient extensions give the same stage trajectory [2, Theorem 6.2], [2, Theorem 6.5], [2, Proposition 6.9].

**Lemma 1.26 (Binary action).** For $G=G^*$, $G^2=I$, $G\ne\pm I$, the two atoms $(I\pm G)/2$ of $\operatorname{alg}(I,G)$ have own weights $p_\pm=(1\pm m)/2$ with $m=\omega(G)$, regardless of ambient rank. At $|m|<1$,
$$
 K=aI+k(m)G,\quad a=\tfrac12\log(p_+p_-),\quad
 k(m)=\operatorname{atanh}m=\tfrac12\log\frac{1+m}{1-m}.
$$
Up to phase, $v_t=\cos(tk)I+i\sin(tk)G$. Balance gives a scalar slope. At $|m|=1$ the slope is zero [2, Corollary 6.10]. An algebra with more atoms can give a different gap even when the slope has the same two spectral subspaces.

Return to the opening report with $0<|z|<1$. The slope for the $Z$ family differs from $k(z)Z$ by a scalar. Direct conjugation gives
$$
 \omega_t(Z)=z,\qquad \omega_t(Y)=-x\sin(2t\,k(z)).
$$
Even the initial $Y$ reading is the same for $x$ and $-x$. Its two initial rates are opposite. The report therefore suffices to compute the slope but can fail to predict what that slope will do to another reading.

**Theorem 1.27 (Activity and recurrence).** Activity is equivalent to $[\rho_{\mathcal M},\rho_S]\ne0$. On a pure full matrix stage this means at least two distinct positive own weights. On a mixed stage that spectral test alone can fail. Orbits recur arbitrarily closely at arbitrarily large extents. Unless $\rho_S$ is minimal, the fixed inside algebra is $\mathcal R_S$ and the time average is spectral pinching [2, Theorem 6.7]. The same spectral proof works block by block. There are only finitely many phases, and averaging removes every term with nonzero frequency. An observable detecting the action lies outside both $\mathcal A_S$ and its commutant. A changed receiver therefore has a projection crossing the acting family [2, Corollary 6.14].

**Theorem 1.28 (Generator characterisation).** On faithful densities in full factors of every size $n\ge2$, let a Hermitian rule be unitarily covariant and additive on tensor products modulo scalars. If its binary eigenvalue gap at $\operatorname{diag}(r,1)/(1+r)$ is continuous at $r=1$, the rule is $\alpha\log\rho+b_n(\rho)I$ for a common real $\alpha$ [2, Theorem 6.4]. On a general finite algebra internal covariance by itself places the rule in $\mathcal B_S$.

**Proposition 1.29 (Scale and conjugation).** Replacing $c_S,K_S,t$ by $\kappa c_S,\kappa K_S,t/\kappa$ for $\kappa>0$ leaves the unitary fixed. Complex conjugation of the entire configuration preserves costs and reverses the parameter and exchange sign [2, Proposition 6.16]. This applies to each matrix block because conjugation preserves the eigenvalues and sends $i$ to $-i$.

## 2. From one act to a global flow

### 2.1 When each act changes the others

One family supplies a constant generator along its own trajectory. With two families each may change the other’s readings. We must evaluate both slopes on the evolving state. If a support changes, the logarithm has no continuous extension there. Fix the list and its real coefficients throughout this chapter.

**Theorem 2.1 (Cost exchange and the local equation).** On any finite stage the quantity $X(U\mid S)$ is real and antisymmetric. It vanishes when the two families commute or one contains the other. For a list $S_1,\ldots,S_m$ with coefficients $a_j$, the equation for every reading and the equation for the state are equivalent. Writing $\rho=\rho_{\mathcal M}$, they are
$$
 G(\rho)=\sum_{j=1}^m a_jK_{S_j}(\rho),\qquad
 \dot\omega(A)=i\omega([A,G(\rho)]),\qquad
 \dot\rho=i[G(\rho),\rho].
$$
At faithful participating densities the solution exists locally and is unique. It preserves the spectrum of every central block and the weighted sum $\sum_j a_jc_{S_j}$. Ordered sweeps with steps $a_jt/n$ converge at rate $O(1/n)$ on sufficiently small compact intervals in this domain [2, Theorem 7.3], [2, Theorem 7.4].

For clarity, the commutator identities extend to singular inputs. The slopes are Hermitian and the commutator changes sign on interchange. For $U\subseteq S$, $\operatorname{tr}_S(\rho_S[K_U,K_S])=0$ by cyclicity. On a pure full matrix stage replacing either family by its full commutant leaves $X$ unchanged. Indeed Schmidt expansion in each central sector gives $K_S\psi=K_{S'}\psi$, including the sector weights. Both inner products in the commutator expectation are therefore unchanged.

The two equations agree by nondegeneracy of the trace pairing. For any faithful receiver $U$, applying Proposition 1.6 to the restricted tangent gives $\dot c_U=\sum_j a_j X(U\mid S_j)$. Neither this differentiation argument nor the smooth local existence proof applies directly when a positive eigenvalue approaches zero.

### 2.2 Continuation through changes of rank

Instead of bounding the logarithm near zero, multiply it by an amplitude for the state. The resulting map is continuous. A bound on one real inner product will suffice for uniqueness. Figure III.1 shows the two uses of this observation.

![Two lifts of the state equation use the same estimate on rectangular matrices.](figures/lifts.png)

*Figure III.1. Hermitian roots preserve the spectrum and give uniqueness for the density equation. Unrestricted amplitudes retain a sharper distance estimate. Here $A=\sum_j|a_j|$.*

**Theorem 2.2 (Global continuation through changes of marginal rank).** Fix a finite stage, a finite list of families $S_j$ and constant real coefficients $a_j$. For every initial stage density the supported equation of Theorem 2.1 has a unique differentiable solution for all $t\in\mathbb R$. The spectrum in each central block is constant. For every receiving family $U$, even at a change of its marginal rank,
$$
 \frac{d}{dt}c_U(\omega_t)=\sum_j a_jX(U|S_j)(\omega_t).
$$
In particular $\sum_j a_jc_{S_j}$ is conserved. For any fixed order of the list, $n$ successive cycles of recomputed acts with extents $a_jt/n$ converge to the joint solution uniformly for $t$ in bounded intervals. On compact subintervals of the faithful domain, smoothness gives the rate in Theorem 2.1.

*Proof.* **An estimate without a spectral floor.** Use one copy of each simple block of the stage. Write $\|\cdot\|_2$ for the Hilbert–Schmidt norm, and extend the trace pairing for restrictions to unnormalised positive inputs. For any rectangular matrix $B$ put $L(B)=i\log_+(BB^*)B$, with the value zero on the kernel. This map is continuous. It is the upper right block of the function $2ix\log|x|$, extended continuously by zero, of the Hermitian dilation with off-diagonal blocks $B,B^*$. On bounded intervals continuous functional calculus follows by polynomial approximation. We claim
$$
 \left|\operatorname{Re}\operatorname{Tr}(B-C)^*(L(B)-L(C))\right|
 \le \|B-C\|_2^2.
$$

Write $B=\sum_i s_i u_iv_i^*$, $C=\sum_j r_j x_jy_j^*$ in singular systems, retaining positive singular values only. Put $z_{ij}=(u_i^*x_j)(y_j^*v_i)$, $w_{ij}=|z_{ij}|$. Each row and column sum of $w$ is at most one by Cauchy–Schwarz and orthonormality. Expanding the left side bounds it by the sum of $2s_ir_j|\log(s_i/r_j)|\,|\operatorname{Im}z_{ij}|$. For $u=\log(s_i/r_j)$,
$$
 \operatorname{Re}z_{ij}+|u|\,|\operatorname{Im}z_{ij}|
 \le w_{ij}\sqrt{1+u^2}\le w_{ij}\cosh u.
$$
The summands are therefore at most $w_{ij}(s_i^2+r_j^2)-2s_ir_j\operatorname{Re}z_{ij}$. Summing proves the estimate even when either singular system is empty.

**From rectangular matrices to restrictions.**

Represent a participating family on the stage row space as $\bigoplus_\alpha(M_{k_\alpha}\otimes I_{m_\alpha})$. Move each row multiplicity index into the columns, giving rectangles $B_\alpha$. This preserves the sum of squared norms. The own density of $BB^*$ has blocks $B_\alpha B_\alpha^*$ by tracing against family observables. Thus $iK_S(BB^*)B$ becomes the list $L(B_\alpha)$. For rectangular amplitudes the same pairing makes sense on all ambient positive matrices. Returning each estimate to the original coordinates, $F(B)=i\sum_j a_jK_{S_j}(BB^*)B$ is continuous and satisfies the estimate with factor $A=\sum_j|a_j|$.

**Existence on the full line.** On Hermitian stage matrices solve
$$
 \dot R=F(R)+F(R)^*=i\Big[\sum_j a_jK_{S_j}(R^2),R\Big],
 \qquad R(0)=\sqrt{\rho_{\mathcal M}(0)} .
$$
A continuous field in finite dimension has local solutions. Indeed Euler polygons on a small closed ball for a common short interval have uniformly bounded speed. Uniform convergence along a subsequence and uniform continuity of the field give the integral equation. All positive power traces within each central block are constant by cyclicity. The spectrum is therefore fixed, positivity persists, and compactness permits continuation in both directions. Squaring gives a density solution.

**Uniqueness.** For two Hermitian solutions,
$$
 \left|\frac{d}{dt}\|R-S\|_2^2\right|\le4A\|R-S\|_2^2.
$$
Integration gives stability with factor $e^{2A|t|}$ in norm. Conversely every differentiable density solution preserves its finite spectrum by the same trace calculation. Its positive square root is one fixed polynomial in the density, by interpolation on that spectrum including any zero. The product rule for a commutator gives the lifted equation, proving uniqueness for densities.

**Differentiation at the boundary.** The receiving density $\rho_U$ has blocks $R_\alpha R_\alpha^*$. Fix an extent, put $p=\operatorname{supp}\rho_U$ there and $q=I-p$. Since the old null space annihilates the rectangles on the left, differentiability gives
$$
 q\rho_U(t+s)q=O(s^2),\qquad q\dot\rho_U(t)q=0.
$$
By the min–max principle each eigenvalue issuing from zero is $O(s^2)$. These eigenvalues contribute $O(s^2\lvert\log\lvert s\rvert\rvert)=o(|s|)$ to the entropy. On the isolated positive cluster the derivative of the trace of $\rho_U\log\rho_U$ is $\operatorname{tr}_U((K_U+p)\dot\rho_U)$. Differentiating the resolvent around that cluster and using cyclicity gives this expression also at repeated eigenvalues. Now
$$
 \operatorname{tr}_U(p\dot\rho_U)=\operatorname{tr}_U(\dot\rho_U)-\operatorname{tr}_U(q\dot\rho_U q)=0.
$$
Restriction gives the exchange derivative of Theorem 2.1. Taking $U=S_l$, multiplying by $a_l$ and summing cancels every pair by antisymmetry. The quadratic estimate uses the actual solution. An arbitrary affine variation can open eigenvalues to first order.

**Alternating acts.** On the invariant compact set of positive roots of unit Hilbert–Schmidt norm each subfield is bounded and uniformly continuous. Let $T_h$ be one cycle in the chosen order and $\Phi_s$ the exact joint flow on roots. Each intermediate displacement is $O(|h|)$. Integrating the fields gives the same linear term for $T_h$ and $\Phi_h$, with uniform difference $o(|h|)$. Write $R_k=T_h^kR_0$. The exact flow carries the error at each step to the same final extent,
$$
 R_n-\Phi_{nh}(R_0)=\sum_{k=0}^{n-1}
 \left[\Phi_{(n-1-k)h}(T_hR_k)-\Phi_{(n-1-k)h}(\Phi_hR_k)\right].
$$
The stability estimate bounds the norm by $n e^{2An|h|}o(|h|)$, which tends to zero for bounded $n|h|$. Intermediate displacements also vanish. Squaring gives convergence of the densities. $\square$

<!-- keep 12 lines -->

**Example 2.2a (A participating family gains an occupied level).** Start a qubit at $\rho(0)=|0\rangle\langle0|$. Give unit weight to each of the binary families $U$ and $S$ generated by $Z$ and $G=(X+Z)/\sqrt2$, respectively. Write $q(t)=\langle1|\rho(t)|1\rangle$ for the initially absent outcome of $U$. At zero, $K_U=0$ by the support convention and $K_S$ differs from $bG$ by a scalar, where $b=\operatorname{atanh}(1/\sqrt2)$. Hence
$$
 \dot\rho_{10}(0)=ib/\sqrt2,\qquad
 \rho_{10}(t)=ibt/\sqrt2+o(|t|).
$$
Theorem 2.2 preserves purity. The zero determinant therefore gives
$$
 q(t)(1-q(t))=|\rho_{10}(t)|^2,\qquad
 q(t)=\tfrac12 b^2t^2+o(t^2).
$$
For all sufficiently small nonzero $t$, both outcomes are occupied. The new logarithmic entry $\log q(t)$ tends to $-\infty$ as $t$ approaches zero. Its contribution to the cost has a finite derivative there. In fact
$$
 c_U(0)-c_U(t)=H_{\rm bin}(q(t))
 \sim b^2t^2\log(1/|t|)
 \qquad(t\to0).
$$
Conservation of $c_U+c_S$ gives the opposite change in $c_S$. Both cost derivatives vanish at zero, in agreement with the exchange formula. This calculation uses only the initial tangent and the conserved spectrum. The slope of $U$ must be recomputed once its second outcome acquires positive weight.

### 2.3 Stability without a spectral lower bound

The same root estimate compares two initial preparations. We keep the list and extents common and evaluate the slope separately on each solution.

**Proposition 2.3 (Stability without a common support).** Let $\rho,\sigma$ be any initial densities on the same finite stage, with $d(\rho,\sigma)=\tfrac12\|\rho-\sigma\|_1$. For a common word of native acts let $T=\sum_j |t_j|$. For a common joint flow of Theorem 2.2 put $T=|t|\sum_j|a_j|$. In either case
$$
 d(\rho_{\rm out},\sigma_{\rm out})
 \le\min\{1,e^T\|\sqrt\rho-\sqrt\sigma\|_2\}
 \le\min\{1,e^T\sqrt{2d(\rho,\sigma)}\}.
$$
*Proof.* For the current list put $A=\sum_j|a_j|$ and $F(B)=i\sum_j a_jK_{S_j}(BB^*)B$ as in Theorem 2.2. For a single act use a list of length one and unit coefficient.

Evolve amplitudes by $\dot B=F(B)$ from the positive roots. Norm conservation gives global existence and $BB^*$ solves the unique density equation. The rectangular estimate bounds the absolute derivative of squared amplitude distance by $2A$ times that distance. Integration gives the factor $e^{A|t|}$. For a word, keep the amplitudes between acts and multiply the successive bounds. Expanding $BB^*-CC^*$ into two differences and applying trace Cauchy–Schwarz gives $d(BB^*,CC^*)\le\|B-C\|_2$ for unit amplitudes. Finally put $D=\sqrt\rho-\sqrt\sigma$. Pair $\rho-\sigma=\sqrt\rho D+D\sqrt\sigma$ with the sign of $D$. In its eigenbasis every diagonal entry of $\sqrt\rho+\sqrt\sigma$ dominates the absolute value of the corresponding difference. Hence $\|\rho-\sigma\|_1\ge\operatorname{Tr}D^2$.

Together with $d\le1$ these inequalities give both bounds. $\square$

The exponent $1/2$ in the trace-distance estimate is sharp in general. On a qubit use diagonal weights $1-a\epsilon,a\epsilon$ and real off-diagonal entry $\sqrt\epsilon/2$, with $a=1,2$ and sufficiently small $\epsilon>0$. Both determinants are positive. The distance is $\epsilon$. The diagonal family at extent $\pi/\log 2$ gives a relative coherence phase of $\pi+O(\epsilon)$ between the two outputs. Their distance is therefore $(1+o(1))\sqrt\epsilon$. These estimates compare common choices. A discontinuous change of the acting list is a separate source of uncertainty.

### 2.4 Which readings can move?

**Balance for any group of terms.** Put $J_{jl}=a_ja_lX(S_j|S_l)$. For every subset $G$ of the index list,
$$
 \frac{d}{dt}\sum_{j\in G}a_jc_{S_j}
   =\sum_{j\in G,\ l\notin G}J_{jl}.
$$
Indeed, the internal sum cancels in pairs. The left side uses the weighted constituent costs. It need not equal the derivative of the cost of their generated algebra. This distinction permits different groupings of the same interaction without introducing an additional action for each grouping. An entire history can be compared at any slice since the solution is unique and autonomous. Changing the comparison slice translates the parameter. No physical first instant or calibrated clock follows from the notation $t=0$.

**The response of a specified reader.** Compare two admissible histories at the same declared extent, with state functionals $\rho,\sigma$ and a common receiving algebra $R$. The largest difference of event probabilities available there is
$$
 \Delta_R(\rho,\sigma)
 =\sup_{0\le E\le I,\ E\in R}|\rho(E)-\sigma(E)|
 =\tfrac12\|\rho_R-\sigma_R\|_{1,R}.
$$
The positive spectral projection of the own-density difference attains the bound since the difference is traceless. Consequently $\Delta_R=0$ means agreement on every available test. Passing to a smaller algebra can only decrease it. A reader with tolerance $\varepsilon$ can resolve the alternatives in this ideal test class precisely when $\Delta_R>\varepsilon$. To attribute a change to a particular contact, the alternative histories must specify what else is held fixed. No spatial surface or additional actor for the group enters this comparison.

A scalar receiving algebra has zero contrast for every pair of histories. A full algebra can distinguish any two different states. Thus absence of an external partner for the whole has a different meaning from access to all its internal tests. The complete tracial blank is stationary under every list in Theorem 2.1 since it is central. By uniqueness no nonconstant solution reaches or leaves that blank at finite extent. Locally blank restrictions can coexist with different active global states, as in the three-part example preceding Proposition 4.12.

The individual readings can oscillate even when the cost is fixed. The one-family case gives their frequencies explicitly.

<!-- keep 15 lines -->

**Proposition 2.4 (Native spectral comb).** Let a family's occupied density have positive spectral weights $\lambda_a$ with projections $\Pi_a$. Under its intrinsic act, every ambient observable $B$ has a finite expectation of the form
$$
f_B(t)=\sum_{a,b}\operatorname{Tr}(\Omega\Pi_aB\Pi_b)
\exp\left[it(\log\lambda_b-\log\lambda_a)\right].
\tag{2.1}
$$
Only occupied indices contribute. If $\Pi_0$ is the local kernel projection, its zero expectation implies $\Pi_0\Omega=\Omega\Pi_0=0$ by Lemma 1.4, so every kernel cross coefficient vanishes. The differences obey
$$
\nu_{ac}=\nu_{ab}+\nu_{bc},\qquad
\nu_{ab}=\log\lambda_b-\log\lambda_a.
$$
For $r$ distinct occupied weights the edge-difference map has rank $r-1$. Numerical rational dependencies can reduce the number of independent frequencies further.

*Proof.* Insert the spectral resolution of $K_S$ into $\operatorname{Tr}(\Omega e^{-itK_S}Be^{itK_S})$. The frequency identities telescope. The difference map of a connected complete graph has kernel the constant vectors, hence rank $r-1$. $\square$

**Remark 2.5 (Finite invariant subalgebras).** Conjugation by a fixed unitary is an automorphism. For any automorphism $\alpha$ of a finite-dimensional algebra, $\alpha(N)\subseteq N$ implies $\alpha(N)=N$, since the restriction is injective and both spaces have the same dimension. Thus no proper one-sided inclusion of an observable algebra can arise from a fixed act.

## 3. What a cost can tell us about motion

The trajectory in Chapter 2 starts with a specified state. A reader may instead have only several expectations, or only their cost. First we determine the least cost compatible with such readings. Then we ask how much a state can move without changing that scalar.

### 3.1 Completing a set of expectations

**Theorem 3.1 (Least-cost completion and Legendre potential).** Fix finitely many self-adjoint observables $F_1,\ldots,F_q$ in one finite algebra with its own trace and capacity $n_S$. For an attainable expectation vector $a$, let
$$
\mathscr C(a)=\{\rho\ge0:\operatorname{tr}_S\rho=1,\
\operatorname{tr}_S(\rho F_i)=a_i\},
\qquad p_a=\bigvee_{\rho\in\mathscr C(a)}\operatorname{supp}\rho.
$$
*Supported variation.* Put $W_a=\operatorname{span}_{\mathbb R}\{p_a,p_aF_ip_a\}$ in the supported Hermitian space. The real span of the differences of feasible states is $W_a^\perp$ in that space. Consequently an expectation of $B=B^*$ is fixed on this fibre exactly when $p_aBp_a\in W_a$. For agreement on every fibre the test is $B\in\operatorname{span}_{\mathbb R}\{I,F_i\}$.

This fibre has a unique least-cost density $\widehat\rho(a)$, faithful on $p_a$. Its logarithm in the supported algebra satisfies
$$
\log\widehat\rho(a)=\lambda_0p_a+\sum_i\lambda_i p_aF_ip_a,
$$
and every $\sigma\in\mathscr C(a)$ obeys
$$
c_S(\sigma)=c_S(\widehat\rho(a))+D_S(\sigma\|\widehat\rho(a)).
$$
Both costs use the original capacity $n_S$, including when $p_a\ne I$.

If the fibre contains a faithful density and the $F_i$ are linearly independent modulo the identity, the minimiser has the form
$$
\rho_\lambda=\exp\!\left(\sum_i\lambda_iF_i-\Psi(\lambda)I\right),\qquad
\Psi(\lambda)=\log\operatorname{tr}_S e^{\sum_i\lambda_iF_i},
$$
with unique parameter $\lambda$. On this faithful expectation domain, writing $C(a)=c_S(\rho_\lambda)$,
$$
a_i=\partial_i\Psi,\quad
C(a)=\log n_S+\lambda\cdot a-\Psi(\lambda),\quad
dC=\sum_i\lambda_i\,da_i,
$$
$$
\nabla^2 C=(\nabla^2\Psi)^{-1}>0,\qquad
g_{\mathrm{BKM}}=da^{\mathsf T}(\nabla^2\Psi)^{-1}da
$$
for tangents within this family. The first, supported statement permits dependent constraints; it does not assert uniqueness of their multipliers. Compressing independent full-algebra constraints can make them dependent on a support face.

*Proof.* The fibre is compact and convex. Continuity and strict convexity of negative entropy give a unique minimiser. In finite dimension a finite convex combination $\tau$ of feasible states has support $p_a$. Suppose $q=p_a-\operatorname{supp}\widehat\rho$ is nonzero. On $p_a$ the eigenvalues of $(1-t)\widehat\rho+t\tau$ issuing from zero have the form $t\lambda_j(q\tau q)+O(t^2)$. Indeed the occupied block stays invertible near zero, so eliminating it changes the small block only by $O(t^2)$ from the two off-diagonal factors.

Here $q\tau q$ is strictly positive on $q$ because $\tau$ is faithful on $p_a$. Its eigenvalues sum to $b=\operatorname{tr}_S(q\tau q)>0$. The opening levels therefore contribute $bt\log t+O(t)$ to the cost variation. Even a vanishing first-order coefficient would contribute only $O(t^2|\log t|)=o(t)$. The occupied levels contribute $O(t)$, so the negative $bt\log t$ dominates for small $t>0$. This contradicts minimality and proves faithfulness on the full feasible support.

The difference of any two feasible states lies in $W_a^\perp$. Conversely for $X\in W_a^\perp$, both $\tau\pm\epsilon X$ are feasible for sufficiently small $\epsilon>0$ by strict positivity on $p_a$. This gives the difference space and the test for a fixed expectation by orthogonality. For necessity on all fibres use the one containing the normalised identity, with full support. Sufficiency follows by taking linear combinations.

Applying the same variations at the minimiser, first-order optimality makes $\log\widehat\rho+p_a$ orthogonal to that tangent space, hence puts its supported logarithm in the real span of $p_a,p_aF_ip_a$. All fibre states agree on these constraints. Lemma 1.5 for $(\sigma,\widehat\rho,\beta_S)$ therefore has zero final pairing and gives the exact cost identity.

If $p_a=I$, the multiplier equation and normalisation give the exponential form. Differentiating the matrix exponential under the trace gives $a=\nabla\Psi$ and
$$
\partial_i\partial_j\Psi
=\int_0^1\operatorname{tr}_S\!\left(\rho_\lambda^s(F_i-a_iI)\rho_\lambda^{1-s}(F_j-a_jI)\right)ds.
$$
This covariance form is positive definite when no nonzero real combination of the $F_i$ is scalar. Thus $\Psi$ is strictly convex, its gradient is injective, and its inverse is smooth on its image. Differentiating $C$ gives the Legendre identities. Along this family, $d\log\rho=\sum_i d\lambda_i(F_i-a_iI)$, so $\operatorname{tr}_S(d\rho\,d\log\rho)=d\lambda\cdot da$, proving the metric formula. $\square$

**Proposition 3.2 (Covariance of the cost slope).** In the faithful coordinates of Theorem 3.1, set $F(q)=C(a(q))$ for a smooth change of expectation coordinates. Then
$$
\frac{\partial F}{\partial q^\alpha}
=\sum_i\lambda_i\frac{\partial a_i}{\partial q^\alpha}.
$$
For a curve $q(t)$, its first-order cost change is the pairing of this covector with $\dot q(t)$.

*Proof.* This is the chain rule applied to the differentiable value function in Theorem 3.1. $\square$

The supported variation criterion agrees with Volume II [2, Proposition 6.27]. The minimum selects a particular representative of the fibre. The observations alone need not identify the actual state with it.

### 3.2 Conditioning at the boundary

**Proposition 3.3 (Conditioning on one fibre).** Fix $0\le A\le H$ and write $p=p_a$. If $pHp=0$ there is no conditioning event on this fibre. Otherwise put $\alpha=\operatorname{tr}_S(\widehat\rho A)/\operatorname{tr}_S(\widehat\rho H)$. The ratio is constant wherever defined on the fibre exactly when
$$
 p(A-\alpha H)p\in W_a .
$$
Indeed the denominator is positive at $\widehat\rho$ and stays so under small supported variations. The difference $A-\alpha H$ must annihilate those variations and has zero expectation at $\widehat\rho$. Conversely the span condition fixes this zero value throughout the fibre. A zero denominator has zero numerator and receives no assigned ratio [2, Proposition 6.27(c)].

**Proposition 3.4 (Conditioning on all fibres).** More generally let $O$ be linear, $n,h$ real linear functionals, and $h>0$ on a nonempty domain $U$. Suppose for every $x\in U$ and $d\in\ker O$ some nonzero $t$ has $x+td\in U$. Then $O$ determines $n/h$ exactly when the ratio is constant or both functionals annihilate $\ker O$.

*Proof.* Clear denominators at $x$ and $x+td$ to get $n(d)h(x)=n(x)h(d)$. A direction with $h(d)\ne0$ fixes the ratio everywhere. If there is none, positivity forces $n$ to vanish on the kernel too. Either alternative suffices.

For states include the trace in $O$ and take $n,h$ to be expectations of $0\le A\le H$, $H\ne0$. The variation argument applies on the faithful states. If the ratio there equals $c$, mix any state $\rho$ with the blank in equal parts. Subtracting the blank identity from the midpoint identity gives $\operatorname{tr}_S(\rho(A-cH))=0$. This holds for every state, so $A=cH$. Otherwise annihilating the kernel puts both $A,H$ in $\operatorname{span}_{\mathbb R}\{I,F_i\}$ by trace duality. Both alternatives cover every singular state of positive conditioning weight [2, Proposition 6.27(d)]. $\square$

### 3.3 Cost change, rotation and stationarity

**Theorem 3.5 (Work and displacement).** For a reference $\rho_0$ with spectral projections $\Pi_a$ including its kernel, let $E_0$ render onto $\operatorname{alg}(I,\rho_0)$ and $E_1$ pinch to those projections. Use the parent trace throughout. Put $p_{j,a}=\operatorname{tr}_S(\rho_j\Pi_a)$ and
$$
 c_{\rm reg}=D(E_0\rho_1\Vert\beta_S),\quad
 c_{\rm in}=D(E_1\rho_1\Vert E_0\rho_1),\quad
 c_{\rm tu}=D(\rho_1\Vert E_1\rho_1).
$$
The target cost is their sum. Its divergence from $\rho_0$ is $D_{\rm KL}(p_1\Vert p_0)+c_{\rm in}+c_{\rm tu}$, finite exactly when $\operatorname{supp}\rho_1\le\operatorname{supp}\rho_0$. Only under that condition do we infer
$$
 \Delta c_S=W_0+D_{\rm KL}(p_1\Vert p_0)+c_{\rm in}+c_{\rm tu}.
$$
The last two terms vanish together exactly for $\rho_1\in\operatorname{alg}(I,\rho_0)$. At a faithful reference the Hessian splits into $\sum_a\dot p_a^2/p_{0,a}$ and $g_{\mathrm{BKM},\rho_0}(f-E_0f,f-E_0f)$ [2, Theorem 5.2]. The support condition matters. Taking $(1,0)$ to $(1/2,1/2)$ gives $W_0=0$ and $\Delta c=-\log2$ while the divergence is infinite.

**Proposition 3.6 (Density balance and cost-null motion).** If $U$ is within $S$ and $\rho_0=\rho_S$ is faithful, its intrinsic action rotates $\rho_0$ unitarily and preserves $c_S$. With $f=i[K_U,\rho_0]$,
$$
g_{\mathrm{BKM},\rho_0}(f,f)
=\operatorname{tr}_S\!\left(i[K_U,\rho_0]\,i[K_U,\log\rho_0]\right).
$$
This vanishes exactly when the local density is stationary. More generally every Hermitian tangent splits into its density-block-diagonal part $E_1f$ and a unitary-orbit tangent $f-E_1f$. At a faithful density, a nonzero block-diagonal tangent with zero cost slope exists exactly when $n_S\ge3$, or when $n_S=2$ and $\rho_0=\beta_S$.

*Proof.* For the rotation identity [2, Theorem 7.8], covariance gives $\rho_t=v_t^U\rho_0(v_t^U)^*$, so its eigenvalues and cost are fixed. Differentiating $\log\rho_t=v_t^U(\log\rho_0)(v_t^U)^*$ gives $D_{\rho_0}\log(f)=i[K_U,\log\rho_0]$. The BKM formula in Proposition 1.6 proves the equality and, by positive definiteness, the vanishing criterion. Between distinct eigenvalues $\lambda_a,\lambda_b$, put
$H_{ab}=-if_{ab}/(\lambda_b-\lambda_a)$ and set the diagonal blocks of $H$ to zero. Then $H=H^*$ and $i[H,\rho_0]=f-E_1f$, proving the stated splitting.

For the existence criterion, let $d_{\rho_0}$ be the real dimension of the Hermitian commutant of $\rho_0$ in $\mathcal A_S$. If the eigenvalue multiplicities within central block $c$ are $m_{c,\lambda}$, then $d_{\rho_0}=\sum_{c,\lambda}m_{c,\lambda}^2\ge n_S$. The trace and cost-slope constraints on this space are independent unless $\log\rho_0$ is scalar: the trace-zero part of a nonscalar $\log\rho_0$ has strictly positive pairing with $\log\rho_0$. Thus the space $\mathcal N_{\rho_0}$ of Hermitian $f\in\mathcal A_S$ satisfying $[f,\rho_0]=0$, $\operatorname{tr}_S f=0$ and $\operatorname{tr}_S(f\log\rho_0)=0$ has dimension
$$
\dim_{\mathbb R}\mathcal N_{\rho_0}=\begin{cases}
d_{\rho_0}-1,&\rho_0=\beta_S,\\
d_{\rho_0}-2,&\rho_0\ne\beta_S.
\end{cases}
$$
At capacity two a nonblank faithful density has two distinct weights, so $d_{\rho_0}=2$; at capacity one there is no nonzero state tangent. Together with $d_{\rho_0}\ge n_S$, this proves the stated criterion. For example, at
$$
\rho_0=\operatorname{diag}(1/2,1/3,1/6),\quad
f=\operatorname{diag}(\log2,-\log3,\log(3/2)),
$$
both $\operatorname{Tr}f$ and $\operatorname{Tr}(f\log\rho_0)$ are zero, but $f\ne0$. A commutator with this diagonal density has zero diagonal, so this tangent is not unitary-orbit motion. $\square$

**Proposition 3.7 (A scalar budget does not determine motion).** Through every faithful diagonal state of $M_n(\mathbb C)$ with $n\ge3$ and distinct eigenvalues there are smooth local curves of constant cost with nonzero first-order spectral change.

*Proof.* Let $p$ be the eigenvalue list. For this simple spectrum the commuting tangents of Proposition 3.6 are diagonal. The variations satisfying
$$
 \sum_i x_i=0,\qquad \sum_i x_i\log p_i=0
$$
form a space of dimension $n-2$. The differentials of trace and entropy at $p$ are independent on the ambient diagonal space because $\log p$ is nonconstant. By the implicit function theorem their common level set in the positive orthant is a smooth manifold with precisely this tangent space at $p$. Every nonzero $x$ in that space is the velocity of a curve on the level set. The diagonal entries remain distinct for a short interval, so at least one eigenvalue has nonzero derivative. $\square$

A rotation preserves every eigenvalue. Proposition 3.7 shows how to change eigenvalues while preserving cost. At the blank every traceless tangent has zero cost slope, yet no nonconstant curve of constant cost passes through this unique minimum.

### 3.4 Changing the resolution of a cut

For groupings of a fixed elementary cut, write $\pi\preceq\sigma$ when every block of $\pi$ lies in a block of $\sigma$, and let $\pi|_B$ be the induced cut of block $B$. Write $\rho_B$ for a block reduction and $\chi_\pi(\rho)=\bigotimes_{B\in\pi}\rho_B$ for the product comparison density. All correlation operators use embedded exact zero-extended own slopes.

**Proposition 3.8 (Correlation across resolutions).** If $\pi\preceq\sigma$, then
$$
C_\pi(\rho)=C_\sigma(\rho)
+\sum_{B\in\sigma}C_{\pi|_B}(\rho_B),
\qquad
R_\pi=R_\sigma+\sum_{B\in\sigma}R_{\pi|_B}.
$$
For arbitrary block densities $\tau_B$,
$$
D\!\left(\rho\middle\|\bigotimes_{B\in\pi}\tau_B\right)
=C_\pi(\rho)+\sum_{B\in\pi}D(\rho_B\|\tau_B).
$$
Consequently $\chi_\pi(\rho)$ uniquely minimises divergence from $\rho$ over product comparison states on $\pi$.

*Proof.* Insert and cancel the intermediate entropies $\sum_{B\in\sigma}H(\rho_B)$ in Theorem 1.23; cancellation of the embedded $K_B$ gives the operator identity. For the divergence formula, logarithms of a product add on its support, and trace restriction evaluates each summand against $\rho_B$. If a marginal support exceeds its comparison support, both sides are infinite. Otherwise Lemma 1.4 puts the joint support under the product of its marginal supports, so expansion is valid, including singular states. Each marginal divergence is nonnegative and vanishes exactly at $\tau_B=\rho_B$. $\square$

The operator cancellation uses the exact zero-extended slopes throughout. At singular product states, zero scalar correlation still need not make every off-support correlation-operator term zero. Likewise the closest product in relative entropy is a comparison object. Its uniqueness does not identify it with the actual density or establish a physical operation that removes the difference.

Work on the fixed tensor product $A\otimes B\otimes E$, of dimensions $d_A,d_B,e$, with initial and final densities $\xi,\xi'$ related by a unitary. The environment includes every additional factor on which this transaction acts. Purifying factors, if present, must remain in the complete account. Put $c_X=\log d_X-H(X)$, and evaluate every difference with the same algebras and reference capacities.

**Proposition 3.9 (Complete correlation budget).** Every such transaction satisfies
$$
\Delta c_A+\Delta c_B+\Delta c_E
+\Delta I(A:B)+\Delta I(AB:E)=0.
$$
For a unitary acting only on $AB$,
$$
\Delta c_A+\Delta c_B=-\Delta I(A:B).
$$
If both $A$ and $B$ marginals are unchanged by an $AB$-only unitary, their mutual information is unchanged. In particular, a correlated state cannot become a product while retaining both marginals under such a unitary.

*Proof.* Use Theorem 1.23 on the complete cut and resolve its correlation by Proposition 3.8 along $(AB,E)$ and $(A,B)$. Subtract the endpoint identities. An $AB$-only unitary fixes the spectra of $\xi_{AB}$ and the whole density, and fixes $\xi_E$. Thus $c_E$ and $I(AB:E)$ are fixed, giving the reduced balance. Fixed marginals fix the two local costs. $\square$

**Proposition 3.10 (Padding and boundary ledgers).** Let an isometry carry a density from dimension $d_{\rm in}$ to a tensor output of dimensions $d_A,d_B$. Then
$$
c(\rho_{\rm in})+\log\frac{d_A d_B}{d_{\rm in}}
=c(\rho_A)+c(\rho_B)+I(A:B).
$$
For a unitary on a tensor cut $P=X\otimes S\otimes Y$ and an interface $\mathcal I\subseteq\mathcal A_S$,
$$
-\Delta c_X=\Delta c_{\mathcal I}+\Delta\delta_S(\mathcal I)+\Delta r_{S\mid\mathcal I}
+\Delta c_Y+\Delta C_{(X,S,Y)}.
$$
For a bipartite cut with interfaces on both sides, the sum of the two interface changes, two retention changes, two room changes, and the mutual-information change is zero.

*Proof.* An isometry preserves nonzero eigenvalues and entropy, while changing the reference capacity by the displayed ratio. Apply Theorem 1.23 to its output. For the unitary identities substitute Theorem 1.10 into the invariant cut account. $\square$

### 3.5 Overlapping groups

**Theorem 3.11 (Overlapping correlation account).** For three commuting one-block factors $A,B,C$, set $Q=ABC$ and $\Delta=K_Q-K_{AB}-K_{BC}+K_B$. Then
$$
\omega(\Delta)=I(A:C|B)\ge0,\qquad
c_Q=c_{AB}+c_{BC}-c_B+I(A:C|B),
$$
$$
X(AB|BC)=i\omega([\Delta,K_{AB}]).
$$
Zero conditional mutual information forces this rate to vanish and each cluster's intrinsic action to preserve the other's own weights. At faithful $\rho_Q$, zero conditional mutual information is equivalent to $\Delta=0$.

These are the overlapping-cluster identities of Volume II [2, Theorem 7.7]. The equality case uses the finite Markov decomposition [7, Theorem 6], also for singular marginals. The converse from zero rate fails. A Bell state on $AC$ tensored with a pure state on $B$ has zero rate by the pure commutant identity and containment, yet $I(A:C\mid B)=2\log2$.

These accounts constrain any proposed interaction. To determine which interaction actually acts we need evidence about the cut, its symmetries and the rates on it.

## 4. Identifying an interaction

### 4.1 Can the state supply a cut?

**Theorem 4.1 (Covariant generators from the state alone).** On $M_d$, a Hermitian rule satisfying $L(U\rho U^*)=UL(\rho)U^*$ for all unitaries lies in $\operatorname{alg}(I,\rho)$ and yields $i[L(\rho),\rho]=0$. For pure $P$ the only algebras invariant under the entire stabiliser are the scalars, $\operatorname{span}\{I,P\}$, the commutant of $P$ and the full algebra. None acts actively at $P$ [2, Theorem 8.1].

**Corollary 4.2 (Spectrally weighted Haar means).** For pure $P$ and a fixed family, rotate its algebra by $U$ and evaluate its slope $K(U)$ at $P$. For any bounded measurable real weight $a(U)$ depending only on the own spectrum, the normalised Haar mean $\int a(U)K(U)\,dU$ exists in norm and is $\alpha P+\beta(I-P)$. Consequently its exchange rate with every fixed slope vanishes [2, Theorem 8.1(c)].

**Theorem 4.3 (No fully covariant tensor cut).** Given a pure state on $M_d$ and $\mathcal A_S\cong M_{k_1k_2}\otimes I_m$, $k_1,k_2\ge2$, no rule for all such pairs selects commuting constituent factors of sizes $k_1,k_2$ equivariantly under all ambient unitaries. Allowing interchange of the factors does not remove the obstruction [2, Theorem 8.2].

The next question is therefore which additional observations or primitive tests can break the relevant symmetries.

### 4.2 What relational data can select

The covariance obstructions for a state alone do not exhaust what a richer configuration can determine. Actual conditional records can identify a receiving family, an optimal boundary, or an active intrinsic act. Actual primitive tests can identify a tensor cut. The distinction is between deriving an object from specified relational data and explaining why those data, or that task, govern the next act. The following results make both sides precise.

Let a group $G$ act on configurations and candidate outputs. For finite matrix configurations, take simultaneous unitary conjugation of every supplied state, family and observable. Ordered records keep their order; an unlabelled collection permits its members to be permuted. Write $H_x=\{g:gx=x\}$ for the symmetries of a configuration. A symmetry fixes a candidate algebra when it preserves the algebra as a set. It may permute its elements.

**Theorem 4.4 (Relational selection criterion).** Let $F$ be a set-valued candidate assignment satisfying $F(gx)=gF(x)$ for every $g\in G$. Equivariant selections on the orbit $Gx$, with $f(z)\in F(z)$, are in bijection with
$$
F(x)^{H_x}=\{y\in F(x):hy=y\text{ for every }h\in H_x\}.
$$
Thus a selection exists exactly when this fixed-candidate set is nonempty, and is unique on the orbit exactly when that set is a singleton. If $D$ is any equivariant construction, enriching $x$ to $(x,D(x))$ leaves its stabiliser unchanged. Finally, for a nonempty surviving candidate set, a prediction is determined exactly when it is constant on that set. If the set is one $H_x$-orbit, every jointly invariant scalar prediction is determined even without a unique selected candidate.

*Proof.* An equivariant selection satisfies $f(x)=f(hx)=hf(x)$, so its value at $x$ is fixed. Conversely, for a fixed candidate $y$, define $f(gx)=gy$. If $gx=kx$, then $k^{-1}g\in H_x$, giving $gy=ky$. Moreover $gy\in gF(x)=F(gx)$, so the selection is admissible. The rule $f(gx)=gy$ is equivariant by the group action law. Every equivariant selection has this form.

Every symmetry of $x$ fixes $D(x)$ by covariance, while every symmetry of the enriched pair fixes its first component. This proves stabiliser equality, also for successive enrichments. A prediction has one value over a nonempty set precisely when it is constant there. For a jointly invariant scalar $q$, $q(x,hy)=q(hx,hy)=q(x,y)$ whenever $h\in H_x$, proving the orbit assertion. $\square$

This criterion concerns existence on an orbit; it does not promise continuity across different orbits or choose among several fixed candidates. Additional actual records can reduce a stabiliser. Canonical operations on already supplied data cannot reduce it by themselves. In particular, forming a covariant set of conditional descriptions does not select one member of that set. A smaller stabiliser can permit more choices without making one obligatory.

The same qualification applies to simultaneous or recursive consistency. Suppose a unitary-covariant constraint depending only on a full matrix state has a unique solution for an effective self-adjoint generator. Every unitary preserving that state carries the solution to another solution of the same constraint, so uniqueness fixes the generator under the entire stabiliser. Theorem 4.1 then makes it commute with the state; its commutator tangent is zero. Packaging boundaries and responses into a uniquely determined intermediate solution does not change this argument. The conclusion concerns deterministic state-only commutator evolution. It does not exclude constraints using additional represented relational data, set-valued continuations, or other response constructions. If several consistent encounters survive, prediction still requires agreement on the receiving laws of interest.

Records can nevertheless narrow the candidate set constructively. Transport-invariant recorded equalities define equivariant subsets, and each added equality removes incompatible candidates. An empty set diagnoses inconsistent constraints. For a finite set of $N$ candidates, pairwise separating tests admit a separating list of at most $N-1$ tests: each added test can split a remaining equivalence class, and there are at most $N$ final classes. This proves availability of a finite discrimination procedure, without selecting its scheduling rule. Alternatively, it can suffice to prove that the intended prediction is constant over all candidates still compatible with the records.

**Theorem 4.5 (The algebra retained by a conditional history).** For actual conditional densities $\rho_1,\ldots,\rho_m$ on a receiver factor $M_d$,
$$
\mathcal D=\operatorname{alg}^{*}(I,\rho_1,\ldots,\rho_m)
$$
is the smallest unital $^*$-subalgebra whose trace-orthogonal expectation fixes every condition. It is covariant and independent of list order. Adding conditions increases this algebra; starting from scalars, at most $d^2-1$ strict increases are possible.

For pure conditions $P_j=|\psi_j\rangle\langle\psi_j|$, form the overlap graph with an edge when $\operatorname{Tr}(P_iP_j)>0$. Let $H_c$ span the vectors in component $c$, and let $H_0$ be the orthogonal complement of all recorded vectors. Then
$$
\mathcal D=\bigoplus_c B(H_c)\;\oplus\;\mathbb C I_{H_0},
$$
omitting the last summand when $H_0=0$. The pointwise unitary stabiliser of the conditions is
$$
\prod_c U(1)I_{H_c}\;\times\;U(H_0),
$$
and its fixed matrix algebra is exactly $\mathcal D$.

*Proof.* The trace-orthogonal expectation onto an algebra $\mathcal B$ fixes $\rho_j$ exactly when $\rho_j\in\mathcal B$. It fixes them all exactly when $\mathcal D\subseteq\mathcal B$, proving minimality. Generation commutes with conjugation and ignores list order. Each strict inclusion raises the complex vector-space dimension by at least one, between 1 and $d^2$.

Distinct overlap components span orthogonal spaces. Along a path $i_0,\ldots,i_\ell$, the product $P_{i_0}\cdots P_{i_\ell}$ is a nonzero scalar multiple of $|\psi_{i_0}\rangle\langle\psi_{i_\ell}|$. Such dyads span $B(H_c)$, since the component vectors span $H_c$. Every generated matrix acts as a scalar on $H_0$, proving the algebra formula. A unitary fixing all projectors commutes with their generated algebra; its commutant has precisely the displayed unitary group. The full-matrix bicommutant theorem gives the fixed algebra. $\square$

The stabiliser formula fixes each condition individually. For an unlabelled history there may also be permutations of the conditions, further restricting invariant outputs. Orthogonal pure records give separate one-dimensional blocks; nonorthogonal records can connect those blocks and retain coherent directions.

These conditions can all be internal. The pure state
$$
|\Psi\rangle=\sum_j\sqrt{w_j}\,|j\rangle_R|\psi_j\rangle_S,
\qquad w_j>0,\quad\sum_jw_j=1,
$$
gives the stated conditions on $S$ upon conditioning on the designated record projections in $R$. Their record and receiver algebras remain arguments of the configuration. Nor does algebraic closure make every generated product an accessible test. Fixing the conditional densities preserves their full statistics; a particular protocol may read only a smaller real span of effects.

**Proposition 4.6 (A boundary selected by discrimination).** For distinct conditions $\rho_0,\rho_1$, put $\Delta=\rho_1-\rho_0$, with positive, negative and zero spectral projections $P_+,P_-,P_0$. Then
$$
\max_{0\le E\le I}\operatorname{Tr}(\Delta E)
=\operatorname{Tr}\Delta_+=\tfrac12\|\Delta\|_1.
$$
Every maximising effect is $P_++E_0$, where $0\le E_0\le P_0$. If $\Delta$ is invertible, the maximising effect is unique and its binary boundary is unchanged upon exchanging the conditions. With a kernel, the canonical algebra $\operatorname{span}\{P_+,P_-,P_0\}$ still has this exchange invariance.

*Proof.* In a spectral basis of $\Delta$, an effect has diagonal entries in $[0,1]$. Maximisation sets them to one on positive eigenvalues and zero on negative eigenvalues. A positive matrix with a zero diagonal entry has a zero corresponding row and column. Applying this to both $E$ and $I-E$ removes all off-diagonal entries joining these saturated eigenspaces to other blocks. Only the zero-eigenspace block is free. Since $\operatorname{Tr}\Delta=0$, the positive and negative spectral masses agree and give half the trace norm. Functional calculus proves covariance; exchanging the conditions exchanges $P_+$ and $P_-$. $\square$

This selects a reader for a specified discrimination task. The task determines what is optimised. It does not make that reader the next acted family, or turn a state estimate into the actual state.

### 4.3 A tensor cut reconstructed from primitive tests

A cut can also be reconstructed from supplied relational data without presupposing the factors. The relevant data here are the actual primitive tests and the precise requirement that each be local to one constituent.

**Theorem 4.7 (Finest primitive-compatible cut).** Let $\mathcal A\cong M_n$ be a one-block family, possibly represented as $M_n\otimes I_m$, and let non-scalar Hermitian primitive tests $A_1,\ldots,A_N$ generate $\mathcal A$. Join two tests by an edge exactly when they fail to commute. For each graph component $c$, let $\mathcal A_c$ be its generated unital $^*$-algebra. Then these algebras are commuting matrix factors, and
$$
\bigotimes_c\mathcal A_c\cong\mathcal A,
\qquad n=\prod_c k_c,\quad \mathcal A_c\cong M_{k_c},\quad k_c\ge2.
$$
Every cut into nontrivial factors in which each primitive test belongs to one constituent is exactly a grouping of the component factors into nonempty groups. The component cut is therefore the unique finest compatible unordered cut. It is covariant under simultaneous conjugation, permutation of the primitive list, and independent nonzero rescaling or scalar shifts of its tests.

*Proof.* Tests in different components commute, hence so do their generated algebras. A central element of $\mathcal A_c$ commutes with its component and all the others. It therefore commutes with the generated $\mathcal A$, while belonging to that factor, and is scalar. Each $\mathcal A_c$ is consequently a matrix factor, nontrivial because it contains a non-scalar primitive.

Multiplication defines a unital $^*$-homomorphism from their tensor product onto $\mathcal A$. Its domain is a full matrix algebra and hence simple, so the map is injective as well as surjective. This proves the factorisation and capacities, leaving the exterior multiplicity $m$ unchanged.

In any compatible cut $(\mathcal B_a)$, a non-scalar test cannot belong to two constituents because their intersection is scalar. Noncommuting tests must belong to the same constituent, so each graph component is assigned entirely to one $\mathcal B_a$. No constituent can receive an empty group: it would then commute with every primitive test, hence with the whole generated $\mathcal A$, and would lie in $Z(\mathcal A)=\mathbb CI$, contrary to its nontriviality. Let $\mathcal C_a$ be the join of its assigned component factors; then $\mathcal C_a\subseteq\mathcal B_a$. The component factorisation shows that the commutant inside $\mathcal A$ of all other $\mathcal C_b$ is $\mathcal C_a$. Since $\mathcal B_a$ commutes with them, the reverse inclusion follows. Thus every compatible cut is precisely a grouping. Every grouping conversely supplies such a cut. Commutator vanishing and generated algebras have all the claimed covariance properties. $\square$

The factor hypothesis excludes central compatibility constraints. In $\mathbb C^3$, the commuting projections $P=\operatorname{diag}(1,1,0)$ and $Q=\operatorname{diag}(0,1,1)$ generate the whole algebra. Their isolated graph components each generate $\mathbb C^2$, but their tensor product has dimension four. Multiplication has a kernel because $(I-P)(I-Q)=0$: one joint alternative is absent.

The designation of primitives also matters. The four tests
$$
X\otimes I,\quad Z\otimes I,\quad I\otimes X,\quad I\otimes Z
$$
reconstruct two cells. Adding $Z\otimes Z$ as an actual primitive joins the components because it fails to commute with both $X\otimes I$ and $I\otimes X$. The finest compatible cut is then one factor. That operator already existed as a product before its designation as primitive; taking algebraic product closure first would change the reconstruction question.

Consequently this theorem does not derive boundaries between interacting bodies from a connected set of entangling primitive tests. If local tests and straddling interactions are separately identified, the former may reconstruct a cut and the latter act across it. That separation must be supplied by actual data or independently proved; a straddling test cannot be discarded to obtain a preferred cut. For a specified target architecture, the remaining choices are finite groupings with the required capacity products. No preference for capacities two and three follows merely from the construction.

### 4.4 A matched pair

An exchange requires a matching between two constituents. The next convention fixes the sign before any expectation is measured.

**Definition 4.8 (Normalised exchange).** Let $S_1,S_2$ be commuting full matrix constituents of the same capacity $k\ge2$. An exchange is a self-adjoint involution $g\in\mathcal A_{S_1\cup S_2}$ carrying one constituent algebra to the other by conjugation. It determines counterparts $A'=gAg$. Its normalised sign is the one satisfying $gPP'=PP'$ for every minimal projection $P$ in the first factor. In matched coordinates this is the usual tensor swap. The pair is held apart when $\omega(g)=-1$. Exchanges among $N$ factors are coherent when $g_{ij}g_{jl}g_{ij}=g_{il}$ for distinct indices, with the corresponding common identifications.

The pair-algebra requirement is essential: an exchange acts trivially on every exterior multiplicity. In arbitrary product coordinates its two possible signs are
$$
g_\pm=\pm(v^*\otimes v)F,
$$
where $F$ is the plain swap and $v$ identifies counterpart vectors. In matched coordinates $v=I$. To see uniqueness, two implementers of the same factor identifications differ by an operator commuting with the generated full matrix algebra, hence by a scalar; self-adjoint involution leaves the two signs. The positive choice fixes every $a\otimes va$, so normalisation chooses it independently of the tested state. A spectator twist such as $F\otimes Z_E$ is not a pair-local exchange and cannot be used to change this normalisation. The relation $g\rho g=\rho$ alone also does not select a sign sector: positive-sector, negative-sector and block-diagonal mixed states can all satisfy it.

Does specifying this exchange select a unique tensor cut? Consider a second obstruction to uniqueness, even when the swap itself is given. On two binary factors, take the singlet $\epsilon_2=(|01\rangle-|10\rangle)/\sqrt2$, swap $F$, and $W=e^{i\pi(Z\otimes Z)/8}$. Since $W$ commutes with $F$ and multiplies the singlet by a phase, conjugating both factor algebras by $W$ preserves the same state and normalised exchange. Yet
$$
W(X\otimes I)W^*=\frac{X\otimes I-Y\otimes Z}{\sqrt2}
$$
belongs to neither original factor algebra. The new unordered cut is therefore different. This nonuniqueness leaves the cut-dependent calculations intact and specifies the level at which their conclusions hold.

### 4.5 Exchange of two states

**Proposition 4.9 (Partial-swap account).** Take two matched $k$-level factors initially in the pure product $|a\rangle\otimes|b\rangle$, with $s=|\langle a,b\rangle|^2\in(0,1)$, and select their normalised exchange family $\operatorname{alg}(I,g)$. Its own weights are $(1+s)/2,(1-s)/2$. Put $\theta=\log[(1+s)/(1-s)]$. Up to a common phase its intrinsic orbit is
$$
\psi_t=\cos(t\theta/2)|a,b\rangle+i\sin(t\theta/2)|b,a\rangle.
$$
Both marginal densities have the same two possibly nonzero eigenvalues
$$
\lambda_\pm(t)=\frac{1\pm\sqrt{1-(1-s)^2\sin^2(t\theta)}}2.
$$
Therefore
$$
c_1(t)=c_2(t)=\log k-H_{\mathrm{bin}}(\lambda_+(t)),\qquad
I(S_1:S_2)_t=2H_{\mathrm{bin}}(\lambda_+(t)),
$$
and $c_1+c_2+I=2\log k$ throughout.

*Proof.* The swap expectation in the product is $s$, giving the two weights. Lemma 1.26 with $G=g$ and $m=s$ gives the logarithmic gap and the orbit. Its reduced density is supported on $\operatorname{span}\{a,b\}$, has trace one, and has determinant $(1-s)^2\sin^2(t\theta)/4$ on that two-dimensional span. The quadratic equation gives its eigenvalues. Global purity gives equal marginal entropies and mutual information twice either entropy; the account follows from Theorem 1.23. $\square$

The initially independent pair is mutually far. The exchange family straddles the cut, so the two local costs can supply an increase in correlation cost. At $s=0$ or $s=1$ the native exchange is stationary. An externally prescribed swap angle would describe a different act. Applying this example to an observed interaction requires a choice of cut and a reason to identify that exchange family.

### 4.6 What would identify an exchange law?

A budget cannot by itself specify which relations contribute to motion. There is a smaller problem with a definite answer. Suppose that, at one part, all its relations with individual partners suffice for its **immediate** response. This still allows joint relations to change those pair densities and hence later responses. What does the immediate requirement imply?

**Theorem 4.10 (Identification of pair exchange on a specified cut).** Fix $n\ge2$ matched factors of common dimension $d\ge2$ on their full tensor product. Consider a finite list of fixed families as in Theorem 2.1, with positive constant weights. Suppose each observable of each acting family is invariant under all $U^{\otimes n}$ in the matched coordinates. Compare all strictly positive densities. The following conditions are equivalent.

1. At each part $i$, equality of all incident pair densities $\rho_{ij}$ implies equality of the immediate rates of all one-part readings at $i$.
2. Every nonscalar acting family is the binary algebra of a single normalised exchange $F_e$.

<!-- keep 6 lines -->

When these conditions hold, the generator up to a scalar is
$$
 K(\rho)=\sum_e b_e k(m_e) F_e,\qquad
 m_e=\operatorname{Tr}(\rho F_e),\qquad k(m)=\operatorname{atanh}m,
$$
where $b_e$ is the sum of weights on that pair, zero for an absent pair. Permutation invariance of the weighted list makes all these sums equal. A common positive weight then fixes only the parameter scale. The positive weights, invariance of the observables and the comparison across states are substantive restrictions.

*Proof.* The displayed formula follows from Lemma 1.26 under condition 2. Only incident terms enter a one-part derivative, proving condition 1. For necessity, decompose Hermitian matrices orthogonally by the set of sites bearing traceless factors, with identities elsewhere. Local commutation preserves each subspace or gives zero. Common rotations preserve the same subspaces. Write $K_{>2}$ for the components on three or more sites. For a local Hermitian $Q_i$, set $X=i[Q_i,K_{>2}]$. Its pair restrictions vanish. Averaging under common rotations reduces $Q_i$ to a scalar and fixes $K_{>2}$, so $X$ pairs to zero with every acting observable. Varying the density slightly along $X$ therefore leaves the generator unchanged. Write $K=K_{\le2}+K_{>2}$. The commutator $i[Q_i,K_{\le2}]$ still acts on at most two sites in each summand, so it is orthogonal to $X$. Subtracting the two rates in condition 1 gives $0=\operatorname{Tr}(X i[Q_i,K])=\operatorname{Tr}X^2$. Commutation with every local matrix forces $K_{>2}=0$.

**The invariant pair space.** The one-site invariants are scalar. On two sites the invariant subspace is spanned by $I,F$. Indeed diagonal phases preserve only entries with the same unordered index pair. Permutations leave a common scalar on equal-index vectors and common diagonal and exchange entries on unequal pairs. Rotating a basis vector to the normalised sum of two basis vectors forces the first scalar to equal the sum of those two entries. Hence $K$ belongs to $W=\operatorname{span}_{\mathbb R}\{I,F_e\}$ at every faithful state.

If $Y\perp W$, then $Y$ is traceless and $H=\sum_s a_s c_s$ is constant on every small line in direction $Y$, since $DH[Y]=\operatorname{Tr}(KY)$. Its second derivative is a sum of positive weights times the nonnegative cost Hessians of the restricted tangents. By Proposition 1.6 each vanishes only at zero tangent. Thus $Y$ pairs to zero with every acting observable. Each family's Hermitian part lies in $W$. The centred exchanges $E_e=F_e-I/d$ have exact two-site support and are mutually orthogonal. Disjoint exchanges commute. For intersecting pairs the commutator has traceless factors on the two outer sites and a traceless commutator on the shared one. Thus $i[W,W]$ lies in the three-site subspace. Within a single acting family it must also lie in $W$, hence vanishes.

Each family is therefore commutative. Its minimal projections have probabilities $p_{sr}=\gamma_{sr}+\sum_e u_{sr,e}m_e$, and
$$
 H=\mathrm{constant}+\sum_{s,r}a_s p_{sr}\log p_{sr},
 \qquad K=\mathrm{scalar}+\sum_e (\partial_{m_e}H)F_e .
$$

<!-- keep 14 lines -->

**Four preparations.** The coordinates $m_e$ vary independently on small neighbourhoods by orthogonality of the $E_e$. For distinct $e,f$, choose $i\in e\setminus f$, $X=i[Q_i,F_e]\ne0$ and $Y=E_f/\operatorname{Tr}(E_f^2)$. Adding $tY$ changes only $m_f$ and preserves every pair at $i$. Adding $\tau X$ changes none of the means by common rotation averaging. Compare $\rho,\rho+tY$ and then the same states with $\tau X$ added. Condition 1 gives equality of rates in each comparison. Subtracting gives equality of $\tau\operatorname{Tr}(X^2)\partial_{m_e}H$ before and after the $m_f$ change, by orthogonality of distinct pair supports. Thus the mixed derivative is zero everywhere in the open domain. Differentiating once more in each variable gives
$$
 0=2\sum_{s,r}a_s u_{sr,e}^2u_{sr,f}^2/p_{sr}^3.
$$
Every nonscalar minimal projection consequently uses one pair only and must be one of its two spectral projections. Two such projections on different pairs have strictly positive trace of their product by orthogonality of the centred exchanges. They cannot be distinct atoms of the same family. This proves condition 2. $\square$

**Proposition 4.11 (Finite test with unknown matching).** Under the pair form of Theorem 4.10, an explicit finite set of preparations and one-part rates determines every aggregate pair weight and every matching of positive weight.

*Proof.* Suppose the constituent algebras and dimensions are known, but even the counterpart identifications and weights may be unknown. Measure all rates in a common unit. On a candidate pair $ij$ choose a product $X$ of two traceless Hermitian Hilbert–Schmidt unit basis elements. Prepare $(I\pm\epsilon X)/d^2$, $0<\epsilon<1/d$, with independent maximally mixed remaining factors. For a Hermitian unit basis element $Q$ on the first part measure
$$
 v_\pm=\pm\frac{d^2}{\epsilon}\left.\frac{d}{dt}\langle Q_i\rangle_{\pm,t}\right|_{t=0}.
$$
Every other incident pair is maximally mixed and contributes zero. Thus
$$
 v_\pm=k(1/d\pm z)\,u,\qquad
 z=\epsilon\operatorname{Tr}(XF_{ij})/d^2,\qquad
 u=\operatorname{Tr}\big(X\,\mathrm{i}[Q\otimes I,b_{ij}F_{ij}]\big).
$$
Here $|z|\le\epsilon$ and both factors multiplying $u$ are positive. When the signal is nonzero the ratio determines $z$ uniquely by strict monotonicity, and hence $u$. Two zeros give $u=0$ directly. For any two compatible models, writing primes for the second,
$$
 k(1/d-\epsilon)|u-u'|
 \le\max\{|v_+-v'_+|,|v_--v'_-|\}.
$$
Indeed order $z\ge z'$ by exchanging the models. The plus factors are then ordered upwards and the minus factors downwards. For two nonnegative $u,u'$ use the factor larger on the larger value. For two nonpositive values apply the same argument to their magnitudes. Opposite signs give the bound directly.

Varying $X$ recovers $Y_Q=i[Q\otimes I,M]$ since it has zero partial traces, with $M=b_{ij}(F_{ij}-I/d)$. For a complete Hermitian orthonormal basis of $Q$'s, including the normalised identity,
$$
 M=-\frac{i}{2d}\sum_Q[Q\otimes I,Y_Q],\qquad
 b_{ij}=\|M\|_2/\sqrt{d^2-1}.
$$
Here the trace over the first part vanishes because $\operatorname{Tr}_iF_{ij}=I$. Also $\sum_Q Q^2=dI$ and $\sum_Q(Q\otimes I)M(Q\otimes I)=I\otimes\operatorname{Tr}_i M=0$ by basis completeness. Definition 4.8 gives $\operatorname{Tr}F_{ij}=d$. A positive weight now determines the exchange and its conjugation of one algebra onto the other. An absent link gives no counterpart information from these rates. Data on cycles can be checked for coherent identifications. This test requires calibrated access to the indicated comparisons. A passive record of an undisturbed blank determines none of these weights. $\square$

### 4.7 A persistent pair and a changing response

Use the same exchange rule for every pair of three matched qubits, with unit weights. No pair has been declared the interior of a group. For each matched Hermitian reading $Q$ the contributions to $\dot{\langle Q_i\rangle}$ are $\mathrm{i}\,k(m_{ij})\langle[Q_i,F_{ij}]\rangle$. The contributions at opposite ends cancel since the swap commutes with $Q_i+Q_j$. Summing over any group cancels its internal contributions. This identity holds for each matched reading separately. Different choices of $Q$ can give different splits or no visible response. These currents, the group balance in §2.4 and the tensor cost identity in Theorem 1.23 concern different quantities.

Put $A=F_{12}$, $B=F_{13}$, $C=F_{23}$, $T=i[A,B]$. Use the readings $(a,b,c,u)=\langle A,B,C,T\rangle$ and coefficients $(p,q,r)=(k(a),k(b),k(c))$. We work in the open binary domain. The relations $A^2=B^2=I$, $ABA=BAB=C$ give equal cyclic commutators and $i[T,A]=2(B-C)$, with cyclic versions. Theorem 2.1 gives
$$
 \dot a=u(q-r),\quad \dot b=u(r-p),\quad \dot c=u(p-q),
 \qquad \dot u=2[p(b-c)+q(c-a)+r(a-b)] .
$$

**One pair can persist while the others become active.** Write $Z=\operatorname{diag}(1,-1)$, $W=i[Z_1,A]$, $V=i[Z_3,B]$. Consider the comparison states
$$
 8\rho_\epsilon=\tfrac53 I-\tfrac23(B+C)
       +\tfrac1{16}(W+V)+\epsilon T,\qquad |\epsilon|\le1/96 .
$$
The first two terms are bounded below by $I/3$. The remaining norms sum to at most $1/4+1/48$, so the states are faithful. Using $F_{ij}=(I+X_iX_j+Y_iY_j+Z_iZ_j)/2$ gives $\operatorname{Tr}T^2=12$, $\operatorname{Tr}W^2=\operatorname{Tr}V^2=16$. The three operators are mutually orthogonal and orthogonal to the swaps. The trace is normalised and $(a,b,c,u)=(1/2,0,0,3\epsilon/2)$. Every term of $T$ is traceless at each site. Thus **all proper marginals agree** across the comparison.

At that slice $g=k(1/2)$ gives $\dot b=-gu$, $\dot c=gu$ and $\dot{\langle Z_1\rangle}=g/8$. For part 3,
$$
 \left.\frac{d}{dt}\langle Z_3\rangle_t\right|_{t=0}=0,\qquad
 \left.\frac{d^2}{dt^2}\langle Z_3\rangle_t\right|_{t=0}=-gu/8.
$$
Indeed $A$ commutes with $Z_3$, the other coefficients initially vanish, and the brackets with $B,C$, multiplied by $i$, have expectations $1/8,0$. Reversing the joint relation reverses the leading change of the plus probability $(1+\langle Z_3\rangle)/2$. At $u=0$ the reduced equations stay fixed and only the first pair acts. Every reading of the third part then stays fixed.

Nevertheless at every real extent in all these histories,
$$
 |p|>11|q|,\qquad |p|>11|r|.
$$
To prove this put $x=a^2,y=b^2,z=c^2,S=x+y+z$ and
$$
 h(v)=\tfrac12[(1+\sqrt v)\log(1+\sqrt v)+(1-\sqrt v)\log(1-\sqrt v)] .
$$
The equations conserve $S_* = S+u^2/2$ and $H=h(x)+h(y)+h(z)$ by direct differentiation. The initial full density is faithful, so the fixed spectrum in Theorem 2.2 keeps every restriction faithful. Here $S_*\le B_*=2049/8192$, $H=h(1/4)$. For $0\le v<1$, integrating the series for $k$ gives $h(v)=\sum_{j\ge1}v^j/(2j(2j-1))$. Positivity gives $h(S)\ge H$, hence $S\ge1/4$. Keeping the quadratic cross terms and bounding $h'(v)\le1/(2(1-v))$ yields
$$
 xy+xz+yz\le6[h(B_*)-h(1/4)]\le3/6143.
$$
If $y+z$ reached $1/500$ from zero then $x(y+z)\ge124/250000>3/6143$, a contradiction in either direction. Thus $x\ge124/500$ and $x>121\max(y,z)$. Since $k(t)/t$ increases for $0<t<1$ by its power series, the coefficient inequalities follow. They describe the strengths in the generator. They give no positive lower bound on the current registered by a particular partner.

**Proposition 4.12 (A finite-extent test of pair orientation).** Take $\epsilon=\pm1/96$, so $u(0)=\pm1/64$. Let $P_\pm(t)$ be the probability of the same $Z_3=+1$ event for these two orientations. For $0\le t\le1$ in the unit-weight parametrisation,
$$
 P_+(t)\le\tfrac12-t^2/40000,\qquad
 P_-(t)\ge\tfrac12+t^2/40000 .
$$
At extent one even the entire collection of proper marginals at the comparison slice cannot give worst-case prediction error below $1/40000$. An additional joint reading, the sign of $u(0)$ for these two alternatives, distinguishes the predictions. The bound concerns actual event probabilities before sampling error.

*Proof.* All terminating decimals below denote exact rationals. The preceding invariants give $0.49<a<0.501$, $|b|,|c|<0.05$ and $|u|\le1/64$. The series bound $0\le k(x)-x\le x^3/[3(1-x^2)]$ for $0\le x<1$ gives $0.49<p<0.56$, $p-a<0.06$ and $|q|,|r|<0.05$, using $|b|,|c|\le1/\sqrt{500}$. Therefore $|b|,|c|\le0.61t/64$ by the equations, so $|q|,|r|\le0.01t$. In $\dot u$ subtract the identically zero expression obtained by replacing $p,q,r$ by $a,b,c$. Since $|q-b|,|r-c|\le0.000001t$, we get
$$
 |\dot u|\le2(0.06\cdot0.02+2\cdot0.511\cdot0.000001)t
 <0.0025t\qquad(t>0).
$$
Thus $u$ keeps its sign with $|u|>0.014$. Integrating $\dot b=u(r-p)$ shows that $q$ has the opposite sign for $t>0$ and $|q|\ge0.014\cdot0.48t>0.0067t$ there.

Put $V_C=i[Z_3,C]$, $v=\langle V\rangle$, $w=\langle V_C\rangle$. Conjugation by $X^{\otimes3}$ fixes all swaps and $T$, and negates the two receiving brackets. Hence only the odd component $O=(W+V)/16$ of $8\rho_\epsilon$ contributes to $v,w$. In the norm $(\operatorname{Tr}(O^*O)/8)^{1/2}$ it has length $1/8$. Compare its evolution with the rotation by $A$ alone using the **actual** angle $\phi=\int_0^t p(s)\,ds$. Under this rotation the two expectations are $\cos^2\phi/8,\sin^2\phi/8$. Indeed $AVA=V_C$, the mixed term $i[A,V]$ is real symmetric and orthogonal to both imaginary brackets, and the rotated $W$ remains on sites 1 and 2.

In the frame rotating with $A$, the remaining generator has norm at most $|q|+|r|$. Integrating the commutator bounds the difference of the odd components by $2(1/8)\int_0^t0.02s\,ds$. Each bracket has normalised norm $\sqrt2$, so the error in either expectation is below $0.004$. Since $|\phi|\le0.56$, this yields $v\ge0.081$ and $|w|\le0.044$. Finally $\dot{\langle Z_3\rangle}=qv+rw$. The leading term has magnitude at least $0.0067\cdot0.081t$, and the other at most $0.01\cdot0.044t$. Their difference exceeds $t/10000$ for $t>0$. Dividing by two for the event probability and integrating proves both bounds. The worst-case bound follows by taking half the separation. $\square$

**Why preservation does not select this list.** At the pure state
$$
 (|100\rangle+(-1+i)|010\rangle+(1+i)|001\rangle)/\sqrt5
$$
direct multiplication gives $(a,b,c,u)=(0,4/5,1/5,4/5)$. The three exchanges give $\dot b=(4/5)k(1/5)>0$. Now add the unit-weight family generated by $T$. It is already contained in the generated algebra and is invariant as a family under relabelling. Every matched additive reading and the full-stage cost are still conserved. Here $P=T^2/3=I-(A+B+C)/3$ and the spectral projections $I-P,(P\pm T/\sqrt3)/2$ have probabilities $1/3,1/3\pm2/(5\sqrt3)$. The additional generator modulo scalars is a combination of $P,T$ with $T$ coefficient $\alpha=k(6/(5\sqrt3))/\sqrt3$. Since $P$ commutes with $B$, the change in $\dot b$ is $2\alpha(a-c)=-2\alpha/5$. The result is strictly negative since $\alpha>2k(1/5)$, by keeping the first two terms of the positive series on the left and bounding $k(t)\le t/(1-t^2)$ on the right. Both lists preserve their own weighted costs. Those functionals differ. The comparison in Theorem 4.10 supplies an additional testable condition that distinguishes the lists. Neither the existence of a generated distinction nor the shared balances decide whether it acts separately.

### 4.8 What persists when the description changes?

**Proposition 4.12a (Independent blank extensions).** Start with a faithful state on matched $d$-level factors, $d\ge2$, and let every pair exchange act with weight one. Adjoin any finite number of independent factors in the state $I/d$ and use the same rule on the enlarged set. Every old exchange mean follows its original trajectory. Each exchange involving a new factor has constant mean $1/d$. The reduced state on the old factors can nevertheless follow a different trajectory.

*Proof.* Let $J$ be the sum of all exchanges on the larger stage and $J_0$ the sum over the old factors. Let $V(t)$ implement the old history. Up to scalar phases, consider the propagator
$$
 e^{it k(1/d)(J-J_0)}(V(t)\otimes I).
$$
The difference $J-J_0$ commutes with every old exchange. The full class sum $J$ commutes with every exchange. In the expectation of a new exchange the rotation by $J$ cancels. What remains is the old evolution followed by a rotation generated by $-J_0$, both acting on the old factors alone. The new factors are still independent blanks in this calculation, and $\operatorname{Tr}[(\tau\otimes I/d)F]=1/d$ for any one-factor density $\tau$. Differentiating gives the required generator. Uniqueness identifies the history.

To compare the reduced states, adjoin one blank and examine the second derivative at zero. At the comparison slice put $L=J-J_0$, $H=\rho\otimes I/d$ for one new factor, and $c=k(1/d)$. The first-order correction vanishes since the partial trace of $L$ is scalar. The difference in second derivatives is $-c^2\operatorname{Tr}_{\rm new}[L,[L,H]]$. Its pairing with $\rho$ is $-dc^2\|[L,H]\|_2^2$. This is strictly negative, for example for one original faithful nonscalar qubit. The old one-part state would have been constant on its own. $\square$

In Proposition 4.12 the largest initial exchange mean is $1/2$. After adjoining a blank fourth qubit, each of its three exchanges ties the old leader at that instant. The old three-part density alone cannot single out a strongest pair on the enlarged stage.

**Construction 4.12b (A correlated extension with a persistent leading pair).** A correlated fourth qubit can retain the original leading pair and register a response of either sign with the same exchange histories. Take either three-part state of Proposition 4.12 and reduce the coefficient of $W+V$ in the expression for $8\rho_\epsilon$ from $1/16$ to $1/512$. Call the resulting density $\sigma$. The initial values of $(a,b,c,u)$ and the persistence proof are unchanged. The reduction lets us check positivity by a short norm bound. Embed inner operators by the fourth identity and put
$$
 L=F_{14}+F_{24}+F_{34},\quad S=(A+B+C)/3,\quad
 D=S/5+5(I-S)/3,\quad U=i[Z_4,L].
$$
Keep every pair at weight one and take
$$
 16\rho=(8\sigma)\otimes I-D(L-3I/2)+\eta U,\qquad |\eta|\le1/2000 .
$$
The two added terms vanish under partial trace over 4, so this has the very same inside as the independent extension of $\sigma$.

To check positivity, the vanishing antisymmetriser of any three qubits gives
$F_{i4}F_{j4}+F_{j4}F_{i4}=F_{ij}+F_{i4}+F_{j4}-I$.
It follows that $L^2=2L+3S$. The projection $S$ onto the symmetric first three sites and $L$ commute with all inner swaps. On $S=1$ the possible $L$ values are $3,-1$. There $5I/3-2(B+C)/3-D(L-3I/2)$ is at least $I/30$. On $S=0$ the possible values are $2,0$, and $B+C=-A$ gives a lower bound $I/6$. The remaining perturbations have norm at most $4/512+2/96+6/2000<1/30$.

Write $\tau_0=\operatorname{Tr}/16$. With $Y=L-3I/2$, symmetry gives $\tau_0(DY F_{i4})=\tau_0(DY L)/3=1/3$. Indeed $\tau_0(S)=1/2$, $\tau_0(DY)=0$ by partial trace, and $Y L=L/2+3S$. Simultaneous conjugation by $X^{\otimes4}$ negates $U$ and fixes every permutation, so $U$ is orthogonal to their algebra. The cross means are consequently $w=1/2-1/3=1/6$.

Test the propagator $e^{it k(w)L}(V(t)\otimes I)$ with $V$ the three-part propagator of $\sigma$. Inner swap means follow the old history since $L$ commutes with all inner swaps. As in the independent extension, the product term gives cross means $1/2$ throughout. The correction $DY$ commutes with both unitaries, and the evolved $U$ remains orthogonal to the permutation algebra because both unitaries belong to it. The cross means therefore stay $w$. Differentiation and uniqueness prove the formula.

Since $\tanh(3k(1/6))=109/234<\sqrt{124/500}$, the original leading coefficient stays more than three times each new coefficient. At the comparison slice $\dot{\langle Z_4\rangle}=6\eta k(1/6)$, since the three summands of $U$ have distinct pair supports and normalised squared norms two. Reversing $\eta$ reverses the first response of part 4 while keeping every exchange history the same. $\square$

<!-- keep 10 lines -->

**Proposition 4.12c (Change of the dominant pair).** Use only the three unit-weight exchanges and the pure state from the comparison following Proposition 4.12,
$$
 |\psi\rangle=\bigl(|100\rangle+(-1+i)|010\rangle+(1+i)|001\rangle\bigr)/\sqrt5.
$$
Each pair in turn has a coefficient whose magnitude exceeds five times that of each other pair on a nonempty interval. The four readings $(a,b,c,u)$ recur periodically.

*Proof.* Write $s=(a+b+c)/3$ and $f(t)=h(t^2)$, with $h$ as in §4.7. The differential equations conserve $s$ and
$$
 D=\sum_m f(m)-3f(s),\qquad L^2=u^2+2\sum_m(m-s)^2,
$$
where both sums run over the three entries $a,b,c$. Initially $(a,b,c,u)=(0,4/5,1/5,4/5)$, so $s=1/3$ and $L^2=4/3$. Strict convexity and the series bounds
$$
 \tfrac12 t^2\le f(t)\le \tfrac12 t^2+\frac{t^4}{12(1-t^2)}\qquad(|t|<1)
$$
give $0<D<1/3$. On the fixed-sum plane, $f''\ge1$ gives $\sum_m(m-s)^2\le2D<2/3$. The nearest face of the cube $[-1,1]^3$ is at squared distance $2/3$ from the centre $(s,s,s)$ within this plane. The level therefore stays in the open binary domain. Along every ray from the centre the cost increases strictly and reaches the prescribed level exactly once. Its positive radial derivative makes the level a smooth closed curve.

On this curve $u^2\ge L^2-4D>0$, so the sign of $u$ is fixed. The three slopes cannot all agree there, so the equations in §4.7 give a nonzero velocity for $(a,b,c)$. By compactness the speed has a positive minimum, and one circuit takes finite time. Each permutation of $(0,4/5,1/5)$ lies on the curve. At each such point $k(4/5)>5k(1/5)$ since $9>(3/2)^5$. Strict dominance persists on a neighbourhood by continuity. After one circuit, $L^2$ and the fixed sign recover the initial $u$. This proves periodicity for the four readings. The full state requires a separate test. $\square$

**Proposition 4.12d (Isolation of product instants).** For a faithful initial state on a full matrix stage and a fixed list with constant real weights, fix a tensor cut $A:B$ of a subsystem. Either $\rho_{AB}(t)=\rho_A(t)\otimes\rho_B(t)$ for all real $t$, or every instant of equality is isolated.

*Proof.* Theorem 2.2 preserves the full spectrum, so every participating restriction remains faithful. The field is real analytic by the locally convergent logarithm series at each positive restriction. The analytic ordinary differential equation gives analytic trajectories. Each entry of $\rho_{AB}-\rho_A\otimes\rho_B$ is therefore real analytic on the full line. An accumulation of product instants at any finite extent forces every entry to vanish identically by the identity theorem. $\square$

Isolated product instants can occur repeatedly. For two qubits take the product of diagonal states with upper entries $3/4,1/4$. The exchange mean is $3/8$. At $\theta=tk(3/8)$ the marginals stay diagonal and the joint $01,10$ entry has modulus $|\cos\theta\sin\theta|/2$ by Lemma 1.26. The state is a product precisely at multiples of $\pi/2$ in $\theta$, alternating the original and interchanged products. A finite-resolution criterion can instead give entire intervals of apparent separation.

### 4.9 Equal costs and different readings

The construction in Theorem 1.17 concerns a fixed joint reading relation. The following example tests a stronger candidate principle: both receivers register, the relation supports faithful comparison in both directions throughout, and the complete endpoint scalar cost accounts agree. These conditions still leave different receiving laws.

**Theorem 4.13 (Reciprocal native encounters with equal scalar accounts).** On $M_2\otimes M_2$, let $F$ be normalised exchange, put $u=|0\rangle|+\rangle$, and define
$$
|\psi_\theta\rangle=\cos\theta\,u+i\sin\theta\,Fu,
\qquad \rho_\theta=|\psi_\theta\rangle\langle\psi_\theta|.
$$
Take the same initial state $\rho_{\pi/12}$ and the same native acting family $\operatorname{alg}(I,F)$. The two positive extents
$$
t_1=\frac{\pi}{6\log3},\qquad
t_2=\frac{\pi}{2\log3}
\tag{4.1}
$$
give endpoints $\rho_{\pi/6}$ and $\rho_{\pi/3}$. Along both entire paths the two constituent marginals are faithful and the global state is pure entangled. Consequently both supported comparison round trips are identity throughout.

Let $E_A,E_B$ be the maximal-eigenvalue projections of the two initial marginals, used as fixed own-boundary tests. Both initial probabilities are $(4+\sqrt{15})/8$. At the first and second endpoints, respectively, both tests have probabilities
$$
q_1=\frac12+\frac{8+3\sqrt3}{8\sqrt{15}},\qquad
q_2=\frac12+\frac{8-\sqrt3}{8\sqrt{15}}.
\tag{4.2}
$$
Both differ from the initial probability, and $q_1-q_2=1/(2\sqrt5)>0$. Nevertheless both endpoints have the same two marginal spectra, the same constituent costs, the same correlation cost and the same full-stage cost. Each path obeys UPR.

<!-- keep 27 lines -->

*Proof.* Since $\langle u,Fu\rangle=1/2$, every $\rho_\theta$ has $F$-expectation $1/2$. Its acting own weights are $3/4,1/4$. Lemma 1.26 therefore gives $e^{itK}$, up to a scalar phase, as $e^{i(t\log3/2)F}$, proving (4.1) by adding the corresponding angles to $\pi/12$.

In standard Pauli coordinates, direct partial traces give marginal Bloch vectors
$$
r_A(\theta)=(\sin^2\theta,\cos\theta\sin\theta,\cos^2\theta),
\quad
r_B(\theta)=(\cos^2\theta,-\cos\theta\sin\theta,\sin^2\theta).
$$
Each marginal has determinant $\sin^2(2\theta)/16$, which is at least $1/64$ on $[\pi/12,\pi/3]$. Thus both supports remain full and the pure joint state remains entangled. Theorem 1.19 makes both comparison round trips identity. At the initial angle the Bloch vectors are
$$
\frac14(2-\sqrt3,1,2+\sqrt3),\qquad
\frac14(2+\sqrt3,-1,2-\sqrt3),
$$
of length $\sqrt{15}/4$. For either initial direction $r_0$, its maximal-eigenvalue test has probability $(1+r_0\cdot r_\theta/|r_0|)/2$. Substitution proves (4.2) and the initial value. The two endpoint vectors differ from the initial vector while having shorter length, so each probability is strictly below the initial maximal-eigenvalue probability.

At both endpoints the marginal determinant is $3/64$; both marginal eigenvalue lists are $((4+\sqrt{13})/8,(4-\sqrt{13})/8)$. If their common entropy is $H_1$, the endpoint account is
$$
c_A=c_B=\log2-H_1,\qquad I(A:B)=2H_1,\qquad c_{AB}=2\log2.
$$
Writing $H_0$ for the initial marginal entropy gives, on either path,
$\Delta c_A=\Delta c_B=H_0-H_1$ and $\Delta I=2(H_1-H_0)$. The sum vanishes, and Theorem 1.23 gives preservation at every intermediate point as well. $\square$

The two extents differ. Reciprocal supported comparison, receiving registration and the complete scalar UPR account leave that choice open. The probabilities refer to fixed tests. Recording their outcomes would require an additional preparation and interaction. We next hold the extent fixed as well.

<!-- keep 36 lines -->

**Example 4.14 (Equal cost histories at the same extent).** We now vary only the acting family. The extent and the entire scalar cost histories agree. Identify two-qubit vectors $a,b_1,b_2$ with their coefficient matrices
$$
 A=\frac1{\sqrt5}\begin{pmatrix}2&0\\0&1\end{pmatrix},\quad
 B_1=\frac1{\sqrt{22}}\begin{pmatrix}1&\sqrt{10}\\\sqrt{10}&1\end{pmatrix},\quad
 B_2=\frac1{\sqrt{22}}\begin{pmatrix}3&2\\0&-3\end{pmatrix}.
$$
They have norm one and $\langle a,b_j\rangle=m=3/\sqrt{110}$. Each reflection $G_j=I-|a-b_j\rangle\langle a-b_j|/(1-m)$ carries $a$ to $b_j$. Both have the same multiplicities and binary weights at $a$. With $k=\operatorname{atanh}m$, $c=\cos(kt)$, $s=\sin(kt)$, Lemma 1.26 gives coefficient matrices $cA+isB_j$ up to phase. Their determinants are $2c^2/5+9s^2/22\pm 3ics/\sqrt{110}$. Thus the two paths have identical positive marginal spectra throughout, by the squared modulus and unit trace. Purity fixes the joint cost, hence also the correlation account. The projective speeds are both $k\sqrt{1-m^2}$.

Read the two original local eigenbases at the common extent $\pi/(2k)$. Equality of the labels has probability $1/11$ for $B_1$ and $9/11$ for $B_2$ by their diagonal entries. Both original local top probabilities have changed on each path. A prediction based solely on those common data has worst absolute error at least $4/11$ for this event. The missing information is the realised family. Proposition 1.25 still determines the answer when that information is given.

In this second comparison both paths start at $A$. At $\gamma=kt$ the probability of equal labels is $\cos^2\gamma+\ell_j\sin^2\gamma$, where $\ell_1=1/11$ and $\ell_2=9/11$. Figure III.2 follows the first marginal and the joint test on the same two paths.

![Two projected marginal paths of equal radius at each extent and their different probabilities of equal labels.](figures/encounters.png)

*Figure III.2. The two reflections give the same marginal eigenvalues at every extent. The dashed circle marks the initial Bloch radius. The left panel projects the first Bloch vector onto $x$ and $(y+z)/\sqrt2$. The right panel uses one fixed two-part test. Its endpoint probabilities differ by $8/11$.*

## 5. Reachability and sharp extent

Specifying two known conditions suggests an interpolation problem. Solving it for a pair of rays supplies a step in the construction of an entire orbit. We then count extent on the fixed stage.

### 5.1 A single act between two rays

Richer records can select an active intrinsic family as well as a boundary. The next result uses two actual endpoints. Its parameter is derived from their overlap and the inherited logarithmic action.

**Theorem 5.1 (Native midpoint interpolation).** Let $P,Q$ be rank-one conditions with
$$
0<c:=\sqrt{\operatorname{Tr}(PQ)}<1.
$$
Let $R$ be the unique largest-eigenvalue spectral projection of $P+Q$. The family $\mathcal S=\operatorname{alg}(I,R)$ is covariant and symmetric in the endpoints. In either condition its two own weights are $p=(1+c)/2$ and $1-p=(1-c)/2$. Its intrinsic slope and positive gap are
$$
K=\log p\,R+\log(1-p)(I-R),\qquad
\kappa=\log\frac{1+c}{1-c}.
$$
The family is active in $P$, and at $t_* =\pi/\kappa$,
$$
e^{it_*K}P e^{-it_*K}=Q.
$$
The same act exchanges $Q$ with $P$.

*Proof.* Choose vector representatives with $\langle\psi,\phi\rangle=c>0$. Normalised versions of $\psi+\phi$ and $\psi-\phi$ are orthogonal eigenvectors of $P+Q$, with eigenvalues $1+c$ and $1-c$; all other eigenvalues vanish. The top eigenspace is therefore one line, whose probability in either endpoint is $(1+c)/2$. These are the binary algebra's own weights regardless of the ambient rank of $I-R$.

For $g=2R-I$, direct substitution gives $g\psi=\phi$ and $g\phi=\psi$. Lemma 1.26 with $m=c$ gives the displayed slope and a scalar phase times $ig$ at $t_*$, proving the exchange. Distinct endpoints establish activity. The vector phases are proof coordinates; the spectral construction uses only the projectors. $\square$

For $P=|0\rangle\langle0|$ and $Q=|+\rangle\langle+|$, this gives $g=(X+Z)/\sqrt2$ and $\kappa=\log(3+2\sqrt2)$. Other overlaps give other gaps. The value is determined by these endpoints, rather than being a universal constant. The selected family gives the same probability to both endpoints: it supplies an act between them, while Proposition 4.6 supplies a reader distinguishing them.

The overlap condition is essential for active covariant choices from these two projectors alone. Coincident projectors retain the single-state stabiliser. Orthogonal projectors retain independent phases on their lines and arbitrary unitaries on the complement. Every invariant Hermitian matrix is then diagonal on those lines and commutes with the current condition. Nonorthogonal records in Theorem 4.5 can remove that obstruction.

The endpoints here are known internal conditions. The same ordered pair also specifies the inactive family $\operatorname{alg}(I,P)$, so availability of a covariant interpolation does not identify it as the actual next act. Its calculated extent supplies no physical-time calibration.

### 5.2 Reaching the entire unitary orbit

The preceding constructions identify acts from specified relational conditions. A different question requires no designated endpoint or preferred family: what states can be reached when the family in Definition 1.24 ranges over all distinctions already permitted by A1? This quantifies over a mathematical possibility set. It supplies neither a law selecting the actual sequence nor an assertion that every permitted act is physically available.

Define a native step from $\rho$ by
$$
\rho'=e^{itK_S(\rho)}\rho e^{-itK_S(\rho)},
$$
where $S$ is any A1 family. A finite native sequence recomputes each slope from the state preceding its step. The endpoint used in a reachability proof is a quantified test of this relation; it is not added to the actual initial data as a future condition that the process knows. Every step preserves the global eigenvalues. The converse is also exact.

Proposition 1.25 proves that a fixed family's own density, support and exact zero-extended slope remain constant along the unique continuously recomputed native solution, including at singular densities on any finite stage. Each segment of a native word is that solution. Changing the family between segments can change later slopes; it is part of the word, not feedback added to a fixed-family act.

**Theorem 5.2 (Full native-orbit reachability).** On $M_d$, the states reachable from a density $\rho$ by finite native sequences are precisely
$$
\{U\rho U^*:U\in U(d)\}.
$$
Every endpoint can be reached in at most $2(d-1)$ binary-family acts with nonnegative extents, their slopes evaluated at the successive current states. For pure states at most two acts suffice. A scalar density has a singleton reachability set.

*Proof.* For a rank-one projection $P$, let $p=\operatorname{Tr}(\rho P)$. Lemma 1.26 applied to $G=2P-I$ gives the binary slope
$$
K=\log(1-p)I+\kappa P,\qquad
\kappa=\log\frac p{1-p}\qquad(0<p<1).
$$
If $0<p<1$ and $p\ne1/2$, the positive extent $\pi/|\kappa|$ implements $H_P=I-2P$ up to scalar phase. At $p=1/2$ the slope is scalar; at $p=0$ or $1$ it is zero. In the latter cases Lemma 1.4 gives $[\rho,P]=0$, so the unavailable reflection would leave the state unchanged.

We next align one eigenvector. Let $u$ be a unit eigenvector of the current density with eigenvalue $\lambda$, and let $v$ be a desired unit vector. Choose its representative phase so that $c=\langle u,v\rangle\in[0,1]$. When $c=1$, the line is already correct. For $0<c<1$, put
$$
w=\frac{v-cu}{\sqrt{1-c^2}},\qquad
r=\langle w,\rho w\rangle.
$$
The compression to the orthonormal pair $u,w$ has diagonal entries $\lambda,r$ and zero off-diagonal entries, since $u$ is an eigenvector. Thus $\lambda,r\ge0$ and $\lambda+r\le1$. Let $P_\pm$ project onto the normalised vectors $u\pm v$. Their current probabilities are
$$
p_+=\frac{\lambda(1+c)+r(1-c)}2,
\qquad
p_-=\frac{\lambda(1-c)+r(1+c)}2.
$$
If $\lambda+r=0$, positivity puts this plane in the kernel, and $v$ is already a correct eigenvector. Otherwise both probabilities are strictly positive and at most $(1+c)(\lambda+r)/2<1$. If both were $1/2$, their sum and difference would give $\lambda+r=1$ and $c(\lambda-r)=0$. Hence $\lambda=r=1/2$. Trace saturation and positivity put all support in the plane, where $\rho=I_{\rm plane}/2$; again $v$ is already correct. In every other case one of the two reflections is a native act. Since
$$
(I-2P_+)u=-v,\qquad (I-2P_-)u=v,
$$
it gives $v$ the desired eigenvalue and preserves every line orthogonal to $\operatorname{span}\{u,v\}$.

If $c=0$, put $w=v$. Both reflection probabilities equal $(\lambda+r)/2$. They are usable when $0<\lambda+r<1$; at zero the plane is in the kernel. At $\lambda+r=1$, the state is supported in the plane. Equal weights $\lambda=r=1/2$ require no change. For unequal weights, use the intermediate line $z=(u+v)/\sqrt2$. A sum-vector reflection first sends the $\lambda$-eigenvector line to $z$, and a second sends it to $v$. At each step the current overlap is $1/\sqrt2$, and the native probability is
$$
p=\frac{1+(\lambda-r)/\sqrt2}{2}
\in(0,1)\setminus\{1/2\}.
$$
Both extents are therefore positive and finite. In every case, alignment needs at most two native acts supported on the plane, up to scalar phase. In the degenerate cases, choosing a new eigenbasis that includes the already-correct $v$ is bookkeeping, not an additional physical act.

Now write an arbitrary isospectral target as
$\sigma=\sum_{i=1}^d\lambda_i|v_i\rangle\langle v_i|$
in an orthonormal eigenbasis. Suppose the first $i-1$ target vectors have been aligned. Their orthogonal complement is invariant under the current density and has the remaining eigenvalue multiset. Choose a current $\lambda_i$-eigenvector in that complement and apply the preceding alignment to $v_i$. Each reflecting projection lies in the same complement, so earlier eigenvector lines remain correct. After $d-1$ alignments the last eigenvalue is automatic. This proves reachability and the bound. The reverse inclusion follows because every native step is unitary conjugation.

For pure states, Theorem 5.1 gives one act between distinct nonorthogonal rays. Orthogonal rays are joined through their normalised sum by two such acts; coincident rays require none. A scalar density is fixed by every unitary. $\square$

The construction includes repeated eigenvalues and rank-deficient states. Its step bound is not a uniform extent bound: a usable probability can approach one half, making the reflection extent large.

The general finite stage has an exact counterpart. Write
$\mathcal M=\bigoplus_cM_{d_c}$ and its own density as $\rho=\bigoplus_c\rho_c$, with $\sum_c\operatorname{Tr}\rho_c=1$. Every native unitary lies in this algebra, so it preserves each central block's spectrum. Conversely, the proof works inside one block at a time. A rank-one $P$ there is a projection of the whole algebra, with binary complement $I-P$ and global probability $\operatorname{Tr}(\rho_cP)$. The alignment proof only needs $\lambda+r\le1$, not normalisation of the individual block. Other blocks remain unchanged. Thus the reachable set is
$$
\left\{\bigoplus_cU_c\rho_cU_c^*:U_c\in U(d_c)\right\},
$$
with at most $2\sum_c(d_c-1)$ acts. Central masses cannot be transferred. Permuting isomorphic central summands by an outer automorphism is not a native act of this construction. On a commutative stage all blocks are one-dimensional, so the reachability set is a singleton, since every intrinsic unitary is central.

### 5.3 Invariants and reading ranges

Full reachability gives both complete invariants and sharp uncertainty about a future reading. These are consequences of quantifying over all permitted finite sequences; no distribution over those sequences is assumed.

**Theorem 5.3 (Complete invariants and fixed readings).** A function on densities of $M_d$, with values in any set, is unchanged by every native act exactly when it depends only on the eigenvalue multiset. No regularity assumption is needed. A real-valued function nonincreasing under every native act has the same property, so there is no strict universal Lyapunov descent along a nontrivial unitary orbit.

For a fixed nonscalar initial density, a Hermitian observable has constant expectation at every natively reachable endpoint exactly when it is scalar. For a scalar initial density every expectation is fixed. A density is fixed by every family exactly when it is scalar.

*Proof.* Step invariance implies finite-sequence invariance. Theorem 5.2 makes this constancy on every unitary orbit, which is precisely dependence on the eigenvalue multiset. Conversely spectral functions are unchanged by each unitary step. If a function is only assumed nonincreasing, positive-extent sequences between any two isospectral states exist in both directions. The two inequalities force equality.

For the observable statement, diagonalise $A$, with eigenvalues $a_i$, and choose unequal eigenvalues $\lambda_s\ne\lambda_t$ of the initial density. For any positions $i,j$ in an eigenbasis of $A$, the orbit contains one density placing these eigenvalues there and another with their positions exchanged. Both are reachable, and their expectation difference is
$(\lambda_s-\lambda_t)(a_i-a_j)$.
Constancy forces all $a_i$ to agree. Scalars suffice, while a scalar initial density never changes. Finally, a unitary orbit is a singleton exactly for scalar densities; apply Theorem 5.2. $\square$

The power sums $\operatorname{Tr}\rho^k$, $1\le k\le d$, give a finite complete list of spectral invariants: Newton identities recover the characteristic polynomial and its roots with multiplicity. Entropy, purity, rank and full-stage cost are invariants, but any one of them can leave spectral information unresolved. On a pure full matrix stage every sequence-invariant state function is constant. Local cost or correlation across a fixed cut need not be.

For a general finite direct sum, complete invariants are the eigenvalue lists within its actual central blocks. A fixed Hermitian reading is expectation-invariant precisely when it is scalar on every block with nonscalar density; it may be arbitrary on scalar-density blocks, including zero blocks. This follows by applying the preceding eigenvalue-swap argument separately in each block. The result concerns constant expectations along state endpoints, rather than requiring an act to fix the observable itself under Heisenberg conjugation.

**Theorem 5.4 (Sharp native reading range).** Let $\lambda_1\ge\cdots\ge\lambda_d$ be the eigenvalues of the initial density and $a_1\ge\cdots\ge a_d$ those of a queried Hermitian observable $A$. Over all finite native sequences, the endpoint expectations fill exactly
$$
\left[\sum_{i=1}^d\lambda_i a_{d+1-i},
\quad\sum_{i=1}^d\lambda_i a_i\right].
\tag{5.1}
$$
The optimal worst-case scalar prediction, without further process information, is the interval midpoint; its unavoidable error is half the width. More generally, for any nonempty bounded reading set with infimum $\ell$ and supremum $u$, its midpoint has worst-case error $(u-\ell)/2$, even if the extrema are not attained or the set has gaps. For a rank-$r$ projection the probability interval is
$$
\left[\sum_{i=d-r+1}^d\lambda_i,
\quad\sum_{i=1}^r\lambda_i\right].
$$
In particular, every nontrivial fixed event on a pure full matrix stage has the entire attainable probability range $[0,1]$.

*Proof.* In an eigenbasis of $A$, let $P_k$ project onto its first $k$ eigenvectors. For any orbit state $\sigma$, express
$\operatorname{Tr}(\sigma P_k)=\sum_i\lambda_iw_i$
in an eigenbasis of $\sigma$. Here $0\le w_i\le1$ and $\sum_iw_i=k$. Moving weight toward larger eigenvalues gives
$\operatorname{Tr}(\sigma P_k)\le\sum_{i=1}^k\lambda_i$.
Now write
$$
A=a_dI+\sum_{k=1}^{d-1}(a_k-a_{k+1})P_k.
$$
The upper bound telescopes to the right endpoint of (5.1), attained by aligned eigenbases. Applying the same argument to $-A$ gives the reverse-order lower endpoint. The unitary group is path connected, as follows by interpolating the eigenphases of a diagonalised unitary. Its orbit is connected, so the continuous expectation map takes every intermediate value. Theorem 5.2 makes each such orbit state natively reachable. For any nonempty bounded reading set, the supremal error of a guess $z$ is $\max\{u-z,z-\ell\}$: sequences approach its infimum and supremum, and all other values lie between them. The midpoint minimises this maximum. This proves both the general minimax assertion and its attained-interval specialisation. The projection and pure-state formulas follow by substituting their spectra. $\square$

For a general finite direct sum, sum these intervals over its central blocks using their unnormalised density eigenvalues. Connectedness of the product unitary group again gives every intermediate value. This extends the sharp range while retaining the central masses as invariants.

A queried tensor cut gives a useful correlation consequence. For a pure stage on $M_k\otimes M_m$, put $r=\min(k,m)$. The Schmidt-rank bound gives local entropy between zero and $\log r$, with product and maximally entangled states attaining the endpoints. Continuous variation of the Schmidt list gives every intermediate entropy; Theorem 5.2 makes these endpoints and intermediate states reachable. Thus
$$
c_S\in[\log(k/r),\log k],\qquad
C_{(S,T)}=I(S:T)\in[0,2\log r].
$$
The full pure-stage cost remains $\log(km)$ throughout. Preservation of that total therefore does not make local cost or correlation cost independent of the act sequence.

These ranges allow arbitrary finite words and unrestricted accumulated extent. One act, a prescribed extent, or a proved restriction on the available families can narrow them. The state-only covariance obstruction concerns selecting one active generator; reachability instead quantifies over all permitted families. The full possibility set therefore leaves the occurrence question open.

### 5.4 One distinguished weight in an abelian family

Lemma 1.26 uses two abstract minimal projections. A full maximal abelian algebra instead has one minimal projection for every basis vector. The following construction fixes all those own weights and will be used both for maximal speed and for a balanced rotation.

**Lemma 5.5 (Flat-tail maximal-abelian realisation).** Let $d\ge2$, let $\psi,\eta\in\mathbb C^d$ be orthogonal unit vectors, and let $0<q<1$. Put
$$
e=\sqrt q\,\psi+\sqrt{1-q}\,\eta,
\qquad b=\frac{1-q}{d-1},\qquad R=|e\rangle\langle e|.
$$
There is a maximal abelian family containing $R$ whose own weights in $P=|\psi\rangle\langle\psi|$ are $q,b,\ldots,b$. Its slope and centred tangent vector are
$$
K=\log b\,I+\Lambda R,\qquad \Lambda=\log(q/b),
\qquad (K-\langle K\rangle_P)\psi
=\Lambda\sqrt{q(1-q)}\,\eta.
$$
Up to the phase $e^{it\log b}$, its orbit vector is
$$
(1-q+qe^{it\Lambda})\psi
+\sqrt{q(1-q)}(e^{it\Lambda}-1)\eta.
$$
At $q=1/d$ the slope is scalar and the act is stationary. At $q=1/2$, its gap is $\log(d-1)$, positive exactly when $d\ge3$.

*Proof.* The component $\psi-\sqrt q\,e$ belongs to $e^\perp$ and has squared norm $1-q$. Extend its normalised vector to an orthonormal basis of $e^\perp$, and apply a discrete Fourier matrix on that $(d-1)$-dimensional space. Its coordinates then all have squared modulus $(1-q)/(d-1)$. Together with $e$, this gives the required full rank-one partition and hence the stated own logarithm. Since $R\psi=q\psi+\sqrt{q(1-q)}\eta$ and $e^{it\Lambda R}=I+(e^{it\Lambda}-1)R$, the tangent and orbit follow directly. The two gap clauses follow by substitution. $\square$

### 5.5 Maximum native speed and its directions

Full native reachability leaves a quantitative question: how quickly can an act move a pure state in its intrinsic group parameter? This can be answered over the complete family class, without naming a preferred family or adopting maximisation as a process law. Throughout this subsection and the next, the stage is the fixed algebra $M_d(\mathbb C)$, $d\ge2$, and $P=|\psi\rangle\langle\psi|$ is pure. No auxiliary stage is added. We measure its tangent $i[K_S,P]$ with the Hilbert–Schmidt norm.

Define $q_d\in(1/2,1)$ as the unique solution
$$
(2q_d-1)\log\frac{(d-1)q_d}{1-q_d}=2,
\qquad
b_d=\frac{1-q_d}{d-1}.
\tag{5.2}
$$
The quantities
$$
u_d=2q_d-1,\qquad A_d=\sqrt{1-u_d^2},\qquad
V_d=\frac{A_d^2}{u_d^2}
=q_d(1-q_d)\log^2\frac{q_d}{b_d}
\tag{5.3}
$$
depend only on the stage dimension. The scalar $V_d$ is the maximum variance of the surprisal established by Reeb and Wolf [8, Theorem 8 and Remark 9]. Their Lemma 15 gives
$\frac14\log^2(d-1)<V_d<\frac14\log^2(d-1)+1$.
The native consequences require the own-trace convention and a separate equality analysis.

**Theorem 5.6 (Maximum native activity and its complete directions).** At every pure state of $M_d$,
$$
\max_S\|i[K_S,P]\|_{\rm HS}=\sqrt{2V_d}.
$$
The maximising families are exactly the maximal abelian algebras whose own probabilities are $q_d,b_d,\ldots,b_d$, up to permutation. Their velocities fill the entire pure-state tangent sphere of this radius. Every such fixed-family act remains maximising along its trajectory and has survival
$$
\operatorname{Tr}(PP_t)=1-A_d^2\sin^2(t/u_d).
$$
At any fixed extent $t$, these acts reach exactly the pure states having that overlap with $P$.

*Proof.* Let $p_i>0$ be the own eigenweights of a family, counted with their abstract multiplicities. The own-trace pairing gives
$$
\operatorname{Var}_P(K_S)
=\sum_ip_i(\log p_i)^2-
\left(\sum_ip_i\log p_i\right)^2
=:\mathcal V(p).
$$
Writing $\chi=(K_S-\langle K_S\rangle_P)\psi\perp\psi$, direct multiplication yields
$$
i[K_S,P]
=i\bigl(|\chi\rangle\langle\psi|-|\psi\rangle\langle\chi|\bigr),
\qquad
\|i[K_S,P]\|_{\rm HS}^2=2\|\chi\|^2=2\mathcal V(p).
$$
Zero own weights contribute nothing, consistently with the support logarithm.

An embedded family has the form
$\bigoplus_a(M_{n_a}\otimes I_{m_a})$, where $\sum_an_am_a=d$. Its own list has at most $\sum_an_a\le d$ entries. Conversely every $d$-entry probability list occurs as the own restriction of this same $P$ to a maximal abelian algebra: choose an orthonormal basis in which $\psi$ has the prescribed squared coordinate magnitudes. Maximising native speed therefore reduces exactly to maximising $\mathcal V$ over the $d$-coordinate probability simplex.

For completeness, the scalar extremum can be seen directly. Extend $p\log p$ and $p\log^2p$ continuously by zero. A maximum exists, and a boundary list cannot maximise: placing mass $\varepsilon$ in a zero coordinate changes the variance by $\varepsilon\log^2\varepsilon+O(\varepsilon|\log\varepsilon|)>0$. At an interior stationary point, putting $\ell_i=\log p_i$ and $m=\sum_ip_i\log p_i$, the multiplier equation is
$$
\ell_i^2+2(1-m)\ell_i-2m=\text{constant}.
$$
There are at most two distinct weights. The uniform list has zero variance. If the larger weight $a$ occurs twice, moving mass between those coordinates has second derivative $4(\log a+1-m)/a>0$, excluding a maximum. Thus the maximising list has one weight $q$ and $d-1$ equal smaller weights. With $L=\log((d-1)q/(1-q))>0$, its variance is $q(1-q)L^2$, whose derivative is $L(2-(2q-1)L)$. This is positive up to $q=1/2$; beyond that point, $(2q-1)L$ increases strictly from zero to infinity. Equation (5.2) gives the unique maximum and (5.3) its value.

<!-- keep 10 lines -->

For the upper bound set
$$
 a=\tfrac12\log(d-1),\qquad z=\operatorname{atanh}(u_d),\qquad u_d=\tanh z.
$$
Equation (5.2) becomes $(a+z)\tanh z=1$. Thus $a=\coth z-z$ and $V_d=1/u_d^2-1=(a+z)^2-1$. The function
$$
(1+z^2/2)\sinh z-z\cosh z
$$
vanishes at zero and has positive derivative $(z^2/2)\cosh z$. Hence $z\coth z<1+z^2/2$, and therefore $V_d-a^2=2z\coth z-z^2-1<1$. Testing the list with $q=1/2$ gives variance $a^2$, strictly below the unique maximum. The finite bound therefore remains valid even though individual logarithmic slopes can diverge near a vanishing own weight.

Equality also determines the family type. A maximising own density has $d$ positive eigenweights. Since the global state is pure, its own density in block $a$ has rank at most $\min(n_a,m_a)$, by the Schmidt decomposition of that block's vector. But
$$
\sum_a\min(n_a,m_a)\le\sum_an_am_a=d,
$$
with equality only if every $n_a=m_a=1$. Hence the maximising algebra must be maximal abelian. This step excludes treating an ambient multiplicity as an additional own weight.

Let $R=|e\rangle\langle e|$ be the unique large-weight minimal projection of such an algebra. Then
$$
K=\log b_d\,I+\Lambda_dR,\qquad
\Lambda_d=\log(q_d/b_d)=2/u_d,\qquad
\operatorname{Tr}(PR)=q_d.
\tag{5.4}
$$
Conversely Lemma 5.5 with $q=q_d$ completes every such $R$ to a maximal abelian algebra with the remaining own probabilities $b_d$. Although this slope has two eigenvalues, replacing the family by the binary algebra $\operatorname{alg}(I,R)$ would give own weights $q_d,1-q_d$, changing its gap for $d>2$.

Choose the phase of $e$ so that
$$
e=\sqrt{q_d}\psi+\sqrt{1-q_d}\eta,\qquad
\eta\perp\psi,\quad\|\eta\|=1.
$$
The centred tangent in Lemma 5.5 gives
$$
(K-\langle K\rangle_P)\psi
=\Lambda_d\sqrt{q_d(1-q_d)}\eta
=\sqrt{V_d}\eta.
$$
Every such $\eta$ is allowed. The velocities therefore fill the complete tangent sphere, including both signs of each direction.

The two phase amplitudes give
$$
F_d(t):=\operatorname{Tr}(PP_t)
=\left|q_de^{it\log q_d}+(1-q_d)e^{it\log b_d}\right|^2
=1-A_d^2\sin^2(t/u_d).
$$
Conjugating a maximising family by a unitary fixing $P$ conjugates its endpoint by that unitary. This stabiliser acts transitively on pure states of any specified overlap with $P$, proving the exact endpoint-shell claim. Finally, the family's own probabilities are constant along its act, by Proposition 1.14, while the maximum is independent of the current pure state. It remains maximising throughout. $\square$

The result gives exact invariant predictions without an oriented continuation. For a queried Hermitian reading $B$, the initial expectation derivatives over maximising acts fill
$$
\left[-2\sqrt{V_d\operatorname{Var}_P(B)},
\quad2\sqrt{V_d\operatorname{Var}_P(B)}\right].
$$
This follows by pairing $(I-P)B\psi$ with the full sphere of vectors $\chi$ above. A stabiliser-invariant reading $\alpha P+\beta(I-P)$, in contrast, has the common finite-extent value $\alpha F_d(t)+\beta(1-F_d(t))$. Maximum activity specifies a weight pattern and a survival curve, while leaving every tangent direction possible. Requiring the currently acting family to remain a maximiser does not resolve this ambiguity: every fixed maximising trajectory already satisfies that requirement.

Nor does replacing “activity” by “cost-gradient norm” resolve it. On the faithful own-density domain, the pure-state cost gradient is $[P,[P,K_S]]$. It has the same Hilbert–Schmidt norm as $i[K_S,P]$, but their Hilbert–Schmidt pairing is zero. The gradient changes the selected cost, while its native act preserves it. These are different vector fields. Moreover, every tangent norm invariant under the state's unitary stabiliser is proportional to the Hilbert–Schmidt norm, since that stabiliser is transitive on its unit sphere. The maximising directions are therefore unchanged by another such invariant norm; an oriented choice remains absent.

For a pure qubit, writing a binary family as $\operatorname{span}\{I,n\cdot\sigma\}$ and the state as $(I+r\cdot\sigma)/2$, put $u=|n\cdot r|$. Its speed squared is $2(1-u^2)\operatorname{atanh}^2u$. The maximising overlap satisfies $u\operatorname{atanh}u=1$, giving $u=0.8335565596\ldots$ and speed $0.9372607320\ldots$; the maximising families form an azimuthal circle. Its cost $\log2-H_{\mathrm{bin}}((1+u)/2)$ instead increases toward the inactive sharp endpoint. The logarithmic gap diverges on approach to that endpoint, whereas the actual state speed tends to zero and the exact zero-extended endpoint slope is zero. Maximum cost, maximum slope diameter, and maximum state activity are different mathematical questions.

### 5.6 Why no finite word minimises extent

Fix the same pure full matrix stage. For a finite native word with successive families and extents $(S_j,t_j)$, compute each slope in the state preceding that segment and define its accumulated absolute extent as
$$
L=\sum_{j=1}^N|t_j|.
$$
This counts only the intrinsic extents of Definition 1.24. Each successive family may be selected from the complete admitted class using the current state and desired endpoint. Switching contributes no separate term to $L$, and no additional stage is introduced.

**Resource convention for native words.** Own reference cost, act count, accumulated extent and the data specifying the controls are different quantities. A family includes its embedding, not merely its dimension or current own weights; a word also specifies the ordered choices and extents. The dimensions and preparations of added state factors are separate resource data; those data do not price the description or implementation of the selected operations. No finite coding precision, elementary gate set, switching charge or general autonomous-controller model is fixed by this account. When a particular construction represents a controller, its proved action and resources must be stated separately. Equality of the recorded costs, counts, extents and prepared factors therefore does not establish equality of control-description length or physical implementation cost.

In particular, the following optimisation concerns the extent sum alone. Restricting the available controls or adding an implementation charge defines a different optimisation problem; the present infimum makes no claim about its value. Nor is $L$ identified with a calibrated physical time. Let
$\vartheta(P,P')=\arccos\sqrt{\operatorname{Tr}(PP')}$
be the Fubini–Study angle between two pure conditions.

**Theorem 5.7 (Native extent infimum and finite-word nonattainment).** Over all finite native words joining $P$ to $P'$,
$$
\inf L=\frac{\vartheta(P,P')}{\sqrt{V_d}}.
\tag{5.5}
$$
For distinct endpoints no finite word attains this infimum. Coincident endpoints admit the empty word of extent zero. Every word also obeys
$$
\operatorname{Tr}(PP')\ge
\cos^2\!\left(\min\{\sqrt{V_d}L,\pi/2\}\right).
$$

*Proof.* On one fixed-family segment the projective speed of a vector representative is
$$
\|\dot\psi-\langle\psi,\dot\psi\rangle\psi\|
=\sqrt{\operatorname{Var}_P(K_S)}\le\sqrt{V_d}.
$$
The variance is constant throughout the segment. The endpoint angle is at most its integrated projective speed: differentiate
$\arccos|\langle\psi_0,\psi(t)\rangle|$ and apply Cauchy–Schwarz to the component of $\psi_0$ orthogonal to $\psi(t)$. On a segment the squared overlap is real analytic on a neighbourhood of the closed interval. A constant overlap gives constant angle. Otherwise the zero and unit overlaps form a finite set. Integrate between these points and take endpoint limits by continuity. Applying this on every segment and using the triangle inequality gives
$\vartheta(P,P')\le\sqrt{V_d}L$.
This proves the lower bound and the survival inequality.

For the matching upper infimum, write $\theta=\vartheta(P,P')>0$, and partition a projective geodesic into $N$ equal angles $\alpha=\theta/N<\arcsin A_d$. After choosing the target representative phase, vectors
$$
\psi_j=\cos(j\alpha)\psi_0+\sin(j\alpha)\eta,
\qquad \eta\perp\psi_0,\quad\|\eta\|=1,
$$
give such a partition, including an orthogonal target. By Theorem 5.6, at the positive extent
$$
t_N=u_d\arcsin\!\left(\frac{\sin(\theta/N)}{A_d}\right)
$$
a maximising act reaches every pure condition at angle $\alpha$ from its starting point. Choose its family so that the endpoint is exactly the next partition point. The resulting finite word reaches $P'$ exactly, and
$$
Nt_N\longrightarrow\frac{\theta u_d}{A_d}
=\frac{\theta}{\sqrt{V_d}}.
$$
The construction uses actual own logarithms at the successive states, not a substitute Hamiltonian or an assumed continuous feedback law.

The approach is quantitative. Expanding the sine and arcsine at zero gives
$$
Nt_N=\frac{\theta}{\sqrt{V_d}}
+\frac{\theta^3}{6V_d^{3/2}N^2}+O(N^{-4}).
$$
Thus each finite construction has a positive excess extent, tending to zero quadratically with its number of segments. The endpoints remain exact at every $N$; only the total extent approaches its infimum. This family of finite witnesses is sufficient for the metric statement and requires no assertion that an infinite switching process occurs.

An explicit short-segment choice confirms the endpoint assertion. For target vector $\cos\alpha\,\psi+\sin\alpha\,\eta_0$, put $z=e^{i\Lambda_dt_N}$,
$$
c_0=1-q_d+q_dz,\qquad
c_1=\sqrt{q_d(1-q_d)}(z-1),\qquad
\eta=e^{i(\arg c_0-\arg c_1)}\eta_0.
$$
These coefficients have magnitudes $\cos\alpha,\sin\alpha$. Taking $e=\sqrt{q_d}\psi+\sqrt{1-q_d}\eta$ in (5.4), and completing the maximal abelian algebra as in Theorem 5.6, sends $\psi$ exactly to the target up to scalar phase. There is no final approximation error to correct.

It remains to distinguish an infimum from an attained minimum. A submaximal segment has endpoint distance strictly below $\sqrt{V_d}|t|$ whenever $t\ne0$. For a maximal segment put $x=|t|/u_d$. Its distance is
$$
\delta(t)=\arcsin(A_d|\sin x|)<A_dx
=\sqrt{V_d}|t|\qquad(t\ne0).
$$
For $0<x\le\pi/2$, the derivative of $\arcsin(A_d\sin x)$ is strictly below $A_d$ away from zero, since $0<A_d<1$. For $x\ge\pi/2$, use
$\delta\le\arcsin A_d<A_d\pi/2\le A_dx$;
the middle inequality follows from strict convexity of $\arcsin$ below its endpoint chord. Every nonzero segment therefore satisfies a strict distance bound. A finite word joining distinct endpoints contains one, so its summed bound is strict after applying the triangle inequality. No such word attains (5.5). $\square$

Every word in this construction reaches the prescribed endpoint exactly. Increasing the number of acts reduces the excess extent. Figure III.3 shows why optimising that extent leaves the choice of a word open.

![A geodesic with a single curved act and a chain of short arcs joining the same endpoints, beside a plot of excess extent.](figures/extent.png)

*Figure III.3. The geodesic and successive native arcs are schematic. The graph uses $d=2$, $\vartheta=0.5$ radians and the exact $Nt_N$. Each doubling of $N$ eventually divides the excess by four.*

**Why the resource class must be fixed.** Start with $|0\rangle\langle0|\otimes I_m/m$, $m\ge2$, and put $P_\pm=(I\pm X)/2$. The family generated by $X\otimes I_m$ is balanced. Instead let the available commutative family have minimal projections $P_+\otimes I_m$ and $P_-\otimes |j\rangle\langle j|$ for $1\le j\le m$. Their own probabilities are $1/2$ and $1/(2m)$ repeated $m$ times. The embedded logarithm is $(-\log 2\,I-\log m\,P_-)\otimes I_m$. At extent $\pi/\log m$ the qubit reaches the orthogonal ray. The auxiliary remains independent and blank throughout, and the total stage cost stays $\log2$. Yet the acting family's capacity is $m+1$ and its cost is $\log(m+1)-\log2-(\log m)/2$. Thus across unrestricted extensions the infimum for this qubit task is zero. Lifting only the original qubit families preserves their original slopes. The fixed pure-stage optimisation in Theorem 5.7 and this enlargement concern different resources.

### 5.7 Reading ranges at fixed cost and extent

Fix the complete stage $M_2(\mathbb C)$. Write its current density, after a simultaneous change of coordinates, as

$$
\rho=\frac{I+rZ}{2},\qquad 0\le r\le1.
$$

The Pauli matrices refer only to coordinates on this stage. Put

$$
c(x)=\log2-H_{\mathrm{bin}}\!\left(\frac{1+x}{2}\right),\qquad 0\le x\le1,
$$

with $0\log0=0$. Thus the full stage has cost $c(r)$. A family's cost below is always the cost in its own algebra; a scalar algebra has own size one and cost zero. Families with the same generated algebra induce the same native action and are counted together.

**Theorem 5.8 (Complete fixed-cost one-act range on a two-level stage).** Consider every family on this stage whose current own cost is a specified number $c_0$, and give each family the same signed extent $t\in\mathbb R$.

1. Such a family exists exactly when $0\le c_0\le c(r)$. At $c_0=0$ and at $c_0=c(r)$, every such native act fixes $\rho$. In particular, the blank state $r=0$ admits only cost zero and is stationary under every native act.

2. Suppose $r>0$ and $0<c_0<c(r)$. There is a unique $\mu\in(0,r)$ with $c(\mu)=c_0$. Define

$$
m=\frac\mu r,\qquad A=\sqrt{1-m^2},\qquad
\kappa=\log\frac{1+\mu}{1-\mu},\qquad
\theta=\kappa t,
$$
$$
\zeta=m^2+(1-m^2)\cos\theta,\qquad
R=r\sqrt{1-\zeta^2}.
$$

Every family of this cost is a binary algebra generated by

$$
G_\phi=mZ+A(\cos\phi\,X+\sin\phi\,Y),\qquad \phi\in\mathbb R,
$$

up to replacing its generator by its negative. Its two own weights are $(1+\mu)/2,(1-\mu)/2$. At the specified extent the complete set of output Bloch vectors is the circle

$$
\bigl\{(R\cos\alpha,R\sin\alpha,r\zeta):\alpha\in\mathbb R\bigr\}.
\tag{5.6}
$$

For any fixed self-adjoint reader

$$
B=b_0I+b_xX+b_yY+b_zZ,\qquad
|b_\perp|=\sqrt{b_x^2+b_y^2},
$$

the exact attained expectation interval is

$$
b_0+r b_z\zeta-|b_\perp|R
\ \le\ \operatorname{Tr}(\rho_t B)\ \le\
b_0+r b_z\zeta+|b_\perp|R.
\tag{5.7}
$$

3. In the interior-cost case the output state is unique exactly when $\kappa t\in2\pi\mathbb Z$, in which case it equals the initial state. A specified reader expectation is unique exactly when this recurrence holds or $b_x=b_y=0$.

*Proof.* First classify the unital $^*$-subalgebras of $M_2$. A nonscalar one contains a nonscalar self-adjoint element and hence a rank-one spectral projection $P$. If all its elements commute with $P$, it is exactly $\operatorname{alg}(I,P)$. Otherwise, compressing an element between $P$ and $I-P$ produces a nonzero off-diagonal matrix unit; that unit, its adjoint and the two projections generate $M_2$. Thus the only possibilities are the scalars, a binary maximal abelian algebra, and the full algebra.

The scalar and full algebras have costs zero and $c(r)$, respectively. Both fix the state: their slopes are scalar or functions of $\rho$. Write a binary generator as $G=n\cdot\sigma$, where $|n|=1$. Its expectation is $rn_z$; replacing $G$ by $-G$ changes neither the algebra nor its slope, and permits $rn_z=\mu\ge0$. Lemma 1.26 gives its own weights $(1\pm\mu)/2$, so its cost is $c(\mu)$, with $0\le\mu\le r$. The function $c$ is continuous and strictly increasing: for $0<x<1$,

$$
c'(x)=\frac12\log\frac{1+x}{1-x}>0.
$$

Consequently all costs in $[0,c(r)]$ occur, no others occur, and an interior cost fixes the unique $\mu\in(0,r)$. Every family at that cost must be binary, with $n_z=m$; these are exactly the displayed $G_\phi$.

For interior cost, Lemma 1.26 gives, modulo a scalar phase,

$$
U_\phi(t)=\cos(\theta/2)I+i\sin(\theta/2)G_\phi.
$$

Multiplication gives the output Bloch vector

$$
\begin{aligned}
x_\phi&=rA\{m(1-\cos\theta)\cos\phi-\sin\theta\sin\phi\},\\
y_\phi&=rA\{m(1-\cos\theta)\sin\phi+\sin\theta\cos\phi\},\\
z_\phi&=r\{m^2+(1-m^2)\cos\theta\}=r\zeta.
\end{aligned}
$$

The transverse pair is a rotation through $\phi$ of the fixed vector
$rA(m(1-\cos\theta),\sin\theta)$. Its length squared equals $r^2(1-\zeta^2)$. It therefore fills the entire circle (5.6), including the degenerate radius-zero case. Taking its scalar product with $(b_x,b_y)$ proves (5.7), including both endpoint attainments and every intermediate value.

Since $0<m<1$, one has $-1<2m^2-1\le\zeta\le1$. Thus $R=0$ exactly when $\zeta=1$, or equivalently $\theta\in2\pi\mathbb Z$. At those extents the output is $\rho$; otherwise the circle has positive radius. Formula (5.7) proves the reader uniqueness criterion.

At cost zero, a binary family has $\mu=0$, so Lemma 1.26 gives a scalar slope and stationary action. At the upper cost, it has $\mu=r$, so its generator commutes with $\rho$; the full algebra is also stationary. When $r=\mu=1$, the exact supported logarithm is zero. No divergent limiting expression for $\kappa$ is used at that endpoint. Finally, when $r=0$, all three algebra types have cost zero and their native acts fix $I/2$. This proves all boundary clauses. $\square$

<!-- keep 30 lines -->

![Admissible axes on a cone, the resulting latitude of output states and the interval projected onto a reader.](figures/latitude.png)

*Figure III.4. Fixing the cost fixes the tilt of the binary axis. At fixed extent the possible outputs have height $r\zeta$ and radius $R$. Projection along the transverse reader gives the full interval about $b_0+r b_z\zeta$, with half-width $|b_\perp|R$.*

For the effect $Q=(I+q\cdot\sigma)/2$, $|q|\le1$, (5.7) reads

$$
\frac{1+r q_z\zeta}{2}-\frac{|q_\perp|R}{2}
\ \le p_Q\le\
\frac{1+r q_z\zeta}{2}+\frac{|q_\perp|R}{2}.
$$

An arbitrary effect $E=e_0I+e\cdot\sigma$, with $0\le e_0\pm|e|\le1$, is covered by (5.7) itself; trace-one effects are not required. The midpoint and half-width are the minimax estimate and error of Theorem 5.4. A unique diagonal reading can change from its initial value even when the output state remains ambiguous. It is therefore useful to distinguish identification of a particular reading from selection of a family or a complete next state.

For a transverse trace-one effect, the probability interval has width $|q_\perp|R$. At interior cost,

$$
|q_\perp|R
=|q_\perp|r\kappa\sqrt{1-m^2}\,|t|+O(|t|^3)
\qquad (t\longrightarrow0).
$$

Indeed $\zeta=1-(1-m^2)\kappa^2t^2/2+O(t^4)$. Thus any reader with a nonzero transverse component has a strictly positive range for all sufficiently small nonzero extents. Matching the complete current two-level state, own cost and extent does not even give a positive short-extent threshold below which all such predictions coincide.

This is a range theorem, not a probability distribution over families. No weighting of the azimuths, maximising policy or actual extent is selected. It identifies exactly which readings survive the entire specified compatible class and quantifies the others. In a larger stage the class must be stated again: embedding these acts gives valid alternatives, but cannot establish completeness of the larger class.

## 6. What the available actions determine

Even a sharp range leaves the next reading undecided when the range has positive width. We first exhibit that failure, then determine when an act can start, when orders agree and when a common observable law survives a choice of generator.

### 6.1 Available acts and the next reading

Definition 1.24 constructs the action of a selected family and extent; Proposition 1.25 proves its unique global single-family solution on every finite stage, including mixed and singular states. Neither selects the family or extent. This distinction survives enrichment of the current state by records, readers and derived structures. The state-only covariance obstruction of Theorem 4.1 can disappear when an oriented reader is included, yet several covariant rules can then be defined. Definability alone does not identify which rule governs occurrence.

Let $x$ contain the complete current configuration on a finite stage $\mathcal M$. This includes its own density $\rho_x$, all specified families and readers, available records and any common realised finite history. Include all derived own densities, costs and native action maps. Call this the *present structure*. It excludes a symbol already naming the next family and extent. If those are included, the constructed action fixes their next state.

For a native act $a=(S,t)$, write
$$
\Phi_a(\rho_x)=
e^{itK_S(\rho_x)}\rho_xe^{-itK_S(\rho_x)}.
$$
For a reader $Q=Q^*\in\mathcal M$, the next expectation is $\operatorname{tr}_{\mathcal M}(\Phi_a(\rho_x)Q)$. The own trace counts each simple block once. On a full matrix stage it equals $\operatorname{Tr}$. For the ambient trace, put $U_a=e^{itK_S(\rho_x)}$ and use the representative $\Omega_x$ of Definition 1.2. The same reading is then $\operatorname{Tr}(U_a\Omega_x U_a^* Q)$.

Let $\mathcal A_x$ be the acts compatible with the stated configuration and existing constraints. Without a further restriction, the construction in Definition 1.24 is defined for every family on the finite stage and every real extent. Studying this possibility set does not assert that all its members occur or assign probabilities to them.

**Theorem 6.1 (Non-entailment of a designated next reading).** Suppose $a,b\in\mathcal A_{x_0}$, and a fixed Hermitian reading $Q$ satisfies
$$
\operatorname{tr}_{\mathcal M}\!\left[\Phi_a(\rho_{x_0})Q\right]
\ne
\operatorname{tr}_{\mathcal M}\!\left[\Phi_b(\rho_{x_0})Q\right].
$$
Then there are two extensions of the same present structure, differing only in which compatible next act is designated, with different next $Q$ expectations. Both are actions of Definition 1.24. Holding the complete current density and common realised history fixed therefore does not entail this next reading.

More generally, assume a lawful default policy $d(x)\in\mathcal A_x$ exists throughout the configuration domain. The two choices extend to total deterministic lawful policies agreeing away from $x_0$. This assertion requires no covariance or regularity of the policies.

*Proof.* In one extension interpret the additional next-act symbol as $a$ at $x_0$, and in the other as $b$. Every object and relation in the present structure retains its interpretation. Each successor is exactly the state given by its constructed native action. A uniquely entailed next expectation would have to agree in both extensions, contradicting the displayed inequality.

For total policies, override $d$ at $x_0$ by $a$ or $b$, leaving it unchanged elsewhere. Every choice remains lawful. In the unrestricted native class, the full-stage family at extent zero supplies a lawful default at every configuration. A common realised word ending at $x_0$ can be prefixed to either continuation. At each subsequent step its own logarithm is recomputed from its actual current state. Each unitary step preserves the spectrum in every central block of the stage. For a cut $\pi$ of a one-block family $S$, Theorem 1.23 gives
$$
 \sum_{i\in\pi}\Delta c_i+\Delta C_\pi=\Delta c_S.
$$
An act internal to $S$ preserves its spectrum and makes the right side zero. If an act couples $S$ to an exterior factor, the complete tensor balance includes that factor as in Proposition 3.9. $\square$

**Why the trace matters.** Consider $M_2\oplus(M_2\otimes I_2)$, writing each abstract block once. Let $|+\rangle=(|0\rangle+|1\rangle)/\sqrt2$. Put $P_0=|0\rangle\langle0|$, $P_+=|+\rangle\langle+|$ and
$$
 \rho_x=\tfrac12(P_0\oplus P_0),\qquad Q=P_0\oplus P_0.
$$
Take the two binary families generated separately by $P_+\oplus0$ and $0\oplus P_+$. Each projection has probability $1/4$. At extent $\pi/\log3$ the corresponding reflection flips the first or the second qubit block. Either way $Q$ has probability $1/2$. Applying the ambient trace directly to the embedded own density would count the second block twice and give $1$ and $1/2$, a spurious separation. In the ambient representative the density in that block is divided by two.

The separating hypothesis of Theorem 6.1 must therefore be checked on the actual readings. Even when two acts give different predictions, the configuration may admit an internal selector.

The next-act ambiguity has a small native witness. On a cell take $\rho=(I+Z)/2$ and the available distinctions $g_\pm=(Z\pm X)/\sqrt2$. Both have own weights $q_\pm=(1\pm1/\sqrt2)/2$. Their intrinsic slopes are $K_\pm=aI+bg_\pm$, where $b=\tfrac12\log(q_+/q_-)>0$. The binary-family formula Lemma 1.26 gives, for the same comparison effect,
$$
\operatorname{Tr}\!\left[e^{itK_\pm}\rho e^{-itK_\pm}\frac{I+Y}{2}\right]
=\frac{1\pm\sin(2bt)/\sqrt2}{2}.
$$
The two permitted acts have identical own costs and slope spectra but different future readings. Conjugation by $Z$ exchanges their families while fixing the initial state and their unordered availability set, so those data have no equivariant choice of one family. Including an oriented $Y$-test as additional data can remove that symmetry; the native construction still does not specify which act to choose as a function of it. A realised conditional protocol can supply that connection.

The same phase ambiguity has a pure-state witness with a nontrivial cut ledger. On $M_2\otimes M_2$, start from $\Omega=|00\rangle\langle00|$ and put
$$
Z_0=Z\otimes I,\qquad Y_0=Y\otimes X,\qquad
g_\pm=\frac{Z\otimes I\pm X\otimes X}{\sqrt2},
\qquad Q=\frac{I+Y_0}{2}.
$$
The two summands in each $g_\pm$ anticommute and square to identity, so $g_\pm$ are distinctions. Each has expectation $m=1/\sqrt2$. Lemma 1.26 gives the own weights $u_\pm=(1\pm m)/2$ and slopes $K_\pm=aI+bg_\pm$, with $b=\tfrac12\log(u_+/u_-)>0$. The slopes have identical spectra and the families identical costs. At the same extent $t$, put $\theta=bt$. The orbit formula in Lemma 1.26 gives, up to the same scalar phase,
$$
|\psi_\pm(t)\rangle
=\left(\cos\theta+\frac{i}{\sqrt2}\sin\theta\right)|00\rangle
\ \pm\frac{i}{\sqrt2}\sin\theta\,|11\rangle.
$$
Since $Y_0|00\rangle=i|11\rangle$ and $Y_0|11\rangle=-i|00\rangle$, the fixed reader gives
$$
\langle\psi_\pm(t)|Q|\psi_\pm(t)\rangle
=\frac{1\pm\sin(2bt)/\sqrt2}{2}.
$$
At the common positive extent $t_*=\pi/(4b)$, the probability difference is $1/\sqrt2$. The reader algebra $\operatorname{alg}(I,Y_0)$ is abelian and is its own density boundary, including at the common blank reference on that family. The queried event is held fixed in both alternatives.

Both one-cell marginals have eigenvalues $1-r,r$, with $r=\sin^2\theta/2$. Thus, writing $h=H_{\mathrm{bin}}(r)$, the entire cut account is identical in the two continuations:
$$
c_{AB}=2\log2,\qquad
c_A+c_B=2\log2-2h,\qquad C_{(A,B)}=2h.
$$
Both acts are internal to $AB$, so UPR holds on that cut throughout. Equal family cost, slope spectrum, extent, marginal costs and correlation amount leave the phase read by $Q$ open.

To see why the parent matters, let the same $g_+$ act on $AE$ in $|000\rangle_{ABE}$ and keep $B$ untouched. At $bt=\pi/2$ the two occupied amplitudes on $AE$ have equal modulus, so $A$ and $E$ are both blank. On $A:B$ we have $\Delta c_A=-\log2$ and $\Delta c_B=\Delta I(A:B)=0$, so the sum is $\Delta c_{AB}=-\log2$. On the full cut the remaining terms are $\Delta c_E=-\log2$ and $\Delta I(AB:E)=2\log2$, restoring the zero sum.

The difference is not removed by a gauge relabelling that keeps the reader fixed. Any automorphism preserving the current state and $Q$, and transporting one act to the other, would preserve their next trace pairing: own densities and support functional calculus are covariant. The unequal pairings exclude such an automorphism. Conjugation by $Z_0$ does exchange $g_+$ and $g_-$, and preserves $\Omega$ and the unordered family set. But it also sends $Q$ to $I-Q$. Rotating the reader together with the act compares relabelled events, not the same oriented event.

Conversely, enriched oriented data can support more than one covariant choice. Since $iZ_0Y_0=X\otimes X$,
$$
g_\pm=(Z_0\pm iZ_0Y_0)/\sqrt2
$$
are two covariant expressions in the same $Z_0,Y_0$ data. More generally these formulas define two distinctions whenever the supplied self-adjoint involutions anticommute; joint conjugation carries each expression to its corresponding conjugate. The existence of both rules is compatible with their different predictions. Declaring one expression to be the actual next choice would add an occurrence prescription. The counterexample itself makes no such declaration.

Fixing the family still leaves extent selection. On two cells take
$$
|\psi\rangle=\sqrt{4/5}|00\rangle+\sqrt{1/5}|11\rangle,
\qquad E=\frac{I+X\otimes X}{2},
$$
and use the first-cell family in both alternatives. Its own density has weights $4/5,1/5$. The native unitary multiplies the two occupied amplitudes by phases whose difference is $t\log4$, so
$$
p_E(t)=\frac12+\frac25\cos(t\log4).
$$
The positive extents $\pi/\log4$ and $2\pi/\log4$ therefore give probabilities $1/10$ and $9/10$ for the same projective event. Both preserve the complete pure cost $2\log2$, the two marginal spectra and their correlation cost. This witness isolates the missing extent designation without changing the family or reader. The second act returns the state after a full relative-phase period; a positive extent need not produce a changed endpoint.

For a configuration with $\mathcal A_x\ne\varnothing$ define the compatible reading set
$$
\mathcal P_Q(x)=
\{\operatorname{tr}_{\mathcal M}[\Phi_a(\rho_x)Q]:a\in\mathcal A_x\}.
$$
The next reading is independent of selection exactly when this set is a singleton. Two distinct members give Theorem 6.1. If $\mathcal A_x$ is empty, the constraints admit no continuation and give no prediction. For a nonempty menu, the next density is fixed exactly when the reading set is a singleton for each member of a Hermitian basis. Several distinct acts may still yield that same density, so determining the successor is weaker than selecting the act.

For an effect $Q$ and a nonempty menu, let $\ell=\inf\mathcal P_Q(x)$ and $u=\sup\mathcal P_Q(x)$. The bounded-set minimax clause of Theorem 5.4 gives the midpoint prediction $(\ell+u)/2$, with error $(u-\ell)/2$. The compatible set need not be an interval or attain its extrema. This is a bound over compatible choices, not a probability law over them. Theorems 5.3 and 5.4 supply the complete spectral invariants and sharp reading intervals when all finite native words are considered.

Finally, inserting a zero-extent act anywhere in a word leaves its endpoint unchanged. Every following restriction and recomputed slope sees the same state. Repeated insertion gives arbitrarily different formal word lengths with that endpoint. These insertions do not create registered clock ticks: changing a counter would cease to be an identity action on the complete stage. Formal depth therefore does not determine physical time.

The permitted positive conclusions are conditional native evolution, encoded record relations, invariant readings and sharp ranges. A stronger actual-process conclusion must exclude the competing continuations by consequences already entailed by the given relations. A uniquely defined optimiser or reconstruction is insufficient unless its identification with next occurrence is also established.

### 6.2 Accessible binary activation

Existence of an active family, departure of a ready apparatus, correct recording, and selection of the actual act are distinct questions. The following tests separate them on a complete full matrix stage. Let $\rho$ be its density and $\mathcal A\subseteq B(H)$ a declared unital accessible algebra. Availability of every binary subfamily of $\mathcal A$ is a hypothesis about this menu; knowledge of the abstract density does not provide an internal reader with tomographic access or with every operator constructed from it.

**Theorem 6.2 (Binary activation and its exceptional case).** For a nonzero proper projection $P$, put $p=\operatorname{Tr}(\rho P)$. Its binary native family is active exactly when
$$
0<p<1,\qquad p\ne\tfrac12,\qquad [P,\rho]\ne0.
$$
Write $\mathcal A\cong\bigoplus_a(M_{d_a}\otimes I_{m_a})$, with minimal central projections $Z_a$. Discard only blocks with $w_a=\operatorname{Tr}(\rho Z_a)=0$, and let
$$
\mathcal A_{\rm eff}=\bigoplus_{w_a>0}M_{d_a},\qquad
n_{\rm eff}=\sum_{w_a>0}d_a,
$$
with own density $\rho_{\rm eff}=\bigoplus_{w_a>0}\rho_a$. Some binary subfamily in $\mathcal A$ is active if and only if
$$
[\rho,\mathcal A]\ne0
\quad\hbox{and}\quad
\neg\bigl(n_{\rm eff}=2\ \hbox{and}\ \rho_{\rm eff}=I_{\rm eff}/2\bigr).
$$
Here $n_{\rm eff}$ is own capacity, not ambient dimension, algebra vector-space dimension, or the rank of $\rho_{\rm eff}$ within its matrix blocks.

*Proof.* For $0<p<1$, the actual own logarithm is
$$
K_P=\log(1-p)I+\log\frac p{1-p}\,P.
$$
Thus $[K_P,\rho]=\log[p/(1-p)][P,\rho]$. At weights zero or one, positivity confines $\rho$ to the corresponding projection; the supported logarithm is zero. This proves the first assertion. Positivity also gives $\rho Z_a=Z_a\rho=0$ for a discarded central block.

If $[\rho,\mathcal A]=0$, every candidate slope commutes with $\rho$. In the exceptional case the effective algebra is $M_2$ or $\mathbb C\oplus\mathbb C$; every projection has reading zero, one half, or one, so every binary act is inactive.

Conversely, suppose every binary act is inactive. At $p=0$ Lemma 1.4 gives $P\rho=\rho P=0$, and at $p=1$ it gives the same identity for $I-P$. Together with the interior criterion, every projection with $p\ne1/2$ therefore commutes with $\rho$. In a matrix block $M_{d_a}$, $d_a\ge2$, primitive projections have reading $v^*\rho_av$ on unit vectors. Unless this quadratic function is identically one half, the projections with reading unequal to one half are dense: a nonzero quadratic form cannot vanish on an open set of unit vectors. Continuity makes every primitive projection commute with $\rho$; their linear span is the entire matrix block. When $n_{\rm eff}\ge3$, the average reading $w_a/d_a<1/2$ in every such block, so this argument applies. Scalar blocks with weights unequal to one half commute as well. At most one scalar block of weight one half can remain; its identity is the effective identity minus the other block identities, so it too commutes. Two such scalar blocks would exhaust the probability and give the excluded capacity two. For $n_{\rm eff}=1$ commutation is automatic. For nonexceptional capacity two, either the $M_2$ primitive reading is nonconstant or both scalar-block weights differ from one half. The same arguments apply. Thus, outside the stated exception, inactivity forces $[\rho,\mathcal A]=0$. $\square$

For a maximally entangled pair of qubits, the complete state fails to commute with its local $M_2$ algebra, but every local binary family is balanced and inactive. For a maximally entangled pair of qutrits, a local rank-one projection has weight $1/3$ and is active. Its full local $M_3$ family is nevertheless inactive because its own density is tracial. Inactivity of a full family cannot be transferred to all its proper subfamilies.

**Theorem 6.3 (Constructive activation and paired successors).** If $\rho\in\mathcal A$, an active binary subfamily exists exactly when $\rho$ is noncentral in $\mathcal A$. Given a Hermitian $R\in\mathcal A$ with $[R,\rho]\ne0$, one can construct two such families from the same present data with equal own weights, cost and positive reflection extent, yet different fixed-reader predictions.

*Proof.* Centrality makes every candidate inactive. Otherwise choose an upper spectral cut $P$ of $\rho$ with $[P,R]\ne0$. Such a cut exists because the upper cuts generate the spectral algebra. Put
$$
B=PR(I-P)+(I-P)RP,\qquad J=2P-I,
\qquad P(u)=e^{iuB}Pe^{-iuB}.
$$
All these operators lie in $\mathcal A$. One has $JBJ=-B$, $J\rho J=\rho$, and $[B,\rho]\ne0$. In a density eigenbasis, with $h$ above and $l$ below the spectral gap,
$$
p'(0)=0,\qquad
p''(0)=-2\sum_{h,l}(\lambda_h-\lambda_l)|R_{hl}|^2<0,
\quad p(u)=\operatorname{Tr}(\rho P(u)).
$$
Also $\frac{d}{du}[\rho,P(u)]|_0=i[\rho,[B,P]]\ne0$. Therefore every sufficiently small positive $u$ gives $0<p(u)<1$, $p(u)\ne1/2$, and $[\rho,P(u)]\ne0$: strict decrease deals also with the initial weights one or one half. Apply Theorem 6.2.

Set $P_\pm=P(\pm u)$. Parity gives $P_-=JP_+J$, so their weights agree. At
$$
\tau=\frac\pi{|\log[p(u)/(1-p(u))]|}
$$
their actual native unitaries are scalar phases times $2P_\pm-I=e^{\pm2iuB}J$. Hence
$$
\rho_\pm=e^{\pm2iuB}\rho e^{\mp2iuB},\qquad
\rho_+-\rho_-=4iu[B,\rho]+O(u^3).
$$
For $T=i[B,\rho]\ne0$, the present-data effect $E=(I+T/\|T\|_\infty)/2$ obeys
$$
\operatorname{Tr}E(\rho_+-\rho_-)
=\frac{2u\operatorname{Tr}(T^2)}{\|T\|_\infty}+O(u^3)>0
$$
for sufficiently small positive $u$. $\square$

The exponential defining $P(u)$ constructs a candidate projection; it is not an uncounted physical preparation or a claim that $B$ is a native slope. The state-containing hypothesis is substantive: $\rho=(I+rZ)/2$, $0<r<1$, does not commute with $\operatorname{alg}(I,X)$, but that algebra's only binary family is balanced. Adjoining $\rho$ changes the access hypothesis. Moreover, the full state-containing algebra is itself inactive. In its ambient blocks $\rho=\bigoplus_a(r_a\otimes I_{m_a})$, its represented own density has blocks $m_ar_a\otimes I_{m_a}$; its logarithm commutes with $\rho$.

For an exact mixed-state instance, take $\rho=(I+Z/2)/2$, $R=X$, and $u=\pi/8$. The two involutions are $(Z\pm Y)/\sqrt2$, both with mean $1/(2\sqrt2)$. Their equal native reflection extents give $\rho_\pm=(I\pm Y/2)/2$, so the same present-derived effect $(I+Y)/2$ has probabilities $3/4$ and $1/4$. Activation has been constructed; its orientation has not been selected as an occurrence law.

### 6.3 Readiness and the recording contract

**Theorem 6.4 (Departure from an occupied ready subspace).** Let $Q$ be a projection with $Q\rho=\rho$, and define $L_Q(X)=(I-Q)X\sqrt\rho$. For a binary candidate $P$ with $0<p=\operatorname{Tr}(\rho P)<1$, let $\Delta=\log[p/(1-p)]$. Its actual native escape probability is
$$
\operatorname{Tr}[(I-Q)U_P(t)\rho U_P(t)^*]
=4\sin^2(t\Delta/2)\|L_Q(P)\|_{\rm HS}^2.
$$
Some binary family in $\mathcal A$ leaves readiness at some positive extent if and only if $L_Q$ is nonzero on $\mathcal A$ and the balanced effective-capacity-two exception of Theorem 6.2 does not hold. The ready projection need not belong to $\mathcal A$.

*Proof.* Modulo a scalar phase,
$U_P(t)=\cos(t\Delta/2)I+i\sin(t\Delta/2)(2P-I)$.
Since $Q\sqrt\rho=\sqrt\rho$, multiplication on the left by $I-Q$ leaves $2i\sin(t\Delta/2)L_Q(P)$; its squared Hilbert–Schmidt norm gives the probability. Endpoint weights zero or one give $P\sqrt\rho=0$ or $\sqrt\rho$, hence no escape. To prove the classification, replace the commutator map in the dense-projector proof of Theorem 6.2 by the continuous linear map $L_Q$. Inactivity of every binary departure gives $L_Q(P)=0$ for every projection of weight unequal to one half. That proof then applies because $L_Q(I_{\rm eff})=0$ and $Z_a\sqrt\rho=0$ on discarded blocks. Outside the exception, it gives $L_Q(\mathcal A)=0$, establishing the contrapositive. $\square$

Global activity can be confined to a source while its apparatus remains ready. Even $[Q,X]\ne0$ is insufficient for departure if $X$ couples only unoccupied directions. Theorem 6.4 tests the occupied support; departure still need not encode the intended source label.

**Proposition 6.5 (Correct labels and input overlap).** Let $\rho_h$ be normalised complete conditional input states, with $\pi_h>0$ and $\sum_h\pi_h=1$. Include all auxiliaries and set $\rho=\sum_h\pi_h\rho_h$. For mutually orthogonal prescribed pointer projections $R_h$, one common unitary $U$ records every label correctly exactly when
$$
(I-R_h)U\sqrt{\rho_h}=0\qquad\hbox{for all }h.
$$
For the actual binary native act, compute $p=\operatorname{Tr}(\rho P)$ from the unread mixture. At $p\in(0,1)\setminus\{1/2\}$ and its first reflection extent, the test is
$$
(I-R_h)(2P-I)\sqrt{\rho_h}=0\qquad\hbox{for all }h.
$$
Any common unitary achieving the specified exact labels requires $\operatorname{Tr}(\rho_h\rho_k)=0$ for $h\ne k$.

*Proof.* The total failure probability is
$$
\sum_h\pi_h[1-\operatorname{Tr}(R_hU\rho_hU^*)]
=\sum_h\pi_h\|(I-R_h)U\sqrt{\rho_h}\|_{\rm HS}^2.
$$
Every summand is nonnegative and every prior is positive, proving the first equivalence. The native reflection is a common scalar phase times $2P-I$, giving the second. Correct outputs have orthogonal supports, so cyclicity yields
$\operatorname{Tr}(\rho_h\rho_k)=\operatorname{Tr}[(U\rho_hU^*)(U\rho_kU^*)]=0$.
For positive matrices this is equivalent to orthogonal input supports, since the overlap is $\|\sqrt{\rho_h}\sqrt{\rho_k}\|_{\rm HS}^2$. $\square$

An identical independent auxiliary $\sigma$ multiplies source overlaps by $\operatorname{Tr}(\sigma^2)>0$; it cannot remove them. A label-dependent auxiliary may already contain the distinguishing record and changes the complete inputs. Orthogonal inputs alone do not establish availability of an appropriate binary family, pointer capacity or extent. Proposition 6.5 requires correct label support, not nondemolition preservation of the source or permanent archive retention. A conditional query also does not authorise replacing the common unread-state native generator by separately normalised branch generators.

### 6.4 Covariance and an independently ready apparatus

**Proposition 6.6 (State-and-cut selection obstruction).** Suppose a deterministic Hermitian generator is selected from only the complete density and a named tensor cut, covariantly under all local changes of basis. At a product state $\rho=\bigotimes_i\rho_i$, it lies in
$$
\bigotimes_i\operatorname{alg}(I_i,\rho_i)
$$
and commutes with $\rho$. Now let the apparatus $R$ be one named factor of the cut, so that local changes of basis include the full unitary group on $R$. Write $S$ for all remaining factors. For an input $\sigma_S\otimes P_R$ with arbitrary joint state $\sigma_S$ and rank-one ready projection $P_R$, the selected generator has the form
$$
K=K_1\otimes P_R+K_0\otimes(I-P_R).
$$
Its frozen act leaves $R$ exactly ready and uncorrelated. The same assertions hold for a covariantly selected native family. They persist under finite recomputation provided the rule at each step uses only the current density and the same named cut and is covariant under the stated local changes of basis.

*Proof.* Each local unitary commuting with $\rho_i$ fixes the product input and its cut. Covariance forces $K$ to commute with all those unitaries. Their commutant is the spectral algebra $\operatorname{alg}(I_i,\rho_i)$, including degenerate and zero eigenspaces. Intersecting these conditions over factors gives the tensor algebra displayed above. For the apparatus assertion, every $I_S\otimes V_R$ with $V_RP_RV_R^*=P_R$ is an allowed symmetry. Such $V_R$ act by a phase on the ready line and arbitrarily on its orthogonal complement. Their commutant is $\operatorname{span}(P_R,I-P_R)$, giving the block form. Thus
$$
e^{itK}(\sigma\otimes P_R)e^{-itK}
=(e^{itK_1}\sigma e^{-itK_1})\otimes P_R.
$$
A selected family's own density and supported logarithm transport covariantly, so the same argument applies to its actual native slope. The updated input has the same product form with the same $P_R$. Reapplying covariance at each step proves the finite assertion by induction. $\square$

**Why the choice of cut matters.** Suppose instead that $R_1,R_2$ are separately named qubits. Give their joint apparatus the pure ready vector
$$
 |\psi_R\rangle=\sqrt{4/5}|00\rangle+\sqrt{1/5}|11\rangle
$$
independently of $S$. Selecting the full $R_1$ family is covariant under separate basis changes on the named factors. The logarithmic gap is $\log4$, so at extent $\pi/\log4$ the relative phase changes by $\pi$. The probability of the original ready projection is now $(4/5-1/5)^2=9/25$. The finer cut permits this rule because its local symmetry group need only act separately on $R_1$ and $R_2$. The example concerns departure from readiness. The apparatus remains independent of $S$.

For continuous feedback, the corresponding invariant-manifold argument requires a well-posed evolution with uniqueness. A zero initial tangent alone cannot guarantee confinement. Extra present interaction relations, pointer orientations or actual conditional records can break the stabiliser. Equivariantly calculated scores from unchanged inputs cannot do so. The obstruction concerns this input class, rather than all relational dynamics. Theorem 6.3 shows how additional noncommuting relations can enable activity while still leaving alternatives.

### 6.5 When the order of acts is immaterial

Some families can be used in any order without changing the final readings. This is a property to prove for the families in question. It does not follow merely from each act preserving its own density, because another act can change that density before the family acts again.

**Theorem 6.7 (Confluence of commuting or nested native families).** Fix family algebras $\mathcal A_{S_1},\ldots,\mathcal A_{S_m}$ on a full matrix stage. Suppose that every pair commutes elementwise or is comparable by inclusion. Then every finite native word, with each slope recomputed in the state preceding its act, depends only on the total extent assigned to each family. Order and subdivision do not matter. The initial state can be mixed or singular, with the exact zero extension in Definition 1.2.

If the family algebras are mutually commuting, the stronger conclusion holds that all their own densities and slopes remain equal to their initial values. Writing $K_j=K_{S_j}(\Omega)$, the final state is then
$$
\Omega_{\boldsymbol t}
=\exp\!\left(i\sum_j t_jK_j\right)\Omega
 \exp\!\left(-i\sum_j t_jK_j\right),
$$
where $t_j$ is the total extent assigned to family $j$. This frozen-initial-slope formula is asserted only for mutually commuting algebras. Commutation of initial slope matrices alone does not imply recomputed confluence.

*Proof.* For the order and subdivision statement apply the finite-word confluence theorem [2, Corollary 6.6]. Its hypotheses hold for the specified algebras at every input. For mutually commuting algebras the other acts fix each restriction, and Proposition 1.25 fixes the acting restriction. Thus no slope changes, and the commuting exponentials combine as displayed. $\square$

Nested families need not retain each other's density matrices. For example, take the diagonal algebra inside $M_2$ and
$$
\Omega=\begin{pmatrix}2/3&1/6\\1/6&1/3\end{pmatrix}.
$$
The full-stage native act is stationary; the diagonal act changes its coherence. Their recomputed state maps commute, but the two initial slopes $\operatorname{diag}(\log(2/3),\log(1/3))$ and $\log\Omega$ do not commute. In fact $[\log\Omega,[K_{\rm diag},\Omega]]\ne0$, so the frozen exponential of their initial-slope sum does not generally give the diagonal-only trajectory. Order independence survives through covariance of the recomputed outer slope.

Commuting initial slopes alone give a different failure. Take a pure qubit with Bloch vector
$$
(x,0,z)=(\sqrt3/2,0,1/2)
$$
and the two families generated by $Y$ and $Z$. Initially their slopes are
$$
K_Y=-(\log2)I,\qquad K_Z=\alpha I+\frac{\log3}{2}Z,
$$
so the matrices commute. A $Y$-act first is stationary. A $Z$-act of extent $t$ first gives
$$
x_t=x\cos(t\log3),\qquad
y_t=-x\sin(t\log3),\qquad z_t=z.
$$
The recomputed $Y$-slope now has non-scalar part
$\operatorname{atanh}(y_t)Y$. A subsequent $Y$-act of extent $s$ gives the fixed $Z$-reading
$$
z\cos\eta+x_t\sin\eta,\qquad
\eta=2s\operatorname{atanh}(y_t).
$$
For small positive $s,t$, this differs from $z$, the reading after $Y$-then-$Z$. Indeed its leading change is
$-\tfrac32 st\log3$. Both own densities are faithful near the initial state. The difference comes from recomputing the slope, not from a support singularity or an external generator.

There is a general differential criterion on any open domain where the relevant own densities are faithful. Let $L_j$ be the linear own-density restriction map and set
$$
F_j(\Omega)=i[K_j(\Omega),\Omega].
$$
These are the native vector fields of Proposition 1.25. Differentiation and the Jacobi identity give
$$
\begin{aligned}
DF_j[F_i]-DF_i[F_j]
={}&i[DK_j[F_i]-DK_i[F_j],\Omega]\\
&+[[K_i,K_j],\Omega],
\end{aligned}
$$
where
$$
DK_j[V]=\int_0^\infty
(\rho_j+rI)^{-1}L_j(V)(\rho_j+rI)^{-1}\,dr.
$$
Thus a frozen commutator is only one term. The recomputed flows commute locally throughout this smooth domain exactly when the full bracket vanishes there. Necessity follows by differentiating the two orders. For sufficiency, bracket zero makes each vector field invariant under the other's flow; uniqueness of the resulting ordinary differential equations then identifies the two orders. This criterion is local to the smooth domain and does not authorise differentiation through a change of support. In the qubit example the initial bracket, with $i=Y,j=Z$ and $a=(\log3)/2$, is $2ax(xZ-zX)\ne0$, entirely from the density-dependent terms.

For a fixed finite list of transaction matrices, exact conserved and order-confluent readings can also be computed algebraically. Here each $K_j$ is a given self-adjoint matrix, independent of the input state and of earlier transactions. Use the Heisenberg convention of §6.7. Put $X_j=-iK_j$, let $\mathfrak g$ be the real Lie algebra they generate and write
$$
 \delta_j(A)=[X_j,A]
 =\left.\frac{d}{dt}\bigl(e^{-itK_j}A e^{itK_j}\bigr)\right|_{t=0}.
$$
The largest algebra fixed by every word is
$$
\mathcal C=\{K_1,\ldots,K_m\}'.
$$
Commutation suffices by exponentiation; necessity follows by differentiating single-letter invariance. It also characterises expectation conservation for every initial state, since states separate observables.

The largest invariant algebra on which words depend only on their per-label total extents is
$$
\mathcal B_{\rm ord}=[\mathfrak g,\mathfrak g]'.
$$
Here $[\mathfrak g,\mathfrak g]$ is the Lie ideal generated by the pair commutators. Its ideal property makes its commutant invariant under the flows. On that commutant,
$$
[\delta_i,\delta_j](A)=[[X_i,X_j],A]=0,
$$
so the restricted exponentials commute. Conversely, order confluence on an invariant algebra forces these pair commutators to commute with that algebra. The Jacobi identity extends the commutation to their generated ideal: if $Y$ commutes with the algebra and $X\in\mathfrak g$, then
$$
[[X,Y],A]=[X,[Y,A]]-[Y,[X,A]]=0,
$$
because $[X,A]$ remains in the invariant algebra. This proves maximality. On the whole matrix stage, confluence requires each $[X_i,X_j]$ to be scalar; its zero trace makes it zero.

For actual tests in a real effect span $\mathcal V_\Pi$, conservation only supplies the intersection with $\mathcal C_{\rm sa}$. To check order confluence for future readings, take the least real space containing those tests and invariant under all $\delta_j$. The restricted derivations must commute on that full prediction envelope. A commutator that annihilates only the original tests can still act on their future images. Neither the conserved intersection nor this envelope asserts access to an unmeasured generated algebra.

These results establish useful conditional independence. They do not designate a commuting or nested family list as the actual next acts, determine the total extents, or make the full class of admissible acts confluent. Theorem 6.10 gives a different fixed-generator criterion: it identifies readings that are independent even of the allocation of a common total extent among labels. Neither fixed-generator criterion licenses freezing a recomputed native slope. In particular, the native qubit counterexample rules out promoting a calculation with initial slopes into an order-independent law without checking the recomputation.

<!-- keep 13 lines -->

### 6.6 Simultaneous local native directions

A different positive route is to identify predictions common to a declared class without selecting its member. On a finite tensor cut, let $K_i(\rho)$ be the embedded supported logarithm of the complete $i$-th marginal. Consider an absolutely continuous density-valued solution on each compact interval, satisfying almost everywhere
$$
\dot\rho=i\left[\sum_i c_i(t,\rho)K_i(\rho),\rho\right],
$$
where each realised coefficient $t\mapsto c_i(t,\rho(t))$ is real-valued and locally integrable. These conditions give a Hermitian generator almost everywhere. The weighted sum specifies a simultaneous law. It need not be the own logarithm of a single family.

**Proposition 6.8 (Exact simultaneous local solution).** Every marginal $\rho_i$ is constant along such a solution. With $K_i^0=K_i(\rho(0))$ and $C_i(t)=\int_0^t c_i(u,\rho(u))\,du$,
$$
\rho(t)=U(t)\rho(0)U(t)^*,\qquad
U(t)=\exp\!\left(i\sum_iC_i(t)K_i^0\right).
$$
All local marginals, global spectral invariants and locally unitary-invariant state quantities are preserved.

*Proof.* The $i$-th partial trace of its own term is $ic_i[\log_+\rho_i,\rho_i]=0$; every other local commutator vanishes under the traced factor. Each marginal is absolutely continuous with derivative zero almost everywhere, hence constant. Thus the actual recomputed local densities and logarithms are fixed, including on singular supports. The embedded slopes commute and their integrated coefficients are real, so $U$ is unitary. Local integrability gives absolute continuity of $U$ and its evolution equation almost everywhere. The derivative of $U^*\rho U$ vanishes almost everywhere, which proves the formula. A product unitary implements the result, proving the invariants. $\square$

For feedback this formula describes each solution through its realised coefficient integrals; it does not prove existence or uniqueness for an arbitrary supplied rule. For nonnegative coefficients and positive time, its endpoint also equals successive actual local native acts of extents $C_i(t)$. Their endpoint equality does not equate their intermediate paths or path speeds.

**Construction 6.9 (Equal scalar accounts and different joint laws).** On two qubits take
$$
\rho_0=\frac14\left[I+\frac15(ZI+IZ+XX+ZX)\right],
\qquad \rho_A=\rho_B=\frac12(I+Z/5),
\qquad \Delta=\log(3/2).
$$
The perturbation bound gives $\rho_0\ge I/20$. Let $K_A,K_B$ be its actual full-local logarithms and choose normalised positive coefficients $(1-c,c)$, $0<c<1$. With $X(\theta)=\cos\theta X-\sin\theta Y$, Proposition 6.8 gives
$$
\rho_c(t)=\frac14\left[I+\frac15(ZI+IZ)
+\frac15X((1-c)\Delta t)\otimes X(c\Delta t)
+\frac15Z\otimes X(c\Delta t)\right].
$$
Consequently the fixed joint effect $E=(I+ZX)/2$ has
$$
p_c(t)=\frac12+\frac1{10}\cos(c\Delta t),\qquad
\{p_c(\pi/\Delta):0<c<1\}=(2/5,3/5).
$$

*Verification.* Both marginals have own weights $3/5,2/5$, and conjugation by $e^{i\theta Z/2}$ sends $X$ to $X(\theta)$, proving the solution and reading. All members have the same local densities, global spectrum, weighted local own cost, total coefficient budget and generator width $\Delta$. Their complete source-state speeds satisfy
$$
\|\dot\rho_c(t)\|_{\rm HS}^2
=\frac{\Delta^2}{100}\bigl[(1-c)^2+2c^2\bigr].
$$
Indeed the two initial tangent directions are $-\Delta YX/20$ and $-\Delta(XY+ZY)/20$; Pauli products have Hilbert–Schmidt norm two and are orthogonal. Local conjugation preserves these norms. The choices $c=1/6$ and $c=1/2$ therefore have equal constant speed squared $3\Delta^2/400$, yet probabilities $1/2+\sqrt3/20$ and $1/2$ at $t=\pi/\Delta$.

The continuum is compatible with internally defined covariant rules. Let $v_i^2=\|i[K_i,\rho]\|_{\rm HS}^2$ and set
$$
c_i^{(\lambda)}(\rho)=\frac{e^{\lambda v_i^2}}{\sum_j e^{\lambda v_j^2}},
\qquad \lambda\in\mathbb R.
$$
These positive normalised scores transport under local unitaries and factor permutations. Proposition 6.8 makes every $v_i$ constant along their own local trajectories. Here $v_A^2=\Delta^2/100$, $v_B^2=2\Delta^2/100$, so $c_B$ ranges over $(0,1)$ as $\lambda$ varies. The faithful neighbourhood gives smooth vector fields and local uniqueness. Neither covariance nor the matched accounts selects $\lambda$.

The oriented reading can itself be obtained from the present state and cut: the nontracial marginal fixes $Z_A$, and
$$
\operatorname{Tr}_A[(Z_A\otimes I)\rho_0]
-\operatorname{Tr}[\rho_0(Z_A\otimes I)]I_B/2=X_B/10.
$$
Normalisation fixes $X_B$, hence $ZX$, before either continuation. To record it, include a common fresh qubit in $|+\rangle$ and the supplied pointer $Z_R$. The involution
$$
W=\frac{X_R+(ZX)Z_R}{\sqrt2}
$$
has actual ready mean $1/\sqrt2$. At its first native reflection, it writes the source sign into $Z_R$, because $(X_R\pm Z_R)|+\rangle/\sqrt2$ are respectively $|0\rangle,|1\rangle$. Its positive record probability is exactly $p_c(t)$. $\square$

The last interaction and its ready/pointer relation are explicit diagnostic inputs. The equal marginal accounts and path speeds above refer to the source continuations before that interaction. They do not assert equal post-diagnostic marginal costs, an equal full generator spectrum, or equal path speeds for a successive-act realisation. The alternatives establish a specific failure of selection while retaining an exact native readout.

### 6.7 Common operator laws and fixed-input readings

The normalised budget is part of the local comparison: $\sum_i c_i=1$. The common-law question also has an exact answer for fixed generators that do not commute. It is important to keep this fixed-generator comparison separate from arbitrary native acts whose slopes change with the state.

Fix Hermitian $K_0,\ldots,K_m$ in a finite-dimensional unital complex *-algebra $\mathcal A$ of the stage, and put
$$
\delta_j(E)=-i[K_j,E],\qquad \Delta_j=K_j-K_0,
$$
$$
W=\operatorname{span}_{\mathbb R}
\{\delta_0^n(\Delta_j):1\le j\le m,\ n\ge0\},\qquad
\mathcal Q=W'\cap\mathcal A.
$$
The space $W$ consists of Hermitian elements, so $\mathcal Q$ is a unital *-subalgebra. When there are no differences, $W=0$ and $\mathcal Q=\mathcal A$.

**Theorem 6.10 (Maximal common Heisenberg algebra).** An operator $E\in\mathcal A$ belongs to $\mathcal Q$ exactly when
$$
e^{-itK_j}Ee^{itK_j}=e^{-itK_0}Ee^{itK_0}
$$
for every $j$ on an open interval containing zero. Equivalently, every finite chronological word in these fixed generators, with any real extents, obeys
$$
U^*EU=e^{-isK_0}Ee^{isK_0},\qquad
U=e^{it_NK_{j_N}}\cdots e^{it_1K_{j_1}},\qquad
s=\sum_{r=1}^N t_r.
$$
Thus $\mathcal Q$ is the largest set of operators, and hence the largest algebra, with a law independent of both the order and the allocation of a common total extent.

More generally, for real locally integrable coefficients $a_j(t)$, let
$$
H(t)=\sum_{j=0}^m a_j(t)K_j,\qquad
s(t)=\int_0^t\sum_j a_j(u)\,du.
$$
The unitary solution of $U'=iH(t)U$, $U(0)=I$, satisfies
$$
U(t)^*EU(t)=e^{-is(t)K_0}Ee^{is(t)K_0}\qquad(E\in\mathcal Q).
$$
In particular, all normalised coefficient histories $\sum_j a_j=1$ have this common law at $s(t)=t$. Neither mutual commutation of the $K_j$ nor coefficient nonnegativity is required. If only nonnegative coefficients are admitted, the same conclusion applies to that smaller class.

*Proof.* By construction $\delta_0(W)\subseteq W$. For $Y\in W$ and $E\in\mathcal Q$, the derivation identity gives
$$
[Y,\delta_0(E)]=\delta_0([Y,E])-[\delta_0(Y),E]=0.
$$
Hence $\mathcal Q$ is invariant under $\delta_0$. Moreover $\Delta_j\in W$, so $\delta_j(E)=\delta_0(E)$ on $\mathcal Q$. Each generator therefore has the same invariant restricted derivation. Its exponentials agree there, and every finite word reduces to the exponential at the summed extent, despite the reversed order of Heisenberg composition.

For necessity, suppose the single-generator curves agree near zero and set $E_t=e^{t\delta_0}E$. Differentiation gives $\delta_j(E_t)=\delta_0(E_t)$, hence $[\Delta_j,E_t]=0$. Conjugating back gives
$$
[e^{-t\delta_0}\Delta_j,E]=0.
$$
Every derivative at zero vanishes, so $[\delta_0^n\Delta_j,E]=0$ for all $j,n$. Thus $E\in\mathcal Q$, proving maximality without assuming invariance of a proposed observable algebra.

On every finite interval the integrable Hermitian coefficient matrix has a unique absolutely continuous unitary evolution. To verify the common law, write $V(t)=e^{-is(t)K_0}U(t)$. Almost everywhere,
$$
V'(t)=iB(t)V(t),\qquad
B(t)=\sum_{j=1}^m a_j(t)e^{-is(t)K_0}\Delta_j e^{is(t)K_0}.
$$
Invariance of $W$ makes $B(t)\in W$. The closed finite-dimensional $^*$-subalgebra $\mathcal Q'\cap\mathcal A$ contains both $W$ and $I$. Solving the integral equation in this subalgebra and invoking uniqueness in $\mathcal A$ gives $V(t)\in\mathcal Q'\cap\mathcal A$. Since $e^{-isK_0}Ee^{isK_0}\in\mathcal Q$, its conjugation by $V$ has no effect, giving the formula. Conversely, either the all-word or all-control property includes each constant-generator curve. $\square$

The criterion is finite. With $D=\dim_{\mathbb R}\mathcal A_{\rm sa}$, Cayley–Hamilton gives
$$
W=\operatorname{span}_{\mathbb R}
\{\delta_0^n\Delta_j:1\le j\le m,\ 0\le n<D\};
$$
on $M_d$, $D=d^2$. Membership in $\mathcal Q$ can therefore be checked by finitely many linear commutator equations. Choosing a different listed reference generator gives the same maximal common algebra and restricted law. If the comparison supplies only constant coefficient vectors in the open normalised simplex, equality of all their curves extends by continuity in the coefficients to its vertices. Thus that open-simplex comparison gives the same exact criterion; it does not assert physical execution of a limiting control.

The coefficient conclusion also applies along an existing state-adaptive trajectory with these same fixed $K_j$, provided its realised coefficients are locally integrable and it satisfies $\rho'=i[H(t),\rho]$. The corresponding linear equation along that trajectory gives $\rho(t)=U(t)\rho(0)U(t)^*$. Therefore trajectories with the same initial restriction to $\mathcal Q$ and the same cumulative total extent have the same $\mathcal Q$ readings, even if a unique full feedback trajectory has not been established. Existence of arbitrary feedback solutions, changing generator lists and state-recomputed slopes are not asserted.

Noncommuting generators can have nonconstant common readings. On two qubits, take
$$
K_0=Z\otimes I+I\otimes X,\qquad
K_1=Z\otimes I+I\otimes Z.
$$
Their commutator is $-2iI\otimes Y\ne0$, whereas
$$
\Delta_1=I\otimes(Z-X),\quad
\delta_0\Delta_1=-2I\otimes Y,\quad
\delta_0^2\Delta_1=-4I\otimes Z.
$$
Hence $W=I\otimes\operatorname{span}_{\mathbb R}\{X,Y,Z\}$ and $\mathcal Q=M_2\otimes I$. Every admitted word has
$$
U^*(X\otimes I)U=\cos(2s)X\otimes I+\sin(2s)Y\otimes I,
$$
although its second-factor dynamics can depend on order and allocation. Common laws need not be stationary or describe the whole stage.

For the actual local slopes $K_1^0,\ldots,K_m^0$ in Proposition 6.8, choose $K_m^0$ as reference. They commute and remain fixed along the stated local dynamics, so all higher commutators of their differences vanish. The criterion reduces to
$$
\mathcal Q=\{E:[E,K_i^0-K_m^0]=0\text{ for every }i<m\},\qquad
U(t)^*EU(t)=e^{-itK_m^0}Ee^{itK_m^0}
$$
for every normalised coefficient history. Thus the general theorem preserves the local native application without presuming that an arbitrary native slope stays fixed.

This maximality concerns operator laws for the specified fixed generators. The actual native slopes must be recomputed for another preparation. Agreement of one scalar expectation in one fixed input can hold in a larger set than $\mathcal Q$, and no algebra structure for that larger set follows. Nor does a common operator curve establish common complete recorded histories under interventions that leave $\mathcal Q$ or change the generator data.

For Construction 6.9,
$$
\mathcal Q=M_2(\operatorname{span}\{|00\rangle,|11\rangle\})
\oplus\mathbb C|01\rangle\langle01|\oplus\mathbb C|10\rangle\langle10|.
$$
Its Hermitian part has real dimension six. The event
$F_+=|\Phi_+\rangle\langle\Phi_+|$, $|\Phi_+\rangle=(|00\rangle+|11\rangle)/\sqrt2$, has the nonconstant common law
$$
\operatorname{Tr}(\rho(t)F_+)=\frac14+\frac1{20}\cos(\Delta t)
$$
for every normalised coefficient history. Its orientation is present-derived: local spectral projectors fix the $00,11$ sectors, and normalising their nonzero cross block in $\rho_0$ fixes $|00\rangle\langle11|+|11\rangle\langle00|$. No absolute ket phase is needed. This probability curve is not automatically an intrinsic counter or a physical clock, and its law is not asserted to be the native flow of $\mathcal Q$'s own restricted density.

For completeness, the larger fixed-input scalar-query space in this example can also be decided exactly. Write entries of a Hermitian $E$ in the order $00,01,10,11$, and let $D_E$ be its diagonal pairing with $\rho_0$. Direct expansion gives
$$
\begin{aligned}
\operatorname{Tr}(\rho_c(t)E)={}&D_E+\tfrac1{10}\operatorname{Re}(e^{i\Delta t}E_{11,00})\\
&+\tfrac1{10}\operatorname{Re}(e^{i(1-2c)\Delta t}E_{10,01})\\
&+\tfrac1{10}\operatorname{Re}\{e^{ic\Delta t}(E_{01,00}-E_{11,10})\}.
\end{aligned}
$$
At fixed nonzero $t$, independence of the distinct exponential frequencies as functions of $c$ proves that agreement for every $0<c<1$ is equivalent to
$$
E_{10,01}=0,\qquad E_{01,00}=E_{11,10}.
$$
These four real constraints leave a twelve-dimensional Hermitian space, common at every extent. Intersecting it with $0\le E\le I$ gives the common effects. It is not an algebra: $XI$ and $IX$ separately have common expectations, while their product $XX$ does not. Individual common readings therefore cannot be multiplied as though their joint experiment had already been shown common.

Within the constant-coefficient class alone, an exact calibrated probability of the $ZX$ record at $t=\pi/\Delta$ identifies
$$
c=\frac1\pi\arccos\bigl(10(p-1/2)\bigr).
$$
This is a probability datum for a specified experiment, not a single binary event or a rule for future coefficient histories. For a query outside the common class, justified additional records, a narrower operative class, or a dynamical selection law are still needed. The explicit common laws give prediction closure for particular questions without falsely selecting a unique full continuation.

### 6.8 What a construction determines

**Proposition 6.11 (Dependency and normalisation).** A well-defined construction assembled from finite algebra, functional calculus, trace, constrained optimisation, justified derivatives and limits has the same output on two configurations agreeing on every argument it consumes. For constrained optimisation the output is either a unique optimiser or the entire optimising set. Transporting all those arguments by the same unital $^*$-algebra isomorphism transports its output in the actual output representation. If a scalar construction is invariant under a positive rescaling of an uncalibrated generator, it cannot distinguish the scale along that ray.

*Proof.* Each algebraic operation depends on its operands. Equal remaining data give equal effective optimisation domains and objective values; equal uniformly specified sequences give equal limits; equal functions on a derivative neighbourhood give equal derivatives. Induction proves dependence. Isomorphism covariance follows through the same operations, using uniqueness where an optimiser is invoked. The scaling statement is the defining invariance identity evaluated on two positive multiples. $\square$

This result does not prohibit new mathematics or require every expression to be continuous. A noncompact supremum can be discontinuous even when all its terms are continuous; a differentiated entropy cost already fixes its full BKM Hessian normalisation. Nor may covariance erase structure that is actually present. Given $n$ named cell factors, erase-factor expectations $E_j$ construct $\sum_j(E_j-\mathrm{id})$, with eigenvalue $-k$ on Pauli words of support $k$. This is natural under local unitaries and factor permutations and is not a global depolariser. The cell decomposition remains an argument of the construction.

<!-- new leaf -->

### 6.9 What determines what?

Start with the same initial state in every row. First decide which information about the action is held fixed. Then choose the question. A row can give a unique probability even when the endpoint is undetermined.

| Data held fixed | What follows | What can still vary |
|---|---|---|
| One family and its signed extent (Proposition 1.25) | The full endpoint. Every reading in that family keeps its initial value. | Other tests can change during the act. |
| A constant weighted list and extent (Theorem 2.2) | One global trajectory through changes of rank. The weighted sum of the acting costs is constant. | Individual costs can change. A finite ordered sweep need not give the joint flow. |
| Pairwise commuting or nested families and each family's total extent (Theorem 6.7) | All orders and subdivisions give the same endpoint. | Intermediate states and, for nested families, the slopes can vary. |
| Local directions with normalised positive weights (Proposition 6.8 and Construction 6.9) | Marginals and their slopes stay fixed. Integrated coefficients give the endpoint. | With only the sum known, joint tests can differ even for equal speeds. |
| Fixed generator matrices and total signed extent (Theorem 6.10) | The common algebra has one operator evolution for all allocations and orders. | Other operators can evolve differently. One input may still mask that difference. |
| One qubit act with fixed own cost and extent (Theorem 5.8) | The attainable states form a circle, possibly a point. Each reader has a sharp interval. | The azimuth can change the expectation of a transverse test. |
| Arbitrary finite words on $M_d$ (Theorem 5.2 and Theorem 5.4) | The unitary orbit and each reader's full range are determined by the initial spectrum and the reader. | The word, its extent and the particular endpoint are unspecified. |

*Table III.1. A family determines a rule for recomputing a slope. A fixed matrix supplies the same generator at every step. The distinction matters even for commuting initial matrices.*

## Conclusion

Return to two distinct pure rays at angle $\vartheta$ on a fixed $M_d$. Their least possible accumulated extent in the sense of an infimum is $\vartheta/\sqrt{V_d}$ by Theorem 5.7. By Theorem 5.2 some finite word reaches the second ray. Every such word has strictly greater extent than the infimum. Neither result selects the word that will occur.

If instead the question is a reading after an unspecified act, compare all acts that the record permits. An interval of positive width in Theorem 5.8 rules out recovery. For the fixed matrices in Theorem 6.10 a reading in the common algebra has a single Heisenberg evolution for the permitted allocations. These are two direct uses of the same fibre test. The answer depends on what the record retains and which alternatives remain.

<!-- new leaf -->

## Notation

| Symbol | Meaning |
|---|---|
| $(\mathcal M,\omega)$ | Finite stage and state |
| $\mathcal A_S,\operatorname{tr}_S,n_S$ | Family algebra, own trace, own capacity |
| $\rho_S,\beta_S=I/n_S$ | Unit-own-trace density and own blank |
| $p_S,r_S$ | Support projection and own support rank |
| $H_S,c_S=\log n_S-H_S$ | Entropy and reference cost |
| $K_S=\log_+\rho_S$ | Zero-extended logarithmic intrinsic slope |
| $V_d$ | Sharp logarithmic-probability variance; maximal squared projective native speed on pure $M_d$ |
| $\vartheta(P,P')$ | Projective angle $\arccos\sqrt{\operatorname{Tr}(PP')}$ between pure states |
| $\sum_j\lvert t_j\rvert$ | Accumulated absolute native extent; infimum $\vartheta/\sqrt{V_d}$ on pure $M_d$ |
| $g_{\mathrm{BKM}}$ | Full relative-entropy Hessian |
| $E_{\mathcal I}^S,\mu$ | Embedded trace-preserving expectation and room operator |
| $\delta_S(\mathcal I),r_{S\mid\mathcal I}$ | Retention divergence and signed room discrepancy |
| $B_S$ | Spectral-value algebra $\operatorname{alg}(I,\rho_S)$ |
| $\mathcal R_S,\mathcal B_S$ | Density record algebra and its centre |
| $\operatorname{Att}(S\mid U)$ | Directed attention algebra |
| $\Phi_{S\leftarrow U},M_{S\mid U}$ | Supported reading map and its CP round trip |
| $\eta(S:U)$ | Round-trip correlation $\operatorname{Tr}_{p_S\mathcal A_Sp_S}M_{S\mid U}-1$ |
| $C_{\mathcal L},q_{\mathcal L}$ | Total correlation and capacity correction for a specified commuting list |
| $\pi,C_\pi,R_\pi$ | Tensor cut, correlation cost, correlation operator |
| $X(U\mid S)$ | Instantaneous antisymmetric cost-exchange rate |
| $W_0$ | Fixed-reference slope work |

<!-- new leaf -->

## Formal verification

The result index uses chapter numbers. Sections and equations have their own sequences. A theorem number names a statement in this volume, a parenthesised number names an equation, and § identifies a section. The [address table](proofs/addresses.tsv) connects the printed results to earlier series identifiers. The [equation table](proofs/equations.tsv) does the same for formulas.

| Record in the companion | Scope |
|---|---|
| `lean/` and `proofs/modules.tsv` | 34 local source modules. The replay includes 31 modules from Volume I and 216 from Volume II, for 281 in all. |
| `proofs/verification.json` | 11,930 logical declarations in the replay, including definitions, prerequisites and generated terms. The audit checks five specified dependency paths. |
| `proofs/Statements.md` | Exact types and axiom dependencies of 56 selected Lean theorems. |
| `proofs/selection.tsv` and `proofs/README.md` | The claim supported by each selection, its hypotheses and the steps left to the written argument. |
| `examples/checks.py` | Finite calculations for particular states and parameters. These check examples and constants. |

*Table III.2. The replay covers the imported projects once. Its declaration count includes material shared with earlier volumes.*

For Theorem 2.2 the formal work includes scalar estimates and identities for moments, polynomial lifts and squaring. The rectangular reduction, existence, the derivative at changing rank and convergence of alternating acts are written arguments. Formal calculations support the inversion of rate data in Proposition 4.11. The classification in Theorem 4.10, the orbit construction in Theorem 5.2 and the extent argument in Theorem 5.7 use written proofs.

The eleven selected declarations in `Plane` establish auxiliary facts about the logarithmic gap and planar motion. The proof of Theorem 5.8 in §5.7 classifies the qubit families, derives the output circle (5.6) and the attained interval (5.7), and proves the recurrence criterion.

With the two prerequisite editions alongside this one, `make lean-check` builds the projects, replays the declarations over a clean Mathlib base and checks the selected types. The pinned toolchain is Lean 4.36.0. The audit reports propositional extensionality, classical choice and quotient soundness. Matching a formal type to the intended mathematical claim remains a separate check.

## Index of results

The companion [result index](results.csv) also gives each source line and section.

<!-- result index -->

## References

1. S. Yaman, *What Present Relations Determine: Hidden Histories, Recoverability, and Prediction*, The Mathematics of Relational Organisation, Volume I, review edition, December 2026. [doi:10.5281/zenodo.25184162](https://doi.org/10.5281/zenodo.25184162).

2. S. Yaman, *Distinctions in Relation: Reference Cost, Correlations, and Intrinsic Flows in Finite-Dimensional Operator Algebras*, The Mathematics of Relational Organisation, Volume II, review edition, December 2026. [doi:10.5281/zenodo.25186545](https://doi.org/10.5281/zenodo.25186545).

3. J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018. [Author's manuscript and chapter index](https://cs.uwaterloo.ca/~watrous/TQI/).

4. A. Müller-Hermes and D. Reeb, “Monotonicity of the Quantum Relative Entropy Under Positive Maps,” *Annales Henri Poincaré* **18**, 1777–1788 (2017), Theorem 1. [doi:10.1007/s00023-017-0550-9](https://doi.org/10.1007/s00023-017-0550-9); [author manuscript, version 3](https://arxiv.org/abs/1512.06117v3).

5. A. Uhlmann, “Relative entropy and the Wigner–Yanase–Dyson–Lieb concavity in an interpolation theory,” *Communications in Mathematical Physics* **54**, 21–32 (1977). [doi:10.1007/BF01609834](https://doi.org/10.1007/BF01609834).

6. K. M. R. Audenaert, “A sharp continuity estimate for the von Neumann entropy,” *Journal of Physics A: Mathematical and Theoretical* **40**, 8127–8136 (2007), Theorem 1. [doi:10.1088/1751-8113/40/28/S18](https://doi.org/10.1088/1751-8113/40/28/S18); [author manuscript](https://arxiv.org/abs/quant-ph/0610146).

7. P. Hayden, R. Jozsa, D. Petz and A. Winter, “Structure of States Which Satisfy Strong Subadditivity of Quantum Entropy with Equality,” *Communications in Mathematical Physics* **246**, 359–374 (2004), Theorem 6. [doi:10.1007/s00220-004-1049-z](https://doi.org/10.1007/s00220-004-1049-z); [author manuscript](https://arxiv.org/abs/quant-ph/0304007).

8. D. Reeb and M. M. Wolf, “Tight bound on relative entropy by entropy difference,” *IEEE Transactions on Information Theory* **61**(3), 1458–1473 (2015), especially Theorem 8, Remark 9 and Lemma 15. [doi:10.1109/TIT.2014.2387822](https://doi.org/10.1109/TIT.2014.2387822); [author manuscript, arXiv:1304.0036v3](https://arxiv.org/abs/1304.0036v3).

## Data availability

The companion includes the Lean sources, theorem types and replay record. Run `make examples` to reproduce the checks in `examples/checks.py` for the rank change, stability example, partial swap, rate inversion, three-pair bounds, both equal-cost comparisons, maximum variance and excess extent, the qubit reading interval, trace and cut conventions, apparatus symmetry and equal-speed local solutions. These calculations use explicit finite inputs and require no external dataset. No new experimental data are reported. See the [source repository](https://github.com/Mathematics-of-Relational-Organisation/native-dynamics-and-reachability) for the files and instructions.

**Formal companion DOI**  [10.5281/zenodo.25219010](https://doi.org/10.5281/zenodo.25219010)

## Publication details

**Serdar Yaman** · [ORCID 0009-0005-8060-5126](https://orcid.org/0009-0005-8060-5126)

Volume III · Review edition · December 2026 · v1.0.0

**Manuscript DOI**  [10.5281/zenodo.25219003](https://doi.org/10.5281/zenodo.25219003)

**Authorship and use of AI**

Serdar Yaman developed the framework, chose the research questions and directed the work. He used large language models and AI agents extensively to develop and refine mathematical definitions, theorem statements and proofs, to produce the Lean formalisations and to draft and revise the text. The author takes responsibility for the mathematics, software and interpretations.

**Rights and permissions**

© 2026 Serdar Yaman. All rights reserved.

Readers may download and read this review edition for personal use. This permission excludes redistribution, republication and sale, including print-on-demand copies. Applicable legal exceptions and independent platform permissions remain unaffected.

Only the original Lean 4 and Python source code is licensed under Apache 2.0. Third-party material retains its own terms.
