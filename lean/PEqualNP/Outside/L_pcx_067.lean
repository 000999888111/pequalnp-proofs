import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_067

open PEqualNP.ProofComplexity

private abbrev Assignment := Fin 4 → Bool
private abbrev Region := Finset Assignment

private def mix (a b c : Assignment) : Assignment :=
  fun i => ((a i) ^^ (b i)) ^^ (c i)

private def Closed (S : Region) : Prop :=
  ∀ ⦃a b c : Assignment⦄, a ∈ S → b ∈ S → c ∈ S → mix a b c ∈ S

private def parity (s : Finset (Fin 4)) (a : Assignment) : Bool :=
  decide (Odd (s.filter (fun v => a v = true)).card)

private lemma insert_parity {i : Fin 4} {s : Finset (Fin 4)} (hi : i ∉ s)
    (a : Assignment) :
    parity (insert i s) a = (a i ^^ parity s a) := by
  unfold parity
  rw [Finset.filter_insert]
  cases h : a i with
  | false => simp [h]
  | true =>
    have hn : i ∉ s.filter (fun v => a v = true) := fun hm => hi (Finset.mem_filter.mp hm).1
    rw [if_pos rfl, Finset.card_insert_of_notMem hn]
    simp only [Nat.odd_add_one, decide_not, Bool.true_xor]

private lemma mix_parity (s : Finset (Fin 4)) (a b c : Assignment) :
    parity s (mix a b c) = ((parity s a ^^ parity s b) ^^ parity s c) := by
  induction s using Finset.induction_on with
  | empty => simp [parity]
  | @insert i s hi ih =>
    rw [insert_parity hi, insert_parity hi, insert_parity hi, insert_parity hi, ih]
    simp only [mix]
    cases a i <;> cases b i <;> cases c i <;>
      cases parity s a <;> cases parity s b <;> cases parity s c <;> rfl

private lemma eqsat_iff (a : Assignment) (q : LinEq (Fin 4)) :
    LinEqSat a q ↔ parity q.1 a = q.2 := by
  cases q with
  | mk s b =>
    cases b <;> simp [LinEqSat, parity]

private lemma mix_false_eq (q : LinEq (Fin 4)) (a b c : Assignment)
    (ha : ¬ LinEqSat a q) (hb : ¬ LinEqSat b q) (hc : ¬ LinEqSat c q) :
    ¬ LinEqSat (mix a b c) q := by
  simp only [eqsat_iff] at *
  rw [mix_parity]
  generalize q.2 = s at *
  generalize parity q.1 a = x at *
  generalize parity q.1 b = y at *
  generalize parity q.1 c = z at *
  cases s <;> cases x <;> cases y <;> cases z <;> simp_all

private noncomputable def falsLin (C : LinClause (Fin 4)) : Region := by
  classical
  exact Finset.univ.filter (fun a => ¬ LinClauseSat a C)

private noncomputable def falsK (C : LinKLine (Fin 4)) : Region := by
  classical
  exact Finset.univ.filter (fun a => ¬ LinKLineSat a C)

private lemma mem_falsLin {a : Assignment} {C : LinClause (Fin 4)} :
    a ∈ falsLin C ↔ ¬ LinClauseSat a C := by simp [falsLin]

private lemma mem_falsK {a : Assignment} {C : LinKLine (Fin 4)} :
    a ∈ falsK C ↔ ¬ LinKLineSat a C := by simp [falsK]

private lemma closed_lin (C : LinClause (Fin 4)) : Closed (falsLin C) := by
  intro a b c ha hb hc
  simp only [mem_falsLin, LinClauseSat, not_exists, not_and] at *
  exact fun q hq => mix_false_eq q a b c (ha q hq) (hb q hq) (hc q hq)

private lemma closed_k (C : LinKLine (Fin 4)) (hC : ∀ T ∈ C, T.card ≤ 1) :
    Closed (falsK C) := by
  intro a b c ha hb hc
  simp only [mem_falsK, LinKLineSat, not_exists, not_and] at *
  intro T hT hsat
  have hnon : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    intro he
    subst T
    exact ha ∅ hT (by simp [LinTermSat]))
  obtain ⟨q, hq⟩ := hnon
  have he : T = {q} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hq, fun r hr => Finset.card_le_one.mp (hC T hT) r hr q hq⟩
  subst T
  have hs (x : Assignment) : LinTermSat x ({q} : LinTerm (Fin 4)) ↔ LinEqSat x q := by
    simp [LinTermSat]
  exact mix_false_eq q a b c (fun h => ha {q} hT ((hs a).mpr h))
    (fun h => hb {q} hT ((hs b).mpr h)) (fun h => hc {q} hT ((hs c).mpr h))
    ((hs (mix a b c)).mp hsat)

private def atom : Fin 6 → Clause (Fin 4) :=
  ![{((0 : Fin 4), true), (1, true)}, {((2 : Fin 4), true), (3, true)},
    {((0 : Fin 4), false), (2, false)}, {((0 : Fin 4), false), (3, false)},
    {((1 : Fin 4), false), (2, false)}, {((1 : Fin 4), false), (3, false)}]

private def formula : Set (Clause (Fin 4)) :=
  {atom 0, atom 1, atom 2, atom 3, atom 4, atom 5}

private lemma atom_of_mem {C : Clause (Fin 4)} (h : C ∈ formula) :
    ∃ i, C = atom i := by
  simp only [formula, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h | h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩
  · exact ⟨4, h⟩
  · exact ⟨5, h⟩

private def bad (i : Fin 6) : Region :=
  Finset.univ.filter (fun a => ∀ l ∈ atom i, a l.1 ≠ l.2)

private lemma lit_sat (a : Assignment) (l : Literal (Fin 4)) :
    LinEqSat a (({l.1} : Finset (Fin 4)), l.2) ↔ a l.1 = l.2 := by
  rw [eqsat_iff]
  change parity (insert l.1 ∅) a = l.2 ↔ _
  rw [insert_parity (Finset.notMem_empty l.1)]
  simp [parity]

private lemma fals_atom (i : Fin 6) : falsLin (linOfClause (atom i)) = bad i := by
  ext a
  simp only [mem_falsLin, bad, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hn l hl hs
    exact hn ⟨_, Finset.mem_image.mpr ⟨l, hl, rfl⟩, (lit_sat a l).mpr hs⟩
  · intro hn hs
    obtain ⟨q, hq, hs⟩ := hs
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hq
    exact hn l hl ((lit_sat a l).mp hs)

private lemma singleton_sat (a : Assignment) (q : LinEq (Fin 4)) :
    LinTermSat a ({q} : LinTerm (Fin 4)) ↔ LinEqSat a q := by
  simp [LinTermSat]

private lemma clause_embed_sat (a : Assignment) (C : Clause (Fin 4)) :
    LinKLineSat a (linKOfClause C) ↔ LinClauseSat a (linOfClause C) := by
  constructor
  · rintro ⟨T, hT, hs⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hT
    exact ⟨q, hq, (singleton_sat a q).mp hs⟩
  · rintro ⟨q, hq, hs⟩
    exact ⟨{q}, Finset.mem_image.mpr ⟨q, hq, rfl⟩, (singleton_sat a q).mpr hs⟩

private lemma fals_k_atom (i : Fin 6) : falsK (linKOfClause (atom i)) = bad i := by
  rw [← fals_atom i]
  ext a
  simp only [mem_falsLin, mem_falsK, clause_embed_sat]

private lemma fals_empty_lin : falsLin ∅ = Finset.univ := by
  ext a
  simp [mem_falsLin, LinClauseSat]

private lemma fals_empty_k : falsK ∅ = Finset.univ := by
  ext a
  simp [mem_falsK, LinKLineSat]

private lemma lin_infer {C D R : LinClause (Fin 4)}
    (h : ∀ a, LinClauseSat a C → LinClauseSat a D → LinClauseSat a R) :
    falsLin R ⊆ falsLin C ∪ falsLin D := by
  classical
  intro a ha
  simp only [Finset.mem_union, mem_falsLin] at *
  by_cases hc : LinClauseSat a C
  · exact Or.inr (fun hd => ha (h a hc hd))
  · exact Or.inl hc

private lemma neg_eq_sat (a : Assignment) (q : LinEq (Fin 4)) :
    LinEqSat a (negLinEq q) ↔ ¬ LinEqSat a q := by
  obtain ⟨s, b⟩ := q
  cases b <;> simp [eqsat_iff, negLinEq]

private lemma lin_res_sound {C D R : LinClause (Fin 4)} (h : IsLinResolvent C D R) :
    ∀ a, LinClauseSat a C → LinClauseSat a D → LinClauseSat a R := by
  classical
  obtain ⟨f, _, _, rfl⟩ := h
  intro a hC hD
  obtain ⟨q, hq, hsat⟩ := hC
  obtain ⟨r, hr, hrsat⟩ := hD
  by_cases hqf : q = (f, false)
  · by_cases hrf : r = (f, true)
    · subst q
      subst r
      exact False.elim ((neg_eq_sat a (f, false)).mp hrsat hsat)
    · exact ⟨r, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hrf, hr⟩), hrsat⟩
  · exact ⟨q, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hqf, hq⟩), hsat⟩

private lemma k_infer {C D R : LinKLine (Fin 4)}
    (h : ∀ a, LinKLineSat a C → LinKLineSat a D → LinKLineSat a R) :
    falsK R ⊆ falsK C ∪ falsK D := by
  classical
  intro a ha
  simp only [Finset.mem_union, mem_falsK] at *
  by_cases hc : LinKLineSat a C
  · exact Or.inr (fun hd => ha (h a hc hd))
  · exact Or.inl hc

private lemma k_cut_sound {C D R : LinKLine (Fin 4)} (h : IsLinKCut C D R) :
    ∀ a, LinKLineSat a C → LinKLineSat a D → LinKLineSat a R := by
  classical
  obtain ⟨T, _, _, rfl⟩ := h
  intro a hC hD
  obtain ⟨S, hS, hs⟩ := hC
  obtain ⟨U, hU, hu⟩ := hD
  by_cases hST : S = T
  · subst S
    by_cases hin : U ∈ T.image (fun e => ({negLinEq e} : LinTerm (Fin 4)))
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hin
      exact False.elim ((neg_eq_sat a e).mp ((singleton_sat a _).mp hu) (hs e he))
    · exact ⟨U, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hU, hin⟩), hu⟩
  · exact ⟨S, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hST, hS⟩), hs⟩

private lemma k_and_sound {C D R : LinKLine (Fin 4)} (h : IsLinKAndIntro C D R) :
    ∀ a, LinKLineSat a C → LinKLineSat a D → LinKLineSat a R := by
  classical
  obtain ⟨T, U, _, _, rfl⟩ := h
  intro a hC hD
  obtain ⟨S, hS, hs⟩ := hC
  obtain ⟨V, hV, hv⟩ := hD
  by_cases hST : S = T
  · by_cases hVU : V = U
    · subst S
      subst V
      refine ⟨T ∪ U, Finset.mem_union_right _ (Finset.mem_singleton_self _), ?_⟩
      intro e he
      exact (Finset.mem_union.mp he).elim (hs e) (hv e)
    · exact ⟨V, Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_erase.mpr ⟨hVU, hV⟩)), hv⟩
  · exact ⟨S, Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_erase.mpr ⟨hST, hS⟩)), hs⟩

private lemma k_weak_sound {C D : LinKLine (Fin 4)} (h : IsLinKWeakening C D) :
    ∀ a, LinKLineSat a C → LinKLineSat a D := by
  intro a
  rintro ⟨T, hT, hs⟩
  rcases h T hT with ⟨S, hS, himp⟩ | himp
  · exact ⟨S, hS, himp a hs⟩
  · obtain ⟨q, hq, hsat⟩ := himp a hs
    exact ⟨{q}, hq, (singleton_sat a q).mpr hsat⟩

private def support (A : Finset (Fin 6)) : Region := A.biUnion bad

private lemma support_union (A B : Finset (Fin 6)) :
    support (A ∪ B) = support A ∪ support B := by
  simp only [support, Finset.union_biUnion]

private inductive Trace : List Region → Finset (Fin 6) → ℕ → Prop
  | nil : Trace [] ∅ 0
  | ax {π A b} (i : Fin 6) : Trace π A b → Trace (bad i :: π) (insert i A) b
  | step {π A b C D R} : Trace π A b → C ∈ π → D ∈ π →
      R ⊆ C ∪ D → Closed R → Trace (R :: π) A (b + 1)

private lemma trace_count {π A b} (h : Trace π A b) : A.card + b ≤ π.length := by
  induction h with
  | nil => simp
  | @ax π A b i _ ih =>
    have hcard := Finset.card_insert_le i A
    simp only [List.length_cons]
    omega
  | step _ _ _ _ _ ih =>
    simp only [List.length_cons]
    omega

private lemma trace_closed {π A b} (h : Trace π A b) :
    ∀ R ∈ π, Closed R := by
  induction h with
  | nil => simp
  | ax i _ ih =>
    intro R hR
    rcases List.mem_cons.mp hR with rfl | hR
    · rw [← fals_atom]
      exact closed_lin _
    · exact ih R hR
  | step _ _ _ _ hclosed ih =>
    intro R hR
    rcases List.mem_cons.mp hR with rfl | hR
    · exact hclosed
    · exact ih R hR

private def Separate (Q : Finset Region) (sources : Region → Finset (Fin 6)) : Prop :=
  ∀ ⦃C D : Region⦄, C ∈ Q → D ∈ Q → C ≠ D → Disjoint (sources C) (sources D)

private structure Allocation (Q : Finset Region) (A : Finset (Fin 6)) (b : ℕ) where
  sources : Region → Finset (Fin 6)
  covers : ∀ R ∈ Q, R ⊆ support (sources R)
  allowed : Q.biUnion sources ⊆ A
  count : (Q.biUnion sources).card ≤ Q.card + b
  separate : (Q.biUnion sources).card = Q.card + b → Separate Q sources

private lemma separate_insert {Q : Finset Region} {R : Region} {f : Region → Finset (Fin 6)}
    (hsep : Separate Q f) (hd : Disjoint (f R) (Q.biUnion f)) : Separate (insert R Q) f := by
  intro C D hC hD hne
  rcases Finset.mem_insert.mp hC with rfl | hCold
  · have hm : D ∈ Q := (Finset.mem_insert.mp hD).resolve_left (Ne.symm hne)
    exact hd.mono_right (fun _ hs => Finset.mem_biUnion.mpr ⟨D, hm, hs⟩)
  · rcases Finset.mem_insert.mp hD with rfl | hD
    · apply Finset.disjoint_left.mpr
      intro j hj hjD
      exact Finset.disjoint_left.mp hd hjD (Finset.mem_biUnion.mpr ⟨C, hCold, hj⟩)
    · exact hsep hCold hD hne

private lemma extend_axiom {Q : Finset Region} {A : Finset (Fin 6)} {b : ℕ}
    (i : Fin 6) (hi : bad i ∈ Q) (al : Allocation (Q.erase (bad i)) A b) :
    Nonempty (Allocation Q (insert i A) b) := by
  classical
  let R := bad i
  let Q₀ := Q.erase R
  let f : Region → Finset (Fin 6) := fun S => if S = R then {i} else al.sources S
  have hf : ∀ S ∈ Q₀, f S = al.sources S := fun S hS =>
    if_neg (Finset.mem_erase.mp hS).1
  have hQ : insert R Q₀ = Q := Finset.insert_erase hi
  have hbase : Q₀.biUnion f = Q₀.biUnion al.sources := Finset.biUnion_congr rfl hf
  have htotal : Q.biUnion f = insert i (Q₀.biUnion al.sources) := by
    calc
      Q.biUnion f = (insert R Q₀).biUnion f := congrArg (fun S => S.biUnion f) hQ.symm
      _ = _ := by rw [Finset.biUnion_insert, hbase]; simp [f]
  have hcard : Q₀.card + 1 = Q.card := Finset.card_erase_add_one hi
  have hinsert := Finset.card_insert_le i (Q₀.biUnion al.sources)
  refine ⟨⟨f, ?_, ?_, ?_, ?_⟩⟩
  · intro S hS
    by_cases he : S = R
    · subst S
      simp [f, support, R]
    · have hmem : S ∈ Q₀ := Finset.mem_erase.mpr ⟨he, hS⟩
      rw [hf S hmem]
      exact al.covers S hmem
  · rw [htotal]
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (al.allowed hj)
  · rw [htotal]
    have hb : (Q₀.biUnion al.sources).card ≤ Q₀.card + b := al.count
    omega
  · intro htight
    rw [htotal] at htight
    have hb : (Q₀.biUnion al.sources).card ≤ Q₀.card + b := al.count
    have hsmall : (Q₀.biUnion al.sources).card = Q₀.card + b := by omega
    have hnot : i ∉ Q₀.biUnion al.sources := by
      intro hm
      rw [Finset.insert_eq_of_mem hm] at htight
      omega
    rw [← hQ]
    apply separate_insert
    · intro C D hC hD hne
      rw [hf C hC, hf D hD]
      exact al.separate hsmall hC hD hne
    · rw [hbase]
      simp [f, hnot]

private lemma extend_step {Q : Finset Region} {A : Finset (Fin 6)} {b : ℕ}
    {C D R : Region} (hR : R ∈ Q) (hsub : R ⊆ C ∪ D)
    (al : Allocation (insert C (insert D (Q.erase R))) A b) :
    Nonempty (Allocation Q A (b + 1)) := by
  classical
  let Q₀ := Q.erase R
  let Q₁ := insert C (insert D Q₀)
  let f : Region → Finset (Fin 6) :=
    fun S => if S = R then al.sources C ∪ al.sources D else al.sources S
  have hf : ∀ S ∈ Q₀, f S = al.sources S := fun S hS =>
    if_neg (Finset.mem_erase.mp hS).1
  have hQ : insert R Q₀ = Q := Finset.insert_erase hR
  have hbase : Q₀.biUnion f = Q₀.biUnion al.sources := Finset.biUnion_congr rfl hf
  have htotal : Q.biUnion f = Q₁.biUnion al.sources := by
    calc
      Q.biUnion f = (insert R Q₀).biUnion f := congrArg (fun S => S.biUnion f) hQ.symm
      _ = _ := by
        rw [Finset.biUnion_insert, hbase]
        simp [f, Q₁, Finset.biUnion_insert, Finset.union_assoc]
  have hc : C ∈ Q₁ := Finset.mem_insert_self _ _
  have hd : D ∈ Q₁ := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hq : Q₀ ⊆ Q₁ := fun _ h =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have hcard : Q₀.card + 1 = Q.card := Finset.card_erase_add_one hR
  have hdcard := Finset.card_insert_le D Q₀
  have hccard : Q₁.card ≤ (insert D Q₀).card + 1 := Finset.card_insert_le C _
  refine ⟨⟨f, ?_, htotal ▸ al.allowed, ?_, ?_⟩⟩
  · intro S hS
    by_cases he : S = R
    · subst S
      simp only [f, if_pos rfl, support_union]
      intro a ha
      rcases Finset.mem_union.mp (hsub ha) with ha | ha
      · exact Finset.mem_union_left _ (al.covers C hc ha)
      · exact Finset.mem_union_right _ (al.covers D hd ha)
    · have hm : S ∈ Q₀ := Finset.mem_erase.mpr ⟨he, hS⟩
      rw [hf S hm]
      exact al.covers S (hq hm)
  · rw [htotal]
    have hb := al.count
    change (Q₁.biUnion al.sources).card ≤ Q₁.card + b at hb
    omega
  · intro htight
    rw [htotal] at htight
    have hb := al.count
    change (Q₁.biUnion al.sources).card ≤ Q₁.card + b at hb
    have hsmall : (Q₁.biUnion al.sources).card = Q₁.card + b := by omega
    have hnewC : C ∉ Q₀ := by
      intro hm
      have he : Q₁ = insert D Q₀ :=
        Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hm)
      rw [he] at hb htight
      omega
    have hnewD : D ∉ Q₀ := by
      intro hm
      rw [Finset.insert_eq_of_mem hm] at hccard
      omega
    have hs := al.separate hsmall
    rw [← hQ]
    apply separate_insert
    · intro S T hS hT hne
      rw [hf S hS, hf T hT]
      exact hs (hq hS) (hq hT) hne
    · rw [hbase]
      simp only [f, if_pos rfl, Finset.disjoint_union_left]
      constructor
      · apply Finset.disjoint_left.mpr
        intro j hj hm
        obtain ⟨S, hS, hSj⟩ := Finset.mem_biUnion.mp hm
        have hne : C ≠ S := fun he => hnewC (he ▸ hS)
        exact Finset.disjoint_left.mp (hs hc (hq hS) hne) hj hSj
      · apply Finset.disjoint_left.mpr
        intro j hj hm
        obtain ⟨S, hS, hSj⟩ := Finset.mem_biUnion.mp hm
        have hne : D ≠ S := fun he => hnewD (he ▸ hS)
        exact Finset.disjoint_left.mp (hs hd (hq hS) hne) hj hSj

private lemma allocate {π A b} (h : Trace π A b) (Q : Finset Region)
    (hQ : ∀ R ∈ Q, R ∈ π) : Nonempty (Allocation Q A b) := by
  classical
  induction h generalizing Q with
  | nil =>
    have he : Q = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun R hR => by simpa using hQ R hR)
    subst Q
    exact ⟨⟨fun _ => ∅, by simp, by simp, by simp, by simp [Separate]⟩⟩
  | @ax π A b i hp ih =>
    by_cases hi : bad i ∈ Q
    · have hprev : ∀ R ∈ Q.erase (bad i), R ∈ π := by
        intro R hR
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hR
        exact (List.mem_cons.mp (hQ R hm)).resolve_left hne
      obtain ⟨al⟩ := ih _ hprev
      exact extend_axiom i hi al
    · have hprev : ∀ R ∈ Q, R ∈ π := by
        intro R hR
        exact (List.mem_cons.mp (hQ R hR)).resolve_left (fun he => hi (he ▸ hR))
      obtain ⟨al⟩ := ih Q hprev
      exact ⟨⟨al.sources, al.covers, fun _ hm => Finset.mem_insert_of_mem (al.allowed hm),
        al.count, al.separate⟩⟩
  | @step π A b C D R hp hC hD hsub hclosed ih =>
    by_cases hr : R ∈ Q
    · have hprev : ∀ S ∈ insert C (insert D (Q.erase R)), S ∈ π := by
        intro S hS
        rcases Finset.mem_insert.mp hS with rfl | hS
        · exact hC
        rcases Finset.mem_insert.mp hS with rfl | hS
        · exact hD
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hS
        exact (List.mem_cons.mp (hQ S hm)).resolve_left hne
      obtain ⟨al⟩ := ih _ hprev
      exact extend_step hr hsub al
    · have hprev : ∀ S ∈ Q, S ∈ π := by
        intro S hS
        exact (List.mem_cons.mp (hQ S hS)).resolve_left (fun he => hr (he ▸ hS))
      obtain ⟨al⟩ := ih Q hprev
      have hb := al.count
      exact ⟨⟨al.sources, al.covers, al.allowed, by omega, fun ht => False.elim (by omega)⟩⟩

private def point (a b c d : Bool) : Assignment := ![a, b, c, d]

private abbrev Exclusive (i : Fin 6) (a : Assignment) : Prop :=
  a ∈ bad i ∧ ∀ j : Fin 6, a ∈ bad j → j = i

private def sample : Fin 6 → Assignment :=
  ![point false false true false, point true false false false, point true false true false,
    point true false false true, point false true true false, point false true false true]

private lemma sample_exclusive (i : Fin 6) : Exclusive i (sample i) := by
  fin_cases i <;> decide +kernel

private lemma bad_proper (i : Fin 6) : bad i ≠ (Finset.univ : Region) := by
  intro h
  by_cases hi : i = 0
  · have hs : sample 1 ∈ bad i := h.symm ▸ Finset.mem_univ _
    have he : i = 1 := (sample_exclusive 1).2 i hs
    exact (by decide : (0 : Fin 6) ≠ 1) (hi.symm.trans he)
  · exact hi ((sample_exclusive 0).2 i (h.symm ▸ Finset.mem_univ _))

private lemma point_mix (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ c₀ c₁ c₂ c₃ : Bool) :
    mix (point a₀ a₁ a₂ a₃) (point b₀ b₁ b₂ b₃) (point c₀ c₁ c₂ c₃) =
      point ((a₀ ^^ b₀) ^^ c₀) ((a₁ ^^ b₁) ^^ c₁) ((a₂ ^^ b₂) ^^ c₂) ((a₃ ^^ b₃) ^^ c₃) := by
  funext i
  fin_cases i <;> rfl

private lemma first_plane {S : Region} (hS : Closed S)
    (h : ∀ a, Exclusive 0 a → a ∈ S) (c d : Bool) :
    point false false c d ∈ S := by
  have h10 := h (point false false true false) (by decide +kernel)
  have h01 := h (point false false false true) (by decide +kernel)
  have h11 := h (point false false true true) (by decide +kernel)
  have h00 : point false false false false ∈ S := by
    simpa [point_mix] using (hS h10 h01 h11)
  cases c <;> cases d
  · exact h00
  · exact h01
  · exact h10
  · exact h11

private lemma second_plane {S : Region} (hS : Closed S)
    (h : ∀ a, Exclusive 1 a → a ∈ S) (c d : Bool) :
    point c d false false ∈ S := by
  have h10 := h (point true false false false) (by decide +kernel)
  have h01 := h (point false true false false) (by decide +kernel)
  have h11 := h (point true true false false) (by decide +kernel)
  have h00 : point false false false false ∈ S := by
    simpa [point_mix] using (hS h10 h01 h11)
  cases c <;> cases d
  · exact h00
  · exact h01
  · exact h10
  · exact h11

private lemma planes_span {S : Region} (hS : Closed S)
    (h₀ : ∀ a, Exclusive 0 a → a ∈ S) (h₁ : ∀ a, Exclusive 1 a → a ∈ S) :
    S = Finset.univ := by
  apply Finset.eq_univ_iff_forall.mpr
  intro a
  have he : mix (point false false (a 2) (a 3)) (point (a 0) (a 1) false false)
      (point false false false false) = a := by
    rw [point_mix]
    funext i
    fin_cases i <;> simp [point]
  rw [← he]
  exact hS (first_plane hS h₀ _ _) (second_plane hS h₁ _ _)
    (first_plane hS h₀ false false)

private lemma mix_cancel_right (a b c : Assignment) : mix (mix a b c) b c = a := by
  funext i
  simp only [mix]
  cases a i <;> cases b i <;> cases c i <;> rfl

private lemma mix_cancel_left (a b c : Assignment) : mix (mix a b c) a c = b := by
  funext i
  simp only [mix]
  cases a i <;> cases b i <;> cases c i <;> rfl

private lemma disjoint_of_cover {C D : Region} (hC : Closed C) (hD : Closed D)
    (hpC : C ≠ Finset.univ) (hpD : D ≠ Finset.univ)
    (hc : ∀ a, a ∈ C ∪ D) : Disjoint C D := by
  classical
  have hex (S : Region) (hp : S ≠ Finset.univ) : ∃ a, a ∉ S :=
    not_forall.mp fun h => hp (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨a, ha⟩ := hex D hpD
  obtain ⟨b, hb⟩ := hex C hpC
  have haC := (Finset.mem_union.mp (hc a)).resolve_right ha
  have hbD := (Finset.mem_union.mp (hc b)).resolve_left hb
  apply Finset.disjoint_left.mpr
  intro c hcC hcD
  rcases Finset.mem_union.mp (hc (mix a b c)) with hm | hm
  · exact hb (mix_cancel_left a b c ▸ hC hm haC hcC)
  · exact ha (mix_cancel_right a b c ▸ hD hm hbD hcD)

private lemma exclusive_source {i : Fin 6} {a : Assignment} {A : Finset (Fin 6)}
    (he : Exclusive i a) (ha : a ∈ support A) : i ∈ A := by
  obtain ⟨j, hj, hm⟩ := Finset.mem_biUnion.mp ha
  exact he.2 j hm ▸ hj

private lemma root_impossible {C D : Region} {A B : Finset (Fin 6)}
    (hC : Closed C) (hD : Closed D) (hpC : C ≠ Finset.univ) (hpD : D ≠ Finset.univ)
    (hc : ∀ a, a ∈ C ∪ D) (hA : C ⊆ support A) (hB : D ⊆ support B)
    (hs : Disjoint A B) : False := by
  have hin (i : Fin 6) : i ∈ A ∨ i ∈ B := by
    rcases Finset.mem_union.mp (hc (sample i)) with ha | hb
    · exact Or.inl (exclusive_source (sample_exclusive i) (hA ha))
    · exact Or.inr (exclusive_source (sample_exclusive i) (hB hb))
  have forceC {i : Fin 6} (hi : i ∈ A) (a : Assignment) (he : Exclusive i a) : a ∈ C :=
    (Finset.mem_union.mp (hc a)).resolve_right
      (fun hm => Finset.disjoint_left.mp hs hi (exclusive_source he (hB hm)))
  have forceD {i : Fin 6} (hi : i ∈ B) (a : Assignment) (he : Exclusive i a) : a ∈ D :=
    (Finset.mem_union.mp (hc a)).resolve_left
      (fun hm => Finset.disjoint_left.mp hs (exclusive_source he (hA hm)) hi)
  have hdis := Finset.disjoint_left.mp (disjoint_of_cover hC hD hpC hpD hc)
  rcases hin 0 with h₀ | h₀ <;> rcases hin 1 with h₁ | h₁
  · exact hpC (planes_span hC (forceC h₀) (forceC h₁))
  · exact hdis (first_plane hC (forceC h₀) false false) (second_plane hD (forceD h₁) false false)
  · exact hdis (second_plane hC (forceC h₁) false false) (first_plane hD (forceD h₀) false false)
  · exact hpD (planes_span hD (forceD h₀) (forceD h₁))

private lemma trace_lower {π A b} (h : Trace π A b) (hfull : Finset.univ ∈ π) :
    12 ≤ π.length := by
  classical
  induction h with
  | nil => simp at hfull
  | @ax π A b i hprev ih =>
    rcases List.mem_cons.mp hfull with he | hfull
    · exact (bad_proper i he.symm).elim
    · simp only [List.length_cons]
      have hlen := ih hfull
      omega
  | @step π A b C D R hprev hC hD hsub hclosed ih =>
    by_cases hprevFull : (Finset.univ : Region) ∈ π
    · simp only [List.length_cons]
      have hlen := ih hprevFull
      omega
    have he : (Finset.univ : Region) = R := (List.mem_cons.mp hfull).resolve_right hprevFull
    have hpC : C ≠ Finset.univ := fun e => hprevFull (e ▸ hC)
    have hpD : D ≠ Finset.univ := fun e => hprevFull (e ▸ hD)
    have hc : ∀ a, a ∈ C ∪ D := fun a => hsub (he ▸ Finset.mem_univ a)
    have hne : C ≠ D := by
      intro e
      apply hpC
      apply Finset.eq_univ_iff_forall.mpr
      intro a
      simpa [← e] using hc a
    let Q : Finset Region := {C, D}
    have hmC : C ∈ Q := by simp [Q]
    have hmD : D ∈ Q := by simp [Q]
    have hQ : ∀ S ∈ Q, S ∈ π := by
      intro S hS
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl
      · exact hC
      · exact hD
    obtain ⟨al⟩ := allocate hprev Q hQ
    have hcoverC := al.covers C hmC
    have hcoverD := al.covers D hmD
    have hall : Q.biUnion al.sources = Finset.univ := by
      apply Finset.eq_univ_iff_forall.mpr
      intro i
      rcases Finset.mem_union.mp (hc (sample i)) with hi | hi
      · exact Finset.mem_biUnion.mpr ⟨C, hmC, exclusive_source (sample_exclusive i) (hcoverC hi)⟩
      · exact Finset.mem_biUnion.mpr ⟨D, hmD, exclusive_source (sample_exclusive i) (hcoverD hi)⟩
    have hA : A = Finset.univ := by
      apply Finset.eq_univ_iff_forall.mpr
      intro i
      apply al.allowed
      rw [hall]
      exact Finset.mem_univ i
    have hAc : A.card = 6 := by simp [hA]
    have hL : (Q.biUnion al.sources).card = 6 := by simp [hall]
    have hQc : Q.card = 2 := by simp [Q, hne]
    have hlen := trace_count hprev
    have hcount := al.count
    by_contra hshort
    have htight : (Q.biUnion al.sources).card = Q.card + b := by
      simp only [List.length_cons] at hshort
      omega
    exact root_impossible (trace_closed hprev C hC) (trace_closed hprev D hD)
      hpC hpD hc hcoverC hcoverD (al.separate htight hmC hmD hne)

private lemma trace_of_lin {π : List (LinClause (Fin 4))}
    (h : IsLinDerivation (linOfClause '' formula) π) :
    ∃ A b, Trace (π.map falsLin) A b := by
  induction h with
  | nil => exact ⟨∅, 0, Trace.nil⟩
  | @ax π C _ hC ih =>
    obtain ⟨A, b, ht⟩ := ih
    obtain ⟨E, hE, rfl⟩ := hC
    obtain ⟨i, rfl⟩ := atom_of_mem hE
    exact ⟨insert i A, b, by simpa only [List.map_cons, fals_atom] using Trace.ax i ht⟩
  | @res π C D R _ hC hD hr ih =>
    obtain ⟨A, b, ht⟩ := ih
    exact ⟨A, b + 1, Trace.step ht (List.mem_map.mpr ⟨C, hC, rfl⟩)
      (List.mem_map.mpr ⟨D, hD, rfl⟩) (lin_infer (lin_res_sound hr)) (closed_lin R)⟩
  | @weak π C D _ hC hw ih =>
    obtain ⟨A, b, ht⟩ := ih
    have hm : falsLin C ∈ π.map falsLin := List.mem_map.mpr ⟨C, hC, rfl⟩
    exact ⟨A, b + 1, Trace.step ht hm hm (lin_infer (fun a hsat _ => hw a hsat)) (closed_lin D)⟩

private lemma trace_of_k {π : List (LinKLine (Fin 4))}
    (h : IsLinKDerivation 1 IsLinKWeakening (linKOfClause '' formula) π) :
    ∃ A b, Trace (π.map falsK) A b := by
  induction h with
  | nil => exact ⟨∅, 0, Trace.nil⟩
  | @ax π C _ hC _ ih =>
    obtain ⟨A, b, ht⟩ := ih
    obtain ⟨E, hE, rfl⟩ := hC
    obtain ⟨i, rfl⟩ := atom_of_mem hE
    exact ⟨insert i A, b, by simpa only [List.map_cons, fals_k_atom] using Trace.ax i ht⟩
  | @cut π C D R _ hC hD hr hwidth ih =>
    obtain ⟨A, b, ht⟩ := ih
    exact ⟨A, b + 1, Trace.step ht (List.mem_map.mpr ⟨C, hC, rfl⟩)
      (List.mem_map.mpr ⟨D, hD, rfl⟩) (k_infer (k_cut_sound hr)) (closed_k R hwidth)⟩
  | @andIntro π C D R _ hC hD hr hwidth ih =>
    obtain ⟨A, b, ht⟩ := ih
    exact ⟨A, b + 1, Trace.step ht (List.mem_map.mpr ⟨C, hC, rfl⟩)
      (List.mem_map.mpr ⟨D, hD, rfl⟩) (k_infer (k_and_sound hr)) (closed_k R hwidth)⟩
  | @weak π C D _ hC hw hwidth ih =>
    obtain ⟨A, b, ht⟩ := ih
    have hm : falsK C ∈ π.map falsK := List.mem_map.mpr ⟨C, hC, rfl⟩
    exact ⟨A, b + 1, Trace.step ht hm hm
      (k_infer (fun a hsat _ => k_weak_sound hw a hsat)) (closed_k D hwidth)⟩

private lemma lin_bound (π : List (LinClause (Fin 4))) (h : IsLinRefutation formula π) :
    12 ≤ π.length := by
  obtain ⟨A, b, ht⟩ := trace_of_lin h.1
  have hm : falsLin ∅ ∈ π.map falsLin := List.mem_map.mpr ⟨_, h.2, rfl⟩
  rw [fals_empty_lin] at hm
  simpa only [List.length_map] using trace_lower ht hm

private lemma k_bound (π : List (LinKLine (Fin 4))) (h : IsLinKRefutation 1 formula π) :
    12 ≤ π.length := by
  obtain ⟨A, b, ht⟩ := trace_of_k h.1
  have hm : falsK ∅ ∈ π.map falsK := List.mem_map.mpr ⟨_, h.2, rfl⟩
  rw [fals_empty_k] at hm
  simpa only [List.length_map] using trace_lower ht hm

end PEqualNP.Outside.L_pcx_067

theorem PEqualNP.Outside.L_pcx_067 : (∀ π : List (PEqualNP.ProofComplexity.LinClause (Fin 4)), PEqualNP.ProofComplexity.IsLinRefutation ({{((0 : Fin 4), true), (1, true)}, {((2 : Fin 4), true), (3, true)}, {((0 : Fin 4), false), (2, false)}, {((0 : Fin 4), false), (3, false)}, {((1 : Fin 4), false), (2, false)}, {((1 : Fin 4), false), (3, false)}} : Set (PEqualNP.ProofComplexity.Clause (Fin 4))) π → 12 ≤ π.length) ∧ (∀ π : List (PEqualNP.ProofComplexity.LinKLine (Fin 4)), PEqualNP.ProofComplexity.IsLinKRefutation 1 ({{((0 : Fin 4), true), (1, true)}, {((2 : Fin 4), true), (3, true)}, {((0 : Fin 4), false), (2, false)}, {((0 : Fin 4), false), (3, false)}, {((1 : Fin 4), false), (2, false)}, {((1 : Fin 4), false), (3, false)}} : Set (PEqualNP.ProofComplexity.Clause (Fin 4))) π → 12 ≤ π.length) := by
  exact ⟨PEqualNP.Outside.L_pcx_067.lin_bound, PEqualNP.Outside.L_pcx_067.k_bound⟩
