import PEqualNP.Defs
import PEqualNP.Defs.ComparatorBank

namespace PEqualNP.Outside.L_meta_95798

open PEqualNP.ComparatorBank

private def Mono {n : Nat} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x y : Fin n → Bool, (∀ j, x j ≤ y j) → f x ≤ f y

private theorem bool_and_le {a b a' b' : Bool} (ha : a ≤ a') (hb : b ≤ b') :
    (a && b) ≤ (a' && b') := by
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp_all

private theorem bool_or_le {a b a' b' : Bool} (ha : a ≤ a') (hb : b ≤ b') :
    (a || b) ≤ (a' || b') := by
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp_all

private theorem applyComp_mono {n : Nat} (c : Fin n × Fin n) {x y : Fin n → Bool}
    (hxy : ∀ j, x j ≤ y j) : ∀ l, applyComp x c l ≤ applyComp y c l := by
  intro l
  unfold applyComp
  split_ifs
  · exact bool_and_le (hxy c.1) (hxy c.2)
  · exact bool_or_le (hxy c.1) (hxy c.2)
  · exact hxy l

private theorem run_mono {n : Nat} (N : Network n) {x y : Fin n → Bool}
    (hxy : ∀ j, x j ≤ y j) : ∀ l, run N x l ≤ run N y l := by
  induction N generalizing x y with
  | nil => exact fun l => hxy l
  | cons c cs ih =>
    intro l
    unfold run
    rw [List.foldl_cons, List.foldl_cons]
    exact ih (applyComp_mono c hxy) l

private theorem bank_mono {n : Nat} (N : Network n) : ∀ f ∈ bank N, Mono f := by
  intro f hf x y hxy
  unfold bank at hf
  rw [List.mem_append] at hf
  rcases hf with h1 | h2
  · rw [List.mem_map] at h1
    rcases h1 with ⟨i, _, rfl⟩
    exact hxy i
  · rw [List.mem_flatMap] at h2
    rcases h2 with ⟨t, _, ht⟩
    unfold compOut at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact bool_and_le (run_mono (N.take t.val) hxy N[t].1) (run_mono (N.take t.val) hxy N[t].2)
    · exact bool_or_le (run_mono (N.take t.val) hxy N[t].1) (run_mono (N.take t.val) hxy N[t].2)

private theorem wireVals_step_length (gates : List Gate) :
    ∀ vals : List Bool, (gates.foldl (fun v g => v ++ [gateVal v g]) vals).length = vals.length + gates.length := by
  induction gates with
  | nil => intro vals; simp
  | cons g gs ih =>
    intro vals
    rw [List.foldl_cons, ih]
    simp; omega

private theorem wireVals_length {n : Nat} (B : List ((Fin n → Bool) → Bool)) (gates : List Gate) (x : Fin n → Bool) :
    (wireVals B gates x).length = B.length + gates.length := by
  unfold wireVals
  rw [wireVals_step_length]
  simp

private theorem foldl_gate_prefix (gates : List Gate) :
    ∀ (vals : List Bool) (w : Nat), w < vals.length →
      (gates.foldl (fun v g => v ++ [gateVal v g]) vals).getD w false = vals.getD w false := by
  induction gates with
  | nil => intro vals w _; simp
  | cons g gs ih =>
    intro vals w hw
    rw [List.foldl_cons]
    have hw2 : w < (vals ++ [gateVal vals g]).length := by simp; omega
    rw [ih _ w hw2]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hw]

private theorem foldl_gate_at (gates : List Gate) :
    ∀ (vals : List Bool) (k : Nat) (hk : k < gates.length),
      (gates.foldl (fun v g => v ++ [gateVal v g]) vals).getD (vals.length + k) false =
        gateVal ((gates.take k).foldl (fun v g => v ++ [gateVal v g]) vals) (gates[k]'hk) := by
  induction gates with
  | nil => intro vals k hk; simp at hk
  | cons g gs ih =>
    intro vals k hk
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.foldl_cons, List.getElem_cons_zero, List.take_zero, List.foldl_nil]
      have hlen : vals.length < (vals ++ [gateVal vals g]).length := by simp
      rw [foldl_gate_prefix gs _ vals.length hlen]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
    | succ k' =>
      simp only [List.foldl_cons, List.getElem_cons_succ, List.take_succ_cons]
      have hk' : k' < gs.length := Nat.lt_of_succ_lt_succ hk
      have ih1 := ih (vals ++ [gateVal vals g]) k' hk'
      have hlen : (vals ++ [gateVal vals g]).length = vals.length + 1 := by simp
      rw [hlen] at ih1
      have hassoc : vals.length + (k' + 1) = vals.length + 1 + k' := by omega
      rw [hassoc]
      exact ih1

private theorem foldl_gate_take_prefix (gates : List Gate) (vals : List Bool) (k : Nat) (i : Nat)
    (hi : i < vals.length + k) :
    ((gates.take k).foldl (fun v g => v ++ [gateVal v g]) vals).getD i false =
      (gates.foldl (fun v g => v ++ [gateVal v g]) vals).getD i false := by
  by_cases hk : k ≤ gates.length
  · have hlen : ((gates.take k).foldl (fun v g => v ++ [gateVal v g]) vals).length =
        vals.length + (gates.take k).length := wireVals_step_length _ _
    have hilt : i < ((gates.take k).foldl (fun v g => v ++ [gateVal v g]) vals).length := by
      rw [hlen, List.length_take_of_le hk]; exact hi
    have hsplit : gates.take k ++ gates.drop k = gates := List.take_append_drop k gates
    conv_rhs => rw [← hsplit, List.foldl_append]
    exact (foldl_gate_prefix (gates.drop k) _ i hilt).symm
  · have hkge : gates.length ≤ k := Nat.le_of_not_ge hk
    rw [List.take_of_length_le hkge]

private theorem evalWire_base {n : Nat} (B : List ((Fin n → Bool) → Bool)) (gates : List Gate)
    (x : Fin n → Bool) {w : Nat} (hw : w < B.length) :
    evalWire B gates x w = (B[w]'hw) x := by
  unfold evalWire wireVals
  have hw2 : w < (B.map (fun f => f x)).length := by simp [hw]
  rw [foldl_gate_prefix gates _ w hw2]
  simp [List.getD_eq_getElem?_getD, hw]

private theorem evalWire_gate {n : Nat} (B : List ((Fin n → Bool) → Bool)) (gates : List Gate)
    (hwf : WellFormed B gates) (hpos : Positive gates)
    (x : Fin n → Bool) {g : Nat} (hg : g < gates.length) :
    (gates[g]'hg).op ≠ Op.not ∧
    (((gates[g]'hg).op = Op.and →
      (evalWire B gates x (B.length + g) =
        (evalWire B gates x (gates[g]'hg).a && evalWire B gates x (gates[g]'hg).b))) ∧
     ((gates[g]'hg).op = Op.or →
      (evalWire B gates x (B.length + g) =
        (evalWire B gates x (gates[g]'hg).a || evalWire B gates x (gates[g]'hg).b)))) := by
  have hmem : gates[g]'hg ∈ gates := List.getElem_mem hg
  have hnot := hpos _ hmem
  have ⟨ha, hb⟩ := hwf ⟨g, hg⟩
  have ha' : (gates[g]'hg).a < (B.map (fun f => f x)).length + g := by simp; exact ha
  have hb' : (gates[g]'hg).b < (B.map (fun f => f x)).length + g := by simp; exact hb
  have hpa := foldl_gate_take_prefix gates (B.map (fun f => f x)) g (gates[g]'hg).a ha'
  have hpb := foldl_gate_take_prefix gates (B.map (fun f => f x)) g (gates[g]'hg).b hb'
  refine ⟨hnot, ?_, ?_⟩
  · intro hand
    have hlen : B.length + g = (B.map (fun f => f x)).length + g := by simp
    have hgv : gateVal ((gates.take g).foldl (fun v g => v ++ [gateVal v g]) (B.map (fun f => f x))) (gates[g]'hg) =
        (((gates.take g).foldl (fun v g => v ++ [gateVal v g]) (B.map (fun f => f x))).getD (gates[g]'hg).a false &&
         ((gates.take g).foldl (fun v g => v ++ [gateVal v g]) (B.map (fun f => f x))).getD (gates[g]'hg).b false) := by
      unfold gateVal; rw [hand]
    unfold evalWire wireVals
    rw [hlen, foldl_gate_at gates (B.map (fun f => f x)) g hg, hgv, hpa, hpb]
  · intro hor
    have hlen : B.length + g = (B.map (fun f => f x)).length + g := by simp
    have hgv : gateVal ((gates.take g).foldl (fun v g => v ++ [gateVal v g]) (B.map (fun f => f x))) (gates[g]'hg) =
        (((gates.take g).foldl (fun v g => v ++ [gateVal v g]) (B.map (fun f => f x))).getD (gates[g]'hg).a false ||
         ((gates.take g).foldl (fun v g => v ++ [gateVal v g]) (B.map (fun f => f x))).getD (gates[g]'hg).b false) := by
      unfold gateVal; rw [hor]
    unfold evalWire wireVals
    rw [hlen, foldl_gate_at gates (B.map (fun f => f x)) g hg, hgv, hpa, hpb]

private theorem evalWire_mono {n : Nat} (B : List ((Fin n → Bool) → Bool)) (gates : List Gate)
    (hB : ∀ f ∈ B, Mono f) (hwf : WellFormed B gates) (hpos : Positive gates) :
    ∀ w < B.length + gates.length, Mono (fun x => evalWire B gates x w) := by
  intro w hw
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hwb : w < B.length
    · intro x y hxy
      dsimp only
      rw [evalWire_base B gates x hwb, evalWire_base B gates y hwb]
      exact hB (B[w]'hwb) (List.getElem_mem hwb) x y hxy
    · obtain ⟨g, rfl⟩ : ∃ g, w = B.length + g := ⟨w - B.length, by omega⟩
      have hg : g < gates.length := by omega
      have hnot := (evalWire_gate B gates hwf hpos default hg).1
      have ⟨ha, hb⟩ := hwf ⟨g, hg⟩
      change (gates[g]'hg).a < B.length + g at ha
      change (gates[g]'hg).b < B.length + g at hb
      have iha := ih (gates[g]'hg).a (by omega) (by omega)
      have ihb := ih (gates[g]'hg).b (by omega) (by omega)
      intro x y hxy
      dsimp only
      have handx := (evalWire_gate B gates hwf hpos x hg).2.1
      have handy := (evalWire_gate B gates hwf hpos y hg).2.1
      have horx := (evalWire_gate B gates hwf hpos x hg).2.2
      have hory := (evalWire_gate B gates hwf hpos y hg).2.2
      cases hop : (gates[g]'hg).op with
      | and =>
        rw [handx hop, handy hop]
        exact bool_and_le (iha x y hxy) (ihb x y hxy)
      | or =>
        rw [horx hop, hory hop]
        exact bool_or_le (iha x y hxy) (ihb x y hxy)
      | not => exact False.elim (hnot hop)

private def wt {n : Nat} (x : Fin n → Bool) : Nat :=
  Finset.univ.sum fun j => if x j = true then 1 else 0

private theorem applyComp_wt {n : Nat} (v : Fin n → Bool) (c : Fin n × Fin n) :
    wt (applyComp v c) = wt v := by
  unfold wt
  by_cases h12 : c.1 = c.2
  · congr 1; ext l
    unfold applyComp
    by_cases h : l = c.1
    · subst h; rw [h12]; simp
    · have h2 : l ≠ c.2 := fun e => h (e.trans h12.symm)
      simp only [h, h2, ↓reduceIte]
  · have hsum : ∀ f : Fin n → Nat,
        Finset.univ.sum f = f c.1 + f c.2 + ((Finset.univ.erase c.1).erase c.2).sum f := by
      intro f
      have hc2 : c.2 ∈ Finset.univ.erase c.1 := Finset.mem_erase.mpr ⟨Ne.symm h12, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ c.1)]
      rw [← Finset.add_sum_erase (Finset.univ.erase c.1) f hc2, Nat.add_assoc]
    rw [hsum, hsum (fun j => if v j = true then 1 else 0)]
    have hrest : ((Finset.univ.erase c.1).erase c.2).sum (fun j => if applyComp v c j = true then 1 else 0) =
        ((Finset.univ.erase c.1).erase c.2).sum (fun j => if v j = true then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro l hl
      have hl2 : l ≠ c.2 := (Finset.mem_erase.mp hl).1
      have hl1 : l ≠ c.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      simp only [applyComp, hl1, hl2, ↓reduceIte]
    rw [hrest]
    have hv1 : applyComp v c c.1 = (v c.1 && v c.2) := by simp [applyComp]
    have hv2 : applyComp v c c.2 = (v c.1 || v c.2) := by simp [applyComp, Ne.symm h12]
    rw [hv1, hv2]
    cases v c.1 <;> cases v c.2 <;> simp

private theorem run_wt {n : Nat} (N : Network n) (x : Fin n → Bool) : wt (run N x) = wt x := by
  induction N generalizing x with
  | nil => rfl
  | cons c cs ih =>
    change wt (run cs (applyComp x c)) = wt x
    rw [ih (applyComp x c), applyComp_wt]

private theorem sorts_lane_iff {n : Nat} {N : Network n} (hS : Sorts N) (x : Fin n → Bool) :
    ∀ l : Fin n, run N x l = true ↔ n - wt x ≤ l.val := by
  have hwt : (Finset.univ.filter (fun j : Fin n => run N x j = true)).card = wt x := by
    rw [← run_wt N x]
    unfold wt
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  let T : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => run N x j = true)
  have hTcard : T.card = wt x := hwt
  let I : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => n - wt x ≤ j.val)
  have hIcard : I.card = wt x := by
    have hmap : I.map ⟨Fin.val, Fin.val_injective⟩ = Finset.Ico (n - wt x) n := by
      ext a
      simp only [I, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_Ico]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨hj, j.isLt⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨a, h2⟩, h1, rfl⟩
    have hc := congrArg Finset.card hmap
    rw [Finset.card_map, Nat.card_Ico] at hc
    have hle : wt x ≤ n := by
      unfold wt
      calc (Finset.univ.sum fun j : Fin n => if x j = true then 1 else 0)
          ≤ Finset.univ.sum (fun _ : Fin n => 1) := by
            apply Finset.sum_le_sum; intro j _; split_ifs <;> omega
        _ = n := by simp
    omega
  have hsub : T ⊆ I := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hlt
    have hlt' : a.val < n - wt x := Nat.lt_of_not_ge hlt
    let J : Finset (Fin n) := Finset.univ.filter (fun b : Fin n => a.val ≤ b.val)
    have hJT : J ⊆ T := by
      intro b hb
      rw [Finset.mem_filter] at hb ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hle : run N x a ≤ run N x b := hS x a b hb.2
      rw [ha.2] at hle
      cases hbval : run N x b with
      | true => rfl
      | false => rw [hbval] at hle; exact absurd hle (by decide)
    have hJcard : wt x < J.card := by
      have hmap : J.map ⟨Fin.val, Fin.val_injective⟩ = Finset.Ico a.val n := by
        ext z
        simp only [J, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Finset.mem_Ico]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨hj, j.isLt⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨z, h2⟩, h1, rfl⟩
      have hc := congrArg Finset.card hmap
      rw [Finset.card_map, Nat.card_Ico] at hc
      omega
    have hc := Finset.card_le_card hJT
    omega
  have heq : T = I := Finset.eq_of_subset_of_card_le hsub (by rw [hTcard, hIcard])
  intro l
  have hl : l ∈ T ↔ l ∈ I := by rw [heq]
  simpa [T, I] using hl

private def IsBinLaminar {n : Nat} (Q : Finset (Fin n)) (F : Finset (Finset (Fin n))) : Prop :=
  Q ∈ F ∧
  (∀ A ∈ F, A ⊆ Q ∧ A.Nonempty) ∧
  (∀ j ∈ Q, ({j} : Finset (Fin n)) ∈ F) ∧
  (∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) ∧
  (∀ A ∈ F, 2 ≤ A.card → ∃ L ∈ F, ∃ R ∈ F, Disjoint L R ∧ L ∪ R = A ∧ L.Nonempty ∧ R.Nonempty)

private noncomputable def maxSib {n : Nat} (F : Finset (Finset (Fin n))) (i : Fin n) : Nat :=
  (F.filter (fun A => i ∉ A)).sup Finset.card

private def cover1 {n : Nat} (F : Finset (Finset (Fin n))) (Q : Finset (Fin n)) (i : Fin n) : Prop :=
  Q.erase i ∈ F

private def cover2 {n : Nat} (F : Finset (Finset (Fin n))) (Q : Finset (Fin n)) (i : Fin n) : Prop :=
  ∃ A ∈ F, ∃ B ∈ F, i ∉ A ∧ i ∉ B ∧ A ∪ B = Q.erase i

open Classical in
private noncomputable def fVal {n : Nat} (F : Finset (Finset (Fin n))) (Q : Finset (Fin n)) (i : Fin n) : Nat :=
  if cover1 F Q i then 0
  else if cover2 F Q i then Q.card - 1
  else 2 * (Q.card - 1) - maxSib F i

private theorem maxSib_le {n : Nat} {Q : Finset (Fin n)} {F : Finset (Finset (Fin n))}
    (hF : IsBinLaminar Q F) {i : Fin n} (hi : i ∈ Q) : maxSib F i ≤ Q.card - 1 := by
  unfold maxSib
  apply Finset.sup_le
  intro A hA
  rw [Finset.mem_filter] at hA
  have hsub : A ⊆ Q.erase i := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun e => hA.2 (e ▸ hx), (hF.2.1 A hA.1).1 hx⟩
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_erase_of_mem hi] at hc

private theorem le_maxSib {n : Nat} {F : Finset (Finset (Fin n))} {i : Fin n}
    {A : Finset (Fin n)} (hA : A ∈ F) (hi : i ∉ A) : A.card ≤ maxSib F i := by
  unfold maxSib
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨hA, hi⟩)

private theorem laminar_split_classify {n : Nat} {Q : Finset (Fin n)} {F : Finset (Finset (Fin n))}
    (hF : IsBinLaminar Q F) {L R : Finset (Fin n)} (hL : L ∈ F) (hR : R ∈ F)
    (hdisj : Disjoint L R) (hun : L ∪ R = Q) (hLne : L.Nonempty) (_hRne : R.Nonempty) :
    ∀ A ∈ F, A = Q ∨ A ⊆ L ∨ A ⊆ R := by
  intro A hA
  by_cases hAQ : A = Q
  · exact Or.inl hAQ
  · right
    have hAsub := (hF.2.1 A hA).1
    rcases hF.2.2.2.1 A hA L hL with h1 | h2 | h3
    · exact Or.inl h1
    · rcases hF.2.2.2.1 A hA R hR with hR1 | hR2 | hR3
      · exfalso
        obtain ⟨x, hx⟩ := hLne
        exact Finset.disjoint_left.mp hdisj hx (hR1 (h2 hx))
      · exfalso
        apply hAQ
        apply Finset.Subset.antisymm hAsub
        rw [← hun]
        exact Finset.union_subset h2 hR2
      · left
        intro x hx
        have hxu := hAsub hx
        rw [← hun, Finset.mem_union] at hxu
        rcases hxu with hxL | hxR
        · exact hxL
        · exact False.elim (Finset.disjoint_left.mp hR3 hx hxR)
    · right
      intro x hx
      have hxu := hAsub hx
      rw [← hun, Finset.mem_union] at hxu
      rcases hxu with hxL | hxR
      · exact False.elim (Finset.disjoint_left.mp h3 hx hxL)
      · exact hxR

private theorem laminar_sub {n : Nat} {Q : Finset (Fin n)} {F : Finset (Finset (Fin n))}
    (hF : IsBinLaminar Q F) {S : Finset (Fin n)} (hS : S ∈ F) :
    IsBinLaminar S (F.filter (fun A => A ⊆ S)) := by
  refine ⟨Finset.mem_filter.mpr ⟨hS, Finset.Subset.refl _⟩, ?_, ?_, ?_, ?_⟩
  · intro A hA
    rw [Finset.mem_filter] at hA
    exact ⟨hA.2, (hF.2.1 A hA.1).2⟩
  · intro j hj
    exact Finset.mem_filter.mpr ⟨hF.2.2.1 j ((hF.2.1 S hS).1 hj), Finset.singleton_subset_iff.mpr hj⟩
  · intro A hA B hB
    rw [Finset.mem_filter] at hA hB
    exact hF.2.2.2.1 A hA.1 B hB.1
  · intro A hA hc
    rw [Finset.mem_filter] at hA
    obtain ⟨L, hLF, R, hRF, hdisj, hun, hLn, hRn⟩ := hF.2.2.2.2 A hA.1 hc
    have hLsub : L ⊆ S := Finset.Subset.trans (hun ▸ Finset.subset_union_left) hA.2
    have hRsub : R ⊆ S := Finset.Subset.trans (hun ▸ Finset.subset_union_right) hA.2
    exact ⟨L, Finset.mem_filter.mpr ⟨hLF, hLsub⟩, R, Finset.mem_filter.mpr ⟨hRF, hRsub⟩, hdisj, hun, hLn, hRn⟩

private theorem laminar_at_most_one_erase {n : Nat} {S : Finset (Fin n)} {F : Finset (Finset (Fin n))}
    (hF : IsBinLaminar S F) (hc : 3 ≤ S.card)
    {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) (hFi : S.erase i ∈ F) (hFj : S.erase j ∈ F) :
    i = j := by
  by_contra hij
  rcases hF.2.2.2.1 (S.erase i) hFi (S.erase j) hFj with h1 | h2 | h3
  · have := h1 (Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩)
    simp at this
  · have := h2 (Finset.mem_erase.mpr ⟨hij, hi⟩)
    simp at this
  · have hc3 : 1 ≤ ((S.erase i).erase j).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩),
          Finset.card_erase_of_mem hi]
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hc3
    have hz1 := (Finset.mem_erase.mp hz).2
    have hz2 := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1, (Finset.mem_erase.mp hz1).2⟩
    exact Finset.disjoint_left.mp h3 hz1 hz2

private theorem sum_max_maxSib_aux {n : Nat} :
    ∀ (m : Nat) (Q : Finset (Fin n)) (F : Finset (Finset (Fin n))),
      Q.card ≤ m → 1 ≤ Q.card → IsBinLaminar Q F → ∀ c : Nat,
        2 * Q.sum (fun i => max c (maxSib F i)) ≤
          if Q.card ≤ c then 2 * c * Q.card else Q.card ^ 2 + c ^ 2 := by
  intro m
  induction m with
  | zero => intro Q _ hm h1 _ _; omega
  | succ m ih =>
    intro Q F hm h1 hF c
    by_cases hq1 : Q.card = 1
    · have hc1 : ∀ i ∈ Q, maxSib F i = 0 := by
        intro i hi
        have hm0 := maxSib_le hF hi
        omega
      have hsum : Q.sum (fun i => max c (maxSib F i)) = c := by
        obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hq1
        subst hi0
        simp [hc1 i0 (Finset.mem_singleton_self i0)]
      rw [hsum, hq1]
      split_ifs with hc
      · omega
      · have hc0 : c = 0 := by omega
        subst hc0; simp
    · have hq2 : 2 ≤ Q.card := by omega
      obtain ⟨L0, hL0, R0, hR0, hdisj0, hun0, hL0ne, hR0ne⟩ := hF.2.2.2.2 Q hF.1 hq2
      have hsplit : ∀ L R : Finset (Fin n),
          L ∈ F → R ∈ F → Disjoint L R → L ∪ R = Q → L.Nonempty → R.Nonempty → L.card ≤ R.card →
          2 * Q.sum (fun i => max c (maxSib F i)) ≤
            if Q.card ≤ c then 2 * c * Q.card else Q.card ^ 2 + c ^ 2 := by
        intro L R hL hR hdisj hun hLne hRne hLR
        have hqcard : Q.card = L.card + R.card := by
          rw [← hun, Finset.card_union_of_disjoint hdisj]
        have hLpos : 1 ≤ L.card := hLne.card_pos
        have hRpos : 1 ≤ R.card := hRne.card_pos
        have hRm : R.card ≤ m := by omega
        have hcls := laminar_split_classify hF hL hR hdisj hun hLne hRne
        have hmaxL : ∀ i ∈ L, maxSib F i = R.card := by
          intro i hi
          apply Nat.le_antisymm
          · unfold maxSib
            apply Finset.sup_le
            intro A hA
            rw [Finset.mem_filter] at hA
            rcases hcls A hA.1 with rfl | hAL | hAR
            · exact False.elim (hA.2 (hun ▸ Finset.mem_union_left _ hi))
            · have hsub : A ⊆ L.erase i := fun z hz => Finset.mem_erase.mpr ⟨fun e => hA.2 (e ▸ hz), hAL hz⟩
              have hc := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem hi] at hc
              omega
            · exact Finset.card_le_card hAR
          · exact le_maxSib hR (Finset.disjoint_left.mp hdisj hi)
        let FR := F.filter (fun A => A ⊆ R)
        have hFR : IsBinLaminar R FR := laminar_sub hF hR
        have hmaxR : ∀ i ∈ R, maxSib F i = max L.card (maxSib FR i) := by
          intro i hi
          apply Nat.le_antisymm
          · unfold maxSib
            apply Finset.sup_le
            intro A hA
            rw [Finset.mem_filter] at hA
            rcases hcls A hA.1 with rfl | hAL | hAR
            · exact False.elim (hA.2 (hun ▸ Finset.mem_union_right _ hi))
            · exact le_max_of_le_left (Finset.card_le_card hAL)
            · exact le_max_of_le_right (le_maxSib (Finset.mem_filter.mpr ⟨hA.1, hAR⟩) hA.2)
          · apply max_le
            · exact le_maxSib hL (Finset.disjoint_right.mp hdisj hi)
            · unfold maxSib
              apply Finset.sup_le
              intro A hA
              rw [Finset.mem_filter] at hA
              have hAF := (Finset.mem_filter.mp hA.1).1
              exact le_maxSib hAF hA.2
        have hqsum : Q.sum (fun i => max c (maxSib F i)) =
            L.sum (fun _ => max c R.card) + R.sum (fun i => max (max c L.card) (maxSib FR i)) := by
          rw [← hun, Finset.sum_union hdisj]
          congr 1
          · apply Finset.sum_congr rfl
            intro i hi; rw [hmaxL i hi]
          · apply Finset.sum_congr rfl
            intro i hi; rw [hmaxR i hi, max_assoc]
        have hihR := ih R FR hRm hRpos hFR (max c L.card)
        rw [hqsum]
        by_cases hRc : R.card ≤ c
        · have hRmaxc : R.card ≤ max c L.card := le_max_of_le_left hRc
          simp only [hRmaxc, ↓reduceIte] at hihR
          have hmcL : max c L.card = c := max_eq_left (Nat.le_trans hLR hRc)
          have hmcR : max c R.card = c := max_eq_left hRc
          rw [hmcL] at hihR
          rw [hmcR, Finset.sum_const, smul_eq_mul]
          have h2c : 2 * (L.card * c + R.sum (fun i => max (max c L.card) (maxSib FR i))) ≤ 2 * c * Q.card := by
            rw [hmcL, hqcard]; nlinarith
          split_ifs with hQc
          · exact h2c
          · have hsq : 2 * c * Q.card ≤ Q.card ^ 2 + c ^ 2 := by nlinarith
            exact le_trans h2c hsq
        · have hcR : c < R.card := Nat.lt_of_not_ge hRc
          have hQc : ¬ (Q.card ≤ c) := by omega
          simp only [hQc, ↓reduceIte]
          have hmcR : max c R.card = R.card := max_eq_right (Nat.le_of_lt hcR)
          rw [hmcR, Finset.sum_const, smul_eq_mul]
          have hRbd : 2 * R.sum (fun i => max (max c L.card) (maxSib FR i)) ≤
              R.card ^ 2 + (max c L.card) ^ 2 := by
            split_ifs at hihR with hRmax
            · have h2 : 2 * max c L.card * R.card ≤ R.card ^ 2 + (max c L.card) ^ 2 := by nlinarith
              exact le_trans hihR h2
            · exact hihR
          have hmaxsq : (max c L.card) ^ 2 ≤ L.card ^ 2 + c ^ 2 := by
            rcases le_total c L.card with hcl | hlc
            · rw [max_eq_right hcl]; nlinarith
            · rw [max_eq_left hlc]; nlinarith
          nlinarith
      rcases le_total L0.card R0.card with h | h
      · exact hsplit L0 R0 hL0 hR0 hdisj0 hun0 hL0ne hR0ne h
      · exact hsplit R0 L0 hR0 hL0 hdisj0.symm (Finset.union_comm L0 R0 ▸ hun0) hR0ne hL0ne h

private theorem sum_maxSib_le {n : Nat} {Q : Finset (Fin n)} {F : Finset (Finset (Fin n))}
    (hF : IsBinLaminar Q F) (h1 : 1 ≤ Q.card) :
    2 * Q.sum (fun i => maxSib F i) ≤ Q.card ^ 2 := by
  have h := sum_max_maxSib_aux Q.card Q F (le_refl _) h1 hF 0
  have hnq : ¬ (Q.card ≤ 0) := by omega
  simp only [hnq, ↓reduceIte, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    zero_le, max_eq_right] at h
  exact h

open Classical in
private noncomputable def extraDef {n : Nat} (F : Finset (Finset (Fin n))) (Q : Finset (Fin n)) (i : Fin n) : Nat :=
  if cover1 F Q i then Q.card - 1
  else if cover2 F Q i then (Q.card - 1) - maxSib F i
  else 0

open Classical in
private theorem fVal_plus_extra {n : Nat} {F : Finset (Finset (Fin n))} {Q : Finset (Fin n)}
    (hF : IsBinLaminar Q F) {i : Fin n} (hi : i ∈ Q) :
    2 * (Q.card - 1) ≤ fVal F Q i + maxSib F i + extraDef F Q i := by
  have hm := maxSib_le hF hi
  unfold fVal extraDef
  split_ifs with h1 h2
  · have hms : (Q.erase i).card ≤ maxSib F i := le_maxSib h1 (Finset.notMem_erase i Q)
    rw [Finset.card_erase_of_mem hi] at hms
    omega
  · omega
  · omega

private theorem fVal_ge_3 {n : Nat} {Q : Finset (Fin n)} {F : Finset (Finset (Fin n))}
    (hF : IsBinLaminar Q F) (h3 : Q.card = 3) :
    4 ≤ Q.sum (fun i => fVal F Q i) := by
  obtain ⟨L0, hL0, R0, hR0, hdisj0, hun0, hL0ne, hR0ne⟩ := hF.2.2.2.2 Q hF.1 (by omega)
  have hsplit : ∀ L R : Finset (Fin n),
      L ∈ F → R ∈ F → Disjoint L R → L ∪ R = Q → L.Nonempty → R.Nonempty → L.card ≤ R.card →
      4 ≤ Q.sum (fun i => fVal F Q i) := by
    intro L R hL hR hdisj hun hLne hRne hLR
    have hqcard : L.card + R.card = 3 := by
      rw [← Finset.card_union_of_disjoint hdisj, hun, h3]
    have hL1 : L.card = 1 := by have := hLne.card_pos; have := hRne.card_pos; omega
    have hR2 : R.card = 2 := by omega
    have hcls := laminar_split_classify hF hL hR hdisj hun hLne hRne
    have hsum : Q.sum (fun i => fVal F Q i) = L.sum (fun i => fVal F Q i) + R.sum (fun i => fVal F Q i) := by
      rw [← hun, Finset.sum_union hdisj]
    have hRval : ∀ i ∈ R, 2 ≤ fVal F Q i := by
      intro i hi
      have hnc1 : ¬ cover1 F Q i := by
        intro hc1
        rcases hcls (Q.erase i) hc1 with heq | hsubL | hsubR
        · have := Finset.card_erase_lt_of_mem (hun ▸ Finset.mem_union_right _ hi)
          rw [heq] at this; omega
        · have hc := Finset.card_le_card hsubL
          rw [Finset.card_erase_of_mem (hun ▸ Finset.mem_union_right _ hi), h3, hL1] at hc
          omega
        · obtain ⟨x0, hx0⟩ := hLne
          have hx0Q : x0 ∈ Q.erase i := Finset.mem_erase.mpr
            ⟨fun e => Finset.disjoint_left.mp hdisj hx0 (e ▸ hi), hun ▸ Finset.mem_union_left _ hx0⟩
          exact Finset.disjoint_left.mp hdisj hx0 (hsubR hx0Q)
      unfold fVal
      simp only [hnc1, ↓reduceIte]
      split_ifs with h2
      · omega
      · have hm := maxSib_le hF (hun ▸ Finset.mem_union_right _ hi)
        rw [h3] at hm ⊢
        omega
    have hRsum : 4 ≤ R.sum (fun i => fVal F Q i) := by
      calc 4 = R.sum (fun _ => 2) := by simp [hR2]
        _ ≤ R.sum (fun i => fVal F Q i) := Finset.sum_le_sum hRval
    omega
  rcases le_total L0.card R0.card with h | h
  · exact hsplit L0 R0 hL0 hR0 hdisj0 hun0 hL0ne hR0ne h
  · exact hsplit R0 L0 hR0 hL0 hdisj0.symm (Finset.union_comm L0 R0 ▸ hun0) hR0ne hL0ne h

private theorem sum_extra_le {n : Nat} {Q : Finset (Fin n)} {F : Finset (Finset (Fin n))}
    (hF : IsBinLaminar Q F) (h4 : 4 ≤ Q.card) :
    Q.sum (fun i => extraDef F Q i) ≤ Q.card := by
  obtain ⟨L0, hL0, R0, hR0, hdisj0, hun0, hL0ne, hR0ne⟩ := hF.2.2.2.2 Q hF.1 (by omega)
  have hsplit : ∀ L R : Finset (Fin n),
      L ∈ F → R ∈ F → Disjoint L R → L ∪ R = Q → L.Nonempty → R.Nonempty → L.card ≤ R.card →
      Q.sum (fun i => extraDef F Q i) ≤ Q.card := by
    intro L R hL hR hdisj hun hLne hRne hLR
    have hqcard : Q.card = L.card + R.card := by
      rw [← hun, Finset.card_union_of_disjoint hdisj]
    have hcls := laminar_split_classify hF hL hR hdisj hun hLne hRne
    have hsum : Q.sum (fun i => extraDef F Q i) =
        L.sum (fun i => extraDef F Q i) + R.sum (fun i => extraDef F Q i) := by
      rw [← hun, Finset.sum_union hdisj]
    rw [hsum, hqcard]
    let FL := F.filter (fun A => A ⊆ L)
    let FR := F.filter (fun A => A ⊆ R)
    have hFL : IsBinLaminar L FL := laminar_sub hF hL
    have hFR : IsBinLaminar R FR := laminar_sub hF hR
    by_cases hL1 : L.card = 1
    · have hR3 : 3 ≤ R.card := by omega
      have hLle : L.sum (fun i => extraDef F Q i) ≤ Q.card - 1 := by
        obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hL1
        subst hi0
        simp only [Finset.sum_singleton]
        unfold extraDef
        split_ifs <;> omega
      have hRnc1 : ∀ i ∈ R, ¬ cover1 F Q i := by
        intro i hi hc1
        rcases hcls (Q.erase i) hc1 with heq | hsubL | hsubR
        · have := Finset.card_erase_lt_of_mem (hun ▸ Finset.mem_union_right _ hi)
          rw [heq] at this; omega
        · have hc := Finset.card_le_card hsubL
          rw [Finset.card_erase_of_mem (hun ▸ Finset.mem_union_right _ hi)] at hc
          omega
        · obtain ⟨x0, hx0⟩ := hLne
          have hx0Q : x0 ∈ Q.erase i := Finset.mem_erase.mpr
            ⟨fun e => Finset.disjoint_left.mp hdisj hx0 (e ▸ hi), hun ▸ Finset.mem_union_left _ hx0⟩
          exact Finset.disjoint_left.mp hdisj hx0 (hsubR hx0Q)
      have hRc2 : ∀ i ∈ R, cover2 F Q i → R.erase i ∈ FR := by
        intro i hi hc2
        rcases hc2 with ⟨A, hA, B, hB, hiA, hiB, hAB⟩
        have hAQ : A ≠ Q := fun e => hiA (e ▸ hun ▸ Finset.mem_union_right _ hi)
        have hBQ : B ≠ Q := fun e => hiB (e ▸ hun ▸ Finset.mem_union_right _ hi)
        rcases hcls A hA with heq | hAL | hAR
        · exact False.elim (hAQ heq)
        · rcases hcls B hB with heqB | hBL | hBR
          · exact False.elim (hBQ heqB)
          · exfalso
            have hc := Finset.card_le_card (hAB ▸ Finset.union_subset hAL hBL)
            rw [Finset.card_erase_of_mem (hun ▸ Finset.mem_union_right _ hi)] at hc
            omega
          · have hRe : R.erase i ⊆ B := by
              intro z hz
              have hz' : z ∈ Q.erase i := Finset.mem_erase.mpr
                ⟨(Finset.mem_erase.mp hz).1, hun ▸ Finset.mem_union_right _ (Finset.mem_erase.mp hz).2⟩
              rw [← hAB, Finset.mem_union] at hz'
              rcases hz' with hzA | hzB
              · exact False.elim (Finset.disjoint_left.mp hdisj (hAL hzA) (Finset.mem_erase.mp hz).2)
              · exact hzB
            have hBe : B ⊆ R.erase i := fun z hz => Finset.mem_erase.mpr ⟨fun e => hiB (e ▸ hz), hBR hz⟩
            have heqBR : B = R.erase i := Finset.Subset.antisymm hBe hRe
            exact Finset.mem_filter.mpr ⟨heqBR ▸ hB, heqBR.symm ▸ hBR⟩
        · rcases hcls B hB with heqB | hBL | hBR
          · exact False.elim (hBQ heqB)
          · have hRe : R.erase i ⊆ A := by
              intro z hz
              have hz' : z ∈ Q.erase i := Finset.mem_erase.mpr
                ⟨(Finset.mem_erase.mp hz).1, hun ▸ Finset.mem_union_right _ (Finset.mem_erase.mp hz).2⟩
              rw [← hAB, Finset.mem_union] at hz'
              rcases hz' with hzA | hzB
              · exact hzA
              · exact False.elim (Finset.disjoint_left.mp hdisj (hBL hzB) (Finset.mem_erase.mp hz).2)
            have hAe : A ⊆ R.erase i := fun z hz => Finset.mem_erase.mpr ⟨fun e => hiA (e ▸ hz), hAR hz⟩
            have heqAR : A = R.erase i := Finset.Subset.antisymm hAe hRe
            exact Finset.mem_filter.mpr ⟨heqAR ▸ hA, heqAR.symm ▸ hAR⟩
          · exfalso
            obtain ⟨x0, hx0⟩ := hLne
            have hx0Q : x0 ∈ Q.erase i := Finset.mem_erase.mpr
              ⟨fun e => Finset.disjoint_left.mp hdisj hx0 (e ▸ hi), hun ▸ Finset.mem_union_left _ hx0⟩
            rw [← hAB, Finset.mem_union] at hx0Q
            rcases hx0Q with hxA | hxB
            · exact Finset.disjoint_left.mp hdisj hx0 (hAR hxA)
            · exact Finset.disjoint_left.mp hdisj hx0 (hBR hxB)
      have hRle : R.sum (fun i => extraDef F Q i) ≤ 1 := by
        by_cases hex : ∃ i ∈ R, extraDef F Q i ≠ 0
        · obtain ⟨i0, hi0, hnz⟩ := hex
          have hsub : ∀ j ∈ R, j ≠ i0 → extraDef F Q j = 0 := by
            intro j hj hji
            unfold extraDef
            simp only [hRnc1 j hj, ↓reduceIte]
            split_ifs with hj2
            · exfalso
              have hi0c2 : cover2 F Q i0 := by
                unfold extraDef at hnz
                simp only [hRnc1 i0 hi0, ↓reduceIte] at hnz
                split_ifs at hnz with hc2
                · exact hc2
                · exact False.elim (hnz rfl)
              exact hji (laminar_at_most_one_erase hFR hR3 hj hi0 (hRc2 j hj hj2) (hRc2 i0 hi0 hi0c2))
            · rfl
          rw [← Finset.add_sum_erase R (fun i => extraDef F Q i) hi0]
          have hrest0 : (R.erase i0).sum (fun i => extraDef F Q i) = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            exact hsub j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1
          rw [hrest0, Nat.add_zero]
          have hi0c2 : cover2 F Q i0 := by
            unfold extraDef at hnz
            simp only [hRnc1 i0 hi0, ↓reduceIte] at hnz
            split_ifs at hnz with hc2
            · exact hc2
            · exact False.elim (hnz rfl)
          have hRe0 := hRc2 i0 hi0 hi0c2
          have hm0 : R.card - 1 ≤ maxSib F i0 := by
            have := le_maxSib (Finset.mem_filter.mp hRe0).1 (Finset.notMem_erase i0 R)
            rwa [Finset.card_erase_of_mem hi0] at this
          unfold extraDef
          simp only [hRnc1 i0 hi0, hi0c2, ↓reduceIte]
          omega
        · have hex' : ∀ i ∈ R, extraDef F Q i = 0 := fun i hi => Classical.not_not.mp (fun h => hex ⟨i, hi, h⟩)
          rw [Finset.sum_eq_zero hex']
          omega
      omega
    · have hL2 : 2 ≤ L.card := by have := hLne.card_pos; omega
      have hR2 : 2 ≤ R.card := by omega
      have hside : ∀ S T : Finset (Fin n), ∀ hS : S ∈ F, ∀ hT : T ∈ F,
          Disjoint S T → S ∪ T = Q → 2 ≤ S.card → 2 ≤ T.card →
          S.sum (fun i => extraDef F Q i) ≤ S.card := by
        intro S T hS hT hST hunST hS2 hT2
        have hclsST := laminar_split_classify hF hS hT hST hunST (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
        have hnc1S : ∀ i ∈ S, ¬ cover1 F Q i := by
          intro i hi hc1
          rcases hclsST (Q.erase i) hc1 with heq | hsubS | hsubT
          · have := Finset.card_erase_lt_of_mem (hunST ▸ Finset.mem_union_left _ hi)
            rw [heq] at this; omega
          · obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
            have htQ : t ∈ Q.erase i := Finset.mem_erase.mpr
              ⟨fun e => Finset.disjoint_right.mp hST ht (e ▸ hi), hunST ▸ Finset.mem_union_right _ ht⟩
            exact Finset.disjoint_right.mp hST ht (hsubS htQ)
          · have hSePos : 0 < (S.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
            obtain ⟨s2, hs2⟩ := Finset.card_pos.mp hSePos
            have hs2Q : s2 ∈ Q.erase i := Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hs2).1, hunST ▸ Finset.mem_union_left _ (Finset.mem_erase.mp hs2).2⟩
            exact Finset.disjoint_left.mp hST (Finset.mem_erase.mp hs2).2 (hsubT hs2Q)
        have hc2S : ∀ i ∈ S, cover2 F Q i → S.erase i ∈ F.filter (fun A => A ⊆ S) := by
          intro i hi hc2
          rcases hc2 with ⟨A, hA, B, hB, hiA, hiB, hAB⟩
          have hAQ : A ≠ Q := fun e => hiA (e ▸ hunST ▸ Finset.mem_union_left _ hi)
          have hBQ : B ≠ Q := fun e => hiB (e ▸ hunST ▸ Finset.mem_union_left _ hi)
          have hSeT : ∀ A0 B0 : Finset (Fin n), A0 ∈ F → B0 ∈ F → i ∉ A0 → i ∉ B0 →
              A0 ∪ B0 = Q.erase i → A0 ⊆ S → B0 ⊆ T → S.erase i ∈ F.filter (fun X => X ⊆ S) := by
            intro A0 B0 hA0 _ hiA0 _ hAB0 hA0S hB0T
            have hSe : S.erase i ⊆ A0 := by
              intro z hz
              have hzQ : z ∈ Q.erase i := Finset.mem_erase.mpr
                ⟨(Finset.mem_erase.mp hz).1, hunST ▸ Finset.mem_union_left _ (Finset.mem_erase.mp hz).2⟩
              rw [← hAB0, Finset.mem_union] at hzQ
              rcases hzQ with h1 | h2
              · exact h1
              · exact False.elim (Finset.disjoint_left.mp hST (Finset.mem_erase.mp hz).2 (hB0T h2))
            have hA0e : A0 ⊆ S.erase i := fun z hz => Finset.mem_erase.mpr ⟨fun e => hiA0 (e ▸ hz), hA0S hz⟩
            have heqA : A0 = S.erase i := Finset.Subset.antisymm hA0e hSe
            exact Finset.mem_filter.mpr ⟨heqA ▸ hA0, heqA.symm ▸ hA0S⟩
          rcases hclsST A hA with heq | hAS | hAT <;> rcases hclsST B hB with heqB | hBS | hBT
          · exact False.elim (hAQ heq)
          · exact False.elim (hAQ heq)
          · exact False.elim (hAQ heq)
          · exact False.elim (hBQ heqB)
          · exfalso
            obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
            have htQ : t ∈ Q.erase i := Finset.mem_erase.mpr
              ⟨fun e => Finset.disjoint_right.mp hST ht (e ▸ hi), hunST ▸ Finset.mem_union_right _ ht⟩
            rw [← hAB, Finset.mem_union] at htQ
            rcases htQ with h1 | h2
            · exact Finset.disjoint_right.mp hST ht (hAS h1)
            · exact Finset.disjoint_right.mp hST ht (hBS h2)
          · exact hSeT A B hA hB hiA hiB hAB hAS hBT
          · exact False.elim (hBQ heqB)
          · exact hSeT B A hB hA hiB hiA (Finset.union_comm A B ▸ hAB) hBS hAT
          · exfalso
            have hSePos : 0 < (S.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
            obtain ⟨s2, hs2⟩ := Finset.card_pos.mp hSePos
            have hs2Q : s2 ∈ Q.erase i := Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hs2).1, hunST ▸ Finset.mem_union_left _ (Finset.mem_erase.mp hs2).2⟩
            rw [← hAB, Finset.mem_union] at hs2Q
            rcases hs2Q with h1 | h2
            · exact Finset.disjoint_left.mp hST (Finset.mem_erase.mp hs2).2 (hAT h1)
            · exact Finset.disjoint_left.mp hST (Finset.mem_erase.mp hs2).2 (hBT h2)
        have hTle_ex : ∀ i ∈ S, extraDef F Q i ≤ S.card - 1 := by
          intro i hi
          have hmT : T.card ≤ maxSib F i := le_maxSib hT (Finset.disjoint_left.mp hST hi)
          have hqst : Q.card = S.card + T.card := by rw [← hunST, Finset.card_union_of_disjoint hST]
          unfold extraDef
          simp only [hnc1S i hi, ↓reduceIte]
          split_ifs <;> omega
        by_cases hS2eq : S.card = 2
        · calc S.sum (fun i => extraDef F Q i)
              ≤ S.sum (fun _ => S.card - 1) := Finset.sum_le_sum hTle_ex
            _ = S.card * (S.card - 1) := by simp
            _ = S.card := by rw [hS2eq]
        · have hS3 : 3 ≤ S.card := by omega
          have hFS := laminar_sub hF hS
          by_cases hex : ∃ i ∈ S, extraDef F Q i ≠ 0
          · obtain ⟨i0, hi0, hnz⟩ := hex
            have hi0c2 : cover2 F Q i0 := by
              unfold extraDef at hnz
              simp only [hnc1S i0 hi0, ↓reduceIte] at hnz
              split_ifs at hnz with hc2
              · exact hc2
              · exact False.elim (hnz rfl)
            have hsub : ∀ j ∈ S, j ≠ i0 → extraDef F Q j = 0 := by
              intro j hj hji
              unfold extraDef
              simp only [hnc1S j hj, ↓reduceIte]
              split_ifs with hj2
              · exfalso
                exact hji (laminar_at_most_one_erase hFS hS3 hj hi0 (hc2S j hj hj2) (hc2S i0 hi0 hi0c2))
              · rfl
            rw [← Finset.add_sum_erase S (fun i => extraDef F Q i) hi0]
            have hrest0 : (S.erase i0).sum (fun i => extraDef F Q i) = 0 := by
              apply Finset.sum_eq_zero
              intro j hj
              exact hsub j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1
            rw [hrest0, Nat.add_zero]
            have := hTle_ex i0 hi0
            omega
          · have hex' : ∀ i ∈ S, extraDef F Q i = 0 := fun i hi => Classical.not_not.mp (fun h => hex ⟨i, hi, h⟩)
            rw [Finset.sum_eq_zero hex']
            omega
      have hsL := hside L R hL hR hdisj hun hL2 hR2
      have hsR := hside R L hR hL hdisj.symm (Finset.union_comm L R ▸ hun) hR2 hL2
      omega
  rcases le_total L0.card R0.card with h | h
  · exact hsplit L0 R0 hL0 hR0 hdisj0 hun0 hL0ne hR0ne h
  · exact hsplit R0 L0 hR0 hL0 hdisj0.symm (Finset.union_comm L0 R0 ▸ hun0) hR0ne hL0ne h

private theorem tree_fVal_bound {n : Nat} {Q : Finset (Fin n)} {F : Finset (Finset (Fin n))}
    (hF : IsBinLaminar Q F) (h2 : 2 ≤ Q.card) :
    4 * Q.card * (Q.card - 2) ≤ 3 * Q.sum (fun i => fVal F Q i) := by
  by_cases h2eq : Q.card = 2
  · rw [h2eq]; omega
  · by_cases h3eq : Q.card = 3
    · have hf := fVal_ge_3 hF h3eq
      rw [h3eq]
      omega
    · have h4 : 4 ≤ Q.card := by omega
      have hrel : 2 * (Q.card - 1) * Q.card ≤
          Q.sum (fun i => fVal F Q i) + Q.sum (fun i => maxSib F i) + Q.sum (fun i => extraDef F Q i) := by
        calc 2 * (Q.card - 1) * Q.card
            = Q.sum (fun _ => 2 * (Q.card - 1)) := by simp [Nat.mul_comm]
          _ ≤ Q.sum (fun i => fVal F Q i + maxSib F i + extraDef F Q i) :=
              Finset.sum_le_sum (fun i hi => fVal_plus_extra hF hi)
          _ = Q.sum (fun i => fVal F Q i) + Q.sum (fun i => maxSib F i) + Q.sum (fun i => extraDef F Q i) := by
              simp only [Finset.sum_add_distrib]
      have hms := sum_maxSib_le hF (by omega)
      have hex := sum_extra_le hF h4
      obtain ⟨k, hk⟩ : ∃ k, Q.card = k + 4 := ⟨Q.card - 4, by omega⟩
      rw [hk] at hrel hms hex ⊢
      have h2k : 2 * (k + 4 - 1) * (k + 4) = 2 * (k + 3) * (k + 4) := rfl
      have h4k : 4 * (k + 4) * (k + 4 - 2) = 4 * (k + 4) * (k + 2) := rfl
      rw [h2k] at hrel
      rw [h4k]
      nlinarith

private def xP {n : Nat} (P : Finset (Fin n)) : Fin n → Bool :=
  fun l => decide (l ∈ P)

private def eP {n : Nat} (P : Finset (Fin n)) (j : Fin n) : Fin n → Bool :=
  fun l => decide (l ∈ P ∨ l = j)

private theorem xP_le_eP {n : Nat} (P : Finset (Fin n)) (j l : Fin n) : xP P l ≤ eP P j l := by
  unfold xP eP
  by_cases h : l ∈ P
  · simp [h]
  · simp [h]

private theorem wt_xP {n : Nat} (P : Finset (Fin n)) : wt (xP P) = P.card := by
  unfold wt xP
  have heq : (Finset.univ.sum fun j : Fin n => if decide (j ∈ P) = true then 1 else 0) =
      (Finset.univ.filter (fun j : Fin n => j ∈ P)).sum (fun _ => 1) := by
    rw [Finset.sum_filter]
    congr 1; ext j; simp
  rw [heq, Finset.sum_const, smul_eq_mul, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem wt_eP {n : Nat} {P : Finset (Fin n)} {j : Fin n} (hj : j ∉ P) :
    wt (eP P j) = P.card + 1 := by
  unfold wt eP
  have hflt : (Finset.univ.filter (fun l : Fin n => l ∈ P ∨ l = j)) = insert j P := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, or_comm]
  have heq : (Finset.univ.sum fun l : Fin n => if decide (l ∈ P ∨ l = j) = true then 1 else 0) =
      (Finset.univ.filter (fun l : Fin n => l ∈ P ∨ l = j)).sum (fun _ => 1) := by
    rw [Finset.sum_filter]
    congr 1; ext l; simp
  rw [heq, hflt, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_insert_of_notMem hj]

private def SP {n : Nat} (P : Finset (Fin n)) (f : (Fin n → Bool) → Bool) : Finset (Fin n) :=
  (Finset.univ \ P).filter (fun j => f (eP P j) = true)

private theorem SP_and {n : Nat} (P : Finset (Fin n)) (u v : (Fin n → Bool) → Bool) :
    SP P (fun x => u x && v x) = SP P u ∩ SP P v := by
  ext j
  simp only [SP, Finset.mem_filter, Finset.mem_inter, Bool.and_eq_true]
  tauto

private theorem SP_or {n : Nat} (P : Finset (Fin n)) (u v : (Fin n → Bool) → Bool) :
    SP P (fun x => u x || v x) = SP P u ∪ SP P v := by
  ext j
  simp only [SP, Finset.mem_filter, Finset.mem_union, Bool.or_eq_true]
  tauto

private theorem SP_mono_true {n : Nat} {P : Finset (Fin n)} {f : (Fin n → Bool) → Bool}
    (hm : Mono f) (ht : f (xP P) = true) : SP P f = Finset.univ \ P := by
  ext j
  simp only [SP, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.1
  · intro hj
    refine ⟨hj, ?_⟩
    have hle := hm (xP P) (eP P j) (xP_le_eP P j)
    rw [ht] at hle
    cases hf : f (eP P j) with
    | true => rfl
    | false => rw [hf] at hle; exact absurd hle (by decide)

private theorem SP_disj_subset {n : Nat} {P : Finset (Fin n)} {f : (Fin n → Bool) → Bool} :
    SP P f ⊆ Finset.univ \ P := Finset.filter_subset _ _

private theorem run_take_succ {n : Nat} (N : Network n) {t : Nat} (ht : t < N.length) (x : Fin n → Bool) :
    run (N.take (t + 1)) x = applyComp (run (N.take t) x) (N[t]'ht) := by
  unfold run
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem bank_mem_iff {n : Nat} (N : Network n) (f : (Fin n → Bool) → Bool) :
    f ∈ bank N ↔
      (∃ i : Fin n, f = fun x => x i) ∨
      (∃ t : Nat, ∃ ht : t < N.length,
        f = (fun x => run (N.take t) x (N[t]'ht).1 && run (N.take t) x (N[t]'ht).2) ∨
        f = (fun x => run (N.take t) x (N[t]'ht).1 || run (N.take t) x (N[t]'ht).2)) := by
  unfold bank
  rw [List.mem_append, List.mem_map, List.mem_flatMap]
  constructor
  · rintro (⟨i, _, rfl⟩ | ⟨t, _, ht⟩)
    · exact Or.inl ⟨i, rfl⟩
    · unfold compOut at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      right
      exact ⟨t.val, t.isLt, ht⟩
  · rintro (⟨i, rfl⟩ | ⟨t, ht, h⟩)
    · exact Or.inl ⟨i, List.mem_finRange i, rfl⟩
    · right
      refine ⟨⟨t, ht⟩, List.mem_finRange ⟨t, ht⟩, ?_⟩
      unfold compOut
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact h

private theorem bank_laminar_exists {n : Nat} (N : Network n) (hS : Sorts N) (k : Nat)
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (P : Finset (Fin n)) (hPk : P.card = k - 1) :
    ∃ F : Finset (Finset (Fin n)),
      IsBinLaminar (Finset.univ \ P) F ∧
      (∀ f ∈ bank N, f (xP P) = false → (SP P f).Nonempty → SP P f ∈ F) := by
  let Q := Finset.univ \ P
  have hQcard : Q.card = n - k + 1 := by
    have h1 : Q.card + P.card = n := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset (Finset.subset_univ P), Finset.card_univ, Fintype.card_fin]
    omega
  have hInv : ∀ t ≤ N.length, ∃ F : Finset (Finset (Fin n)),
      (∀ A ∈ F, A ⊆ Q ∧ A.Nonempty) ∧
      (∀ j ∈ Q, ({j} : Finset (Fin n)) ∈ F) ∧
      (∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) ∧
      (∀ A ∈ F, 2 ≤ A.card → ∃ L ∈ F, ∃ R ∈ F, Disjoint L R ∧ L ∪ R = A ∧ L.Nonempty ∧ R.Nonempty) ∧
      (∀ l₁ l₂ : Fin n, l₁ ≠ l₂ → run (N.take t) (xP P) l₁ = false → run (N.take t) (xP P) l₂ = false →
        Disjoint (SP P (fun x => run (N.take t) x l₁)) (SP P (fun x => run (N.take t) x l₂))) ∧
      (∀ j ∈ Q, ∃ l : Fin n, run (N.take t) (xP P) l = false ∧ j ∈ SP P (fun x => run (N.take t) x l)) ∧
      (∀ A ∈ F, ∃ l : Fin n, run (N.take t) (xP P) l = false ∧ A ⊆ SP P (fun x => run (N.take t) x l)) ∧
      (∀ l : Fin n, run (N.take t) (xP P) l = false → (SP P (fun x => run (N.take t) x l)).Nonempty →
        SP P (fun x => run (N.take t) x l) ∈ F) ∧
      (∀ r < t, ∀ hr : r < N.length,
        ((fun x => run (N.take r) x (N[r]'hr).1 && run (N.take r) x (N[r]'hr).2) (xP P) = false →
         (SP P (fun x => run (N.take r) x (N[r]'hr).1 && run (N.take r) x (N[r]'hr).2)).Nonempty →
         SP P (fun x => run (N.take r) x (N[r]'hr).1 && run (N.take r) x (N[r]'hr).2) ∈ F) ∧
        ((fun x => run (N.take r) x (N[r]'hr).1 || run (N.take r) x (N[r]'hr).2) (xP P) = false →
         (SP P (fun x => run (N.take r) x (N[r]'hr).1 || run (N.take r) x (N[r]'hr).2)).Nonempty →
         SP P (fun x => run (N.take r) x (N[r]'hr).1 || run (N.take r) x (N[r]'hr).2) ∈ F)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨Q.image (fun j => ({j} : Finset (Fin n))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro A hA
        rw [Finset.mem_image] at hA
        rcases hA with ⟨j, hj, rfl⟩
        exact ⟨Finset.singleton_subset_iff.mpr hj, Finset.singleton_nonempty j⟩
      · intro j hj
        exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
      · intro A hA B hB
        rw [Finset.mem_image] at hA hB
        rcases hA with ⟨a, _, rfl⟩
        rcases hB with ⟨b, _, rfl⟩
        by_cases hab : a = b
        · subst hab; exact Or.inl (Finset.Subset.refl _)
        · exact Or.inr (Or.inr (Finset.disjoint_singleton.mpr hab))
      · intro A hA hc
        rw [Finset.mem_image] at hA
        rcases hA with ⟨a, _, rfl⟩
        simp at hc
      · intro l₁ l₂ hne hl₁ hl₂
        rw [Finset.disjoint_left]
        intro j hj₁ hj₂
        simp only [List.take_zero, run, List.foldl_nil, xP, decide_eq_false_iff_not] at hl₁ hl₂
        simp only [SP, Finset.mem_filter, List.take_zero, run, List.foldl_nil, eP,
          decide_eq_true_eq] at hj₁ hj₂
        rcases hj₁.2 with h1 | h1
        · exact hl₁ h1
        · rcases hj₂.2 with h2 | h2
          · exact hl₂ h2
          · exact hne (h1.trans h2.symm)
      · intro j hj
        refine ⟨j, ?_, ?_⟩
        · simp [run, xP, (Finset.mem_sdiff.mp hj).2]
        · simp [SP, run, eP, (Finset.mem_sdiff.mp hj).2]
      · intro A hA
        rw [Finset.mem_image] at hA
        rcases hA with ⟨j, hj, rfl⟩
        refine ⟨j, ?_, ?_⟩
        · simp [run, xP, (Finset.mem_sdiff.mp hj).2]
        · simp [SP, run, eP, (Finset.mem_sdiff.mp hj).2]
      · intro l hl hne
        have hlQ : l ∈ Q := by
          simp only [List.take_zero, run, List.foldl_nil, xP, decide_eq_false_iff_not] at hl
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ l, hl⟩
        have hsp : SP P (fun x => run (N.take 0) x l) = {l} := by
          ext j
          simp only [SP, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
            List.take_zero, run, List.foldl_nil, eP, decide_eq_true_eq, Finset.mem_singleton]
          constructor
          · rintro ⟨_, h1 | h2⟩
            · exact False.elim ((Finset.mem_sdiff.mp hlQ).2 h1)
            · exact h2.symm
          · rintro rfl
            exact ⟨(Finset.mem_sdiff.mp hlQ).2, Or.inr rfl⟩
        rw [hsp]
        exact Finset.mem_image.mpr ⟨l, hlQ, rfl⟩
      · intro r hr; omega
    | succ t ih =>
      intro ht1
      have ht : t < N.length := Nat.lt_of_succ_le ht1
      obtain ⟨F, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ih (Nat.le_of_lt ht)
      let c := N[t]'ht
      let u := fun x => run (N.take t) x c.1
      let v := fun x => run (N.take t) x c.2
      have hm_u : Mono u := fun x y hxy => run_mono (N.take t) hxy c.1
      have hm_v : Mono v := fun x y hxy => run_mono (N.take t) hxy c.2
      have hnext : ∀ x l, run (N.take (t + 1)) x l = applyComp (run (N.take t) x) c l :=
        fun x l => congrFun (run_take_succ N ht x) l
      by_cases hcc : c.1 = c.2
      · have hrun_eq : ∀ x l, run (N.take (t + 1)) x l = run (N.take t) x l := by
          intro x l
          rw [hnext x l]
          unfold applyComp
          by_cases hl : l = c.1
          · subst hl; rw [hcc]; simp
          · have hl2 : l ≠ c.2 := fun e => hl (e.trans hcc.symm)
            simp [hl, hl2]
        refine ⟨F, h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_⟩
        · intro l₁ l₂ hne hl₁ hl₂
          simp only [hrun_eq] at hl₁ hl₂ ⊢
          exact h5 l₁ l₂ hne hl₁ hl₂
        · intro j hj
          obtain ⟨l, hl, hjl⟩ := h6 j hj
          exact ⟨l, by rw [hrun_eq]; exact hl, by simpa [SP, hrun_eq] using hjl⟩
        · intro A hA
          obtain ⟨l, hl, hAl⟩ := h7 A hA
          exact ⟨l, by rw [hrun_eq]; exact hl, by intro z hz; simpa [SP, hrun_eq] using hAl hz⟩
        · intro l hl hne
          have hsp : SP P (fun x => run (N.take (t + 1)) x l) = SP P (fun x => run (N.take t) x l) := by
            ext z; simp [SP, hrun_eq]
          rw [hsp]
          exact h8 l (by rw [← hrun_eq]; exact hl) (by rw [← hsp]; exact hne)
        · intro r hr hrl
          by_cases hrt : r < t
          · exact h9 r hrt hrl
          · have hreq : r = t := by omega
            subst hreq
            refine ⟨?_, ?_⟩
            · intro hfx hne
              have hfx' : u (xP P) = false := by simpa [u, v, hcc, c] using hfx
              have hsp : SP P (fun x => u x && v x) = SP P u := by ext z; simp [SP, u, v, hcc]
              rw [hsp]
              have hne' : (SP P u).Nonempty := by rw [← hsp]; exact hne
              exact h8 c.1 hfx' hne'
            · intro hfx hne
              have hfx' : u (xP P) = false := by simpa [u, v, hcc, c] using hfx
              have hsp : SP P (fun x => u x || v x) = SP P u := by ext z; simp [SP, u, v, hcc]
              rw [hsp]
              have hne' : (SP P u).Nonempty := by rw [← hsp]; exact hne
              exact h8 c.1 hfx' hne'
      · cases hu : u (xP P) <;> cases hv : v (xP P)
        · by_cases hneU : (SP P u).Nonempty
          · by_cases hneV : (SP P v).Nonempty
            · let F' := insert (SP P u ∪ SP P v) F
              have hUmem : SP P u ∈ F := h8 c.1 hu hneU
              have hVmem : SP P v ∈ F := h8 c.2 hv hneV
              have hUVdisj : Disjoint (SP P u) (SP P v) := h5 c.1 c.2 hcc hu hv
              have hUVsub : SP P u ∪ SP P v ⊆ Q := Finset.union_subset SP_disj_subset SP_disj_subset
              have hUVne : (SP P u ∪ SP P v).Nonempty := hneU.mono Finset.subset_union_left
              have hUVcard2 : 2 ≤ (SP P u ∪ SP P v).card := by
                rw [Finset.card_union_of_disjoint hUVdisj]
                have := hneU.card_pos; have := hneV.card_pos; omega
              have hsp1 : ∀ l, l ≠ c.1 → l ≠ c.2 →
                  SP P (fun x => run (N.take (t + 1)) x l) = SP P (fun x => run (N.take t) x l) := by
                intro l hl1 hl2; ext z
                simp [SP, hnext, applyComp, hl1, hl2]
              have hsp_c1 : SP P (fun x => run (N.take (t + 1)) x c.1) = ∅ := by
                have h1' : (fun x => run (N.take (t + 1)) x c.1) = fun x => u x && v x := by
                  ext x; simp [hnext, applyComp, u, v]
                rw [h1', SP_and]
                exact Finset.disjoint_iff_inter_eq_empty.mp hUVdisj
              have hsp_c2 : SP P (fun x => run (N.take (t + 1)) x c.2) = SP P u ∪ SP P v := by
                have h2' : (fun x => run (N.take (t + 1)) x c.2) = fun x => u x || v x := by
                  ext x; simp [hnext, applyComp, u, v, Ne.symm hcc]
                rw [h2', SP_or]
              have hzl : ∀ l, run (N.take (t + 1)) (xP P) l = false ↔ run (N.take t) (xP P) l = false := by
                intro l
                rw [hnext (xP P) l]
                unfold applyComp
                by_cases hl1 : l = c.1
                · subst hl1; simp [u, v, hu, hv]
                · by_cases hl2 : l = c.2
                  · subst hl2; simp [u, v, hu, hv, hl1]
                  · simp [hl1, hl2]
              refine ⟨F', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro A hA
                rw [Finset.mem_insert] at hA
                rcases hA with rfl | hAF
                · exact ⟨hUVsub, hUVne⟩
                · exact h1 A hAF
              · intro j hj
                exact Finset.mem_insert_of_mem (h2 j hj)
              · intro A hA B hB
                have hlam1 : ∀ C ∈ F, C ⊆ SP P u ∪ SP P v ∨ Disjoint C (SP P u ∪ SP P v) := by
                  intro C hCF
                  obtain ⟨l, _, hCl⟩ := h7 C hCF
                  by_cases hlc1 : l = c.1
                  · subst hlc1; exact Or.inl (Finset.Subset.trans hCl Finset.subset_union_left)
                  · by_cases hlc2 : l = c.2
                    · subst hlc2; exact Or.inl (Finset.Subset.trans hCl Finset.subset_union_right)
                    · right
                      have hdl := h5 l c.1 hlc1 (by assumption) hu
                      have hdr := h5 l c.2 hlc2 (by assumption) hv
                      exact Finset.disjoint_of_subset_left hCl (Finset.disjoint_union_right.mpr ⟨hdl, hdr⟩)
                rw [Finset.mem_insert] at hA hB
                rcases hA with rfl | hAF <;> rcases hB with rfl | hBF
                · exact Or.inl (Finset.Subset.refl _)
                · rcases hlam1 B hBF with hsub | hdj
                  · exact Or.inr (Or.inl hsub)
                  · exact Or.inr (Or.inr hdj.symm)
                · rcases hlam1 A hAF with hsub | hdj
                  · exact Or.inl hsub
                  · exact Or.inr (Or.inr hdj)
                · exact h3 A hAF B hBF
              · intro A hA hc
                rw [Finset.mem_insert] at hA
                rcases hA with rfl | hAF
                · exact ⟨SP P u, Finset.mem_insert_of_mem hUmem, SP P v, Finset.mem_insert_of_mem hVmem,
                    hUVdisj, rfl, hneU, hneV⟩
                · obtain ⟨L, hLF, R, hRF, hd, hun, hLn, hRn⟩ := h4 A hAF hc
                  exact ⟨L, Finset.mem_insert_of_mem hLF, R, Finset.mem_insert_of_mem hRF, hd, hun, hLn, hRn⟩
              · intro l₁ l₂ hne hl₁ hl₂
                rw [hzl] at hl₁ hl₂
                have hsub1 : SP P (fun x => run (N.take (t + 1)) x l₁) ⊆
                    (if l₁ = c.1 then ∅ else if l₁ = c.2 then SP P u ∪ SP P v else SP P (fun x => run (N.take t) x l₁)) := by
                  by_cases h1a : l₁ = c.1
                  · subst h1a; rw [hsp_c1]; simp
                  · by_cases h1b : l₁ = c.2
                    · subst h1b; rw [hsp_c2]; simp [h1a]
                    · rw [hsp1 l₁ h1a h1b]; simp [h1a, h1b]
                by_cases h1a : l₁ = c.1
                · subst h1a; rw [hsp_c1]; exact Finset.disjoint_empty_left _
                · by_cases h2a : l₂ = c.1
                  · subst h2a; rw [hsp_c1]; exact Finset.disjoint_empty_right _
                  · by_cases h1b : l₁ = c.2
                    · have hne1 : c.1 ≠ l₂ := Ne.symm h2a
                      have hne2 : c.2 ≠ l₂ := fun e => hne (h1b.trans e)
                      rw [h1b, hsp_c2, hsp1 l₂ h2a (Ne.symm hne2)]
                      exact Finset.disjoint_union_left.mpr ⟨h5 c.1 l₂ hne1 hu hl₂, h5 c.2 l₂ hne2 hv hl₂⟩
                    · by_cases h2b : l₂ = c.2
                      · subst h2b; rw [hsp_c2, hsp1 l₁ h1a h1b]
                        exact Finset.disjoint_union_right.mpr
                          ⟨h5 l₁ c.1 h1a hl₁ hu, h5 l₁ c.2 h1b hl₁ hv⟩
                      · rw [hsp1 l₁ h1a h1b, hsp1 l₂ h2a h2b]
                        exact h5 l₁ l₂ hne hl₁ hl₂
              · intro j hj
                obtain ⟨l, hl, hjl⟩ := h6 j hj
                by_cases hl1 : l = c.1
                · subst hl1
                  refine ⟨c.2, (hzl c.2).mpr hv, ?_⟩
                  rw [hsp_c2]
                  exact Finset.mem_union_left _ hjl
                · by_cases hl2 : l = c.2
                  · subst hl2
                    refine ⟨c.2, (hzl c.2).mpr hv, ?_⟩
                    rw [hsp_c2]
                    exact Finset.mem_union_right _ hjl
                  · exact ⟨l, (hzl l).mpr hl, by rw [hsp1 l hl1 hl2]; exact hjl⟩
              · intro A hA
                rw [Finset.mem_insert] at hA
                rcases hA with rfl | hAF
                · exact ⟨c.2, (hzl c.2).mpr hv, by rw [hsp_c2]⟩
                · obtain ⟨l, hl, hAl⟩ := h7 A hAF
                  by_cases hl1 : l = c.1
                  · subst hl1
                    exact ⟨c.2, (hzl c.2).mpr hv, by rw [hsp_c2]; exact Finset.Subset.trans hAl Finset.subset_union_left⟩
                  · by_cases hl2 : l = c.2
                    · subst hl2
                      exact ⟨c.2, (hzl c.2).mpr hv, by rw [hsp_c2]; exact Finset.Subset.trans hAl Finset.subset_union_right⟩
                    · exact ⟨l, (hzl l).mpr hl, by rw [hsp1 l hl1 hl2]; exact hAl⟩
              · intro l hl hne
                rw [hzl] at hl
                by_cases hl1 : l = c.1
                · subst hl1; rw [hsp_c1] at hne; exact False.elim (Finset.not_nonempty_empty hne)
                · by_cases hl2 : l = c.2
                  · subst hl2; rw [hsp_c2]; exact Finset.mem_insert_self _ _
                  · rw [hsp1 l hl1 hl2] at hne ⊢
                    exact Finset.mem_insert_of_mem (h8 l hl hne)
              · intro r hr hrl
                by_cases hrt : r < t
                · have hr9 := h9 r hrt hrl
                  exact ⟨fun hx hne => Finset.mem_insert_of_mem (hr9.1 hx hne),
                         fun hx hne => Finset.mem_insert_of_mem (hr9.2 hx hne)⟩
                · have hreq : r = t := by omega
                  subst hreq
                  refine ⟨?_, ?_⟩
                  · intro _ hne
                    have : SP P (fun x => u x && v x) = ∅ := by rw [SP_and]; exact Finset.disjoint_iff_inter_eq_empty.mp hUVdisj
                    rw [this] at hne
                    exact False.elim (Finset.not_nonempty_empty hne)
                  · intro _ _
                    have : SP P (fun x => u x || v x) = SP P u ∪ SP P v := SP_or P u v
                    rw [this]
                    exact Finset.mem_insert_self _ _
            · have hVe : SP P v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hneV
              have hsp1 : ∀ l, l ≠ c.1 → l ≠ c.2 →
                  SP P (fun x => run (N.take (t + 1)) x l) = SP P (fun x => run (N.take t) x l) := by
                intro l hl1 hl2; ext z; simp [SP, hnext, applyComp, hl1, hl2]
              have hsp_c1 : SP P (fun x => run (N.take (t + 1)) x c.1) = ∅ := by
                have h1' : (fun x => run (N.take (t + 1)) x c.1) = fun x => u x && v x := by
                  ext x; simp [hnext, applyComp, u, v]
                rw [h1', SP_and, hVe, Finset.inter_empty]
              have hsp_c2 : SP P (fun x => run (N.take (t + 1)) x c.2) = SP P u := by
                have h2' : (fun x => run (N.take (t + 1)) x c.2) = fun x => u x || v x := by
                  ext x; simp [hnext, applyComp, u, v, Ne.symm hcc]
                rw [h2', SP_or, hVe, Finset.union_empty]
              have hzl : ∀ l, run (N.take (t + 1)) (xP P) l = false ↔ run (N.take t) (xP P) l = false := by
                intro l; rw [hnext (xP P) l]; unfold applyComp
                by_cases hl1 : l = c.1
                · subst hl1; simp [u, v, hu, hv]
                · by_cases hl2 : l = c.2
                  · subst hl2; simp [u, v, hu, hv, hl1]
                  · simp [hl1, hl2]
              refine ⟨F, h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_⟩
              · intro l₁ l₂ hne hl₁ hl₂
                rw [hzl] at hl₁ hl₂
                by_cases h1a : l₁ = c.1
                · rw [h1a, hsp_c1]; exact Finset.disjoint_empty_left _
                · by_cases h2a : l₂ = c.1
                  · rw [h2a, hsp_c1]; exact Finset.disjoint_empty_right _
                  · by_cases h1b : l₁ = c.2
                    · have hne1 : c.1 ≠ l₂ := Ne.symm h2a
                      have hne2 : c.2 ≠ l₂ := fun e => hne (h1b.trans e)
                      rw [h1b, hsp_c2, hsp1 l₂ h2a (Ne.symm hne2)]
                      exact h5 c.1 l₂ hne1 hu hl₂
                    · by_cases h2b : l₂ = c.2
                      · rw [h2b, hsp_c2, hsp1 l₁ h1a h1b]
                        exact h5 l₁ c.1 h1a hl₁ hu
                      · rw [hsp1 l₁ h1a h1b, hsp1 l₂ h2a h2b]
                        exact h5 l₁ l₂ hne hl₁ hl₂
              · intro j hj
                obtain ⟨l, hl, hjl⟩ := h6 j hj
                by_cases hl1 : l = c.1
                · subst hl1; exact ⟨c.2, (hzl c.2).mpr hv, by rw [hsp_c2]; exact hjl⟩
                · by_cases hl2 : l = c.2
                  · subst hl2; rw [hVe] at hjl; simp at hjl
                  · exact ⟨l, (hzl l).mpr hl, by rw [hsp1 l hl1 hl2]; exact hjl⟩
              · intro A hA
                obtain ⟨l, hl, hAl⟩ := h7 A hA
                by_cases hl1 : l = c.1
                · subst hl1; exact ⟨c.2, (hzl c.2).mpr hv, by rw [hsp_c2]; exact hAl⟩
                · by_cases hl2 : l = c.2
                  · subst hl2; rw [hVe] at hAl
                    exfalso; obtain ⟨a, ha⟩ := (h1 A hA).2; exact absurd (hAl ha) (Finset.notMem_empty a)
                  · exact ⟨l, (hzl l).mpr hl, by rw [hsp1 l hl1 hl2]; exact hAl⟩
              · intro l hl hne
                rw [hzl] at hl
                by_cases hl1 : l = c.1
                · subst hl1; rw [hsp_c1] at hne; exact False.elim (Finset.not_nonempty_empty hne)
                · by_cases hl2 : l = c.2
                  · subst hl2; rw [hsp_c2] at hne ⊢; exact h8 c.1 hu hne
                  · rw [hsp1 l hl1 hl2] at hne ⊢; exact h8 l hl hne
              · intro r hr hrl
                by_cases hrt : r < t
                · exact h9 r hrt hrl
                · have hreq : r = t := by omega
                  subst hreq
                  refine ⟨?_, ?_⟩
                  · intro _ hne
                    have : SP P (fun x => u x && v x) = ∅ := by rw [SP_and, hVe, Finset.inter_empty]
                    rw [this] at hne; exact False.elim (Finset.not_nonempty_empty hne)
                  · intro _ hne
                    have : SP P (fun x => u x || v x) = SP P u := by rw [SP_or, hVe, Finset.union_empty]
                    rw [this] at hne ⊢; exact h8 c.1 hu hne
          · have hUe : SP P u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hneU
            have hsp1 : ∀ l, l ≠ c.1 → l ≠ c.2 →
                SP P (fun x => run (N.take (t + 1)) x l) = SP P (fun x => run (N.take t) x l) := by
              intro l hl1 hl2; ext z; simp [SP, hnext, applyComp, hl1, hl2]
            have hsp_c1 : SP P (fun x => run (N.take (t + 1)) x c.1) = ∅ := by
              have h1' : (fun x => run (N.take (t + 1)) x c.1) = fun x => u x && v x := by
                ext x; simp [hnext, applyComp, u, v]
              rw [h1', SP_and, hUe, Finset.empty_inter]
            have hsp_c2 : SP P (fun x => run (N.take (t + 1)) x c.2) = SP P v := by
              have h2' : (fun x => run (N.take (t + 1)) x c.2) = fun x => u x || v x := by
                ext x; simp [hnext, applyComp, u, v, Ne.symm hcc]
              rw [h2', SP_or, hUe, Finset.empty_union]
            have hzl : ∀ l, run (N.take (t + 1)) (xP P) l = false ↔ run (N.take t) (xP P) l = false := by
              intro l; rw [hnext (xP P) l]; unfold applyComp
              by_cases hl1 : l = c.1
              · subst hl1; simp [u, v, hu, hv]
              · by_cases hl2 : l = c.2
                · subst hl2; simp [u, v, hu, hv, hl1]
                · simp [hl1, hl2]
            refine ⟨F, h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_⟩
            · intro l₁ l₂ hne hl₁ hl₂
              rw [hzl] at hl₁ hl₂
              by_cases h1a : l₁ = c.1
              · rw [h1a, hsp_c1]; exact Finset.disjoint_empty_left _
              · by_cases h2a : l₂ = c.1
                · rw [h2a, hsp_c1]; exact Finset.disjoint_empty_right _
                · by_cases h1b : l₁ = c.2
                  · have hne2 : c.2 ≠ l₂ := fun e => hne (h1b.trans e)
                    rw [h1b, hsp_c2, hsp1 l₂ h2a (Ne.symm hne2)]
                    exact h5 c.2 l₂ hne2 hv hl₂
                  · by_cases h2b : l₂ = c.2
                    · rw [h2b, hsp_c2, hsp1 l₁ h1a h1b]
                      exact h5 l₁ c.2 h1b hl₁ hv
                    · rw [hsp1 l₁ h1a h1b, hsp1 l₂ h2a h2b]
                      exact h5 l₁ l₂ hne hl₁ hl₂
            · intro j hj
              obtain ⟨l, hl, hjl⟩ := h6 j hj
              by_cases hl1 : l = c.1
              · subst hl1; rw [hUe] at hjl; simp at hjl
              · by_cases hl2 : l = c.2
                · subst hl2; exact ⟨c.2, (hzl c.2).mpr hv, by rw [hsp_c2]; exact hjl⟩
                · exact ⟨l, (hzl l).mpr hl, by rw [hsp1 l hl1 hl2]; exact hjl⟩
            · intro A hA
              obtain ⟨l, hl, hAl⟩ := h7 A hA
              by_cases hl1 : l = c.1
              · subst hl1; rw [hUe] at hAl
                exfalso; obtain ⟨a, ha⟩ := (h1 A hA).2; exact absurd (hAl ha) (Finset.notMem_empty a)
              · by_cases hl2 : l = c.2
                · subst hl2; exact ⟨c.2, (hzl c.2).mpr hv, by rw [hsp_c2]; exact hAl⟩
                · exact ⟨l, (hzl l).mpr hl, by rw [hsp1 l hl1 hl2]; exact hAl⟩
            · intro l hl hne
              rw [hzl] at hl
              by_cases hl1 : l = c.1
              · subst hl1; rw [hsp_c1] at hne; exact False.elim (Finset.not_nonempty_empty hne)
              · by_cases hl2 : l = c.2
                · subst hl2; rw [hsp_c2] at hne ⊢; exact h8 c.2 hv hne
                · rw [hsp1 l hl1 hl2] at hne ⊢; exact h8 l hl hne
            · intro r hr hrl
              by_cases hrt : r < t
              · exact h9 r hrt hrl
              · have hreq : r = t := by omega
                subst hreq
                refine ⟨?_, ?_⟩
                · intro _ hne
                  have : SP P (fun x => u x && v x) = ∅ := by rw [SP_and, hUe, Finset.empty_inter]
                  rw [this] at hne; exact False.elim (Finset.not_nonempty_empty hne)
                · intro _ hne
                  have : SP P (fun x => u x || v x) = SP P v := by rw [SP_or, hUe, Finset.empty_union]
                  rw [this] at hne ⊢; exact h8 c.2 hv hne
        · have hvQ : SP P v = Q := SP_mono_true hm_v hv
          have hsp1 : ∀ l, l ≠ c.1 → l ≠ c.2 →
              SP P (fun x => run (N.take (t + 1)) x l) = SP P (fun x => run (N.take t) x l) := by
            intro l hl1 hl2; ext z; simp [SP, hnext, applyComp, hl1, hl2]
          have hsp_c1 : SP P (fun x => run (N.take (t + 1)) x c.1) = SP P u := by
            have h1' : (fun x => run (N.take (t + 1)) x c.1) = fun x => u x && v x := by
              ext x; simp [hnext, applyComp, u, v]
            rw [h1', SP_and, hvQ, Finset.inter_eq_left.mpr SP_disj_subset]
          have hzl : ∀ l, run (N.take (t + 1)) (xP P) l = false ↔ run (N.take t) (xP P) l = false := by
            intro l; rw [hnext (xP P) l]; unfold applyComp
            by_cases hl1 : l = c.1
            · subst hl1; simp [u, v, hu, hv]
            · by_cases hl2 : l = c.2
              · subst hl2; simp [u, v, hu, hv, hl1]
              · simp [hl1, hl2]
          refine ⟨F, h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_⟩
          · intro l₁ l₂ hne hl₁ hl₂
            rw [hzl] at hl₁ hl₂
            have h1b : l₁ ≠ c.2 := fun e => by rw [e] at hl₁; exact absurd (hl₁.symm.trans hv) (by decide)
            have h2b : l₂ ≠ c.2 := fun e => by rw [e] at hl₂; exact absurd (hl₂.symm.trans hv) (by decide)
            by_cases h1a : l₁ = c.1
            · have hne1 : c.1 ≠ l₂ := fun e => hne (h1a.trans e)
              rw [h1a, hsp_c1, hsp1 l₂ (Ne.symm hne1) h2b]
              exact h5 c.1 l₂ hne1 hu hl₂
            · by_cases h2a : l₂ = c.1
              · rw [h2a, hsp_c1, hsp1 l₁ h1a h1b]; exact h5 l₁ c.1 h1a hl₁ hu
              · rw [hsp1 l₁ h1a h1b, hsp1 l₂ h2a h2b]; exact h5 l₁ l₂ hne hl₁ hl₂
          · intro j hj
            obtain ⟨l, hl, hjl⟩ := h6 j hj
            have hlb : l ≠ c.2 := fun e => by rw [e] at hl; exact absurd (hl.symm.trans hv) (by decide)
            by_cases hla : l = c.1
            · subst hla; exact ⟨c.1, (hzl c.1).mpr hu, by rw [hsp_c1]; exact hjl⟩
            · exact ⟨l, (hzl l).mpr hl, by rw [hsp1 l hla hlb]; exact hjl⟩
          · intro A hA
            obtain ⟨l, hl, hAl⟩ := h7 A hA
            have hlb : l ≠ c.2 := fun e => by rw [e] at hl; exact absurd (hl.symm.trans hv) (by decide)
            by_cases hla : l = c.1
            · subst hla; exact ⟨c.1, (hzl c.1).mpr hu, by rw [hsp_c1]; exact hAl⟩
            · exact ⟨l, (hzl l).mpr hl, by rw [hsp1 l hla hlb]; exact hAl⟩
          · intro l hl hne
            rw [hzl] at hl
            have hlb : l ≠ c.2 := fun e => by rw [e] at hl; exact absurd (hl.symm.trans hv) (by decide)
            by_cases hla : l = c.1
            · subst hla; rw [hsp_c1] at hne ⊢; exact h8 c.1 hu hne
            · rw [hsp1 l hla hlb] at hne ⊢; exact h8 l hl hne
          · intro r hr hrl
            by_cases hrt : r < t
            · exact h9 r hrt hrl
            · have hreq : r = t := by omega
              subst hreq
              refine ⟨?_, ?_⟩
              · intro _ hne
                have : SP P (fun x => u x && v x) = SP P u := by
                  rw [SP_and, hvQ, Finset.inter_eq_left.mpr SP_disj_subset]
                rw [this] at hne ⊢; exact h8 c.1 hu hne
              · intro hfx _
                exfalso
                have : (u (xP P) || v (xP P)) = true := by rw [hv]; simp
                exact Bool.false_ne_true (hfx.symm.trans this)
        · have huQ : SP P u = Q := SP_mono_true hm_u hu
          have hsp1 : ∀ l, l ≠ c.1 → l ≠ c.2 →
              SP P (fun x => run (N.take (t + 1)) x l) = SP P (fun x => run (N.take t) x l) := by
            intro l hl1 hl2; ext z; simp [SP, hnext, applyComp, hl1, hl2]
          have hsp_c1 : SP P (fun x => run (N.take (t + 1)) x c.1) = SP P v := by
            have h1' : (fun x => run (N.take (t + 1)) x c.1) = fun x => u x && v x := by
              ext x; simp [hnext, applyComp, u, v]
            rw [h1', SP_and, huQ, Finset.inter_eq_right.mpr SP_disj_subset]
          have hzl : ∀ l, run (N.take (t + 1)) (xP P) l = false ↔
              ((l = c.1) ∨ (l ≠ c.2 ∧ run (N.take t) (xP P) l = false)) := by
            intro l; rw [hnext (xP P) l]; unfold applyComp
            by_cases hl1 : l = c.1
            · subst hl1; simp [u, v, hu, hv]
            · by_cases hl2 : l = c.2
              · subst hl2; simp [u, v, hu, hv, hl1]
              · simp [hl1, hl2]
          refine ⟨F, h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_⟩
          · intro l₁ l₂ hne hl₁ hl₂
            rw [hzl] at hl₁ hl₂
            rcases hl₁ with h1a | ⟨h1b, hl₁'⟩ <;> rcases hl₂ with h2a | ⟨h2b, hl₂'⟩
            · exact False.elim (hne (h1a.trans h2a.symm))
            · have h2a : l₂ ≠ c.1 := fun e => hne (h1a.trans e.symm)
              rw [h1a, hsp_c1, hsp1 l₂ h2a h2b]
              exact h5 c.2 l₂ (fun e => h2b e.symm) hv hl₂'
            · rw [h2a, hsp_c1, hsp1 l₁ (fun e => hne (e.trans h2a.symm)) h1b]
              exact h5 l₁ c.2 h1b hl₁' hv
            · have h1a : l₁ ≠ c.1 := fun e => by rw [e] at hl₁'; exact absurd (hl₁'.symm.trans hu) (by decide)
              have h2a : l₂ ≠ c.1 := fun e => by rw [e] at hl₂'; exact absurd (hl₂'.symm.trans hu) (by decide)
              rw [hsp1 l₁ h1a h1b, hsp1 l₂ h2a h2b]; exact h5 l₁ l₂ hne hl₁' hl₂'
          · intro j hj
            obtain ⟨l, hl, hjl⟩ := h6 j hj
            by_cases hlb : l = c.2
            · subst hlb
              refine ⟨c.1, (hzl c.1).mpr (Or.inl rfl), ?_⟩
              rw [hsp_c1]; exact hjl
            · have hla : l ≠ c.1 := fun e => by rw [e] at hl; exact absurd (hl.symm.trans hu) (by decide)
              exact ⟨l, (hzl l).mpr (Or.inr ⟨hlb, hl⟩), by rw [hsp1 l hla hlb]; exact hjl⟩
          · intro A hA
            obtain ⟨l, hl, hAl⟩ := h7 A hA
            by_cases hlb : l = c.2
            · subst hlb
              refine ⟨c.1, (hzl c.1).mpr (Or.inl rfl), ?_⟩
              rw [hsp_c1]; exact hAl
            · have hla : l ≠ c.1 := fun e => by rw [e] at hl; exact absurd (hl.symm.trans hu) (by decide)
              exact ⟨l, (hzl l).mpr (Or.inr ⟨hlb, hl⟩), by rw [hsp1 l hla hlb]; exact hAl⟩
          · intro l hl hne
            rw [hzl] at hl
            rcases hl with rfl | ⟨hlb, hl'⟩
            · rw [hsp_c1] at hne ⊢; exact h8 c.2 hv hne
            · have hla : l ≠ c.1 := fun e => by rw [e] at hl'; exact absurd (hl'.symm.trans hu) (by decide)
              rw [hsp1 l hla hlb] at hne ⊢; exact h8 l hl' hne
          · intro r hr hrl
            by_cases hrt : r < t
            · exact h9 r hrt hrl
            · have hreq : r = t := by omega
              subst hreq
              refine ⟨?_, ?_⟩
              · intro _ hne
                have : SP P (fun x => u x && v x) = SP P v := by
                  rw [SP_and, huQ, Finset.inter_eq_right.mpr SP_disj_subset]
                rw [this] at hne ⊢; exact h8 c.2 hv hne
              · intro hfx _
                exfalso
                have : (u (xP P) || v (xP P)) = true := by rw [hu]; simp
                exact Bool.false_ne_true (hfx.symm.trans this)
        · have hsp1 : ∀ l, l ≠ c.1 → l ≠ c.2 →
              SP P (fun x => run (N.take (t + 1)) x l) = SP P (fun x => run (N.take t) x l) := by
            intro l hl1 hl2; ext z; simp [SP, hnext, applyComp, hl1, hl2]
          have hzl : ∀ l, run (N.take (t + 1)) (xP P) l = false ↔
              l ≠ c.1 ∧ l ≠ c.2 ∧ run (N.take t) (xP P) l = false := by
            intro l; rw [hnext (xP P) l]; unfold applyComp
            by_cases hl1 : l = c.1
            · subst hl1; simp [u, v, hu, hv]
            · by_cases hl2 : l = c.2
              · subst hl2; simp [u, v, hu, hv, hl1]
              · simp [hl1, hl2]
          refine ⟨F, h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_⟩
          · intro l₁ l₂ hne hl₁ hl₂
            rw [hzl] at hl₁ hl₂
            rw [hsp1 l₁ hl₁.1 hl₁.2.1, hsp1 l₂ hl₂.1 hl₂.2.1]
            exact h5 l₁ l₂ hne hl₁.2.2 hl₂.2.2
          · intro j hj
            obtain ⟨l, hl, hjl⟩ := h6 j hj
            have hl1 : l ≠ c.1 := fun e => by rw [e] at hl; exact absurd (hl.symm.trans hu) (by decide)
            have hl2 : l ≠ c.2 := fun e => by rw [e] at hl; exact absurd (hl.symm.trans hv) (by decide)
            exact ⟨l, (hzl l).mpr ⟨hl1, hl2, hl⟩, by rw [hsp1 l hl1 hl2]; exact hjl⟩
          · intro A hA
            obtain ⟨l, hl, hAl⟩ := h7 A hA
            have hl1 : l ≠ c.1 := fun e => by rw [e] at hl; exact absurd (hl.symm.trans hu) (by decide)
            have hl2 : l ≠ c.2 := fun e => by rw [e] at hl; exact absurd (hl.symm.trans hv) (by decide)
            exact ⟨l, (hzl l).mpr ⟨hl1, hl2, hl⟩, by rw [hsp1 l hl1 hl2]; exact hAl⟩
          · intro l hl hne
            rw [hzl] at hl
            rw [hsp1 l hl.1 hl.2.1] at hne ⊢
            exact h8 l hl.2.2 hne
          · intro r hr hrl
            by_cases hrt : r < t
            · exact h9 r hrt hrl
            · have hreq : r = t := by omega
              subst hreq
              refine ⟨?_, ?_⟩
              · intro hfx _; exfalso
                have : (u (xP P) && v (xP P)) = true := by rw [hu, hv]; simp
                exact Bool.false_ne_true (hfx.symm.trans this)
              · intro hfx _; exfalso
                have : (u (xP P) || v (xP P)) = true := by rw [hu, hv]; simp
                exact Bool.false_ne_true (hfx.symm.trans this)
  obtain ⟨F, h1, h2, h3, h4, _, _, _, h8, h9⟩ := hInv N.length (le_refl _)
  have hQmem : Q ∈ F := by
    let l0 : Fin n := ⟨n - k, by omega⟩
    have hl0x : run (N.take N.length) (xP P) l0 = false := by
      rw [List.take_length]
      cases hval : run N (xP P) l0 with
      | false => rfl
      | true =>
        exfalso
        have hs := (sorts_lane_iff hS (xP P) l0).mp hval
        rw [wt_xP] at hs
        change n - P.card ≤ n - k at hs
        omega
    have hsp0 : SP P (fun x => run (N.take N.length) x l0) = Q := by
      ext j
      simp only [SP, Finset.mem_filter, List.take_length]
      constructor
      · exact fun h => h.1
      · intro hj
        refine ⟨hj, ?_⟩
        rw [sorts_lane_iff hS]
        rw [wt_eP (Finset.mem_sdiff.mp hj).2]
        change n - (P.card + 1) ≤ n - k
        omega
    have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
    rw [← hsp0]
    exact h8 l0 hl0x (by rw [hsp0]; exact hQne)
  refine ⟨F, ⟨hQmem, h1, h2, h3, h4⟩, ?_⟩
  intro f hf hfx hne
  rw [bank_mem_iff] at hf
  rcases hf with ⟨i, rfl⟩ | ⟨t, ht, rfl | rfl⟩
  · have hiQ : i ∈ Q := by
      simp only [xP, decide_eq_false_iff_not] at hfx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hfx⟩
    have hsp : SP P (fun x => x i) = {i} := by
      ext j
      simp only [SP, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        eP, decide_eq_true_eq, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h1' | h2'⟩
        · exact False.elim ((Finset.mem_sdiff.mp hiQ).2 h1')
        · exact h2'.symm
      · rintro rfl
        exact ⟨(Finset.mem_sdiff.mp hiQ).2, Or.inr rfl⟩
    rw [hsp]
    exact h2 i hiQ
  · exact (h9 t ht ht).1 hfx hne
  · exact (h9 t ht ht).2 hfx hne

private noncomputable def FSlice {n : Nat} (N : Network n) (hS : Sorts N) (k : Nat)
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (P : Finset (Fin n)) (hPk : P.card = k - 1) :
    Finset (Finset (Fin n)) :=
  Classical.choose (bank_laminar_exists N hS k hk1 hkn P hPk)

private theorem FSlice_laminar {n : Nat} (N : Network n) (hS : Sorts N) (k : Nat)
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (P : Finset (Fin n)) (hPk : P.card = k - 1) :
    IsBinLaminar (Finset.univ \ P) (FSlice N hS k hk1 hkn P hPk) :=
  (Classical.choose_spec (bank_laminar_exists N hS k hk1 hkn P hPk)).1

private theorem FSlice_bank {n : Nat} (N : Network n) (hS : Sorts N) (k : Nat)
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (P : Finset (Fin n)) (hPk : P.card = k - 1) :
    ∀ f ∈ bank N, f (xP P) = false → (SP P f).Nonempty →
      SP P f ∈ FSlice N hS k hk1 hkn P hPk :=
  (Classical.choose_spec (bank_laminar_exists N hS k hk1 hkn P hPk)).2

private theorem countP_finRange_eq {n : Nat} (p : Fin n → Bool) :
    (List.finRange n).countP p = (Finset.univ.filter (fun j : Fin n => p j = true)).card := by
  rw [List.countP_eq_length_filter]
  have hnodup : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter p
  have hfin : Finset.univ.filter (fun j : Fin n => p j = true) =
      ((List.finRange n).filter p).toFinset := by
    ext j
    simp
  rw [hfin, List.toFinset_card_of_nodup hnodup]

private theorem del_SP {n : Nat} {k : Nat} (hk1 : 1 ≤ k) {P : Finset (Fin n)} (hPk : P.card = k - 1)
    {i : Fin n} (hiQ : i ∈ Finset.univ \ P) :
    SP P (del i k) = (Finset.univ \ P).erase i := by
  have hiP : i ∉ P := (Finset.mem_sdiff.mp hiQ).2
  ext j
  simp only [SP, Finset.mem_filter, Finset.mem_erase, del, decide_eq_true_eq]
  rw [countP_finRange_eq]
  constructor
  · rintro ⟨hjQ, hcnt⟩
    refine ⟨?_, hjQ⟩
    intro hji
    subst hji
    have hsub : (Finset.univ.filter (fun l : Fin n => (decide (l ≠ j) && eP P j l) = true)) ⊆ P := by
      intro l hl
      rw [Finset.mem_filter] at hl
      have hl2 : l ≠ j ∧ (l ∈ P ∨ l = j) := by
        simpa [Bool.and_eq_true, eP, decide_eq_true_eq] using hl.2
      rcases hl2.2 with h1 | h2
      · exact h1
      · exact False.elim (hl2.1 h2)
    have hc := Finset.card_le_card hsub
    omega
  · rintro ⟨hji, hjQ⟩
    refine ⟨hjQ, ?_⟩
    have hjP : j ∉ P := (Finset.mem_sdiff.mp hjQ).2
    have heq : Finset.univ.filter (fun l : Fin n => (decide (l ≠ i) && eP P j l) = true) = insert j P := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        eP, decide_eq_true_eq, Finset.mem_insert]
      constructor
      · rintro ⟨_, h1 | h2⟩
        · exact Or.inr h1
        · exact Or.inl h2
      · rintro (rfl | hlP)
        · exact ⟨hji, Or.inr rfl⟩
        · exact ⟨fun e => hiP (e ▸ hlP), Or.inl hlP⟩
    rw [heq, Finset.card_insert_of_notMem hjP]
    omega

open Classical in
private noncomputable def orGates (gates : List Gate) : Finset (Fin gates.length) :=
  Finset.univ.filter (fun g => gates[g].op = Op.or)

open Classical in
private noncomputable def andGates (gates : List Gate) : Finset (Fin gates.length) :=
  Finset.univ.filter (fun g => gates[g].op = Op.and)

open Classical in
private theorem orGate_extraction {n : Nat} (N : Network n) (hS : Sorts N) (k : Nat)
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (P : Finset (Fin n)) (hPk : P.card = k - 1)
    {i : Fin n} (hiQ : i ∈ Finset.univ \ P) (gates : List Gate)
    (hwf : WellFormed (bank N) gates) (hpos : Positive gates)
    (hcomp : Computes (bank N) gates (del i k)) :
    fVal (FSlice N hS k hk1 hkn P hPk) (Finset.univ \ P) i ≤
      (orGates gates).sum (fun g =>
        if i ∉ SP P (fun x => evalWire (bank N) gates x ((bank N).length + g.val)) then
          (SP P (fun x => evalWire (bank N) gates x ((bank N).length + g.val))).card
        else 0) := by
  let B := bank N
  let Q := Finset.univ \ P
  let F := FSlice N hS k hk1 hkn P hPk
  have hFl : IsBinLaminar Q F := FSlice_laminar N hS k hk1 hkn P hPk
  have hFb : ∀ f ∈ B, f (xP P) = false → (SP P f).Nonempty → SP P f ∈ F :=
    FSlice_bank N hS k hk1 hkn P hPk
  have hQcard : Q.card = n - k + 1 := by
    have h1 : Q.card + P.card = n := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset (Finset.subset_univ P), Finset.card_univ, Fintype.card_fin]
    omega
  have hQ2 : 2 ≤ Q.card := by omega
  let wSP : Nat → Finset (Fin n) := fun w => SP P (fun x => evalWire B gates x w)
  let term : Fin gates.length → Nat := fun g =>
    if i ∉ wSP (B.length + g.val) then (wSP (B.length + g.val)).card else 0
  have hbase_mem : ∀ w : Nat, ∀ hw : w < B.length, i ∉ wSP w → (wSP w).Nonempty → wSP w ∈ F := by
    intro w hw hnw hne
    have hfeq : (fun x => evalWire B gates x w) = B[w]'hw := by
      ext x; exact evalWire_base B gates x hw
    have hfx : (B[w]'hw) (xP P) = false := by
      cases hv : (B[w]'hw) (xP P) with
      | false => rfl
      | true =>
        exfalso
        have hmono : Mono (B[w]'hw) := bank_mono N (B[w]'hw) (List.getElem_mem hw)
        have hspQ : wSP w = Q := by
          change SP P (fun x => evalWire B gates x w) = Q
          rw [hfeq]
          exact SP_mono_true hmono hv
        rw [hspQ] at hnw
        exact hnw hiQ
    have hne' : (SP P (B[w]'hw)).Nonempty := by simpa [wSP, hfeq] using hne
    have hm := hFb (B[w]'hw) (List.getElem_mem hw) hfx hne'
    simpa [wSP, hfeq] using hm
  have hgate_and : ∀ g : Fin gates.length, gates[g].op = Op.and →
      wSP (B.length + g.val) = wSP gates[g].a ∩ wSP gates[g].b := by
    intro g hop
    have hg : g.val < gates.length := g.isLt
    have heq : (fun x => evalWire B gates x (B.length + g.val)) =
        fun x => evalWire B gates x gates[g].a && evalWire B gates x gates[g].b := by
      ext x
      exact (evalWire_gate B gates hwf hpos x hg).2.1 hop
    change SP P (fun x => evalWire B gates x (B.length + g.val)) = _
    rw [heq, SP_and]
  have hgate_or : ∀ g : Fin gates.length, gates[g].op = Op.or →
      wSP (B.length + g.val) = wSP gates[g].a ∪ wSP gates[g].b := by
    intro g hop
    have hg : g.val < gates.length := g.isLt
    have heq : (fun x => evalWire B gates x (B.length + g.val)) =
        fun x => evalWire B gates x gates[g].a || evalWire B gates x gates[g].b := by
      ext x
      exact (evalWire_gate B gates hwf hpos x hg).2.2 hop
    change SP P (fun x => evalWire B gates x (B.length + g.val)) = _
    rw [heq, SP_or]
  by_cases hc1 : cover1 F Q i
  · unfold fVal
    rw [if_pos hc1]
    exact Nat.zero_le _
  · have hex : ∃ w, w < B.length + gates.length ∧ wSP w = Q.erase i := by
      obtain ⟨w, hw1, hw2⟩ := hcomp
      refine ⟨w, hw1, ?_⟩
      have heq : (fun x => evalWire B gates x w) = del i k := funext hw2
      change SP P (fun x => evalWire B gates x w) = Q.erase i
      rw [heq]
      exact del_SP hk1 hPk hiQ
    let w1 := Nat.find hex
    have hw1_spec : w1 < B.length + gates.length ∧ wSP w1 = Q.erase i := Nat.find_spec hex
    have hw1_min : ∀ w < w1, wSP w ≠ Q.erase i := by
      intro w hlt hweq
      have hwlt : w < B.length + gates.length := Nat.lt_trans hlt hw1_spec.1
      exact Nat.find_min hex hlt ⟨hwlt, hweq⟩
    have hQe_ne : (Q.erase i).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hiQ]; change 0 < Q.card - 1; omega)
    have hnot_base : ¬ (w1 < B.length) := by
      intro hwb
      have hnw : i ∉ wSP w1 := by rw [hw1_spec.2]; exact Finset.notMem_erase i Q
      have hne : (wSP w1).Nonempty := by rw [hw1_spec.2]; exact hQe_ne
      have hm := hbase_mem w1 hwb hnw hne
      rw [hw1_spec.2] at hm
      exact hc1 hm
    obtain ⟨g1v, hg1_eq⟩ : ∃ g1v, w1 = B.length + g1v := ⟨w1 - B.length, by omega⟩
    have hg1lt : g1v < gates.length := by
      have hw1lt : w1 < B.length + gates.length := hw1_spec.1
      omega
    let g1 : Fin gates.length := ⟨g1v, hg1lt⟩
    have hg1_not : gates[g1].op ≠ Op.not := hpos _ (List.getElem_mem hg1lt)
    have hg1_or : gates[g1].op = Op.or := by
      cases hop : gates[g1].op with
      | or => rfl
      | not => exact False.elim (hg1_not hop)
      | and =>
        exfalso
        have ⟨ha, hb⟩ := hwf g1
        have hau : gates[g1].a < w1 := by rw [hg1_eq]; exact ha
        have hbv : gates[g1].b < w1 := by rw [hg1_eq]; exact hb
        have hinter : wSP gates[g1].a ∩ wSP gates[g1].b = Q.erase i := by
          rw [← hgate_and g1 hop, ← hg1_eq]
          exact hw1_spec.2
        have hsubA : Q.erase i ⊆ wSP gates[g1].a := hinter ▸ Finset.inter_subset_left
        have hsubB : Q.erase i ⊆ wSP gates[g1].b := hinter ▸ Finset.inter_subset_right
        have hiA : i ∈ wSP gates[g1].a := by
          by_contra hni
          have hsubAQ : wSP gates[g1].a ⊆ Q.erase i :=
            fun z hz => Finset.mem_erase.mpr ⟨fun e => hni (e ▸ hz), SP_disj_subset hz⟩
          exact hw1_min gates[g1].a hau (Finset.Subset.antisymm hsubAQ hsubA)
        have hiB : i ∈ wSP gates[g1].b := by
          by_contra hni
          have hsubBQ : wSP gates[g1].b ⊆ Q.erase i :=
            fun z hz => Finset.mem_erase.mpr ⟨fun e => hni (e ▸ hz), SP_disj_subset hz⟩
          exact hw1_min gates[g1].b hbv (Finset.Subset.antisymm hsubBQ hsubB)
        have hiAB : i ∈ Q.erase i := by rw [← hinter]; exact Finset.mem_inter.mpr ⟨hiA, hiB⟩
        exact Finset.notMem_erase i Q hiAB
    have hg1_mem : g1 ∈ orGates gates := Finset.mem_filter.mpr ⟨Finset.mem_univ g1, hg1_or⟩
    have hg1_term : term g1 = Q.card - 1 := by
      have hnw : i ∉ wSP (B.length + g1.val) := by
        show i ∉ wSP (B.length + g1v)
        rw [← hg1_eq, hw1_spec.2]; exact Finset.notMem_erase i Q
      have hc : (wSP (B.length + g1.val)).card = Q.card - 1 := by
        show (wSP (B.length + g1v)).card = Q.card - 1
        rw [← hg1_eq, hw1_spec.2, Finset.card_erase_of_mem hiQ]
      dsimp only [term]; rw [if_pos hnw, hc]
    by_cases hc2 : cover2 F Q i
    · unfold fVal
      rw [if_neg hc1, if_pos hc2]
      rw [← hg1_term]
      exact Finset.single_le_sum (fun g _ => Nat.zero_le (term g)) hg1_mem
    · have find_or_below : ∀ w : Nat, w < w1 → i ∉ wSP w →
          (¬ ∃ A ∈ F, i ∉ A ∧ wSP w ⊆ A) →
          ∃ g ∈ orGates gates, B.length + g.val ≤ w ∧
            i ∉ wSP (B.length + g.val) ∧ wSP w ⊆ wSP (B.length + g.val) ∧
            wSP (B.length + g.val) ≠ Q.erase i := by
        intro w
        induction w using Nat.strong_induction_on with
        | ind w ih =>
          intro hltw hniw huncov
          by_cases hwb : w < B.length
          · exfalso
            by_cases hne : (wSP w).Nonempty
            · exact huncov ⟨wSP w, hbase_mem w hwb hniw hne, hniw, Finset.Subset.refl _⟩
            · obtain ⟨j0, hj0⟩ := hQe_ne
              have hj0Q : j0 ∈ Q := Finset.erase_subset i Q hj0
              have hj0ne : i ∉ ({j0} : Finset (Fin n)) := by
                simp only [Finset.mem_singleton]
                exact Ne.symm (Finset.mem_erase.mp hj0).1
              have hwe : wSP w = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
              exact huncov ⟨{j0}, hFl.2.2.1 j0 hj0Q, hj0ne, by rw [hwe]; exact Finset.empty_subset _⟩
          · obtain ⟨gv, rfl⟩ : ∃ gv, w = B.length + gv := ⟨w - B.length, by omega⟩
            have hglt : gv < gates.length := by omega
            let g : Fin gates.length := ⟨gv, hglt⟩
            have hg_not : gates[g].op ≠ Op.not := hpos _ (List.getElem_mem hglt)
            cases hop : gates[g].op with
            | or =>
              refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hop⟩, le_refl _, hniw,
                Finset.Subset.refl _, hw1_min (B.length + gv) hltw⟩
            | not => exact False.elim (hg_not hop)
            | and =>
              have ⟨ha, hb⟩ := hwf g
              change gates[g].a < B.length + gv at ha
              change gates[g].b < B.length + gv at hb
              have hwa_and : wSP (B.length + gv) = wSP gates[g].a ∩ wSP gates[g].b := hgate_and g hop
              have hni_ab : i ∉ wSP gates[g].a ∨ i ∉ wSP gates[g].b := by
                by_contra hboth
                have hba : i ∈ wSP gates[g].a := by by_contra h; exact hboth (Or.inl h)
                have hbb : i ∈ wSP gates[g].b := by by_contra h; exact hboth (Or.inr h)
                exact hniw (hwa_and ▸ Finset.mem_inter.mpr ⟨hba, hbb⟩)
              rcases hni_ab with hnia | hnib
              · have hsub : wSP (B.length + gv) ⊆ wSP gates[g].a := hwa_and ▸ Finset.inter_subset_left
                have huncA : ¬ ∃ A ∈ F, i ∉ A ∧ wSP gates[g].a ⊆ A := by
                  rintro ⟨A, hAF, hniA, hsubA⟩
                  exact huncov ⟨A, hAF, hniA, Finset.Subset.trans hsub hsubA⟩
                obtain ⟨g', hg'mem, hg'le, hnig', hsubg', hneq'⟩ :=
                  ih gates[g].a ha (Nat.lt_trans ha hltw) hnia huncA
                exact ⟨g', hg'mem, le_trans hg'le (Nat.le_of_lt ha), hnig',
                  Finset.Subset.trans hsub hsubg', hneq'⟩
              · have hsub : wSP (B.length + gv) ⊆ wSP gates[g].b := hwa_and ▸ Finset.inter_subset_right
                have huncB : ¬ ∃ A ∈ F, i ∉ A ∧ wSP gates[g].b ⊆ A := by
                  rintro ⟨A, hAF, hniA, hsubA⟩
                  exact huncov ⟨A, hAF, hniA, Finset.Subset.trans hsub hsubA⟩
                obtain ⟨g', hg'mem, hg'le, hnig', hsubg', hneq'⟩ :=
                  ih gates[g].b hb (Nat.lt_trans hb hltw) hnib huncB
                exact ⟨g', hg'mem, le_trans hg'le (Nat.le_of_lt hb), hnig',
                  Finset.Subset.trans hsub hsubg', hneq'⟩
      have hun_g1 : wSP gates[g1].a ∪ wSP gates[g1].b = Q.erase i := by
        rw [← hgate_or g1 hg1_or, ← hg1_eq]
        exact hw1_spec.2
      have ⟨ha1, hb1⟩ := hwf g1
      have hau1 : gates[g1].a < w1 := by rw [hg1_eq]; exact ha1
      have hbv1 : gates[g1].b < w1 := by rw [hg1_eq]; exact hb1
      have hnia1 : i ∉ wSP gates[g1].a := fun h =>
        Finset.notMem_erase i Q (hun_g1 ▸ Finset.mem_union_left _ h)
      have hnib1 : i ∉ wSP gates[g1].b := fun h =>
        Finset.notMem_erase i Q (hun_g1 ▸ Finset.mem_union_right _ h)
      have hm_fval : fVal F Q i = 2 * (Q.card - 1) - maxSib F i := by
        unfold fVal
        rw [if_neg hc1, if_neg hc2]
      rw [hm_fval]
      by_cases hcovA : ∃ A ∈ F, i ∉ A ∧ wSP gates[g1].a ⊆ A
      · by_cases hcovB : ∃ B0 ∈ F, i ∉ B0 ∧ wSP gates[g1].b ⊆ B0
        · exfalso
          obtain ⟨A, hAF, hniA, hsubA⟩ := hcovA
          obtain ⟨B0, hBF, hniB, hsubB⟩ := hcovB
          have hAe : A ⊆ Q.erase i := fun z hz => Finset.mem_erase.mpr ⟨fun e => hniA (e ▸ hz), (hFl.2.1 A hAF).1 hz⟩
          have hBe : B0 ⊆ Q.erase i := fun z hz => Finset.mem_erase.mpr ⟨fun e => hniB (e ▸ hz), (hFl.2.1 B0 hBF).1 hz⟩
          have hunAB : A ∪ B0 = Q.erase i := by
            apply Finset.Subset.antisymm (Finset.union_subset hAe hBe)
            rw [← hun_g1]
            exact Finset.union_subset_union hsubA hsubB
          exact hc2 ⟨A, hAF, B0, hBF, hniA, hniB, hunAB⟩
        · obtain ⟨A, hAF, hniA, hsubA⟩ := hcovA
          obtain ⟨g2, hg2_mem, hg2_le, hnig2, hsubg2, _⟩ :=
            find_or_below gates[g1].b hbv1 hnib1 hcovB
          have hg2_lt : g2.val < g1.val := by
            have : B.length + g2.val < B.length + g1.val := by
              rw [← hg1_eq]; exact lt_of_le_of_lt hg2_le hbv1
            omega
          have hg2_ne : g2 ≠ g1 := fun e => by subst e; omega
          have hcov_card : Q.card - 1 ≤ (wSP (B.length + g2.val)).card + A.card := by
            have h1 : Q.erase i ⊆ A ∪ wSP (B.length + g2.val) := by
              rw [← hun_g1]
              exact Finset.union_subset_union hsubA hsubg2
            have h2 := Finset.card_le_card h1
            have h3 := Finset.card_union_le A (wSP (B.length + g2.val))
            rw [Finset.card_erase_of_mem hiQ] at h2
            change Q.card - 1 ≤ _ at h2
            omega
          have hA_le : A.card ≤ maxSib F i := le_maxSib hAF hniA
          have hg2_term : term g2 = (wSP (B.length + g2.val)).card := by
            dsimp only [term]; rw [if_pos hnig2]
          have hpair : term g1 + term g2 ≤ (orGates gates).sum term := by
            have hsub2 : ({g1, g2} : Finset (Fin gates.length)) ⊆ orGates gates := by
              intro g hg
              rw [Finset.mem_insert, Finset.mem_singleton] at hg
              rcases hg with rfl | rfl <;> assumption
            have hsum2 : ({g1, g2} : Finset (Fin gates.length)).sum term = term g1 + term g2 :=
              Finset.sum_pair hg2_ne.symm
            rw [← hsum2]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => Nat.zero_le _)
          change 2 * (Q.card - 1) - maxSib F i ≤ (orGates gates).sum term
          omega
      · by_cases hcovB : ∃ B0 ∈ F, i ∉ B0 ∧ wSP gates[g1].b ⊆ B0
        · obtain ⟨B0, hBF, hniB, hsubB⟩ := hcovB
          obtain ⟨g2, hg2_mem, hg2_le, hnig2, hsubg2, _⟩ :=
            find_or_below gates[g1].a hau1 hnia1 hcovA
          have hg2_lt : g2.val < g1.val := by
            have : B.length + g2.val < B.length + g1.val := by
              rw [← hg1_eq]; exact lt_of_le_of_lt hg2_le hau1
            omega
          have hg2_ne : g2 ≠ g1 := fun e => by subst e; omega
          have h1 : Q.erase i ⊆ wSP (B.length + g2.val) ∪ B0 := by
            rw [← hun_g1]
            exact Finset.union_subset_union hsubg2 hsubB
          have h2 := Finset.card_le_card h1
          have h3 := Finset.card_union_le (wSP (B.length + g2.val)) B0
          rw [Finset.card_erase_of_mem hiQ] at h2
          change Q.card - 1 ≤ _ at h2
          have hB_le : B0.card ≤ maxSib F i := le_maxSib hBF hniB
          have hg2_term : term g2 = (wSP (B.length + g2.val)).card := by
            dsimp only [term]; rw [if_pos hnig2]
          have hsub2 : ({g1, g2} : Finset (Fin gates.length)) ⊆ orGates gates := by
            intro g hg
            rw [Finset.mem_insert, Finset.mem_singleton] at hg
            rcases hg with rfl | rfl <;> assumption
          have hsum2 : ({g1, g2} : Finset (Fin gates.length)).sum term = term g1 + term g2 :=
            Finset.sum_pair hg2_ne.symm
          have hle_sum : term g1 + term g2 ≤ (orGates gates).sum term := by
            rw [← hsum2]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => Nat.zero_le _)
          change 2 * (Q.card - 1) - maxSib F i ≤ (orGates gates).sum term
          omega
        · obtain ⟨g2, hg2_mem, hg2_le, hnig2, hsubg2, hneq2⟩ :=
            find_or_below gates[g1].a hau1 hnia1 hcovA
          obtain ⟨g3, hg3_mem, hg3_le, hnig3, hsubg3, _⟩ :=
            find_or_below gates[g1].b hbv1 hnib1 hcovB
          have hg2_ne1 : g2 ≠ g1 := by
            intro e; subst e
            rw [hg1_eq] at hau1
            have : B.length + g1v < B.length + g1v := lt_of_le_of_lt hg2_le hau1
            omega
          have hg3_ne1 : g3 ≠ g1 := by
            intro e; subst e
            rw [hg1_eq] at hbv1
            have : B.length + g1v < B.length + g1v := lt_of_le_of_lt hg3_le hbv1
            omega
          have hg2_ne3 : g2 ≠ g3 := by
            intro e; subst e
            have hsubQe : wSP (B.length + g2.val) ⊆ Q.erase i :=
              fun z hz => Finset.mem_erase.mpr ⟨fun eqz => hnig2 (eqz ▸ hz), SP_disj_subset hz⟩
            have hQe_sub : Q.erase i ⊆ wSP (B.length + g2.val) := by
              rw [← hun_g1]
              exact Finset.union_subset hsubg2 hsubg3
            exact hneq2 (Finset.Subset.antisymm hsubQe hQe_sub)
          have h1 : Q.erase i ⊆ wSP (B.length + g2.val) ∪ wSP (B.length + g3.val) := by
            rw [← hun_g1]
            exact Finset.union_subset_union hsubg2 hsubg3
          have h2 := Finset.card_le_card h1
          have h3 := Finset.card_union_le (wSP (B.length + g2.val)) (wSP (B.length + g3.val))
          rw [Finset.card_erase_of_mem hiQ] at h2
          change Q.card - 1 ≤ _ at h2
          have hg2_term : term g2 = (wSP (B.length + g2.val)).card := by
            dsimp only [term]; rw [if_pos hnig2]
          have hg3_term : term g3 = (wSP (B.length + g3.val)).card := by
            dsimp only [term]; rw [if_pos hnig3]
          have hsub3 : ({g1, g2, g3} : Finset (Fin gates.length)) ⊆ orGates gates := by
            intro g hg
            rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hg
            rcases hg with rfl | rfl | rfl <;> assumption
          have hsum3 : ({g1, g2, g3} : Finset (Fin gates.length)).sum term =
              term g1 + term g2 + term g3 := by
            rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
            · rw [Nat.add_assoc]
            · exact fun h => hg2_ne3 (Finset.mem_singleton.mp h)
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hg2_ne1.symm, hg3_ne1.symm⟩
          have hle_sum : term g1 + term g2 + term g3 ≤ (orGates gates).sum term := by
            rw [← hsum3]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub3 (fun _ _ _ => Nat.zero_le _)
          change 2 * (Q.card - 1) - maxSib F i ≤ (orGates gates).sum term
          omega

private theorem choose_succ_mul (r m : Nat) :
    (m + 1) * Nat.choose r (m + 1) = (r - m) * Nat.choose r m := by
  have h := Nat.choose_succ_right_eq r m
  nlinarith

private theorem succ_mul_choose_eq' (r m : Nat) :
    (r + 1) * Nat.choose r m = (r + 1 - m) * Nat.choose (r + 1) m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.choose_succ_succ]
    by_cases hm : m ≤ r
    · have h1 := choose_succ_mul r m
      have hm1 : r + 1 - (m + 1) = r - m := by omega
      have hm2 : (m + 1) + (r - m) = r + 1 := by omega
      rw [hm1, Nat.mul_add, ← h1, ← Nat.add_mul, hm2]
    · rw [Nat.choose_eq_zero_of_lt (by omega : r < m + 1),
          Nat.choose_eq_zero_of_lt (by omega : r < m)]
      simp

private theorem double_count_erase_insert {n : Nat} (U : Finset (Fin n)) (t : Nat)
    (f : Finset (Fin n) → Fin n → ℚ) :
    (U.powersetCard (t + 1)).sum (fun S => S.sum (fun j => f (S.erase j) j)) =
      (U.powersetCard t).sum (fun P => (U \ P).sum (fun j => f P j)) := by
  have hL : (U.powersetCard (t + 1)).sum (fun S => S.sum (fun j => f (S.erase j) j)) =
      U.sum (fun j => ((U.powersetCard (t + 1)).filter (fun S => j ∈ S)).sum (fun S => f (S.erase j) j)) := by
    have h1 : (U.powersetCard (t + 1)).sum (fun S => S.sum (fun j => f (S.erase j) j)) =
        (U.powersetCard (t + 1)).sum (fun S => U.sum (fun j => if j ∈ S then f (S.erase j) j else 0)) := by
      apply Finset.sum_congr rfl
      intro S hS
      have hSU : S ⊆ U := (Finset.mem_powersetCard.mp hS).1
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨hSU h, h⟩, fun h => h.2⟩
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_filter]
  have hR : (U.powersetCard t).sum (fun P => (U \ P).sum (fun j => f P j)) =
      U.sum (fun j => ((U.powersetCard t).filter (fun P => j ∉ P)).sum (fun P => f P j)) := by
    have h1 : (U.powersetCard t).sum (fun P => (U \ P).sum (fun j => f P j)) =
        (U.powersetCard t).sum (fun P => U.sum (fun j => if j ∉ P then f P j else 0)) := by
      apply Finset.sum_congr rfl
      intro P _
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp [Finset.mem_sdiff, Finset.mem_filter]
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_filter]
  rw [hL, hR]
  apply Finset.sum_congr rfl
  intro j hjU
  refine Finset.sum_bij (fun S _ => S.erase j) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
    refine ⟨⟨Finset.Subset.trans (Finset.erase_subset j S) hS.1.1, ?_⟩, Finset.notMem_erase j S⟩
    rw [Finset.card_erase_of_mem hS.2, hS.1.2]
    simp
  · intro S₁ hS₁ S₂ hS₂ heq
    rw [Finset.mem_filter] at hS₁ hS₂
    have h1 := Finset.insert_erase hS₁.2
    have h2 := Finset.insert_erase hS₂.2
    rw [← h1, ← h2, heq]
  · intro P hP
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hP
    refine ⟨insert j P, ?_, Finset.erase_insert hP.2⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.insert_subset hjU hP.1.1, ?_⟩, Finset.mem_insert_self j P⟩
    rw [Finset.card_insert_of_notMem hP.2, hP.1.2]
  · intro _ _; rfl

private theorem eP_erase_eq_xP {n : Nat} (S : Finset (Fin n)) {j : Fin n} (hj : j ∈ S) :
    eP (S.erase j) j = xP S := by
  ext l
  unfold eP xP
  by_cases hlj : l = j
  · subst hlj; simp [hj]
  · simp [Finset.mem_erase, hlj]

private theorem mono_chain_bound {n : Nat} (hn : 2 ≤ n) (i : Fin n)
    (h : (Fin n → Bool) → Bool) (hm : Mono h) :
    (Finset.range (n - 1)).sum (fun t =>
      (1 / ((Nat.choose (n - 1) t : ℚ) * ((n - 1 - t : Nat) : ℚ))) *
        ((Finset.univ.erase i).powersetCard t).sum (fun P =>
          if h (eP P i) = false then ((SP P h).card : ℚ) else 0)) ≤ 1 := by
  let U : Finset (Fin n) := Finset.univ.erase i
  have hUcard : U.card = n - 1 := by simp [U]
  let avgAt : Nat → ℚ := fun t =>
    ((U.powersetCard t).sum (fun S => if h (xP S) = true then (1 : ℚ) else 0)) /
      (Nat.choose (n - 1) t : ℚ)
  have hstep : ∀ t ∈ Finset.range (n - 1),
      (1 / ((Nat.choose (n - 1) t : ℚ) * ((n - 1 - t : Nat) : ℚ))) *
        (U.powersetCard t).sum (fun P =>
          if h (eP P i) = false then ((SP P h).card : ℚ) else 0) ≤ avgAt (t + 1) - avgAt t := by
    intro t ht
    rw [Finset.mem_range] at ht
    have hc_pos1 : (0 : ℚ) < (Nat.choose (n - 1) t : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega : t ≤ n - 1)
    have hc_pos2 : (0 : ℚ) < (Nat.choose (n - 1) (t + 1) : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega : t + 1 ≤ n - 1)
    have hm_pos : (0 : ℚ) < ((n - 1 - t : Nat) : ℚ) := by
      exact_mod_cast (by omega : 0 < n - 1 - t)
    have ht1_pos : (0 : ℚ) < ((t + 1 : Nat) : ℚ) := by
      exact_mod_cast Nat.succ_pos t
    have hch : ((t + 1 : Nat) : ℚ) * (Nat.choose (n - 1) (t + 1) : ℚ) =
        ((n - 1 - t : Nat) : ℚ) * (Nat.choose (n - 1) t : ℚ) := by
      exact_mod_cast choose_succ_mul (n - 1) t
    have hdc := double_count_erase_insert U t (fun P _ => if h (xP P) = true then (1 : ℚ) else 0)
    have hdc2 := double_count_erase_insert U t (fun P j => if h (eP P j) = true then (1 : ℚ) else 0)
    have hL_dc : (U.powersetCard (t + 1)).sum (fun S => ((t + 1 : Nat) : ℚ) * (if h (xP S) = true then (1 : ℚ) else 0)) =
        (U.powersetCard t).sum (fun P => (U \ P).sum (fun j => if h (eP P j) = true then (1 : ℚ) else 0)) := by
      rw [← hdc2]
      apply Finset.sum_congr rfl
      intro S hS
      have hSc : S.card = t + 1 := (Finset.mem_powersetCard.mp hS).2
      have hsub : S.sum (fun j => if h (eP (S.erase j) j) = true then (1 : ℚ) else 0) =
          S.sum (fun _ => if h (xP S) = true then (1 : ℚ) else 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [eP_erase_eq_xP S hj]
      rw [hsub, Finset.sum_const, nsmul_eq_mul, hSc]
    have hR_dc : (U.powersetCard t).sum (fun P => ((n - 1 - t : Nat) : ℚ) * (if h (xP P) = true then (1 : ℚ) else 0)) =
        (U.powersetCard t).sum (fun P => (U \ P).sum (fun _ => if h (xP P) = true then (1 : ℚ) else 0)) := by
      apply Finset.sum_congr rfl
      intro P hP
      have hPU : P ⊆ U := (Finset.mem_powersetCard.mp hP).1
      have hPc : P.card = t := (Finset.mem_powersetCard.mp hP).2
      have hcUP : (U \ P).card = n - 1 - t := by
        have hsd : (U \ P).card + P.card = U.card := by
          rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hPU]
        omega
      rw [Finset.sum_const, nsmul_eq_mul, hcUP]
    have hdiff_eq : avgAt (t + 1) - avgAt t =
        (1 / ((Nat.choose (n - 1) t : ℚ) * ((n - 1 - t : Nat) : ℚ))) *
          (U.powersetCard t).sum (fun P =>
            (U \ P).sum (fun j =>
              (if h (eP P j) = true then (1 : ℚ) else 0) -
                (if h (xP P) = true then (1 : ℚ) else 0))) := by
      unfold avgAt
      have h1 : ((U.powersetCard (t + 1)).sum (fun S => if h (xP S) = true then (1 : ℚ) else 0)) /
          (Nat.choose (n - 1) (t + 1) : ℚ) =
          ((U.powersetCard (t + 1)).sum (fun S => ((t + 1 : Nat) : ℚ) * (if h (xP S) = true then (1 : ℚ) else 0))) /
            ((Nat.choose (n - 1) t : ℚ) * ((n - 1 - t : Nat) : ℚ)) := by
        rw [← Finset.mul_sum]
        rw [div_eq_div_iff (ne_of_gt hc_pos2) (mul_ne_zero (ne_of_gt hc_pos1) (ne_of_gt hm_pos))]
        set Ssum := (U.powersetCard (t + 1)).sum (fun S => if h (xP S) = true then (1 : ℚ) else 0)
        calc Ssum * ((Nat.choose (n - 1) t : ℚ) * ((n - 1 - t : Nat) : ℚ))
            = Ssum * (((n - 1 - t : Nat) : ℚ) * (Nat.choose (n - 1) t : ℚ)) := by ring
          _ = Ssum * (((t + 1 : Nat) : ℚ) * (Nat.choose (n - 1) (t + 1) : ℚ)) := by rw [hch]
          _ = ((t + 1 : Nat) : ℚ) * Ssum * (Nat.choose (n - 1) (t + 1) : ℚ) := by ring
      have h2 : ((U.powersetCard t).sum (fun P => if h (xP P) = true then (1 : ℚ) else 0)) /
          (Nat.choose (n - 1) t : ℚ) =
          ((U.powersetCard t).sum (fun P => ((n - 1 - t : Nat) : ℚ) * (if h (xP P) = true then (1 : ℚ) else 0))) /
            ((Nat.choose (n - 1) t : ℚ) * ((n - 1 - t : Nat) : ℚ)) := by
        rw [← Finset.mul_sum]
        rw [div_eq_div_iff (ne_of_gt hc_pos1) (mul_ne_zero (ne_of_gt hc_pos1) (ne_of_gt hm_pos))]
        ring
      rw [h1, h2, hL_dc, hR_dc, ← sub_div, ← Finset.sum_sub_distrib, div_eq_mul_inv, mul_comm, one_div]
      congr 1
      apply Finset.sum_congr rfl
      intro P _
      rw [Finset.sum_sub_distrib]
    rw [hdiff_eq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro P _
    by_cases hfi : h (eP P i) = false
    · rw [if_pos hfi]
      have hfx : h (xP P) = false := by
        have hle := hm (xP P) (eP P i) (xP_le_eP P i)
        rw [hfi] at hle
        cases hx : h (xP P) with
        | false => rfl
        | true => rw [hx] at hle; exact absurd hle (by decide)
      have hSP_eq : SP P h = (U \ P).filter (fun j => h (eP P j) = true) := by
        ext j
        simp only [SP, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, U, Finset.mem_erase]
        constructor
        · rintro ⟨hjP, hfj⟩
          refine ⟨⟨⟨fun e => ?_, trivial⟩, hjP⟩, hfj⟩
          subst e; rw [hfi] at hfj; exact Bool.false_ne_true hfj
        · rintro ⟨⟨⟨_, _⟩, hjP⟩, hfj⟩
          exact ⟨hjP, hfj⟩
      rw [hSP_eq, Finset.card_eq_sum_ones, Finset.sum_filter]
      push_cast
      apply Finset.sum_le_sum
      intro j _
      simp only [hfx, Bool.false_eq_true, ↓reduceIte, sub_zero]
      exact le_refl _
    · rw [if_neg hfi]
      apply Finset.sum_nonneg
      intro j _
      have hle := hm (xP P) (eP P j) (xP_le_eP P j)
      cases hx : h (xP P) <;> cases hjv : h (eP P j) <;> simp [hx, hjv]
      rw [hx, hjv] at hle
      exact absurd hle (by decide)
  calc (Finset.range (n - 1)).sum (fun t =>
        (1 / ((Nat.choose (n - 1) t : ℚ) * ((n - 1 - t : Nat) : ℚ))) *
          (U.powersetCard t).sum (fun P =>
            if h (eP P i) = false then ((SP P h).card : ℚ) else 0))
      ≤ (Finset.range (n - 1)).sum (fun t => avgAt (t + 1) - avgAt t) := Finset.sum_le_sum hstep
    _ = avgAt (n - 1) - avgAt 0 := Finset.sum_range_sub avgAt (n - 1)
    _ ≤ 1 - 0 := by
      apply sub_le_sub
      · unfold avgAt
        have hch_pos : (0 : ℚ) < (Nat.choose (n - 1) (n - 1) : ℚ) := by
          rw [Nat.choose_self]; norm_num
        rw [div_le_one hch_pos]
        calc (U.powersetCard (n - 1)).sum (fun S => if h (xP S) = true then (1 : ℚ) else 0)
            ≤ (U.powersetCard (n - 1)).sum (fun _ => (1 : ℚ)) := by
              apply Finset.sum_le_sum; intro _ _; split_ifs <;> norm_num
          _ = (Nat.choose (n - 1) (n - 1) : ℚ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard, hUcard]
      · unfold avgAt
        apply div_nonneg
        · apply Finset.sum_nonneg; intro _ _; split_ifs <;> norm_num
        · exact Nat.cast_nonneg _
    _ = 1 := by norm_num

open Classical in
private noncomputable def phiOR {n : Nat} (N : Network n) (hS : Sorts N) (hn : 2 ≤ n) (i : Fin n) : ℚ :=
  (Finset.range (n - 1)).sum (fun t =>
    if ht : t < n - 1 then
      (1 / ((Nat.choose (n - 1) t : ℚ) * ((n - 1 - t : Nat) : ℚ))) *
        ((Finset.univ.erase i).powersetCard t).sum (fun P =>
          if hP : P.card = t then
            (fVal (FSlice N hS (t + 1) (by omega) (by omega) P (by simpa using hP)) (Finset.univ \ P) i : ℚ)
          else 0)
    else 0)

open Classical in
private theorem phiOR_le_orGates {n : Nat} (N : Network n) (hS : Sorts N) (hn : 2 ≤ n) (i : Fin n)
    (gates : List Gate) (hwf : WellFormed (bank N) gates) (hpos : Positive gates)
    (hcomp : ComputesAll (bank N) gates ((List.range (n - 1)).map (fun t => del i (t + 1)))) :
    phiOR N hS hn i ≤ ((orGates gates).card : ℚ) := by
  let B := bank N
  have hpt : ∀ t ∈ Finset.range (n - 1), ∀ P ∈ (Finset.univ.erase i).powersetCard t,
      (if ht : t < n - 1 then
        if hP : P.card = t then
          (fVal (FSlice N hS (t + 1) (by omega) (by omega) P (by simpa using hP)) (Finset.univ \ P) i : ℚ)
        else 0
      else 0) ≤
      (orGates gates).sum (fun g =>
        if evalWire B gates (eP P i) (B.length + g.val) = false then
          ((SP P (fun x => evalWire B gates x (B.length + g.val))).card : ℚ)
        else 0) := by
    intro t ht P hPmem
    rw [Finset.mem_range] at ht
    have hPcard : P.card = t := (Finset.mem_powersetCard.mp hPmem).2
    have hPU : P ⊆ Finset.univ.erase i := (Finset.mem_powersetCard.mp hPmem).1
    have hiP : i ∉ P := fun h => (Finset.mem_erase.mp (hPU h)).1 rfl
    have hiQ : i ∈ Finset.univ \ P := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiP⟩
    rw [dif_pos ht, dif_pos hPcard]
    have hcomp_t : Computes B gates (del i (t + 1)) := by
      apply hcomp
      rw [List.mem_map]
      exact ⟨t, List.mem_range.mpr ht, rfl⟩
    have hextr := orGate_extraction N hS (t + 1) (by omega) (by omega) P (by simpa using hPcard) hiQ gates hwf hpos hcomp_t
    have hextrQ : (fVal (FSlice N hS (t + 1) (by omega) (by omega) P (by simpa using hPcard)) (Finset.univ \ P) i : ℚ) ≤
        ((orGates gates).sum (fun g =>
          if i ∉ SP P (fun x => evalWire B gates x (B.length + g.val)) then
            (SP P (fun x => evalWire B gates x (B.length + g.val))).card
          else 0) : ℚ) := by
      exact_mod_cast hextr
    refine le_trans hextrQ ?_
    apply Finset.sum_le_sum
    intro g _
    have hni_iff : i ∉ SP P (fun x => evalWire B gates x (B.length + g.val)) ↔
        evalWire B gates (eP P i) (B.length + g.val) = false := by
      simp only [SP, Finset.mem_filter, hiQ, true_and, Bool.not_eq_true]
    by_cases hni : evalWire B gates (eP P i) (B.length + g.val) = false
    · have hni1 : i ∉ SP P (fun x => evalWire B gates x (B.length + g.val)) := hni_iff.mpr hni
      simp only [hni, hni1, ↓reduceIte]; exact le_refl _
    · have hni1 : ¬ (i ∉ SP P (fun x => evalWire B gates x (B.length + g.val))) :=
        fun h => hni (hni_iff.mp h)
      simp only [hni, hni1, ↓reduceIte]; exact le_refl _
  calc phiOR N hS hn i
      ≤ (Finset.range (n - 1)).sum (fun t =>
          (1 / ((Nat.choose (n - 1) t : ℚ) * ((n - 1 - t : Nat) : ℚ))) *
            ((Finset.univ.erase i).powersetCard t).sum (fun P =>
              (orGates gates).sum (fun g =>
                if evalWire B gates (eP P i) (B.length + g.val) = false then
                  ((SP P (fun x => evalWire B gates x (B.length + g.val))).card : ℚ)
                else 0))) := by
        unfold phiOR
        apply Finset.sum_le_sum
        intro t ht
        have htr : t < n - 1 := Finset.mem_range.mp ht
        rw [dif_pos htr]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro P hP
        have h := hpt t ht P hP
        rwa [dif_pos htr] at h
    _ = (Finset.range (n - 1)).sum (fun t =>
          (orGates gates).sum (fun g =>
            (1 / ((Nat.choose (n - 1) t : ℚ) * ((n - 1 - t : Nat) : ℚ))) *
              ((Finset.univ.erase i).powersetCard t).sum (fun P =>
                if evalWire B gates (eP P i) (B.length + g.val) = false then
                  ((SP P (fun x => evalWire B gates x (B.length + g.val))).card : ℚ)
                else 0))) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.mul_sum]
        calc ((Finset.univ.erase i).powersetCard t).sum (fun P =>
              (1 / ((Nat.choose (n - 1) t : ℚ) * ((n - 1 - t : Nat) : ℚ))) *
                (orGates gates).sum (fun g =>
                  if evalWire B gates (eP P i) (B.length + g.val) = false then
                    ((SP P (fun x => evalWire B gates x (B.length + g.val))).card : ℚ)
                  else 0))
            = ((Finset.univ.erase i).powersetCard t).sum (fun P =>
                (orGates gates).sum (fun g =>
                  (1 / ((Nat.choose (n - 1) t : ℚ) * ((n - 1 - t : Nat) : ℚ))) *
                    (if evalWire B gates (eP P i) (B.length + g.val) = false then
                      ((SP P (fun x => evalWire B gates x (B.length + g.val))).card : ℚ)
                    else 0))) := by
              apply Finset.sum_congr rfl; intro P _; rw [Finset.mul_sum]
          _ = (orGates gates).sum (fun g =>
                ((Finset.univ.erase i).powersetCard t).sum (fun P =>
                  (1 / ((Nat.choose (n - 1) t : ℚ) * ((n - 1 - t : Nat) : ℚ))) *
                    (if evalWire B gates (eP P i) (B.length + g.val) = false then
                      ((SP P (fun x => evalWire B gates x (B.length + g.val))).card : ℚ)
                    else 0))) := Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl; intro g _; rw [← Finset.mul_sum]
    _ = (orGates gates).sum (fun g =>
          (Finset.range (n - 1)).sum (fun t =>
            (1 / ((Nat.choose (n - 1) t : ℚ) * ((n - 1 - t : Nat) : ℚ))) *
              ((Finset.univ.erase i).powersetCard t).sum (fun P =>
                if evalWire B gates (eP P i) (B.length + g.val) = false then
                  ((SP P (fun x => evalWire B gates x (B.length + g.val))).card : ℚ)
                else 0))) := Finset.sum_comm
    _ ≤ (orGates gates).sum (fun _ => (1 : ℚ)) := by
        apply Finset.sum_le_sum
        intro g _
        have hm : Mono (fun x => evalWire B gates x (B.length + g.val)) :=
          evalWire_mono B gates (bank_mono N) hwf hpos (B.length + g.val) (by omega)
        exact mono_chain_bound hn i (fun x => evalWire B gates x (B.length + g.val)) hm
    _ = ((orGates gates).card : ℚ) := by simp

private theorem sum_range_eq_list_map_sum {α : Type} [AddCommMonoid α] (g : Nat → α) :
    ∀ m : Nat, (Finset.range m).sum g = ((List.range m).map g).sum
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton, sum_range_eq_list_map_sum g m]

private theorem sum_powerset_erase_swap {n : Nat} (t : Nat) (g : Fin n → Finset (Fin n) → ℚ) :
    (Finset.univ : Finset (Fin n)).sum (fun i => ((Finset.univ.erase i).powersetCard t).sum (fun P => g i P)) =
      (Finset.univ.powersetCard t).sum (fun P => (Finset.univ \ P).sum (fun i => g i P)) := by
  have h1 : (Finset.univ : Finset (Fin n)).sum (fun i => ((Finset.univ.erase i).powersetCard t).sum (fun P => g i P)) =
      (Finset.univ : Finset (Fin n)).sum (fun i => (Finset.univ.powersetCard t).sum (fun P => if i ∉ P then g i P else 0)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_filter]
    congr 1
    ext P
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and]
    exact ⟨fun ⟨hsub, hc⟩ => ⟨hc, fun h => (Finset.mem_erase.mp (hsub h)).1 rfl⟩,
      fun ⟨hc, hni⟩ => ⟨fun z hz => Finset.mem_erase.mpr ⟨fun e => hni (e ▸ hz), Finset.mem_univ z⟩, hc⟩⟩
  rw [h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro P _
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp [Finset.mem_sdiff]

open Classical in
private theorem sum_phiOR_ge {n : Nat} (N : Network n) (hS : Sorts N) (hn : 2 ≤ n) :
    (4 / 3 : ℚ) * (n : ℚ) * (((n - 1 : Nat) : ℚ) -
      ((List.range (n - 1)).map (fun s => (1 : ℚ) / ((s + 1 : Nat) : ℚ))).sum) ≤
      Finset.univ.sum (phiOR N hS hn) := by
  have hsw : Finset.univ.sum (phiOR N hS hn) =
      (Finset.range (n - 1)).sum (fun t =>
        if ht : t < n - 1 then
          (1 / ((Nat.choose (n - 1) t : ℚ) * ((n - 1 - t : Nat) : ℚ))) *
            (Finset.univ.powersetCard t).sum (fun P =>
              (Finset.univ \ P).sum (fun i =>
                if hP : P.card = t then
                  (fVal (FSlice N hS (t + 1) (by omega) (by omega) P (by simpa using hP)) (Finset.univ \ P) i : ℚ)
                else 0))
        else 0) := by
    unfold phiOR
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t < n - 1
    · simp only [ht, ↓reduceDIte]
      rw [← Finset.mul_sum]
      congr 1
      exact sum_powerset_erase_swap t _
    · simp [ht]
  have hterm : ∀ t ∈ Finset.range (n - 1),
      (4 / 3 : ℚ) * (n : ℚ) * (1 - 1 / ((n - 1 - t : Nat) : ℚ)) ≤
        if ht : t < n - 1 then
          (1 / ((Nat.choose (n - 1) t : ℚ) * ((n - 1 - t : Nat) : ℚ))) *
            (Finset.univ.powersetCard t).sum (fun P =>
              (Finset.univ \ P).sum (fun i =>
                if hP : P.card = t then
                  (fVal (FSlice N hS (t + 1) (by omega) (by omega) P (by simpa using hP)) (Finset.univ \ P) i : ℚ)
                else 0))
        else 0 := by
    intro t ht
    rw [Finset.mem_range] at ht
    rw [dif_pos ht]
    have hPbd : ∀ P ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
        (4 / 3 : ℚ) * (((n - t : Nat) : ℚ) * ((n - t - 2 : Nat) : ℚ)) ≤
          (Finset.univ \ P).sum (fun i =>
            if hP : P.card = t then
              (fVal (FSlice N hS (t + 1) (by omega) (by omega) P (by simpa using hP)) (Finset.univ \ P) i : ℚ)
            else 0) := by
      intro P hPmem
      have hPcard : P.card = t := (Finset.mem_powersetCard.mp hPmem).2
      have hQcard : (Finset.univ \ P).card = n - t := by
        have h1 : (Finset.univ \ P).card + P.card = n := by
          rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
              Finset.sdiff_union_of_subset (Finset.subset_univ P), Finset.card_univ, Fintype.card_fin]
        omega
      have hQ2 : 2 ≤ (Finset.univ \ P).card := by omega
      have hF := FSlice_laminar N hS (t + 1) (by omega) (by omega) P (by simpa using hPcard)
      have htb := tree_fVal_bound hF hQ2
      have htbQ : (4 : ℚ) * ((n - t : Nat) : ℚ) * ((n - t - 2 : Nat) : ℚ) ≤
          (3 : ℚ) * (Finset.univ \ P).sum (fun i =>
            if hP : P.card = t then
              (fVal (FSlice N hS (t + 1) (by omega) (by omega) P (by simpa using hP)) (Finset.univ \ P) i : ℚ)
            else 0) := by
        have hsum_eq : (Finset.univ \ P).sum (fun i =>
            if hP : P.card = t then
              (fVal (FSlice N hS (t + 1) (by omega) (by omega) P (by simpa using hP)) (Finset.univ \ P) i : ℚ)
            else 0) =
            (((Finset.univ \ P).sum (fun i =>
              fVal (FSlice N hS (t + 1) (by omega) (by omega) P (by simpa using hPcard)) (Finset.univ \ P) i) : Nat) : ℚ) := by
          rw [Nat.cast_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [dif_pos hPcard]
        rw [hsum_eq]
        rw [hQcard] at htb
        exact_mod_cast htb
      linarith
    have hsumP : (Nat.choose n t : ℚ) * ((4 / 3 : ℚ) * (((n - t : Nat) : ℚ) * ((n - t - 2 : Nat) : ℚ))) ≤
        (Finset.univ.powersetCard t).sum (fun P =>
          (Finset.univ \ P).sum (fun i =>
            if hP : P.card = t then
              (fVal (FSlice N hS (t + 1) (by omega) (by omega) P (by simpa using hP)) (Finset.univ \ P) i : ℚ)
            else 0)) := by
      have hc : (Finset.univ.powersetCard t : Finset (Finset (Fin n))).card = Nat.choose n t := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      calc (Nat.choose n t : ℚ) * ((4 / 3 : ℚ) * (((n - t : Nat) : ℚ) * ((n - t - 2 : Nat) : ℚ)))
          = (Finset.univ.powersetCard t : Finset (Finset (Fin n))).sum (fun _ =>
              (4 / 3 : ℚ) * (((n - t : Nat) : ℚ) * ((n - t - 2 : Nat) : ℚ))) := by
            rw [Finset.sum_const, nsmul_eq_mul, hc]
        _ ≤ _ := Finset.sum_le_sum hPbd
    have hch : (n : ℚ) * (Nat.choose (n - 1) t : ℚ) = ((n - t : Nat) : ℚ) * (Nat.choose n t : ℚ) := by
      have hn1 : (n - 1) + 1 = n := by omega
      have hm := succ_mul_choose_eq' (n - 1) t
      change (n - 1 + 1) * Nat.choose (n - 1) t = (n - 1 + 1 - t) * Nat.choose (n - 1 + 1) t at hm
      rw [hn1] at hm
      exact_mod_cast hm
    have hc1_pos : (0 : ℚ) < (Nat.choose (n - 1) t : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega : t ≤ n - 1)
    have hm_pos : (0 : ℚ) < ((n - 1 - t : Nat) : ℚ) := by
      exact_mod_cast (by omega : 0 < n - 1 - t)
    have hnt_eq : ((n - t : Nat) : ℚ) = ((n - 1 - t : Nat) : ℚ) + 1 := by
      exact_mod_cast (by omega : n - t = (n - 1 - t) + 1)
    have hnt2_eq : ((n - t - 2 : Nat) : ℚ) = ((n - 1 - t : Nat) : ℚ) - 1 := by
      have : n - t - 2 + 1 = n - 1 - t := by omega
      have hcast : ((n - t - 2 : Nat) : ℚ) + 1 = ((n - 1 - t : Nat) : ℚ) := by exact_mod_cast this
      linarith
    have hid : (4 / 3 : ℚ) * (n : ℚ) * (1 - 1 / ((n - 1 - t : Nat) : ℚ)) =
        (1 / ((Nat.choose (n - 1) t : ℚ) * ((n - 1 - t : Nat) : ℚ))) *
          ((Nat.choose n t : ℚ) * ((4 / 3 : ℚ) * (((n - t : Nat) : ℚ) * ((n - t - 2 : Nat) : ℚ)))) := by
      rw [hnt2_eq]
      have hdenom : (Nat.choose (n - 1) t : ℚ) * ((n - 1 - t : Nat) : ℚ) ≠ 0 :=
        mul_ne_zero (ne_of_gt hc1_pos) (ne_of_gt hm_pos)
      field_simp [hdenom, ne_of_gt hm_pos]
      rw [hnt_eq] at hch ⊢
      have hrearr : (n : ℚ) * (((n - 1 - t : Nat) : ℚ) - 1) * (Nat.choose (n - 1) t : ℚ) =
          (((n - 1 - t : Nat) : ℚ) - 1) * ((n : ℚ) * (Nat.choose (n - 1) t : ℚ)) := by ring
      rw [hrearr, hch]
      ring
    rw [hid]
    exact mul_le_mul_of_nonneg_left hsumP (by positivity)
  have hsum_ge : (Finset.range (n - 1)).sum (fun t =>
        (4 / 3 : ℚ) * (n : ℚ) * (1 - 1 / ((n - 1 - t : Nat) : ℚ))) ≤
      Finset.univ.sum (phiOR N hS hn) := by
    rw [hsw]
    exact Finset.sum_le_sum hterm
  have href : (Finset.range (n - 1)).sum (fun t => 1 - (1 : ℚ) / ((n - 1 - t : Nat) : ℚ)) =
      ((n - 1 : Nat) : ℚ) - ((List.range (n - 1)).map (fun s => (1 : ℚ) / ((s + 1 : Nat) : ℚ))).sum := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range]
    congr 1
    rw [← sum_range_eq_list_map_sum (fun s => (1 : ℚ) / ((s + 1 : Nat) : ℚ)) (n - 1)]
    rw [← Finset.sum_range_reflect (fun s => (1 : ℚ) / ((s + 1 : Nat) : ℚ)) (n - 1)]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    have hidx : ((n - 1) - 1 - t) + 1 = n - 1 - t := by omega
    rw [hidx]
  have heq_lhs : (Finset.range (n - 1)).sum (fun t =>
      (4 / 3 : ℚ) * (n : ℚ) * (1 - 1 / ((n - 1 - t : Nat) : ℚ))) =
      (4 / 3 : ℚ) * (n : ℚ) * (((n - 1 : Nat) : ℚ) -
        ((List.range (n - 1)).map (fun s => (1 : ℚ) / ((s + 1 : Nat) : ℚ))).sum) := by
    rw [← Finset.mul_sum, href]
  linarith

private def revFin {n : Nat} (l : Fin n) : Fin n := ⟨n - 1 - l.val, by omega⟩

private theorem revFin_revFin {n : Nat} (l : Fin n) : revFin (revFin l) = l := by
  apply Fin.ext
  unfold revFin
  simp only [Fin.val_mk]
  omega

private theorem revFin_inj {n : Nat} : Function.Injective (@revFin n) := by
  intro a b h
  have := congrArg revFin h
  rwa [revFin_revFin, revFin_revFin] at this

private theorem revFin_le {n : Nat} {a b : Fin n} (hab : a ≤ b) : revFin b ≤ revFin a := by
  change (revFin b).val ≤ (revFin a).val
  unfold revFin
  simp only [Fin.val_mk]
  have h1 : a.val ≤ b.val := hab
  omega

private def negRev {n : Nat} (x : Fin n → Bool) : Fin n → Bool :=
  fun l => !(x (revFin l))

private def dualNet {n : Nat} (N : Network n) : Network n :=
  N.map (fun c => (revFin c.2, revFin c.1))

private theorem dualNet_length {n : Nat} (N : Network n) : (dualNet N).length = N.length := by
  simp [dualNet]

private theorem applyComp_dual {n : Nat} (u v : Fin n → Bool) (c : Fin n × Fin n)
    (huv : ∀ l, v (revFin l) = !(u l)) :
    ∀ l, applyComp v (revFin c.2, revFin c.1) (revFin l) = !(applyComp u c l) := by
  intro l
  unfold applyComp
  by_cases h12 : c.1 = c.2
  · rw [h12]
    by_cases hl : l = c.2
    · subst hl; simp [huv]
    · have hrl : revFin l ≠ revFin c.2 := fun e => hl (revFin_inj e)
      simp [hl, hrl, huv]
  · have hr12 : revFin c.2 ≠ revFin c.1 := fun e => h12 (revFin_inj e).symm
    by_cases hl1 : l = c.1
    · subst hl1
      have hrl1 : revFin c.1 ≠ revFin c.2 := fun e => h12 (revFin_inj e)
      simp [hrl1, huv, Bool.not_and, Bool.or_comm]
    · by_cases hl2 : l = c.2
      · subst hl2
        simp [hl1, huv, Bool.not_or, Bool.or_comm, Bool.and_comm]
      · have hrl1 : revFin l ≠ revFin c.1 := fun e => hl1 (revFin_inj e)
        have hrl2 : revFin l ≠ revFin c.2 := fun e => hl2 (revFin_inj e)
        simp [hl1, hl2, hrl1, hrl2, huv]

private theorem run_dualNet {n : Nat} (N : Network n) :
    ∀ t ≤ N.length, ∀ (x : Fin n → Bool) (l : Fin n),
      run ((dualNet N).take t) x (revFin l) = !(run (N.take t) (negRev x) l) := by
  intro t
  induction t with
  | zero =>
    intro _ x l
    simp [run, negRev, revFin_revFin]
  | succ t ih =>
    intro ht1 x l
    have ht : t < N.length := Nat.lt_of_succ_le ht1
    have htd : t < (dualNet N).length := by rw [dualNet_length]; exact ht
    rw [run_take_succ (dualNet N) htd x, run_take_succ N ht (negRev x)]
    have hget : (dualNet N)[t]'htd = (revFin (N[t]'ht).2, revFin (N[t]'ht).1) := by
      simp [dualNet]
    rw [hget]
    exact applyComp_dual _ _ (N[t]'ht) (ih (Nat.le_of_lt ht) x) l

private theorem sorts_dualNet {n : Nat} {N : Network n} (hS : Sorts N) : Sorts (dualNet N) := by
  intro x a b hab
  have ha := run_dualNet N N.length (le_refl _) x (revFin a)
  have hb := run_dualNet N N.length (le_refl _) x (revFin b)
  rw [List.take_length, revFin_revFin] at ha hb
  have htd : N.length = (dualNet N).length := (dualNet_length N).symm
  rw [htd, List.take_length] at ha hb
  have hle : run N (negRev x) (revFin b) ≤ run N (negRev x) (revFin a) := hS (negRev x) (revFin b) (revFin a) (revFin_le hab)
  rw [ha, hb]
  cases ha1 : run N (negRev x) (revFin a) <;> cases hb1 : run N (negRev x) (revFin b) <;> simp_all

private theorem flatMap_pair_length {α β : Type} (l : List β) (f : β → List α)
    (hf : ∀ b ∈ l, (f b).length = 2) :
    (l.flatMap f).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons,
        hf b List.mem_cons_self, ih (fun z hz => hf z (List.mem_cons_of_mem _ hz))]
    omega

private theorem flatMap_pair_getElem {α β : Type} (l : List β) (f : β → List α)
    (hf : ∀ b ∈ l, (f b).length = 2) :
    ∀ t : Nat, ∀ ht : t < l.length,
      (∀ h0 : 2 * t < (l.flatMap f).length, ∀ h0' : 0 < (f (l[t]'ht)).length,
        (l.flatMap f)[2 * t]'h0 = (f (l[t]'ht))[0]'h0') ∧
      (∀ h1 : 2 * t + 1 < (l.flatMap f).length, ∀ h1' : 1 < (f (l[t]'ht)).length,
        (l.flatMap f)[2 * t + 1]'h1 = (f (l[t]'ht))[1]'h1') := by
  induction l with
  | nil => intro t ht; simp at ht
  | cons b bs ih =>
    intro t ht
    have hfb : (f b).length = 2 := hf b List.mem_cons_self
    have hih_len := fun z hz => hf z (List.mem_cons_of_mem b hz)
    cases t with
    | zero =>
      refine ⟨fun h0 h0' => ?_, fun h1 h1' => ?_⟩
      · simp only [Nat.mul_zero, List.flatMap_cons, List.getElem_cons_zero]
        exact List.getElem_append_left (by omega)
      · simp only [Nat.mul_zero, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
        exact List.getElem_append_left (by omega)
    | succ t' =>
      have ht' : t' < bs.length := Nat.lt_of_succ_lt_succ ht
      have hsub := ih hih_len t' ht'
      refine ⟨fun h0 h0' => ?_, fun h1 h1' => ?_⟩
      · have hge : (f b).length ≤ 2 * (t' + 1) := by omega
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right hge]
        have hidx : 2 * (t' + 1) - (f b).length = 2 * t' := by omega
        have h0_bs : 2 * t' < (bs.flatMap f).length := by
          rw [flatMap_pair_length bs f hih_len]; omega
        simpa [hidx] using hsub.1 h0_bs h0'
      · have hge : (f b).length ≤ 2 * (t' + 1) + 1 := by omega
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right hge]
        have hidx : 2 * (t' + 1) + 1 - (f b).length = 2 * t' + 1 := by omega
        have h1_bs : 2 * t' + 1 < (bs.flatMap f).length := by
          rw [flatMap_pair_length bs f hih_len]; omega
        simpa [hidx] using hsub.2 h1_bs h1'

private theorem bank_length {n : Nat} (N : Network n) : (bank N).length = n + 2 * N.length := by
  unfold bank
  rw [List.length_append, List.length_map, List.length_finRange]
  congr 1
  rw [flatMap_pair_length]
  · simp
  · intro t _; simp [compOut]

private theorem bank_getElem_lt {n : Nat} (N : Network n) {w : Nat} (hw : w < n)
    (hwB : w < (bank N).length) :
    ((bank N)[w]'hwB) = fun x => x ⟨w, hw⟩ := by
  have h1 : w < ((List.finRange n).map (fun i : Fin n => fun x : Fin n → Bool => x i)).length := by
    rw [List.length_map, List.length_finRange]; exact hw
  unfold bank at hwB ⊢
  rw [List.getElem_append_left h1]
  simp

private theorem bank_getElem_even {n : Nat} (N : Network n) {t : Nat} (ht : t < N.length)
    (hwB : n + 2 * t < (bank N).length) :
    ((bank N)[n + 2 * t]'hwB) = fun x => run (N.take t) x (N[t]'ht).1 && run (N.take t) x (N[t]'ht).2 := by
  have h1 : ((List.finRange n).map (fun i : Fin n => fun x : Fin n → Bool => x i)).length ≤ n + 2 * t := by
    rw [List.length_map, List.length_finRange]; omega
  unfold bank at hwB ⊢
  rw [List.getElem_append_right h1]
  have hsub : n + 2 * t - ((List.finRange n).map (fun i : Fin n => fun x : Fin n → Bool => x i)).length = 2 * t := by
    rw [List.length_map, List.length_finRange]; omega
  have ht' : t < (List.finRange N.length).length := by rw [List.length_finRange]; exact ht
  have hf : ∀ b ∈ List.finRange N.length, (compOut N b.val N[b]).length = 2 := fun _ _ => rfl
  have hfm := (flatMap_pair_getElem (List.finRange N.length) (fun b => compOut N b.val N[b]) hf t ht').1
  have hl1 : 2 * t < ((List.finRange N.length).flatMap (fun b => compOut N b.val N[b])).length := by
    rw [flatMap_pair_length _ _ hf, List.length_finRange]; omega
  have hl2 : 0 < (compOut N ((List.finRange N.length)[t]'ht').val N[(List.finRange N.length)[t]'ht']).length := by
    simp [compOut]
  simpa [hsub, compOut] using hfm hl1 hl2

private theorem bank_getElem_odd {n : Nat} (N : Network n) {t : Nat} (ht : t < N.length)
    (hwB : n + 2 * t + 1 < (bank N).length) :
    ((bank N)[n + 2 * t + 1]'hwB) = fun x => run (N.take t) x (N[t]'ht).1 || run (N.take t) x (N[t]'ht).2 := by
  have h1 : ((List.finRange n).map (fun i : Fin n => fun x : Fin n → Bool => x i)).length ≤ n + 2 * t + 1 := by
    rw [List.length_map, List.length_finRange]; omega
  unfold bank at hwB ⊢
  rw [List.getElem_append_right h1]
  have hsub : n + 2 * t + 1 - ((List.finRange n).map (fun i : Fin n => fun x : Fin n → Bool => x i)).length = 2 * t + 1 := by
    rw [List.length_map, List.length_finRange]; omega
  have ht' : t < (List.finRange N.length).length := by rw [List.length_finRange]; exact ht
  have hf : ∀ b ∈ List.finRange N.length, (compOut N b.val N[b]).length = 2 := fun _ _ => rfl
  have hfm := (flatMap_pair_getElem (List.finRange N.length) (fun b => compOut N b.val N[b]) hf t ht').2
  have hl1 : 2 * t + 1 < ((List.finRange N.length).flatMap (fun b => compOut N b.val N[b])).length := by
    rw [flatMap_pair_length _ _ hf, List.length_finRange]; omega
  have hl2 : 1 < (compOut N ((List.finRange N.length)[t]'ht').val N[(List.finRange N.length)[t]'ht']).length := by
    simp [compOut]
  have hsub2 : n + 2 * t + 1 - n = 2 * t + 1 := by omega
  simp only [List.length_map, List.length_finRange, hsub2]
  simpa [compOut] using hfm hl1 hl2

private def dualIdx (n bn w : Nat) : Nat :=
  if w < n then n - 1 - w
  else if w < bn then (if (w - n) % 2 = 0 then w + 1 else w - 1)
  else w

private theorem dualIdx_lt {n bn m w : Nat} (hbn : n ≤ bn) (heven : (bn - n) % 2 = 0)
    (hw : w < bn + m) : dualIdx n bn w < bn + m := by
  unfold dualIdx
  by_cases h1 : w < n
  · simp [h1]; omega
  · by_cases h2 : w < bn
    · simp only [h1, h2, ↓reduceIte]
      split_ifs <;> omega
    · simp only [h1, h2, ↓reduceIte]
      exact hw

private def dualGate (n bn : Nat) (g : Gate) : Gate :=
  ⟨match g.op with | .and => .or | .or => .and | .not => .not,
   dualIdx n bn g.a, dualIdx n bn g.b⟩

private def dualGates {n : Nat} (N : Network n) (gates : List Gate) : List Gate :=
  gates.map (dualGate n (bank N).length)

private theorem dualGates_wf {n : Nat} (N : Network n) (gates : List Gate)
    (hwf : WellFormed (bank N) gates) : WellFormed (bank (dualNet N)) (dualGates N gates) := by
  intro g
  have hg : g.val < gates.length := by simpa [dualGates] using g.isLt
  have hlenB : (bank (dualNet N)).length = (bank N).length := by
    rw [bank_length, bank_length, dualNet_length]
  have hbn_eq : (bank N).length = n + 2 * N.length := bank_length N
  have hnB : n ≤ (bank N).length := by omega
  have hevenB : ((bank N).length - n) % 2 = 0 := by omega
  have ⟨ha, hb⟩ := hwf ⟨g.val, hg⟩
  have ha' : (gates[g.val]'hg).a < (bank N).length + g.val := ha
  have hb' : (gates[g.val]'hg).b < (bank N).length + g.val := hb
  have hga : ((dualGates N gates)[g]).a = dualIdx n (bank N).length (gates[g.val]'hg).a := by
    change ((dualGates N gates)[g.val]'g.isLt).a = _
    simp [dualGates, dualGate]
  have hgb : ((dualGates N gates)[g]).b = dualIdx n (bank N).length (gates[g.val]'hg).b := by
    change ((dualGates N gates)[g.val]'g.isLt).b = _
    simp [dualGates, dualGate]
  rw [hga, hgb, hlenB]
  exact ⟨dualIdx_lt hnB hevenB ha', dualIdx_lt hnB hevenB hb'⟩

private theorem dualGates_pos {n : Nat} (N : Network n) (gates : List Gate)
    (hpos : Positive gates) : Positive (dualGates N gates) := by
  intro g hg
  rw [dualGates, List.mem_map] at hg
  rcases hg with ⟨g0, hg0, rfl⟩
  have hn := hpos g0 hg0
  unfold dualGate
  cases hop : g0.op with
  | and => simp
  | or => simp
  | not => exact False.elim (hn hop)

private theorem evalWire_dual {n : Nat} (N : Network n) (gates : List Gate)
    (hwf : WellFormed (bank N) gates) (hpos : Positive gates) :
    ∀ w < (bank N).length + gates.length, ∀ x : Fin n → Bool,
      evalWire (bank (dualNet N)) (dualGates N gates) x (dualIdx n (bank N).length w) =
        !(evalWire (bank N) gates (negRev x) w) := by
  have hlenB : (bank (dualNet N)).length = (bank N).length := by
    rw [bank_length, bank_length, dualNet_length]
  have hwf_d := dualGates_wf N gates hwf
  have hpos_d := dualGates_pos N gates hpos
  intro w hw x
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hwn : w < n
    · have hdw : dualIdx n (bank N).length w = n - 1 - w := by simp [dualIdx, hwn]
      have hwb : w < (bank N).length := by rw [bank_length]; omega
      have hdwb : n - 1 - w < (bank (dualNet N)).length := by rw [hlenB, bank_length]; omega
      rw [hdw, evalWire_base _ _ x hdwb, evalWire_base _ _ (negRev x) hwb]
      rw [bank_getElem_lt (dualNet N) (by omega) hdwb, bank_getElem_lt N hwn hwb]
      simp [negRev, revFin]
    · by_cases hwb : w < (bank N).length
      · have hbn : (bank N).length = n + 2 * N.length := bank_length N
        let t := (w - n) / 2
        have ht : t < N.length := by omega
        have htd : t < (dualNet N).length := by rw [dualNet_length]; exact ht
        have hget : (dualNet N)[t]'htd = (revFin (N[t]'ht).2, revFin (N[t]'ht).1) := by
          simp [dualNet]
        by_cases heven : (w - n) % 2 = 0
        · have hw_eq : w = n + 2 * t := by omega
          have hdw : dualIdx n (bank N).length w = n + 2 * t + 1 := by
            simp only [dualIdx, hwn, hwb, heven, ↓reduceIte]
            omega
          have hdwb : n + 2 * t + 1 < (bank (dualNet N)).length := by rw [hlenB, hbn]; omega
          rw [hdw, evalWire_base _ _ x hdwb, evalWire_base _ _ (negRev x) hwb]
          rw [bank_getElem_odd (dualNet N) htd hdwb]
          have hbe : (bank N)[w]'hwb =
              fun y => run (N.take t) y (N[t]'ht).1 && run (N.take t) y (N[t]'ht).2 := by
            have hidx : (bank N)[w]'hwb = (bank N)[n + 2 * t]'(by rw [hbn]; omega) := by
              congr 1
            rw [hidx, bank_getElem_even N ht (by rw [hbn]; omega)]
          rw [hbe, hget]
          dsimp only
          rw [run_dualNet N t (Nat.le_of_lt ht) x (N[t]'ht).2,
              run_dualNet N t (Nat.le_of_lt ht) x (N[t]'ht).1]
          simp [Bool.not_and, Bool.or_comm]
        · have heven1 : (w - n) % 2 = 1 := by omega
          have hw_eq : w = n + 2 * t + 1 := by omega
          have hdw : dualIdx n (bank N).length w = n + 2 * t := by
            simp only [dualIdx, hwn, hwb, heven, ↓reduceIte]
            omega
          have hdwb : n + 2 * t < (bank (dualNet N)).length := by rw [hlenB, hbn]; omega
          rw [hdw, evalWire_base _ _ x hdwb, evalWire_base _ _ (negRev x) hwb]
          rw [bank_getElem_even (dualNet N) htd hdwb]
          have hbo : (bank N)[w]'hwb =
              fun y => run (N.take t) y (N[t]'ht).1 || run (N.take t) y (N[t]'ht).2 := by
            have hidx : (bank N)[w]'hwb = (bank N)[n + 2 * t + 1]'(by rw [hbn]; omega) := by
              congr 1
            rw [hidx, bank_getElem_odd N ht (by rw [hbn]; omega)]
          rw [hbo, hget]
          dsimp only
          rw [run_dualNet N t (Nat.le_of_lt ht) x (N[t]'ht).2,
              run_dualNet N t (Nat.le_of_lt ht) x (N[t]'ht).1]
          simp [Bool.not_or, Bool.and_comm]
      · obtain ⟨g, rfl⟩ : ∃ g, w = (bank N).length + g := ⟨w - (bank N).length, by omega⟩
        have hg : g < gates.length := by omega
        have hgd : g < (dualGates N gates).length := by simpa [dualGates] using hg
        have hdw : dualIdx n (bank N).length ((bank N).length + g) = (bank (dualNet N)).length + g := by
          have hnB : n ≤ (bank N).length := by rw [bank_length]; omega
          have hnw : ¬ (bank N).length + g < n := by omega
          have hnb : ¬ (bank N).length + g < (bank N).length := by omega
          simp only [dualIdx, hnw, hnb, ↓reduceIte, hlenB]
        have ⟨ha, hb⟩ := hwf ⟨g, hg⟩
        change (gates[g]'hg).a < (bank N).length + g at ha
        change (gates[g]'hg).b < (bank N).length + g at hb
        have iha := ih (gates[g]'hg).a ha (Nat.lt_trans ha hw)
        have ihb := ih (gates[g]'hg).b hb (Nat.lt_trans hb hw)
        have hnot := (evalWire_gate (bank N) gates hwf hpos (negRev x) hg).1
        have hand := (evalWire_gate (bank N) gates hwf hpos (negRev x) hg).2.1
        have hor := (evalWire_gate (bank N) gates hwf hpos (negRev x) hg).2.2
        have hand_d := (evalWire_gate (bank (dualNet N)) (dualGates N gates) hwf_d hpos_d x hgd).2.1
        have hor_d := (evalWire_gate (bank (dualNet N)) (dualGates N gates) hwf_d hpos_d x hgd).2.2
        have hga_d : ((dualGates N gates)[g]'hgd).a = dualIdx n (bank N).length (gates[g]'hg).a := by
          simp [dualGates, dualGate]
        have hgb_d : ((dualGates N gates)[g]'hgd).b = dualIdx n (bank N).length (gates[g]'hg).b := by
          simp [dualGates, dualGate]
        rw [hdw]
        cases hop : (gates[g]'hg).op with
        | and =>
          have hop_d : ((dualGates N gates)[g]'hgd).op = Op.or := by
            simp [dualGates, dualGate, hop]
          rw [hor_d hop_d, hand hop, hga_d, hgb_d, iha, ihb, Bool.not_and]
        | or =>
          have hop_d : ((dualGates N gates)[g]'hgd).op = Op.and := by
            simp [dualGates, dualGate, hop]
          rw [hand_d hop_d, hor hop, hga_d, hgb_d, iha, ihb, Bool.not_or]
        | not => exact False.elim (hnot hop)

private theorem not_del_negRev {n : Nat} (i : Fin n) {k : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (x : Fin n → Bool) :
    (!del i k (negRev x)) = del (revFin i) (n - k) x := by
  unfold del negRev
  rw [countP_finRange_eq, countP_finRange_eq]
  let Ff : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => (decide (j ≠ i) && !(x (revFin j))) = true)
  let Ft : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => (decide (j ≠ revFin i) && x j) = true)
  have hsum : Ff.card + Ft.card = n - 1 := by
    have hmap : Ff.map ⟨revFin, revFin_inj⟩ =
        (Finset.univ.erase (revFin i)).filter (fun j : Fin n => x j = false) := by
      ext j
      simp only [Ff, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Function.Embedding.coeFn_mk,
        Finset.mem_erase]
      constructor
      · rintro ⟨a, ⟨ha, hxa⟩, rfl⟩
        exact ⟨⟨fun e => ha (revFin_inj e), trivial⟩, hxa⟩
      · rintro ⟨⟨hj, _⟩, hxj⟩
        refine ⟨revFin j, ⟨fun e => hj (by rw [← revFin_revFin j, e]), ?_⟩, revFin_revFin j⟩
        rwa [revFin_revFin]
    have hFt_eq : Ft = (Finset.univ.erase (revFin i)).filter (fun j : Fin n => x j = true) := by
      ext j
      simp only [Ft, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq, Finset.mem_erase]
      tauto
    have hcFf : Ff.card = ((Finset.univ.erase (revFin i)).filter (fun j : Fin n => x j = false)).card := by
      rw [← hmap, Finset.card_map]
    rw [hcFf, hFt_eq]
    have hpart : (Finset.univ.erase (revFin i)).filter (fun j : Fin n => x j = false) ∪
        (Finset.univ.erase (revFin i)).filter (fun j : Fin n => x j = true) =
        Finset.univ.erase (revFin i) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hj
        cases hxj : x j <;> simp [hj, hxj]
    have hdisj : Disjoint ((Finset.univ.erase (revFin i)).filter (fun j : Fin n => x j = false))
        ((Finset.univ.erase (revFin i)).filter (fun j : Fin n => x j = true)) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      rw [Finset.mem_filter] at h1 h2
      rw [h1.2] at h2
      cases h2.2
    rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
  cases hL : decide (k ≤ Ff.card) <;> cases hR : decide (n - k ≤ Ft.card)
  · rw [decide_eq_false_iff_not] at hL hR; omega
  · rfl
  · rfl
  · rw [decide_eq_true_eq] at hL hR; omega

open Classical in
private theorem orGates_dualGates_card {n : Nat} (N : Network n) (gates : List Gate) :
    (orGates (dualGates N gates)).card = (andGates gates).card := by
  refine Finset.card_bij (fun g _ => ⟨g.val, by simpa [dualGates] using g.isLt⟩) ?_ ?_ ?_
  · intro g hg
    unfold orGates at hg
    rw [Finset.mem_filter] at hg
    have hg0 : g.val < gates.length := by simpa [dualGates] using g.isLt
    have hmem : ((dualGates N gates)[g.val]'g.isLt).op = Op.or := hg.2
    simp only [dualGates, List.getElem_map, dualGate] at hmem
    unfold andGates
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    cases hop : (gates[g.val]'hg0).op with
    | and => rfl
    | or => rw [hop] at hmem; cases hmem
    | not => rw [hop] at hmem; cases hmem
  · intro g1 _ g2 _ heq
    exact Fin.ext (Fin.mk.inj heq)
  · intro g hg
    unfold andGates at hg
    rw [Finset.mem_filter] at hg
    have hgop : (gates[g.val]'g.isLt).op = Op.and := hg.2
    have hg_d : g.val < (dualGates N gates).length := by simp [dualGates]
    refine ⟨⟨g.val, hg_d⟩, ?_, Fin.ext rfl⟩
    unfold orGates
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change ((dualGates N gates)[g.val]'hg_d).op = Op.or
    simp [dualGates, dualGate, hgop]

open Classical in
private theorem orGates_add_andGates_le {gates : List Gate} :
    (orGates gates).card + (andGates gates).card ≤ gates.length := by
  have hdisj : Disjoint (orGates gates) (andGates gates) := by
    rw [Finset.disjoint_left]
    intro g h1 h2
    unfold orGates at h1
    unfold andGates at h2
    rw [Finset.mem_filter] at h1 h2
    rw [h1.2] at h2
    cases h2.2
  have hsub : orGates gates ∪ andGates gates ⊆ Finset.univ := Finset.subset_univ _
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hc
  exact hc

open Classical in
private theorem main_bound :
    ∀ n : Nat, 2 ≤ n → ∀ N : Network n, Sorts N →
      ∃ i : Fin n, ∀ gates : List Gate,
        WellFormed (bank N) gates →
        Positive gates →
        ComputesAll (bank N) gates ((List.range (n - 1)).map (fun t => del i (t + 1))) →
        (8 / 3 : ℚ) * (((n - 1 : Nat) : ℚ) - ((List.range (n - 1)).map (fun s => (1 : ℚ) / ((s + 1 : Nat) : ℚ))).sum)
          ≤ (gates.length : ℚ) := by
  intro n hn N hS
  have hSd : Sorts (dualNet N) := sorts_dualNet hS
  let phiTotal : Fin n → ℚ := fun i => phiOR N hS hn i + phiOR (dualNet N) hSd hn (revFin i)
  let H : ℚ := ((List.range (n - 1)).map (fun s => (1 : ℚ) / ((s + 1 : Nat) : ℚ))).sum
  let target : ℚ := (8 / 3 : ℚ) * (((n - 1 : Nat) : ℚ) - H)
  have hsum1 := sum_phiOR_ge N hS hn
  have hsum2 := sum_phiOR_ge (dualNet N) hSd hn
  have hsum2_bij : (Finset.univ : Finset (Fin n)).sum (fun i => phiOR (dualNet N) hSd hn (revFin i)) =
      (Finset.univ : Finset (Fin n)).sum (phiOR (dualNet N) hSd hn) := by
    refine Finset.sum_bij (fun i _ => revFin i) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => revFin_inj h) (fun j _ => ⟨revFin j, Finset.mem_univ _, revFin_revFin j⟩)
      (fun _ _ => rfl)
  have hsum_tot : (n : ℚ) * target ≤ (Finset.univ : Finset (Fin n)).sum phiTotal := by
    have htot_eq : (Finset.univ : Finset (Fin n)).sum phiTotal =
        (Finset.univ : Finset (Fin n)).sum (phiOR N hS hn) +
          (Finset.univ : Finset (Fin n)).sum (fun i => phiOR (dualNet N) hSd hn (revFin i)) := by
      simp only [phiTotal, Finset.sum_add_distrib]
    rw [htot_eq, hsum2_bij]
    dsimp only [target, H]
    linarith
  have hex : ∃ i : Fin n, target ≤ phiTotal i := by
    by_contra hnone
    have hlt : ∀ i ∈ (Finset.univ : Finset (Fin n)), phiTotal i < target := by
      intro i _; by_contra h; exact hnone ⟨i, le_of_not_gt h⟩
    have hlt_sum : (Finset.univ : Finset (Fin n)).sum phiTotal < (Finset.univ : Finset (Fin n)).sum (fun _ => target) := by
      apply Finset.sum_lt_sum (fun i hi => le_of_lt (hlt i hi))
      exact ⟨⟨0, by omega⟩, Finset.mem_univ _, hlt _ (Finset.mem_univ _)⟩
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hlt_sum
    linarith
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, fun gates hwf hpos hcomp => ?_⟩
  have hOR := phiOR_le_orGates N hS hn i gates hwf hpos hcomp
  have hcomp_d : ComputesAll (bank (dualNet N)) (dualGates N gates)
      ((List.range (n - 1)).map (fun t => del (revFin i) (t + 1))) := by
    intro f hf
    rw [List.mem_map] at hf
    rcases hf with ⟨t, ht, rfl⟩
    have htr : t < n - 1 := List.mem_range.mp ht
    let k := n - 1 - t
    have hk_range : n - 2 - t ∈ List.range (n - 1) := List.mem_range.mpr (by omega)
    have hfk : del i k ∈ (List.range (n - 1)).map (fun s => del i (s + 1)) := by
      rw [List.mem_map]
      exact ⟨n - 2 - t, hk_range, by congr 1; omega⟩
    obtain ⟨w, hwb, hwe⟩ := hcomp (del i k) hfk
    have hlenB : (bank (dualNet N)).length = (bank N).length := by
      rw [bank_length, bank_length, dualNet_length]
    have hbn_eq : (bank N).length = n + 2 * N.length := bank_length N
    have hnB : n ≤ (bank N).length := by omega
    have hevenB : ((bank N).length - n) % 2 = 0 := by omega
    refine ⟨dualIdx n (bank N).length w, ?_, ?_⟩
    · rw [hlenB]; simp only [dualGates, List.length_map]; exact dualIdx_lt hnB hevenB hwb
    · intro x
      rw [evalWire_dual N gates hwf hpos w hwb x, hwe (negRev x)]
      have hnk : n - k = t + 1 := by omega
      have hdel := not_del_negRev i (by omega : 1 ≤ k) (by omega : k ≤ n - 1) x
      rw [hnk] at hdel
      exact hdel
  have hAND0 := phiOR_le_orGates (dualNet N) hSd hn (revFin i) (dualGates N gates)
    (dualGates_wf N gates hwf) (dualGates_pos N gates hpos) hcomp_d
  have hAND : phiOR (dualNet N) hSd hn (revFin i) ≤ ((andGates gates).card : ℚ) := by
    rwa [orGates_dualGates_card] at hAND0
  have hlen : ((orGates gates).card : ℚ) + ((andGates gates).card : ℚ) ≤ (gates.length : ℚ) := by
    exact_mod_cast orGates_add_andGates_le (gates := gates)
  change target ≤ phiTotal i at hi
  dsimp only [phiTotal, target, H] at hi
  linarith

end PEqualNP.Outside.L_meta_95798

theorem PEqualNP.Outside.L_meta_95798 :
  ∀ n : Nat, 2 ≤ n → ∀ N : PEqualNP.ComparatorBank.Network n, PEqualNP.ComparatorBank.Sorts N →
    ∃ i : Fin n, ∀ gates : List PEqualNP.ComparatorBank.Gate,
      PEqualNP.ComparatorBank.WellFormed (PEqualNP.ComparatorBank.bank N) gates →
      PEqualNP.ComparatorBank.Positive gates →
      PEqualNP.ComparatorBank.ComputesAll (PEqualNP.ComparatorBank.bank N) gates ((List.range (n - 1)).map (fun t => PEqualNP.ComparatorBank.del i (t + 1))) →
      (8 / 3 : ℚ) * (((n - 1 : Nat) : ℚ) - ((List.range (n - 1)).map (fun s => (1 : ℚ) / ((s + 1 : Nat) : ℚ))).sum)
        ≤ (gates.length : ℚ) :=
  PEqualNP.Outside.L_meta_95798.main_bound
