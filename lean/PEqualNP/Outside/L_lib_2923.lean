import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2923_aux

def mj {α : Type} [DecidableEq α] (a b c : α) : α := if a = b then a else c

theorem mj_comm {α : Type} [DecidableEq α] (a b c : α) : mj a b c = mj b a c := by
  unfold mj
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem mj_self {α : Type} [DecidableEq α] (a c : α) : mj a a c = a := by
  unfold mj; simp

theorem two : ∀ (D : Finset (Fin 3)) (a1 a2 a3 : Fin 3), D.card ≤ 2 → a1 ∈ D → a2 ∈ D →
    a3 ∈ D → a1 ≠ a2 → a3 = a1 ∨ a3 = a2 := by decide

theorem rel_mj {D1 D2 : Finset (Fin 3)} (h1 : D1.card ≤ 2) (h2 : D2.card ≤ 2)
    (R : Fin 3 → Fin 3 → Prop) {a1 a2 a3 b1 b2 b3 : Fin 3} (ha1 : a1 ∈ D1) (ha2 : a2 ∈ D1)
    (ha3 : a3 ∈ D1) (hb1 : b1 ∈ D2) (hb2 : b2 ∈ D2) (hb3 : b3 ∈ D2) (r1 : R a1 b1)
    (r2 : R a2 b2) (r3 : R a3 b3) : R (mj a1 a2 a3) (mj b1 b2 b3) := by
  unfold mj
  by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2
  · rw [if_pos ha, if_pos hb]; exact r1
  · rw [if_pos ha, if_neg hb]
    rcases two D2 b1 b2 b3 h2 hb1 hb2 hb3 hb with h | h
    · rw [h]; exact r1
    · rw [h, ha]; exact r2
  · rw [if_neg ha, if_pos hb]
    rcases two D1 a1 a2 a3 h1 ha1 ha2 ha3 ha with h | h
    · rw [h]; exact r1
    · rw [h, hb]; exact r2
  · rw [if_neg ha, if_neg hb]; exact r3

theorem mj_mem {D : Finset (Fin 3)} {a b c : Fin 3} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) :
    mj a b c ∈ D := by
  unfold mj; split_ifs <;> assumption

theorem enc_mj (p q r : Bool) : mj (if p then (1 : Fin 3) else 0) (if q then 1 else 0)
    (if r then 1 else 0) = if mj p q r then 1 else 0 := by
  cases p <;> cases q <;> cases r <;> decide

theorem adj_of : ∀ p q : Fin 3, ((q.val : ℤ) - p.val).natAbs ≤ 1 → q ≠ p →
    (p.val + 1 = q.val ∨ q.val + 1 = p.val) := by decide

theorem three0 : ∀ p1 p2 p3 q1 q2 q3 : Fin 3, (p1 = p2 ∨ p3 = p1 ∨ p3 = p2) →
    (q1 = q2 ∨ q3 = q1 ∨ q3 = q2) → (p1.val + 1 = q1.val ∨ q1.val + 1 = p1.val) →
    (p2.val + 1 = q2.val ∨ q2.val + 1 = p2.val) → (p3.val + 1 = q3.val ∨ q3.val + 1 = p3.val) →
    (p1 = p2 ∧ q1 = q2) ∨ (p1 = p3 ∧ q1 = q3) ∨ (p2 = p3 ∧ q2 = q3) := by decide

theorem bool3 : ∀ p q r s : Bool, p = r → p ≠ q → r ≠ s → q = s := by decide

def Ok {n : ℕ} {V J E : Type} (levels : V → Finset (Fin 3)) (emb : Fin n → V)
    (enc : Bool → Fin 3) (u v : J → V)
    (base : J → Finset ℤ) (tag : J → Option E) (A : Finset E) (x : Fin n → Bool)
    (h : V → Fin 3) : Prop :=
  (∀ j, h j ∈ levels j) ∧ (∀ i, h (emb i) = enc (x i)) ∧
    ∀ j, ((h (v j)).val : ℤ) - (h (u j)).val ∈ base j ∨
      (h (v j) = h (u j) ∧ ∃ e, tag j = some e ∧ e ∉ A)

section P1

variable {n : ℕ} {V J E : Type} {levels : V → Finset (Fin 3)} {emb : Fin n → V} {enc : Bool → Fin 3} {u v : J → V}
  {base : J → Finset ℤ} {tag : J → Option E}

theorem ok_maj (hlev : ∀ j, (levels j).card ≤ 2)
    (henc : ∀ p q r, mj (enc p) (enc q) (enc r) = enc (mj p q r)) {x1 x2 x3 : Fin n → Bool} {h1 h2 h3 : V → Fin 3}
    (o1 : Ok levels emb enc u v base tag ∅ x1 h1) (o2 : Ok levels emb enc u v base tag ∅ x2 h2)
    (o3 : Ok levels emb enc u v base tag ∅ x3 h3) :
    Ok levels emb enc u v base tag ∅ (fun i => mj (x1 i) (x2 i) (x3 i))
      (fun w => mj (h1 w) (h2 w) (h3 w)) := by
  refine ⟨fun j => mj_mem (o1.1 j) (o2.1 j) (o3.1 j), fun i => ?_, fun j => ?_⟩
  · show mj (h1 (emb i)) (h2 (emb i)) (h3 (emb i)) = _
    rw [o1.2.1 i, o2.2.1 i, o3.2.1 i]; exact henc _ _ _
  · exact rel_mj (hlev (u j)) (hlev (v j))
      (fun a b => ((b.val : ℤ) - a.val ∈ base j ∨ (b = a ∧ ∃ e, tag j = some e ∧ e ∉ (∅ : Finset E))))
      (o1.1 _) (o2.1 _) (o3.1 _) (o1.1 _) (o2.1 _) (o3.1 _) (o1.2.2 j) (o2.2.2 j) (o3.2.2 j)

theorem ok_sub {A : Finset E} {x : Fin n → Bool} {h : V → Fin 3}
    (o : Ok levels emb enc u v base tag A x h) : Ok levels emb enc u v base tag ∅ x h := by
  refine ⟨o.1, o.2.1, fun j => ?_⟩
  rcases o.2.2 j with hb | ⟨heq, e, he, -⟩
  · exact Or.inl hb
  · exact Or.inr ⟨heq, e, he, Finset.notMem_empty e⟩

theorem ok_iff {G : Finset E} (htag : ∀ j e, tag j = some e → e ∈ G ∧ ∀ d, d ∈ base j ↔ d.natAbs = 1)
    {A : Finset E} {x : Fin n → Bool} {h : V → Fin 3}
    (o : Ok levels emb enc u v base tag ∅ x h) :
    (Ok levels emb enc u v base tag A x h ↔ ∀ e ∈ A, ∀ j, tag j = some e → h (v j) ≠ h (u j)) := by
  constructor
  · intro oA e he j hj heq
    rcases oA.2.2 j with hb | ⟨_, e', he', hn⟩
    · have := ((htag j e hj).2 _).1 hb
      rw [heq] at this; simp at this
    · obtain rfl : e = e' := Option.some.inj (hj.symm.trans he')
      exact hn he
  · intro hc
    refine ⟨o.1, o.2.1, fun j => ?_⟩
    rcases o.2.2 j with hb | ⟨heq, e, he, -⟩
    · exact Or.inl hb
    · exact Or.inr ⟨heq, e, he, fun hA => hc e hA j he heq⟩

end P1

theorem count_aux {n : ℕ} {E : Type} (A : Finset E) (a hd : E → Fin n) (fx : E → Prop)
    (Q : (Fin n → Bool) → Prop) [DecidablePred Q]
    (hQ : ∀ x, Q x → ∀ e ∈ A, (fx e → x (hd e) = false) ∧
      (¬ fx e → a e < hd e ∧ x (a e) ≠ x (hd e))) :
    (Finset.univ.filter Q).card ≤ 2 ^ (n - (A.image hd).card) := by
  classical
  have hcard : ((Finset.univ \ A.image hd).powerset).card = 2 ^ (n - (A.image hd).card) := by
    rw [Finset.card_powerset, Finset.card_univ_diff, Fintype.card_fin]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn
    (fun x => (Finset.univ \ A.image hd).filter (fun i => x i = true)) ?_ ?_
  · intro x _
    simp only [Finset.mem_coe, Finset.mem_powerset]
    exact Finset.filter_subset _ _
  · intro x hx x' hx' hxx
    have hQx : Q x := (Finset.mem_filter.1 hx).2
    have hQx' : Q x' := (Finset.mem_filter.1 hx').2
    have off : ∀ i, i ∉ A.image hd → x i = x' i := by
      intro i hi
      have := congrArg (fun s => i ∈ s) hxx
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, hi,
        not_false_eq_true] at this
      cases h1 : x i <;> cases h2 : x' i <;> simp_all
    have main : ∀ k, ∀ i : Fin n, i.val = k → x i = x' i := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro i hik
        by_cases hi : i ∈ A.image hd
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hi
          obtain ⟨c1, c2⟩ := hQ x hQx e he
          obtain ⟨d1, d2⟩ := hQ x' hQx' e he
          by_cases hf : fx e
          · rw [c1 hf, d1 hf]
          · obtain ⟨hlt, hne⟩ := c2 hf
            obtain ⟨-, hne'⟩ := d2 hf
            have := ih (a e).val (by rw [← hik]; exact hlt) (a e) rfl
            exact bool3 _ _ _ _ this hne hne'
        · exact off i hi
    funext i
    exact main i.val i rfl

open Classical in
theorem part1 {n : ℕ} {V J E : Type} [Fintype V] [DecidableEq V] [Fintype J]
    (a b : E → Fin n) (G : Finset E) (levels : V → Finset (Fin 3)) (emb : Fin n → V)
    (enc : Bool → Fin 3) (henc : ∀ p q r, mj (enc p) (enc q) (enc r) = enc (mj p q r))
    (u v : J → V) (base : J → Finset ℤ) (tag : J → Option E)
    (hab : ∀ e, a e < b e)
    (hlev : ∀ j, (levels j).card ≤ 2) (hbase : ∀ j d, d ∈ base j → d.natAbs ≤ 1)
    (htag : ∀ j e, tag j = some e → e ∈ G ∧ ∀ d, d ∈ base j ↔ d.natAbs = 1)
    (N : Finset E → (Fin n → Bool) → ℕ)
    (hN : ∀ A, A ⊆ G → ∀ x, N A x =
      (Finset.univ.filter (fun h => Ok levels emb enc u v base tag A x h)).card)
    (hpos : ∀ A, A ⊆ G → ∀ x, (0 < N A x ↔ ∀ e ∈ A, x (a e) = false ∨ x (b e) = false)) :
    ∃ head : E → Fin n, (∀ e ∈ G, head e = a e ∨ head e = b e) ∧
      ∀ A, A ⊆ G → (Finset.univ.filter (fun x => N A x = N ∅ x)).card ≤
        2 ^ (n - (A.image head).card) := by
  have key : ∀ A, A ⊆ G → ∀ x, (N A x = N ∅ x ↔ ∀ h, Ok levels emb enc u v base tag ∅ x h →
      Ok levels emb enc u v base tag A x h) := by
    intro A hA x
    rw [hN A hA x, hN ∅ (Finset.empty_subset _) x]
    have hs : Finset.univ.filter (fun h => Ok levels emb enc u v base tag A x h) ⊆
        Finset.univ.filter (fun h => Ok levels emb enc u v base tag ∅ x h) := by
      intro h hh
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ok_sub (Finset.mem_filter.1 hh).2⟩
    constructor
    · intro hc h ho
      have he := Finset.eq_of_subset_of_card_le hs (le_of_eq hc.symm)
      have hm : h ∈ Finset.univ.filter (fun h => Ok levels emb enc u v base tag ∅ x h) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ho⟩
      rw [← he] at hm
      exact (Finset.mem_filter.1 hm).2
    · intro hall
      congr 1
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ok_sub, hall h⟩
  have hnon : ∀ x, ∃ h, Ok levels emb enc u v base tag ∅ x h := by
    intro x
    have := (hpos ∅ (Finset.empty_subset _) x).2 (by simp)
    rw [hN ∅ (Finset.empty_subset _) x] at this
    obtain ⟨h, hh⟩ := Finset.card_pos.1 this
    exact ⟨h, (Finset.mem_filter.1 hh).2⟩
  have hand : ∀ e ∈ G, ∀ x, x (a e) = true → x (b e) = true → ∀ h,
      Ok levels emb enc u v base tag ∅ x h → ∃ j, tag j = some e ∧ h (v j) = h (u j) := by
    intro e he x ha hb h ho
    by_contra hc
    push_neg at hc
    have hok : Ok levels emb enc u v base tag {e} x h := (ok_iff htag ho).2 (by
      intro e' he' j hj
      rw [Finset.mem_singleton] at he'
      subst he'
      exact hc j hj)
    have hG : ({e} : Finset E) ⊆ G := by simpa using he
    have h0 : ¬ 0 < N {e} x := by
      rw [hpos {e} hG x]; simp [ha, hb]
    rw [hN {e} hG x] at h0
    exact h0 (Finset.card_pos.2 ⟨h, Finset.mem_filter.2 ⟨Finset.mem_univ _, hok⟩⟩)
  obtain ⟨good, hgood⟩ : ∃ good : E → (Fin n → Bool) → Prop, ∀ e x, good e x ↔
      ∀ h, Ok levels emb enc u v base tag ∅ x h → ∀ j, tag j = some e → h (v j) ≠ h (u j) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hnand : ∀ e ∈ G, ∀ x, good e x → x (a e) = true → x (b e) = false := by
    intro e he x hg ha
    rcases Bool.eq_false_or_eq_true (x (b e)) with hb | hb
    · obtain ⟨h, ho⟩ := hnon x
      obtain ⟨j, hj, heq⟩ := hand e he x ha hb h ho
      exact absurd heq ((hgood e x).1 hg h ho j hj)
    · exact hb
  have hnand' : ∀ e ∈ G, ∀ x, good e x → x (b e) = true → x (a e) = false := by
    intro e he x hg hb
    rcases Bool.eq_false_or_eq_true (x (a e)) with ha | ha
    · have := hnand e he x hg ha
      rw [hb] at this; exact absurd this (by decide)
    · exact ha
  have hstrict : ∀ e x, good e x → ∀ h, Ok levels emb enc u v base tag ∅ x h → ∀ j,
      tag j = some e → ((h (u j)).val + 1 = (h (v j)).val ∨ (h (v j)).val + 1 = (h (u j)).val) := by
    intro e x hg h ho j hj
    have hne := (hgood e x).1 hg h ho j hj
    rcases ho.2.2 j with hb | ⟨heq, _⟩
    · exact adj_of _ _ (hbase j _ hb) hne
    · exact absurd heq hne
  have tri : ∀ e ∈ G, (∀ x, good e x → x (a e) = false) ∨ (∀ x, good e x → x (b e) = false) ∨
      (∀ x, good e x → x (a e) ≠ x (b e)) := by
    intro e he
    by_contra hc
    push_neg at hc
    obtain ⟨⟨y, hy, hya⟩, ⟨z, hz, hzb⟩, ⟨w, hw, hwab⟩⟩ := hc
    have hya' : y (a e) = true := by simpa using hya
    have hzb' : z (b e) = true := by simpa using hzb
    have hyb := hnand e he y hy hya'
    have hza := hnand' e he z hz hzb'
    have hwa : w (a e) = false := by
      rcases Bool.eq_false_or_eq_true (w (a e)) with h | h
      · have := hnand e he w hw h; rw [← hwab, h] at this; exact absurd this (by decide)
      · exact h
    have hwb : w (b e) = false := by rw [← hwab]; exact hwa
    have hne : a e ≠ b e := ne_of_lt (hab e)
    obtain ⟨X, hX⟩ : ∃ X : Fin n → Bool, ∀ i, X i =
        if i = a e ∨ i = b e then true else (if w i = y i then z i else y i) := ⟨_, fun _ => rfl⟩
    obtain ⟨H, oH⟩ := hnon X
    obtain ⟨hy0, oy⟩ := hnon y
    obtain ⟨hz0, oz⟩ := hnon z
    obtain ⟨hw0, ow⟩ := hnon w
    have oK := ok_maj hlev henc oy oz oH
    have oM := ok_maj hlev henc ow oy oH
    have oN := ok_maj hlev henc ow oz oH
    have eM : (fun i => mj (w i) (y i) (X i)) = y := by
      funext i
      rcases Classical.em (i = a e) with rfl | h1
      · simp [mj, hX, hwa, hya']
      rcases Classical.em (i = b e) with rfl | h2
      · simp [mj, hX, hwb, hyb]
      · rw [hX i, if_neg (by tauto)]
        unfold mj
        cases w i <;> cases y i <;> cases z i <;> simp
    have eN : (fun i => mj (w i) (z i) (X i)) = z := by
      funext i
      rcases Classical.em (i = a e) with rfl | h1
      · simp [mj, hX, hwa, hza]
      rcases Classical.em (i = b e) with rfl | h2
      · simp [mj, hX, hwb, hzb', hne.symm]
      · rw [hX i, if_neg (by tauto)]
        unfold mj
        cases w i <;> cases y i <;> cases z i <;> simp
    have k1 : mj (y (a e)) (z (a e)) (X (a e)) = true := by simp [mj, hX, hya', hza]
    have k2 : mj (y (b e)) (z (b e)) (X (b e)) = true := by simp [mj, hX, hyb, hzb']
    obtain ⟨j, hj, heq⟩ := hand e he (fun i => mj (y i) (z i) (X i)) k1 k2 _ oK
    rw [eM] at oM
    rw [eN] at oN
    have sM := (hgood e y).1 hy _ oM j hj
    have sN := (hgood e z).1 hz _ oN j hj
    have nY := (hgood e y).1 hy hy0 oy j hj
    have aY := hstrict e y hy hy0 oy j hj
    have aZ := hstrict e z hz hz0 oz j hj
    have aW := hstrict e w hw hw0 ow j hj
    have pP : hw0 (u j) = hy0 (u j) ∨ hz0 (u j) = hw0 (u j) ∨ hz0 (u j) = hy0 (u j) := by
      by_cases h : hw0 (u j) = hy0 (u j)
      · exact Or.inl h
      · exact Or.inr (two _ _ _ _ (hlev (u j)) (ow.1 _) (oy.1 _) (oz.1 _) h)
    have qP : hw0 (v j) = hy0 (v j) ∨ hz0 (v j) = hw0 (v j) ∨ hz0 (v j) = hy0 (v j) := by
      by_cases h : hw0 (v j) = hy0 (v j)
      · exact Or.inl h
      · exact Or.inr (two _ _ _ _ (hlev (v j)) (ow.1 _) (oy.1 _) (oz.1 _) h)
    rcases three0 _ _ _ _ _ _ pP qP aW aY aZ with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · apply sN
      show mj (hw0 (v j)) (hz0 (v j)) (H (v j)) = mj (hw0 (u j)) (hz0 (u j)) (H (u j))
      rw [e1, e2]; exact heq
    · apply sM
      show mj (hw0 (v j)) (hy0 (v j)) (H (v j)) = mj (hw0 (u j)) (hy0 (u j)) (H (u j))
      rw [e1, e2, mj_comm (hz0 (v j)), mj_comm (hz0 (u j))]; exact heq
    · apply nY
      have heq' : mj (hy0 (v j)) (hz0 (v j)) (H (v j)) = mj (hy0 (u j)) (hz0 (u j)) (H (u j)) :=
        heq
      rw [← e1, ← e2, mj_self, mj_self] at heq'
      exact heq'
  refine ⟨fun e => if (∀ x, good e x → x (a e) = false) then a e else b e, ?_, ?_⟩
  · intro e _
    by_cases h : ∀ x, good e x → x (a e) = false
    · left; simp only [if_pos h]
    · right; simp only [if_neg h]
  · intro A hA
    apply count_aux A a _ (fun e => (∀ x, good e x → x (a e) = false) ∨
      (∀ x, good e x → x (b e) = false))
    intro x hx e heA
    have hg : good e x := by
      rw [hgood]
      intro h ho
      exact (ok_iff htag ho).1 ((key A hA x).1 hx h ho) e heA
    have heG := hA heA
    constructor
    · intro hf
      by_cases h1 : ∀ x, good e x → x (a e) = false
      · simp only [if_pos h1]; exact h1 x hg
      · simp only [if_neg h1]
        rcases hf with h | h
        · exact absurd h h1
        · exact h x hg
    · intro hf
      have h1 : ¬ ∀ x, good e x → x (a e) = false := fun h => hf (Or.inl h)
      have h2 : ¬ ∀ x, good e x → x (b e) = false := fun h => hf (Or.inr h)
      simp only [if_neg h1]
      rcases tri e heG with h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact ⟨hab e, h x hg⟩

def idl (K : ℕ) (ord : List (Fin K × Fin K)) (w : Fin K → Fin 3) : Prop :=
  (∀ k, (w k).val ≤ 1) ∧ ∀ e ∈ ord, ((w e.2).val : ℤ) - (w e.1).val ∈ ({0, -1} : Finset ℤ)

instance idlDec (K : ℕ) (ord : List (Fin K × Fin K)) : DecidablePred (idl K ord) :=
  fun w => by unfold idl; infer_instance

def lift {K : ℕ} (e : Fin K × Fin K) : Fin (K+1) × Fin (K+1) := (e.1.castSucc, e.2.castSucc)

theorem card_two : Fintype.card {x : Fin 3 // x.val ≤ 1} = 2 := by decide

theorem iso_card (K : ℕ) (ord : List (Fin K × Fin K)) :
    Fintype.card {w : Fin (K+1) → Fin 3 // idl (K+1) (ord.map lift) w} =
      Fintype.card {w : Fin K → Fin 3 // idl K ord w} * 2 := by
  rw [← card_two, ← Fintype.card_prod]
  refine Fintype.card_congr
    { toFun := fun w => (⟨Fin.init w.1, fun k => w.2.1 _, fun e he => by
          have := w.2.2 (lift e) (List.mem_map_of_mem he)
          simpa [lift, Fin.init] using this⟩, ⟨w.1 (Fin.last K), w.2.1 _⟩)
      invFun := fun p => ⟨Fin.snoc p.1.1 p.2.1, fun k => by
          refine Fin.lastCases ?_ (fun j => ?_) k
          · simpa using p.2.2
          · simpa using p.1.2.1 j, fun e he => by
          obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
          simpa [lift] using p.1.2.2 e0 he0⟩
      left_inv := fun w => by
        apply Subtype.ext
        simp
      right_inv := fun p => by
        ext <;> simp }

def topEdges (K : ℕ) : List (Fin (K+1) × Fin (K+1)) :=
  (List.finRange K).map (fun k => (k.castSucc, Fin.last K))

theorem top_card (K : ℕ) (ord : List (Fin K × Fin K)) :
    Fintype.card {w : Fin (K+1) → Fin 3 // idl (K+1) (ord.map lift ++ topEdges K) w} =
      Fintype.card {w : Fin K → Fin 3 // idl K ord w} + 1 := by
  rw [← Fintype.card_option]
  have hone : ∀ w : Fin (K+1) → Fin 3, idl (K+1) (ord.map lift ++ topEdges K) w →
      w (Fin.last K) = 1 → ∀ k, w k = 1 := by
    intro w hw hl k
    refine Fin.lastCases hl (fun j => ?_) k
    have h1 := hw.2 (j.castSucc, Fin.last K) (List.mem_append_right _
      (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩))
    have h2 := hw.1 j.castSucc
    simp only [hl, Finset.mem_insert, Finset.mem_singleton] at h1
    apply Fin.ext
    simp only [Fin.val_one] at h1 ⊢
    omega
  refine Fintype.card_congr
    { toFun := fun w => if h : w.1 (Fin.last K) = 1 then none else
          some ⟨Fin.init w.1, fun k => w.2.1 _, fun e he => by
            have := w.2.2 (lift e) (List.mem_append_left _ (List.mem_map_of_mem he))
            simpa [lift, Fin.init] using this⟩
      invFun := fun o => match o with
        | none => ⟨fun _ => 1, fun _ => by simp, fun e _ => by simp⟩
        | some w => ⟨Fin.snoc w.1 0, fun k => by
            refine Fin.lastCases ?_ (fun j => ?_) k
            · simp
            · simpa using w.2.1 j, fun e he => by
            rcases List.mem_append.1 he with he | he
            · obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
              simpa [lift] using w.2.2 e0 he0
            · obtain ⟨j, _, rfl⟩ := List.mem_map.1 he
              have := w.2.1 j
              simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_zero, Finset.mem_insert,
                Finset.mem_singleton]
              omega⟩
      left_inv := fun w => by
        by_cases h : w.1 (Fin.last K) = 1
        · simp only [h, dite_true]
          apply Subtype.ext
          funext k
          exact (hone w.1 w.2 h k).symm
        · simp only [h, dite_false]
          apply Subtype.ext
          have h0 : w.1 (Fin.last K) = 0 := by
            have := w.2.1 (Fin.last K)
            apply Fin.ext
            have h' : (w.1 (Fin.last K)).val ≠ 1 := fun e => h (Fin.ext e)
            simp only [Fin.val_zero]
            omega
          simp only
          conv_rhs => rw [← Fin.snoc_init_self w.1]
          rw [h0]
      right_inv := fun o => by
        rcases o with _ | w
        · simp
        · simp }

theorem poset : ∀ m, 1 ≤ m → ∃ K, ∃ ord : List (Fin K × Fin K),
    K ≤ 2 * Nat.log2 m ∧ ord.length ≤ K * K ∧
    Fintype.card {w : Fin K → Fin 3 // idl K ord w} = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  rcases Nat.lt_or_ge m 2 with h2 | h2
  · refine ⟨0, [], by omega, by simp, ?_⟩
    have : m = 1 := by omega
    subst this
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨fun k => k.elim0, fun k => k.elim0, by simp⟩, fun w => Subtype.ext (funext fun k => k.elim0)⟩
  · obtain ⟨K, ord, hK, hl, hc⟩ := ih (m / 2) (by omega) (by omega)
    have hlog : Nat.log2 m = Nat.log2 (m / 2) + 1 := by
      rw [Nat.log2_def]
      simp [h2]
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨K+1, ord.map lift, by omega, ?_, ?_⟩
      · simp only [List.length_map]
        nlinarith
      · rw [iso_card, hc]
        omega
    · refine ⟨K+1+1, (ord.map lift).map lift ++ topEdges (K+1), by omega, ?_, ?_⟩
      · simp only [List.length_append, List.length_map, topEdges, List.length_finRange]
        nlinarith
      · rw [top_card, iso_card, hc]
        omega

def D (a b : Fin 3) : ℤ := (a.val : ℤ) - b.val
def loc (K : ℕ) (ord : List (Fin K × Fin K)) (A NA B NB : Fin 3) (rz : Bool)
    (x : Fin 3 × (Fin K → Fin 3)) : Prop :=
  D x.1 A ∈ ({0, 1} : Finset ℤ) ∧ D x.1 NB ∈ ({0, 1} : Finset ℤ) ∧ D x.1 1 ∈ ({0, -1} : Finset ℤ) ∧
    (D B x.1 ∈ ({-1, 1} : Finset ℤ) ∨ (B = x.1 ∧ rz = true)) ∧
    (∀ k, D (x.2 k) x.1 ∈ ({0, -1} : Finset ℤ) ∧ D (x.2 k) NA ∈ ({0, -1} : Finset ℤ) ∧
      D (x.2 k) B ∈ ({0, -1} : Finset ℤ)) ∧
    ∀ e ∈ ord, D (x.2 e.2) (x.2 e.1) ∈ ({0, -1} : Finset ℤ)

instance locDec (K : ℕ) (ord : List (Fin K × Fin K)) (A NA B NB : Fin 3) (rz : Bool) :
    DecidablePred (loc K ord A NA B NB rz) := fun x => by unfold loc; infer_instance

theorem loc_zero (K : ℕ) (ord : List (Fin K × Fin K)) (A NA B NB : Fin 3) (rz : Bool)
    (x : Fin 3 × (Fin K → Fin 3)) (hx : loc K ord A NA B NB rz x)
    (h0 : x.1 = 0 ∨ NA = 0 ∨ B = 0) : ∀ k, x.2 k = 0 := by
  intro k
  obtain ⟨_, _, _, _, hk, _⟩ := hx
  obtain ⟨a1, a2, a3⟩ := hk k
  simp only [D, Finset.mem_insert, Finset.mem_singleton] at a1 a2 a3
  apply Fin.ext
  rcases h0 with h0 | h0 | h0 <;> have hv := congrArg Fin.val h0 <;> simp only [Fin.val_zero] at hv ⊢ <;> omega

theorem card_L11 (K : ℕ) (ord : List (Fin K × Fin K)) (rz : Bool) :
    Fintype.card {x // loc K ord 1 0 1 0 rz x} = if rz then 1 else 0 := by
  have hu : ∀ x, loc K ord 1 0 1 0 rz x → x.1 = 1 ∧ rz = true := by
    intro x hx
    obtain ⟨a1, _, a3, a4, _, _⟩ := hx
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at a1 a3 a4
    have b := x.1.isLt
    have h1 : x.1 = 1 := Fin.ext (by simp at a1 a3 ⊢; omega)
    refine ⟨h1, ?_⟩
    rw [h1] at a4
    simp at a4
    exact a4
  cases rz with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun x => by simpa using (hu x.1 x.2).2⟩
  | true =>
    simp only [if_true]
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨(1, fun _ => 0), ?_⟩, fun x => ?_⟩
    · refine ⟨by simp [D], by simp [D], by simp [D], Or.inr ⟨rfl, rfl⟩, fun k => ⟨by simp [D], by simp [D], by simp [D]⟩,
        fun e _ => by simp [D]⟩
    · apply Subtype.ext
      have h1 := (hu x.1 x.2).1
      have h2 := loc_zero K ord 1 0 1 0 true x.1 x.2 (Or.inr (Or.inl rfl))
      ext
      · exact congrArg Fin.val h1
      · simp [h2]

theorem card_B0 (K : ℕ) (ord : List (Fin K × Fin K)) (A NA : Fin 3) (rz : Bool)
    (hA : (A = 1 ∧ NA = 0) ∨ (A = 0 ∧ NA = 1)) :
    Fintype.card {x // loc K ord A NA 0 1 rz x} = 1 := by
  rw [Fintype.card_eq_one_iff]
  have hu : ∀ x, loc K ord A NA 0 1 rz x → x.1 = 1 := by
    intro x hx
    obtain ⟨_, a2, a3, _, _, _⟩ := hx
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at a2 a3
    exact Fin.ext (by simp at a2 a3 ⊢; omega)
  refine ⟨⟨(1, fun _ => 0), ?_⟩, fun x => ?_⟩
  · rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by simp [D], by simp [D], by simp [D], Or.inl (by simp [D]), fun k => ⟨by simp [D], by simp [D], by simp [D]⟩,
        fun e _ => by simp [D]⟩
    · exact ⟨by simp [D], by simp [D], by simp [D], Or.inl (by simp [D]), fun k => ⟨by simp [D], by simp [D], by simp [D]⟩,
        fun e _ => by simp [D]⟩
  · apply Subtype.ext
    have h1 := hu x.1 x.2
    have h2 := loc_zero K ord A NA 0 1 rz x.1 x.2 (Or.inr (Or.inr rfl))
    ext
    · exact congrArg Fin.val h1
    · simp [h2]

theorem card_L01 (K : ℕ) (ord : List (Fin K × Fin K)) (rz : Bool) :
    Fintype.card {x // loc K ord 0 1 1 0 rz x} =
      if rz then Fintype.card {w : Fin K → Fin 3 // idl K ord w} + 1 else 1 := by
  have hle : ∀ x, loc K ord 0 1 1 0 rz x → x.1 = 0 ∨ (x.1 = 1 ∧ rz = true) := by
    intro x hx
    obtain ⟨_, _, a3, a4, _, _⟩ := hx
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at a3 a4
    have b := x.1.isLt
    rcases a4 with a4 | ⟨a4, a5⟩
    · left
      apply Fin.ext
      simp at a3 a4 ⊢
      omega
    · right
      exact ⟨a4.symm, a5⟩
  have w0 : loc K ord 0 1 1 0 rz (0, fun _ => 0) :=
    ⟨by simp [D], by simp [D], by simp [D], Or.inl (by simp [D]),
      fun k => ⟨by simp [D], by simp [D], by simp [D]⟩, fun e _ => by simp [D]⟩
  have z0 : ∀ x, loc K ord 0 1 1 0 rz x → x.1 = 0 → x = (0, fun _ => 0) := by
    intro x hx h0
    have h2 := loc_zero K ord 0 1 1 0 rz x hx (Or.inl h0)
    ext
    · exact congrArg Fin.val h0
    · simp [h2]
  cases rz with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨_, w0⟩, fun x => Subtype.ext ?_⟩
    rcases hle x.1 x.2 with h | ⟨_, h⟩
    · exact z0 x.1 x.2 h
    · exact absurd h (by simp)
  | true =>
    simp only [if_true]
    rw [← Fintype.card_option]
    refine Fintype.card_congr
      { toFun := fun x => if h : x.1.1 = 0 then none else
            some ⟨x.1.2, fun k => by
              have h1 : x.1.1 = 1 := by
                rcases hle x.1 x.2 with h' | ⟨h', _⟩
                · exact absurd h' h
                · exact h'
              have := (x.2.2.2.2.2.1 k).1
              rw [h1] at this
              simp only [D, Finset.mem_insert, Finset.mem_singleton] at this
              simp at this
              omega, fun e he => x.2.2.2.2.2.2 e he⟩
        invFun := fun o => match o with
          | none => ⟨_, w0⟩
          | some w => ⟨(1, w.1), by
              refine ⟨by simp [D], by simp [D], by simp [D], Or.inr ⟨rfl, rfl⟩, fun k => ?_,
                fun e he => w.2.2 e he⟩
              have := w.2.1 k
              simp only [D, Finset.mem_insert, Finset.mem_singleton]
              simp
              omega⟩
        left_inv := fun x => by
          by_cases h : x.1.1 = 0
          · simp only [h, dite_true]
            exact Subtype.ext (z0 x.1 x.2 h).symm
          · simp only [h, dite_false]
            apply Subtype.ext
            have h1 : x.1.1 = 1 := by
              rcases hle x.1 x.2 with h' | ⟨h', _⟩
              · exact absurd h' h
              · exact h'
            ext
            · simp [h1]
            · rfl
        right_inv := fun o => by
          rcases o with _ | w
          · simp
          · simp }

theorem card_loc_eq (K : ℕ) (ord : List (Fin K × Fin K)) {A NA B NB A' NA' B' NB' : Fin 3} (rz : Bool)
    (h1 : A = A') (h2 : NA = NA') (h3 : B = B') (h4 : NB = NB') :
    Fintype.card {x // loc K ord A NA B NB rz x} = Fintype.card {x // loc K ord A' NA' B' NB' rz x} := by
  subst h1 h2 h3 h4
  rfl


def encB (b : Bool) : Fin 3 := if b then 1 else 0

def lev01 : Finset (Fin 3) := {0, 1}

theorem lev01_card : lev01.card ≤ 2 := by decide

theorem xor_forced : ∀ (b : Bool) (c : Fin 3), c ∈ ({0, 1} : Finset (Fin 3)) →
    D c (encB b) ∈ ({-1, 1} : Finset ℤ) → c = encB (!b) := by decide
theorem xor_ok : ∀ b : Bool, D (encB (!b)) (encB b) ∈ ({-1, 1} : Finset ℤ) := by decide
theorem encB_mem : ∀ b : Bool, encB b ∈ ({0, 1} : Finset (Fin 3)) := by decide
theorem le1_of_mem : ∀ c : Fin 3, c ∈ ({0, 1} : Finset (Fin 3)) → D c 1 ∈ ({0, -1} : Finset ℤ) := by
  decide
theorem mem_of_le1 : ∀ c : Fin 3, D c 1 ∈ ({0, -1} : Finset ℤ) → c ∈ ({0, 1} : Finset (Fin 3)) := by
  decide
theorem mem_of_le : ∀ w c : Fin 3, D w c ∈ ({0, -1} : Finset ℤ) → D c 1 ∈ ({0, -1} : Finset ℤ) →
    w ∈ ({0, 1} : Finset (Fin 3)) := by decide

abbrev Aux (I : Type) (K : ℕ) := I × (Fin 3 ⊕ Fin K)
abbrev Con (I : Type) (K L : ℕ) := I × (Fin 5 ⊕ (Fin K × Fin 3) ⊕ Fin L)

section G2
variable {n K : ℕ} {I E : Type} [DecidableEq E] (ord : List (Fin K × Fin K)) (tl hd : I → Fin n) (name : I → E)

def vx (i : Fin n) : Fin n ⊕ Aux I K := .inl i
def zz (g : I) : Fin n ⊕ Aux I K := .inr (g, .inl 0)
def ct (g : I) : Fin n ⊕ Aux I K := .inr (g, .inl 1)
def ch (g : I) : Fin n ⊕ Aux I K := .inr (g, .inl 2)
def ww (g : I) (k : Fin K) : Fin n ⊕ Aux I K := .inr (g, .inr k)

def csrc : Con I K ord.length → Fin n ⊕ Aux I K
  | (g, .inl k) => ![vx (tl g), vx (hd g), vx (tl g), ch g, zz g] k
  | (g, .inr (.inl (k, j))) => ![zz g, ct g, vx (hd g)] j
  | (g, .inr (.inr l)) => ww g (ord.get l).1

def cdst : Con I K ord.length → Fin n ⊕ Aux I K
  | (g, .inl k) => ![ct g, ch g, zz g, zz g, vx (hd g)] k
  | (g, .inr (.inl (k, _))) => ww g k
  | (g, .inr (.inr l)) => ww g (ord.get l).2

def cbase {L : ℕ} : Con I K L → Finset ℤ
  | (_, .inl k) => ![{-1, 1}, {-1, 1}, {0, 1}, {0, 1}, {-1, 1}] k
  | (_, .inr _) => {0, -1}

def ctag {L : ℕ} : Con I K L → Option E
  | (g, .inl k) => if k = 4 then some (name g) else none
  | _ => none

def Sol (A : Finset E) (x : Fin n → Bool) (h : Fin n ⊕ Aux I K → Fin 3) : Prop :=
  (∀ j, h j ∈ lev01) ∧ (∀ i, h (.inl i) = encB (x i)) ∧
    ∀ c, D (h (cdst ord hd c)) (h (csrc ord tl hd c)) ∈ cbase c ∨
      (h (cdst ord hd c) = h (csrc ord tl hd c) ∧ ∃ e, ctag name c = some e ∧ e ∉ A)

def LP (A : Finset E) (x : Fin n → Bool) (g : I) (y : Fin 3 × (Fin K → Fin 3)) : Prop :=
  loc K ord (encB (x (tl g))) (encB (!x (tl g))) (encB (x (hd g))) (encB (!x (hd g)))
    (decide (name g ∉ A)) y

theorem untag2 {A : Finset E} {x : Fin n → Bool} {h : Fin n ⊕ Aux I K → Fin 3}
    (H : Sol ord tl hd name A x h) (c : Con I K ord.length) (hc : ctag name c = none) :
    D (h (cdst ord hd c)) (h (csrc ord tl hd c)) ∈ cbase c := by
  rcases H.2.2 c with h1 | ⟨_, e, he, _⟩
  · exact h1
  · rw [hc] at he; cases he

def bld2 (x : Fin n → Bool) (y : I → Fin 3 × (Fin K → Fin 3)) : Fin n ⊕ Aux I K → Fin 3
  | .inl i => encB (x i)
  | .inr (g, .inl k) => ![(y g).1, encB (!x (tl g)), encB (!x (hd g))] k
  | .inr (g, .inr k) => (y g).2 k

theorem equiv2 [Fintype I] [DecidableEq I] (A : Finset E) (x : Fin n → Bool) :
    Nonempty ({h : Fin n ⊕ Aux I K → Fin 3 // Sol ord tl hd name A x h} ≃
      ((g : I) → {y // LP ord tl hd name A x g y})) := by
  refine ⟨{ toFun := fun h g => ⟨(h.1 (zz g), fun k => h.1 (ww g k)), ?_⟩
            invFun := fun y => ⟨bld2 tl hd x (fun g => (y g).1), ?_⟩
            left_inv := ?_
            right_inv := fun y => rfl }⟩
  · have H := h.2
    have fx : ∀ i, h.1 (vx i) = encB (x i) := H.2.1
    have fct : h.1 (ct g) = encB (!x (tl g)) := by
      have := untag2 ord tl hd name H (g, .inl 0) rfl
      simp only [csrc, cdst, cbase] at this
      exact xor_forced _ _ (H.1 _) (by rw [← fx]; exact this)
    have fch : h.1 (ch g) = encB (!x (hd g)) := by
      have := untag2 ord tl hd name H (g, .inl 1) rfl
      simp only [csrc, cdst, cbase] at this
      exact xor_forced _ _ (H.1 _) (by rw [← fx]; exact this)
    refine ⟨?_, ?_, le1_of_mem _ (H.1 _), ?_, fun k => ⟨?_, ?_, ?_⟩, fun e he => ?_⟩
    · have : D (h.1 (zz g)) (h.1 (vx (tl g))) ∈ ({0, 1} : Finset ℤ) :=
        untag2 ord tl hd name H (g, .inl 2) rfl
      rw [fx] at this; exact this
    · have : D (h.1 (zz g)) (h.1 (ch g)) ∈ ({0, 1} : Finset ℤ) :=
        untag2 ord tl hd name H (g, .inl 3) rfl
      rw [fch] at this; exact this
    · have T4 : D (h.1 (vx (hd g))) (h.1 (zz g)) ∈ ({-1, 1} : Finset ℤ) ∨
          (h.1 (vx (hd g)) = h.1 (zz g) ∧ ∃ e, (some (name g) : Option E) = some e ∧ e ∉ A) :=
        H.2.2 (g, .inl 4)
      rw [fx] at T4
      rcases T4 with h1 | ⟨h1, e, he, hn⟩
      · left; exact h1
      · right
        refine ⟨h1, ?_⟩
        simp only [Option.some.injEq] at he
        subst he
        simpa using hn
    · have := untag2 ord tl hd name H (g, .inr (.inl (k, 0))) rfl
      simp only [csrc, cdst, cbase] at this
      exact this
    · have : D (h.1 (ww g k)) (h.1 (ct g)) ∈ ({0, -1} : Finset ℤ) :=
        untag2 ord tl hd name H (g, .inr (.inl (k, 1))) rfl
      rw [fct] at this; exact this
    · have : D (h.1 (ww g k)) (h.1 (vx (hd g))) ∈ ({0, -1} : Finset ℤ) :=
        untag2 ord tl hd name H (g, .inr (.inl (k, 2))) rfl
      rw [fx] at this; exact this
    · obtain ⟨l, rfl⟩ := List.mem_iff_get.1 he
      exact untag2 ord tl hd name H (g, .inr (.inr l)) rfl
  · refine ⟨fun j => ?_, fun i => rfl, fun c => ?_⟩
    · rcases j with i | ⟨g, k | k⟩
      · exact encB_mem _
      · obtain ⟨l1, _, l3, _, _, _⟩ := (y g).2
        fin_cases k
        · exact mem_of_le1 _ l3
        · exact encB_mem _
        · exact encB_mem _
      · obtain ⟨_, _, l3, _, l5, _⟩ := (y g).2
        exact mem_of_le _ _ (l5 k).1 l3
    · rcases c with ⟨g, k | ⟨k, j⟩ | l⟩
      · obtain ⟨l1, l2, _, l4, _, _⟩ := (y g).2
        fin_cases k
        · left; exact xor_ok _
        · left; exact xor_ok _
        · left; exact l1
        · left; exact l2
        · rcases l4 with h4 | ⟨h4, h5⟩
          · left; exact h4
          · right
            refine ⟨h4, name g, rfl, ?_⟩
            simpa using h5
      · obtain ⟨_, _, _, _, l5, _⟩ := (y g).2
        fin_cases j
        · left; exact (l5 k).1
        · left; exact (l5 k).2.1
        · left; exact (l5 k).2.2
      · obtain ⟨_, _, _, _, _, l6⟩ := (y g).2
        left
        exact l6 _ (List.get_mem _ _)
  · intro h
    have H := h.2
    have fx : ∀ i, h.1 (vx i) = encB (x i) := H.2.1
    apply Subtype.ext
    funext v
    rcases v with i | ⟨g, k | k⟩
    · exact (fx i).symm
    · fin_cases k
      · rfl
      · have := untag2 ord tl hd name H (g, .inl 0) rfl
        simp only [csrc, cdst, cbase] at this
        exact (xor_forced _ _ (H.1 _) (by rw [← fx]; exact this)).symm
      · have := untag2 ord tl hd name H (g, .inl 1) rfl
        simp only [csrc, cdst, cbase] at this
        exact (xor_forced _ _ (H.1 _) (by rw [← fx]; exact this)).symm
    · rfl


def fval (c : ℕ) (a b rz : Bool) : ℕ :=
  if b then (if a then (if rz then 1 else 0) else (if rz then c + 1 else 1)) else 1

open Classical in
theorem card_LP (A : Finset E) (x : Fin n → Bool) (g : I) :
    Fintype.card {y // LP ord tl hd name A x g y} =
      fval (Fintype.card {w : Fin K → Fin 3 // idl K ord w}) (x (tl g)) (x (hd g))
        (decide (name g ∉ A)) := by
  unfold LP fval
  generalize decide (name g ∉ A) = rz
  cases x (tl g) <;> cases x (hd g) <;>
    simp only [Bool.false_eq_true, if_false, if_true, Bool.not_false, Bool.not_true]
  · exact (card_loc_eq K ord (A' := 0) (NA' := 1) (B' := 0) (NB' := 1) rz (by decide) (by decide)
      (by decide) (by decide)).trans (card_B0 K ord 0 1 rz (Or.inr ⟨rfl, rfl⟩))
  · exact (card_loc_eq K ord (A' := 0) (NA' := 1) (B' := 1) (NB' := 0) rz (by decide) (by decide)
      (by decide) (by decide)).trans (card_L01 K ord rz)
  · exact (card_loc_eq K ord (A' := 1) (NA' := 0) (B' := 0) (NB' := 1) rz (by decide) (by decide)
      (by decide) (by decide)).trans (card_B0 K ord 1 0 rz (Or.inl ⟨rfl, rfl⟩))
  · exact (card_loc_eq K ord (A' := 1) (NA' := 0) (B' := 1) (NB' := 0) rz (by decide) (by decide)
      (by decide) (by decide)).trans (card_L11 K ord rz)

open Classical in
theorem count2 [Fintype I] [DecidableEq I] (A : Finset E) (x : Fin n → Bool) :
    Fintype.card {h // Sol ord tl hd name A x h} = ∏ g, fval (Fintype.card {w : Fin K → Fin 3 // idl K ord w})
      (x (tl g)) (x (hd g)) (decide (name g ∉ A)) := by
  rw [Fintype.card_congr (equiv2 ord tl hd name A x).some, Fintype.card_pi]
  exact Finset.prod_congr rfl (fun g _ => by rw [← card_LP ord tl hd name A x g])

open Classical in
theorem link [Fintype I] [DecidableEq I] {p q : ℕ} (eV : Aux I K ≃ Fin p)
    (eC : Con I K ord.length ≃ Fin q) (A : Finset E) (x : Fin n → Bool) :
    (Finset.univ.filter (fun h => Ok (fun _ => lev01) Sum.inl encB
      (fun j => Sum.map id eV (csrc ord tl hd (eC.symm j)))
      (fun j => Sum.map id eV (cdst ord hd (eC.symm j)))
      (fun j => cbase (eC.symm j)) (fun j => ctag name (eC.symm j)) A x h)).card =
      Fintype.card {h // Sol ord tl hd name A x h} := by
  rw [← Fintype.card_subtype]
  apply Fintype.card_congr
  refine Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.sumCongr (Equiv.refl _) eV.symm)
    (Equiv.refl _)) (fun h => ?_)
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun j => ?_, fun i => h2 i, fun c => ?_⟩
    · rcases j with i | ⟨g, k⟩
      · exact h1 _
      · exact h1 _
    · have := h3 (eC c)
      simp only [Equiv.symm_apply_apply] at this
      simpa [Equiv.arrowCongr_apply, D] using this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun j => ?_, fun i => ?_, fun j => ?_⟩
    · rcases j with i | k
      · simpa using h1 (.inl i)
      · simpa using h1 (.inr (eV.symm k))
    · simpa using h2 i
    · have := h3 (eC.symm j)
      simpa [Equiv.arrowCongr_apply, D] using this

end G2

theorem fval_pos (c : ℕ) (a b rz : Bool) : 0 < fval c a b rz ↔ ¬ (a = true ∧ b = true ∧ rz = false) := by
  cases a <;> cases b <;> cases rz <;> simp [fval]

theorem fval_mod (m : ℕ) (hm : 2 ≤ m) (a b rz : Bool) (h : 0 < fval m a b rz) : fval m a b rz % m = 1 := by
  have h1 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
  have h2 : (m + 1) % m = 1 := by rw [Nat.add_mod_left]; exact h1
  cases a <;> cases b <;> cases rz <;> simp_all [fval]

theorem fval_le (c : ℕ) (a b rz : Bool) : fval c a b rz ≤ fval c a b true := by
  cases a <;> cases b <;> cases rz <;> simp [fval]

theorem fval_tpos (c : ℕ) (a b : Bool) : 0 < fval c a b true := by
  cases a <;> cases b <;> simp [fval]

theorem fval_lt (c : ℕ) (hc : 1 ≤ c) (a : Bool) : fval c a true false < fval c a true true := by
  cases a <;> simp [fval] <;> omega

theorem prod_lt {I : Type} (s : Finset I) (f g : I → ℕ) (hle : ∀ i ∈ s, f i ≤ g i)
    (hpos : ∀ i ∈ s, 0 < g i) {i0 : I} (hi0 : i0 ∈ s) (hlt : f i0 < g i0) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  rw [← Finset.insert_erase hi0, Finset.prod_insert (Finset.notMem_erase i0 s),
    Finset.prod_insert (Finset.notMem_erase i0 s)]
  have h1 : ∏ i ∈ s.erase i0, f i ≤ ∏ i ∈ s.erase i0, g i :=
    Finset.prod_le_prod' (fun i hi => hle i (Finset.mem_of_mem_erase hi))
  have h2 : 0 < ∏ i ∈ s.erase i0, g i :=
    Finset.prod_pos (fun i hi => hpos i (Finset.mem_of_mem_erase hi))
  calc f i0 * ∏ i ∈ s.erase i0, f i ≤ f i0 * ∏ i ∈ s.erase i0, g i := Nat.mul_le_mul_left _ h1
    _ < g i0 * ∏ i ∈ s.erase i0, g i := Nat.mul_lt_mul_of_pos_right hlt h2

open Classical in
theorem card_off {n : ℕ} (H : Finset (Fin n)) :
    (Finset.univ.filter (fun x : Fin n → Bool => ∀ i ∈ H, x i = false)).card = 2 ^ (n - H.card) := by
  rw [show 2 ^ (n - H.card) = ((Finset.univ \ H).powerset).card by
    rw [Finset.card_powerset, Finset.card_univ_diff, Fintype.card_fin]]
  apply Finset.card_nbij' (fun x => Finset.univ.filter (fun i => x i = true))
    (fun s => fun i => decide (i ∈ s))
  · intro x hx
    have hx' := (Finset.mem_filter.1 hx).2
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
      Finset.mem_powerset]
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hH
    rw [hx' i hH] at hi
    exact absurd hi (by decide)
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_powerset] at hs
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
      Finset.mem_filter]
    intro i hi
    have : i ∉ s := fun h => (Finset.mem_sdiff.1 (hs h)).2 hi
    simpa using this
  · intro x _
    funext i
    simp
  · intro s _
    ext i
    simp


open Classical in
theorem part2 {n : ℕ} {E : Type} [DecidableEq E] [Fintype E] (G : Finset E) (a b : E → Fin n)
    (m : ℕ) (hm : 2 ≤ m) (head : E → Fin n) (hhead : ∀ e ∈ G, head e = a e ∨ head e = b e)
    (hab : ∀ e, a e ≠ b e) :
    ∃ (p q : ℕ) (u v : Fin q → Fin n ⊕ Fin p) (base : Fin q → Finset ℤ) (tag : Fin q → Option E),
      (∀ j d, d ∈ base j → d.natAbs ≤ 1) ∧
      (∀ j e, tag j = some e → e ∈ G ∧ ∀ d, d ∈ base j ↔ d.natAbs = 1) ∧
      (p ≤ 64 * (G.card + 1) * (Nat.log2 m + 1) ^ 2 ∧ q ≤ 64 * (G.card + 1) * (Nat.log2 m + 1) ^ 2 ∧
        ∀ e ∈ G, ∃! j, tag j = some e) ∧
      ∃ N : Finset E → (Fin n → Bool) → ℕ,
        (∀ A x, N A x = (Finset.univ.filter
          (fun h => Ok (fun _ => lev01) Sum.inl encB u v base tag A x h)).card) ∧
        (∀ A, A ⊆ G → ∀ x, (0 < N A x ↔ ∀ e ∈ A, x (a e) = false ∨ x (b e) = false)) ∧
        (∀ A, A ⊆ G → ∀ x, (∀ e ∈ A, x (a e) = false ∨ x (b e) = false) → N A x % m = 1) ∧
        (∀ A, A ⊆ G → (Finset.univ.filter (fun x => N A x = N ∅ x)).card =
          2 ^ (n - (A.image head).card)) := by
  obtain ⟨K, ord, hK, hl, hc⟩ := poset m (by omega)
  obtain ⟨tl, htl⟩ : ∃ tl : {e // e ∈ G} → Fin n, ∀ g, tl g = if head g.1 = a g.1 then b g.1 else a g.1 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨hd, hhd⟩ : ∃ hd : {e // e ∈ G} → Fin n, ∀ g, hd g = head g.1 := ⟨_, fun _ => rfl⟩
  obtain ⟨nm, hnm⟩ : ∃ nm : {e // e ∈ G} → E, ∀ g, nm g = g.1 := ⟨_, fun _ => rfl⟩
  have hend : ∀ (x : Fin n → Bool) (g : {e // e ∈ G}),
      (x (tl g) = true ∧ x (hd g) = true) ↔ (x (a g.1) = true ∧ x (b g.1) = true) := by
    intro x g
    rw [htl, hhd]
    rcases hhead g.1 g.2 with h | h
    · rw [if_pos h, h] <;> tauto
    · have : head g.1 ≠ a g.1 := by rw [h]; exact (hab g.1).symm
      rw [if_neg this, h] <;> tauto
  obtain ⟨eV⟩ : Nonempty (Aux {e // e ∈ G} K ≃ Fin (Fintype.card (Aux {e // e ∈ G} K))) :=
    ⟨Fintype.equivFin _⟩
  obtain ⟨eC⟩ : Nonempty (Con {e // e ∈ G} K ord.length ≃
      Fin (Fintype.card (Con {e // e ∈ G} K ord.length))) := ⟨Fintype.equivFin _⟩
  have hN : ∀ A x, (Finset.univ.filter (fun h => Ok (fun _ => lev01) Sum.inl encB
      (fun j => Sum.map id eV (csrc ord tl hd (eC.symm j)))
      (fun j => Sum.map id eV (cdst ord hd (eC.symm j)))
      (fun j => cbase (eC.symm j)) (fun j => ctag nm (eC.symm j)) A x h)).card =
      ∏ g, fval m (x (tl g)) (x (hd g)) (decide (nm g ∉ A)) := by
    intro A x
    rw [link ord tl hd nm eV eC A x, count2 ord tl hd nm A x, hc]
  have h0 : ∀ g : {e // e ∈ G}, decide (nm g ∉ (∅ : Finset E)) = true := fun g => by simp
  have hLP : 1 ≤ m := by omega
  refine ⟨Fintype.card (Aux {e // e ∈ G} K), Fintype.card (Con {e // e ∈ G} K ord.length),
    fun j => Sum.map id eV (csrc ord tl hd (eC.symm j)), fun j => Sum.map id eV (cdst ord hd (eC.symm j)),
    fun j => cbase (eC.symm j), fun j => ctag nm (eC.symm j), ?_, ?_, ⟨?_, ?_, ?_⟩,
    fun A x => (Finset.univ.filter (fun h => Ok (fun _ => lev01) Sum.inl encB
      (fun j => Sum.map id eV (csrc ord tl hd (eC.symm j)))
      (fun j => Sum.map id eV (cdst ord hd (eC.symm j)))
      (fun j => cbase (eC.symm j)) (fun j => ctag nm (eC.symm j)) A x h)).card,
    fun A x => rfl, ?_, ?_, ?_⟩
  · intro j d hd'
    obtain ⟨c, rfl⟩ : ∃ c, j = eC c := ⟨eC.symm j, by simp⟩
    simp only [Equiv.symm_apply_apply] at hd'
    rcases c with ⟨g, k | c2 | c3⟩
    · fin_cases k <;> simp [cbase] at hd' <;> omega
    · simp [cbase] at hd'; omega
    · simp [cbase] at hd'; omega
  · intro j e he
    obtain ⟨c, rfl⟩ : ∃ c, j = eC c := ⟨eC.symm j, by simp⟩
    simp only [Equiv.symm_apply_apply] at he ⊢
    rcases c with ⟨g, k | c2 | c3⟩
    · by_cases hk : k = 4
      · subst hk
        simp [ctag] at he
        subst he
        refine ⟨by rw [hnm]; exact g.2, fun d => ?_⟩
        simp [cbase]
        omega
      · simp [ctag, hk] at he
    · cases he
    · cases he
  · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    nlinarith [Nat.zero_le (G.card * Nat.log2 m), Nat.zero_le (Nat.log2 m * Nat.log2 m),
      Nat.zero_le (G.card * Nat.log2 m * Nat.log2 m)]
  · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    have hl2 : ord.length ≤ 2 * Nat.log2 m * (2 * Nat.log2 m) := hl.trans (Nat.mul_le_mul hK hK)
    nlinarith [Nat.zero_le (G.card * Nat.log2 m), Nat.zero_le (Nat.log2 m * Nat.log2 m),
      Nat.zero_le (G.card * Nat.log2 m * Nat.log2 m), Nat.zero_le G.card]
  · intro e he
    refine ⟨eC (⟨e, he⟩, .inl 4), by simp [ctag, hnm], fun j hj => ?_⟩
    obtain ⟨c, rfl⟩ : ∃ c, j = eC c := ⟨eC.symm j, by simp⟩
    simp only [Equiv.symm_apply_apply] at hj
    congr 1
    rcases c with ⟨g, k | c2 | c3⟩
    · by_cases hk : k = 4
      · subst hk
        simp [ctag, hnm] at hj
        subst hj
        rfl
      · simp [ctag, hk] at hj
    · cases hj
    · cases hj
  · intro A hA x
    beta_reduce
    rw [hN, Nat.pos_iff_ne_zero, Ne, Finset.prod_eq_zero_iff]
    constructor
    · intro h e he
      by_contra hc'
      push_neg at hc'
      apply h
      refine ⟨⟨e, hA he⟩, Finset.mem_univ _, ?_⟩
      have := (hend x ⟨e, hA he⟩).2 ⟨by simpa using hc'.1, by simpa using hc'.2⟩
      apply Nat.eq_zero_of_not_pos
      rw [fval_pos]
      simp [this.1, this.2, hnm, he]
    · rintro h ⟨g, -, hg⟩
      have hz : ¬ 0 < fval m (x (tl g)) (x (hd g)) (decide (nm g ∉ A)) := by rw [hg]; exact lt_irrefl 0
      rw [fval_pos, not_not] at hz
      obtain ⟨h1, h2, h3⟩ := hz
      have hgA : g.1 ∈ A := by simpa [hnm] using h3
      have := (hend x g).1 ⟨h1, h2⟩
      rcases h g.1 hgA with h4 | h4
      · rw [this.1] at h4; exact absurd h4 (by decide)
      · rw [this.2] at h4; exact absurd h4 (by decide)
  · intro A hA x hind
    beta_reduce
    rw [hN, Finset.prod_nat_mod]
    have hall : ∀ g : {e // e ∈ G}, fval m (x (tl g)) (x (hd g)) (decide (nm g ∉ A)) % m = 1 := by
      intro g
      apply fval_mod m hm
      rw [fval_pos]
      rintro ⟨h1, h2, h3⟩
      have hgA : g.1 ∈ A := by simpa [hnm] using h3
      have := (hend x g).1 ⟨h1, h2⟩
      rcases hind g.1 hgA with h4 | h4
      · rw [this.1] at h4; exact absurd h4 (by decide)
      · rw [this.2] at h4; exact absurd h4 (by decide)
    rw [Finset.prod_congr rfl (fun g _ => hall g), Finset.prod_const_one]
    exact Nat.mod_eq_of_lt (by omega)
  · intro A hA
    rw [← card_off (A.image head)]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hN, hN]
    constructor
    · intro heq i hi
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hi
      by_contra hx
      have hx' : x (hd ⟨e, hA he⟩) = true := by rw [hhd]; simpa using hx
      have hlt := prod_lt Finset.univ
        (fun g => fval m (x (tl g)) (x (hd g)) (decide (nm g ∉ A)))
        (fun g => fval m (x (tl g)) (x (hd g)) (decide (nm g ∉ (∅ : Finset E))))
        (fun g _ => by simp only [h0 g]; exact fval_le _ _ _ _)
        (fun g _ => by simp only [h0 g]; exact fval_tpos _ _ _)
        (Finset.mem_univ ⟨e, hA he⟩)
        (by
          have hd0 : decide (nm ⟨e, hA he⟩ ∉ A) = false := by simp [hnm, he]
          simp only [h0, hd0, hx']
          exact fval_lt m hLP _)
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    · intro hoff
      apply Finset.prod_congr rfl
      intro g _
      rw [h0 g]
      by_cases hgA : g.1 ∈ A
      · have : x (hd g) = false := by
          rw [hhd]; exact hoff _ (Finset.mem_image_of_mem _ hgA)
        rw [this]
        simp [fval]
      · have : decide (nm g ∉ A) = true := by simp [hnm, hgA]
        rw [this]

end PEqualNP.Outside.L_lib_2923_aux

theorem PEqualNP.Outside.L_lib_2923 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n m : Nat, 2 ≤ m →
  let T := Fin n
  let X := T → Bool
  let Edge := {ij : T × T // ij.1 < ij.2}
  ∀ G : Finset Edge,
    let ind := fun (A : Finset Edge) (x : X) =>
      ∀ e ∈ A, x e.val.1 = false ∨ x e.val.2 = false
    let stay := fun (N : Finset Edge → X → Nat) (A : Finset Edge) =>
      ((Finset.univ : Finset X).filter (fun x => N A x = N ∅ x)).card
    let modular := fun (N : Finset Edge → X → Nat) =>
      ∀ A, A ⊆ G → ∀ x, ind A x → N A x % m = 1
    let host := fun (small : Bool) (N : Finset Edge → X → Nat) =>
      (∀ A, A ⊆ G → ∀ x, (0 < N A x ↔ ind A x)) ∧
      ∃ p q : Nat,
        let V := T ⊕ Fin p
        let cap := 64*(G.card+1)*(Nat.log2 m+1)^2
        ∃ (levels : V → Finset (Fin 3)) (u v : Fin q → V)
          (base : Fin q → Finset Int) (tag : Fin q → Option Edge),
          (∀ j, (levels j).card ≤ 2) ∧ (∀ j d, d ∈ base j → d.natAbs ≤ 1) ∧
          (∀ j e, tag j = some e → e ∈ G ∧ ∀ d, d ∈ base j ↔ d.natAbs = 1) ∧
          (small = true → p ≤ cap ∧ q ≤ cap ∧ ∀ e ∈ G, ∃! j, tag j = some e) ∧
          ∀ A, A ⊆ G → ∀ x, N A x =
            (Finset.univ.filter (fun h : V → Fin 3 =>
              (∀ j, h j ∈ levels j) ∧ (∀ i, h (.inl i) = (if x i then 1 else 0)) ∧
              ∀ j, ((h (v j)).val : Int)-(h (u j)).val ∈ base j ∨
                (h (v j) = h (u j) ∧ ∃ e, tag j = some e ∧ e ∉ A))).card
    let oriented := fun (head : Edge → T) =>
      ∀ e ∈ G, head e = e.val.1 ∨ head e = e.val.2
    let profile := fun (head : Edge → T) (A : Finset Edge) => 2^(n-(A.image head).card)
    (∀ N, host false N → ∃ head, oriented head ∧ ∀ A, A ⊆ G → stay N A ≤ profile head A) ∧
    (∀ head, oriented head → ∃ N, host true N ∧ modular N ∧
      ∀ A, A ⊆ G → stay N A = profile head A) := by
  intro n m hm T X Edge G ind stay modular host oriented profile
  refine ⟨?_, ?_⟩
  · intro N hN
    obtain ⟨hpos, p, q, levels, u, v, base, tag, hlev, hbase, htag, -, hcount⟩ := hN
    obtain ⟨head, hor, hb⟩ := PEqualNP.Outside.L_lib_2923_aux.part1
      (fun e : Edge => e.val.1) (fun e => e.val.2) G levels Sum.inl (fun b => if b then 1 else 0)
      (by intro p q r; cases p <;> cases q <;> cases r <;> simp [PEqualNP.Outside.L_lib_2923_aux.mj])
      u v base tag
      (fun e => e.prop) hlev hbase htag N (fun A hA x => by
        convert hcount A hA x <;>
          (unfold PEqualNP.Outside.L_lib_2923_aux.Ok; constructor <;> intro hh <;> convert hh)) hpos
    exact ⟨head, hor, fun A hA => by convert hb A hA⟩
  · intro head hhead
    obtain ⟨p, q, u, v, base, tag, hbase, htag, ⟨hp, hq, huniq⟩, N, hNdef, hpos, hmod, hstay⟩ :=
      PEqualNP.Outside.L_lib_2923_aux.part2 G (fun e : Edge => e.val.1) (fun e => e.val.2) m hm head
        hhead (fun e => ne_of_lt e.prop)
    refine ⟨N, ⟨hpos, p, q, fun _ => PEqualNP.Outside.L_lib_2923_aux.lev01, u, v, base, tag,
      fun _ => PEqualNP.Outside.L_lib_2923_aux.lev01_card, hbase, htag, fun _ => ⟨hp, hq, huniq⟩,
      fun A hA x => ?_⟩, fun A hA x hx => hmod A hA x hx, fun A hA => by convert hstay A hA⟩
    rw [hNdef]
    congr 1
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold PEqualNP.Outside.L_lib_2923_aux.Ok
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, fun i => by rw [h2 i]; cases x i <;> simp [PEqualNP.Outside.L_lib_2923_aux.encB], h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, fun i => by rw [h2 i]; cases x i <;> simp [PEqualNP.Outside.L_lib_2923_aux.encB], h3⟩
