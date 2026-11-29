import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3262

theorem mfg {α : Type} (p : α → Prop) (i : DecidablePred p) (A : Finset α) (a : α) :
    a ∈ @Finset.filter α p i A ↔ a ∈ A ∧ p a := Finset.mem_filter

def Before {α : Type} (l : List α) (d e : α) : Prop := ∃ P Q, l = P ++ e :: Q ∧ d ∈ P

theorem before_asymm {α : Type} {l : List α} (hl : l.Nodup) {d e : α}
    (h : Before l d e) (h' : Before l e d) : False := by
  classical
  have key : ∀ {d e : α}, Before l d e → l.idxOf d < l.idxOf e := by
    rintro d e ⟨P, Q, rfl, hd⟩
    have he : e ∉ P := by
      intro he
      rw [List.nodup_append] at hl
      exact hl.2.2 e he e (by simp) rfl
    rw [List.idxOf_append_of_mem hd, List.idxOf_append_of_notMem he]
    have := List.idxOf_lt_length_of_mem hd
    omega
  exact absurd (key h) (Nat.not_lt.2 (key h').le)

theorem fold_last {V E : Type} (src tgt : E → V) (R : E → Prop)
    (step : Finset V → E → Finset V)
    (hstep : ∀ A e y, y ∈ step A e ↔ y ∈ A ∨ (R e ∧ src e ∈ A ∧ tgt e = y))
    (A : Finset V) (b : V) (hb : b ∉ A) (l : List E) (h : b ∈ l.foldl step A) :
    ∃ P e Q, l = P ++ e :: Q ∧ R e ∧ tgt e = b ∧ src e ∈ P.foldl step A := by
  induction l using List.reverseRecOn with
  | nil => exact absurd h hb
  | append_singleton l e ih =>
    rw [List.foldl_append] at h
    simp only [List.foldl_cons, List.foldl_nil] at h
    rcases (hstep _ _ _).1 h with h | ⟨h1, h2, h3⟩
    · obtain ⟨P, d, Q, rfl, hr⟩ := ih h
      exact ⟨P, d, Q ++ [e], by simp, hr⟩
    · exact ⟨l, e, [], rfl, h1, h3, h2⟩

def Pth {V : Type} (s t u a b c d e f : V) (p : V × V) : Prop :=
  p = (s,a) ∨ p = (a,b) ∨ p = (b,c) ∨ p = (c,d) ∨ p = (d,e) ∨ p = (e,f) ∨ p = (f,t) ∨ p = (s,u)

theorem scan {V : Type} (s t u a b c d e f : V)
    (hn : [s,t,u,a,b,c,d,e,f].Nodup)
    (step : Finset V → {e : V × V // e.1 ≠ e.2} → Finset V)
    (hstep : ∀ A g y, y ∈ step A g ↔
      y ∈ A ∨ (Pth s t u a b c d e f g.val ∧ g.val.1 ∈ A ∧ g.val.2 = y))
    (l : List {e : V × V // e.1 ≠ e.2}) (h : t ∈ l.foldl step {s})
    (h1 : a ≠ b) (h2 : c ≠ d) (h3 : e ≠ f) :
    Before l ⟨(a,b),h1⟩ ⟨(c,d),h2⟩ ∧ Before l ⟨(c,d),h2⟩ ⟨(e,f),h3⟩ := by
  have hL := fun y hb l h => fold_last (fun g : {e : V × V // e.1 ≠ e.2} => g.val.1)
    (fun g => g.val.2) (fun g => Pth s t u a b c d e f g.val) step hstep {s} y hb l h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, not_false_eq_true,
    List.nodup_nil, and_true] at hn
  obtain ⟨⟨n1,n2,n3,n4,n5,n6,n7,n8⟩,⟨m1,m2,m3,m4,m5,m6,m7⟩,⟨k1,k2,k3,k4,k5,k6⟩,⟨j1,j2,j3,j4,j5⟩,
    ⟨i1,i2,i3,i4⟩,⟨q1,q2,q3⟩,⟨r1,r2⟩,w⟩ := hn
  have I : ∀ p : V × V, Pth s t u a b c d e f p →
      (p.2 = t → p.1 = f) ∧ (p.2 = f → p.1 = e) ∧ (p.2 = e → p.1 = d) ∧ (p.2 = d → p.1 = c) ∧
      (p.2 = c → p.1 = b) ∧ (p.2 = b → p.1 = a) := by
    intro p hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hh <;> first | rfl | exact absurd hh (by assumption) | exact absurd hh.symm (by assumption)
  obtain ⟨P1, g1, Q1, rfl, R1, T1, S1⟩ := hL t (by simpa using Ne.symm n1) l h
  rw [(I _ R1).1 T1] at S1
  obtain ⟨P2, g2, Q2, rfl, R2, T2, S2⟩ := hL f (by simpa using Ne.symm n8) _ S1
  have U2 := (I _ R2).2.1 T2
  rw [U2] at S2
  obtain ⟨P3, g3, Q3, rfl, R3, T3, S3⟩ := hL e (by simpa using Ne.symm n7) _ S2
  rw [(I _ R3).2.2.1 T3] at S3
  obtain ⟨P4, g4, Q4, rfl, R4, T4, S4⟩ := hL d (by simpa using Ne.symm n6) _ S3
  have U4 := (I _ R4).2.2.2.1 T4
  rw [U4] at S4
  obtain ⟨P5, g5, Q5, rfl, R5, T5, S5⟩ := hL c (by simpa using Ne.symm n5) _ S4
  rw [(I _ R5).2.2.2.2.1 T5] at S5
  obtain ⟨P6, g6, Q6, rfl, R6, T6, S6⟩ := hL b (by simpa using Ne.symm n4) _ S5
  have U6 := (I _ R6).2.2.2.2.2 T6
  have e2 : g2 = ⟨(e,f),h3⟩ := Subtype.ext (Prod.ext U2 T2)
  have e4 : g4 = ⟨(c,d),h2⟩ := Subtype.ext (Prod.ext U4 T4)
  have e6 : g6 = ⟨(a,b),h1⟩ := Subtype.ext (Prod.ext U6 T6)
  subst e2 e4 e6
  exact ⟨⟨P6 ++ ⟨(a,b),h1⟩ :: Q6 ++ g5 :: Q5, Q4 ++ g3 :: Q3 ++ ⟨(e,f),h3⟩ :: Q2 ++ g1 :: Q1,
      by simp [List.append_assoc], by simp⟩,
    ⟨P6 ++ ⟨(a,b),h1⟩ :: Q6 ++ g5 :: Q5 ++ ⟨(c,d),h2⟩ :: Q4 ++ g3 :: Q3, Q2 ++ g1 :: Q1,
      by simp [List.append_assoc], by simp⟩⟩

theorem pth_level {V : Type} (s t u a b c d e f : V)
    (hn : [s,t,u,a,b,c,d,e,f].Nodup) :
    ∃ level : V → Fin 8, ∀ p, Pth s t u a b c d e f p → level p.1 < level p.2 := by
  classical
  refine ⟨fun v => if v = a then 1 else if v = b then 2 else if v = c then 3 else if v = d then 4
    else if v = e then 5 else if v = f then 6 else if v = t then 7 else if v = u then 1 else 0, ?_⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, not_false_eq_true,
    List.nodup_nil, and_true] at hn
  obtain ⟨⟨n1,n2,n3,n4,n5,n6,n7,n8⟩,⟨m1,m2,m3,m4,m5,m6,m7⟩,⟨k1,k2,k3,k4,k5,k6⟩,⟨j1,j2,j3,j4,j5⟩,
    ⟨i1,i2,i3,i4⟩,⟨q1,q2,q3⟩,⟨r1,r2⟩,w⟩ := hn
  intro p hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [*, Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7,
      Ne.symm n8, Ne.symm m1, Ne.symm m2, Ne.symm m3, Ne.symm m4, Ne.symm m5, Ne.symm m6, Ne.symm m7,
      Ne.symm k1, Ne.symm k2, Ne.symm k3, Ne.symm k4, Ne.symm k5, Ne.symm k6, Ne.symm j1, Ne.symm j2,
      Ne.symm j3, Ne.symm j4, Ne.symm j5, Ne.symm i1, Ne.symm i2, Ne.symm i3, Ne.symm i4,
      Ne.symm q1, Ne.symm q2, Ne.symm q3, Ne.symm r1, Ne.symm r2, Ne.symm w] <;> decide

theorem sperner_part {K m v : ℕ} (hv : 0 < v) (code : Fin K → Finset (Fin m))
    (hc : ∀ i j, i ≠ j → v ≤ (code i \ code j).card ∧ v ≤ (code j \ code i).card) :
    K ≤ m.choose (m/2) := by
  classical
  have hns : ∀ i j, i ≠ j → ¬ code i ⊆ code j := by
    intro i j hij h
    have := (hc i j hij).1
    rw [Finset.sdiff_eq_empty_iff_subset.2 h] at this
    simp at this; omega
  have hinj : Function.Injective code := by
    intro i j h
    by_contra hij
    exact hns i j hij h.le
  have anti : IsAntichain (· ⊆ ·) (↑(Finset.univ.image code) : Set (Finset (Fin m))) := by
    intro A hA B hB hAB
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hA hB
    obtain ⟨i, rfl⟩ := hA
    obtain ⟨j, rfl⟩ := hB
    exact hns i j (fun h => hAB (by rw [h]))
  have := anti.sperner
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin] at this

theorem ball_part {K m v : ℕ} (code : Fin K → Finset (Fin m))
    (hc : ∀ i j, i ≠ j → v ≤ (code i \ code j).card ∧ v ≤ (code j \ code i).card) :
    K * ((Finset.range v).sum (fun j => m.choose j)) ≤ 2^m := by
  classical
  let B : Fin K → Finset (Finset (Fin m)) := fun i =>
    Finset.univ.filter (fun A => (symmDiff (code i) A).card < v)
  have hB : ∀ i, (B i).card = (Finset.range v).sum (fun j => m.choose j) := by
    intro i
    have h1 : (B i).card =
        (Finset.univ.filter (fun A : Finset (Fin m) => A.card < v)).card := by
      refine Finset.card_bij' (fun A _ => symmDiff (code i) A) (fun A _ => symmDiff (code i) A)
        ?_ ?_ ?_ ?_
      · intro A hA; simpa [B] using hA
      · intro A hA; simpa [B] using hA
      · intro A _; simp
      · intro A _; simp
    rw [h1, Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.range v)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have : (Finset.univ.filter (fun A : Finset (Fin m) => A.card < v)).filter (fun A => A.card = j)
          = Finset.powersetCard j Finset.univ := by
        ext A
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
          Finset.subset_univ]
        have := Finset.mem_range.1 hj
        constructor
        · exact fun h => h.2
        · exact fun h => ⟨by omega, h⟩
      rw [this]; simp
    · intro A hA; simpa using hA
  have hd : ∀ i ∈ (Finset.univ : Finset (Fin K)), ∀ j ∈ (Finset.univ : Finset (Fin K)), i ≠ j →
      Disjoint (B i) (B j) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro A hA hA'
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hA hA'
    obtain ⟨c1, c2⟩ := hc i j hij
    have hs : (code i \ code j) ∪ (code j \ code i) ⊆ symmDiff (code i) A ∪ symmDiff (code j) A := by
      intro y hy
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_symmDiff] at hy ⊢
      tauto
    have h2 := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    rw [Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]; intro y; simp only [Finset.mem_sdiff]; tauto)] at h2
    omega
  have h := Finset.card_le_univ (Finset.univ.biUnion B)
  rw [Finset.card_biUnion hd, Finset.sum_congr rfl (fun i _ => hB i)] at h
  simpa using h

theorem codes {n k m v : ℕ} (hk : 3 ≤ k) (hn : 2*k+3 ≤ n) (s t u : Fin n)
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (order : Fin m → List {e : Fin n × Fin n // e.1 ≠ e.2})
    (hord : ∀ z, (order z).Nodup)
    (H : ∀ a b c d e f : Fin n, [s,t,u,a,b,c,d,e,f].Nodup → ∀ h1 : a ≠ b, ∀ h2 : c ≠ d, ∀ h3 : e ≠ f,
      ∃ G : Finset (Fin m), v ≤ G.card ∧ ∀ z ∈ G,
        Before (order z) ⟨(a,b),h1⟩ ⟨(c,d),h2⟩ ∧ Before (order z) ⟨(c,d),h2⟩ ⟨(e,f),h3⟩) :
    ∃ code : Fin (k-1) → Finset (Fin m), ∀ i j, i ≠ j →
        v ≤ (code i \ code j).card ∧ v ≤ (code j \ code i).card := by
  classical
  let T : Finset (Fin n) := ((Finset.univ.erase s).erase t).erase u
  have hT : T.card = n - 3 := by
    simp only [T]
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem]
    · simp; omega
    · simp
    · simp [hst.symm]
    · simp [htu.symm, hsu.symm]
  obtain ⟨g⟩ : Nonempty ((Fin k × Bool) ↪ T) := by
    apply Function.Embedding.nonempty_of_card_le
    simp [hT]; omega
  let g' : Fin k × Bool → Fin n := fun p => (g p).val
  have gi : ∀ p q, g' p = g' q ↔ p = q := fun p q =>
    ⟨fun h => g.injective (Subtype.ext h), fun h => by rw [h]⟩
  have gT : ∀ p, g' p ≠ s ∧ g' p ≠ t ∧ g' p ≠ u := by
    intro p
    have := (g p).property
    simp only [T, Finset.mem_erase, Finset.mem_univ, and_true] at this
    exact ⟨this.2.2, this.2.1, this.1⟩
  have hne : ∀ i, g' (i, false) ≠ g' (i, true) := by intro i; rw [Ne, gi]; simp
  let arc : Fin k → {e : Fin n × Fin n // e.1 ≠ e.2} := fun i => ⟨(g' (i,false), g' (i,true)), hne i⟩
  let mid : Fin k := ⟨k-1, by omega⟩
  let up : Fin (k-1) → Fin k := fun i => ⟨i.val, by omega⟩
  let code : Fin (k-1) → Finset (Fin m) := fun i =>
    Finset.univ.filter (fun z => Before (order z) (arc (up i)) (arc mid))
  have one : ∀ i j, i ≠ j → v ≤ (code i \ code j).card := by
    intro i j hij
    have d1 : up i ≠ mid := by simp [up, mid]; omega
    have d2 : up j ≠ mid := by simp [up, mid]; omega
    have d3 : up i ≠ up j := by simp [up, Fin.ext_iff] at hij ⊢; exact hij
    obtain ⟨G, hG, hz⟩ := H (g' (up i,false)) (g' (up i,true)) (g' (mid,false)) (g' (mid,true))
      (g' (up j,false)) (g' (up j,true)) (by
        simp [gi, hst, hsu, htu, d1, d2, d3, d2.symm, (gT _).1.symm, (gT _).2.1.symm,
          (gT _).2.2.symm]) (hne _) (hne _) (hne _)
    refine hG.trans (Finset.card_le_card ?_)
    intro z hzG
    obtain ⟨b1, b2⟩ := hz z hzG
    simp only [code, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨b1, fun b3 => before_asymm (hord z) b2 b3⟩
  exact ⟨code, fun i j hij => ⟨one i j hij, one j i hij.symm⟩⟩

end PEqualNP.Outside.L_lib_3262

theorem PEqualNP.Outside.L_lib_3262 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n k m v : Nat), 3 ≤ k → 2*k+3 ≤ n → 0 < v →
  let V := Fin n
  let E := {e : V × V // e.1 ≠ e.2}
  let edge := fun (x : E → Bool) (a b : V) => ∃ e : E, e.val = (a,b) ∧ x e = false
  let visit := fun (order : List E) (x : E → Bool) (s : V) =>
    order.foldl (fun (seen : Finset V) e =>
      if x e = false ∧ e.val.1 ∈ seen then insert e.val.2 seen else seen) {s}
  let valid := fun (order : List E) => order.Nodup ∧ ∀ e : E, e ∈ order
  ∀ (s t u : V), s ≠ t → s ≠ u → t ≠ u →
    ∀ (order : Fin m → List E), (∀ z, valid (order z)) →
      (∀ x : E → Bool,
        (∃ level : V → Fin 8, ∀ a b, edge x a b → level a < level b) →
        Relation.ReflTransGen (edge x) s t → Relation.ReflTransGen (edge x) s u →
        v ≤ ((Finset.univ : Finset (Fin m)).filter
          (fun z => t ∈ visit (order z) x s ∧ u ∈ visit (order z) x s)).card) →
      (∃ code : Fin (k-1) → Finset (Fin m), ∀ i j, i ≠ j →
        v ≤ (code i \ code j).card ∧ v ≤ (code j \ code i).card) ∧
      k-1 ≤ m.choose (m/2) ∧
      (k-1)*((Finset.range v).sum (fun j => m.choose j)) ≤ 2^m) := by
  intro n k m v hk hn hv V E edge visit valid s t u hst hsu htu order hval H
  have hc : ∃ code : Fin (k-1) → Finset (Fin m), ∀ i j, i ≠ j →
      v ≤ (code i \ code j).card ∧ v ≤ (code j \ code i).card := by
    refine L_lib_3262.codes hk hn s t u hst hsu htu order (fun z => (hval z).1) ?_
    intro a b c d e f hnd h1 h2 h3
    obtain ⟨x, hx⟩ : ∃ x : E → Bool, ∀ g, x g = false ↔ L_lib_3262.Pth s t u a b c d e f g.val := by
      refine ⟨fun g => @decide (¬ L_lib_3262.Pth s t u a b c d e f g.val) (Classical.propDecidable _), ?_⟩
      intro g
      rw [@decide_eq_false_iff_not _ (Classical.propDecidable _), not_not]
    have hnd' := hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, not_false_eq_true,
      List.nodup_nil, and_true] at hnd'
    obtain ⟨⟨n1,n2,n3,n4,n5,n6,n7,n8⟩,⟨m1,m2,m3,m4,m5,m6,m7⟩,⟨k1,k2,k3,k4,k5,k6⟩,⟨j1,j2,j3,j4,j5⟩,
      ⟨i1,i2,i3,i4⟩,⟨q1,q2,q3⟩,⟨r1,r2⟩,w⟩ := hnd'
    have ed : ∀ p q (_ : p ≠ q), L_lib_3262.Pth s t u a b c d e f (p,q) → edge x p q :=
      fun p q hpq hP => ⟨⟨(p,q),hpq⟩, rfl, (hx _).2 hP⟩
    have hb := H x ?_ ?_ ?_
    · refine ⟨_, hb, ?_⟩
      intro z hz
      have hz' := (L_lib_3262.mfg _ _ _ _).1 hz
      refine L_lib_3262.scan s t u a b c d e f hnd _ ?_ (order z) hz'.2.1 h1 h2 h3
      intro A g y
      by_cases hg : x g = false ∧ g.val.1 ∈ A
      · rw [if_pos hg, @Finset.mem_insert]
        have := (hx g).1 hg.1
        constructor
        · rintro (rfl | h)
          · exact Or.inr ⟨this, hg.2, rfl⟩
          · exact Or.inl h
        · rintro (h | ⟨_, _, h⟩)
          · exact Or.inr h
          · exact Or.inl h.symm
      · rw [if_neg hg]
        constructor
        · exact Or.inl
        · rintro (h | ⟨h, h', _⟩)
          · exact h
          · exact absurd ⟨(hx g).2 h, h'⟩ hg
    · obtain ⟨level, hl⟩ := L_lib_3262.pth_level s t u a b c d e f hnd
      refine ⟨level, ?_⟩
      rintro p q ⟨g, hg, hxg⟩
      have := hl _ ((hx g).1 hxg)
      rw [hg] at this
      exact this
    · refine Relation.ReflTransGen.head (ed s a n3 (by simp [L_lib_3262.Pth])) ?_
      refine Relation.ReflTransGen.head (ed a b h1 (by simp [L_lib_3262.Pth])) ?_
      refine Relation.ReflTransGen.head (ed b c i1 (by simp [L_lib_3262.Pth])) ?_
      refine Relation.ReflTransGen.head (ed c d h2 (by simp [L_lib_3262.Pth])) ?_
      refine Relation.ReflTransGen.head (ed d e r1 (by simp [L_lib_3262.Pth])) ?_
      refine Relation.ReflTransGen.head (ed e f h3 (by simp [L_lib_3262.Pth])) ?_
      exact Relation.ReflTransGen.single (ed f t (Ne.symm m7) (by simp [L_lib_3262.Pth]))
    · exact Relation.ReflTransGen.single (ed s u hsu (by simp [L_lib_3262.Pth]))
  obtain ⟨code, hcode⟩ := hc
  refine ⟨⟨code, ?_⟩, L_lib_3262.sperner_part hv code hcode, L_lib_3262.ball_part code hcode⟩
  intro i j hij
  convert hcode i j hij
