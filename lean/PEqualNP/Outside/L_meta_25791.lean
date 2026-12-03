import PEqualNP.Defs
import Mathlib.Analysis.SpecialFunctions.Exp

namespace PEqualNP.Outside.L_meta_25791_aux

open Classical
open PEqualNP.ReadTwo (Sk)
open PEqualNP.ReadTwo.Sk

def pack (f : Bool → Bool → Bool) : ℕ :=
  (f false false).toNat + 2 * (f false true).toNat +
    4 * (f true false).toNat + 8 * (f true true).toNat

def unpack (n : ℕ) (x y : Bool) : Bool :=
  n.testBit (2 * x.toNat + y.toNat)

@[simp] theorem unpack_pack (f : Bool → Bool → Bool) (x y : Bool) :
    unpack (pack f) x y = f x y := by
  revert f x y
  decide

namespace T


def eval (e : ℕ → Bool) : Sk → Bool
  | lf i => e i
  | nd f a b => unpack f (eval e a) (eval e b)

noncomputable def gates : Sk → Finset (Sk)
  | lf _ => ∅
  | nd f a b => insert (nd f a b) (gates a ∪ gates b)

noncomputable def size (t : Sk) : ℕ := (gates t).card

noncomputable def leaves : Sk → Finset ℕ
  | lf i => {i}
  | nd _ a b => leaves a ∪ leaves b

noncomputable def kids : Sk → Finset (Sk)
  | lf _ => ∅
  | nd _ a b => {a, b}

def sz : Sk → ℕ
  | lf _ => 1
  | nd _ a b => sz a + sz b + 1

noncomputable def rd (t x : Sk) : Finset (Sk) := (gates t).filter (fun g => x ∈ kids g)

def Norm (t : Sk) : Prop := ∀ f a b, nd f a b ∈ gates t → a ≠ b

theorem self_mem (f : ℕ) (a b : Sk) : nd f a b ∈ gates (nd f a b) := by
  simp [gates]

theorem leaf_not_mem (t : Sk) (i : ℕ) : lf i ∉ gates t := by
  induction t with
  | lf j => simp [gates]
  | nd f a b iha ihb => simp [gates, iha, ihb]

theorem sz_le {g : Sk} : ∀ {t : Sk}, g ∈ gates t → sz g ≤ sz t := by
  intro t
  induction t with
  | lf j => simp [gates]
  | nd f a b iha ihb =>
    intro h
    simp only [gates, Finset.mem_insert, Finset.mem_union] at h
    rcases h with h | h | h
    · rw [h]
    · have := iha h; simp only [sz]; omega
    · have := ihb h; simp only [sz]; omega

theorem gates_trans {g : Sk} : ∀ {t : Sk}, g ∈ gates t → gates g ⊆ gates t := by
  intro t
  induction t with
  | lf j => simp [gates]
  | nd f a b iha ihb =>
    intro h
    simp only [gates, Finset.mem_insert, Finset.mem_union] at h
    rcases h with h | h | h
    · rw [h]
    · exact (iha h).trans (by simp only [gates]; intro x hx; simp [hx])
    · exact (ihb h).trans (by simp only [gates]; intro x hx; simp [hx])

theorem kid_gates {f : ℕ} {a b t : Sk} (h : nd f a b ∈ gates t) :
    gates a ⊆ gates t ∧ gates b ⊆ gates t := by
  have := gates_trans h
  simp only [gates] at this
  constructor
  · intro x hx; exact this (by simp [hx])
  · intro x hx; exact this (by simp [hx])

theorem leaves_gate {g : Sk} : ∀ {t : Sk}, g ∈ gates t → leaves g ⊆ leaves t := by
  intro t
  induction t with
  | lf j => simp [gates]
  | nd f a b iha ihb =>
    intro h
    simp only [gates, Finset.mem_insert, Finset.mem_union] at h
    rcases h with h | h | h
    · rw [h]
    · exact (iha h).trans (by simp only [leaves]; exact Finset.subset_union_left)
    · exact (ihb h).trans (by simp only [leaves]; exact Finset.subset_union_right)

theorem exists_parent {g : Sk} : ∀ {t : Sk}, g ∈ gates t → g ≠ t →
    ∃ p ∈ gates t, g ∈ kids p := by
  intro t
  induction t with
  | lf j => simp [gates]
  | nd f a b iha ihb =>
    intro h hne
    simp only [gates, Finset.mem_insert, Finset.mem_union] at h
    rcases h with h | h | h
    · exact absurd h hne
    · by_cases hga : g = a
      · exact ⟨nd f a b, self_mem f a b, by simp [kids, hga]⟩
      · obtain ⟨p, hp, hk⟩ := iha h hga
        exact ⟨p, by simp [gates, hp], hk⟩
    · by_cases hgb : g = b
      · exact ⟨nd f a b, self_mem f a b, by simp [kids, hgb]⟩
      · obtain ⟨p, hp, hk⟩ := ihb h hgb
        exact ⟨p, by simp [gates, hp], hk⟩

theorem leaf_parent (i : ℕ) : ∀ t : Sk, i ∈ leaves t → t ≠ lf i →
    ∃ p ∈ gates t, lf i ∈ kids p := by
  intro t
  induction t with
  | lf j =>
    intro h hne
    simp only [leaves, Finset.mem_singleton] at h
    exact absurd (by rw [h]) hne
  | nd f a b iha ihb =>
    intro h _
    simp only [leaves, Finset.mem_union] at h
    rcases h with h | h
    · by_cases hga : a = lf i
      · exact ⟨nd f a b, self_mem f a b, by simp [kids, hga]⟩
      · obtain ⟨p, hp, hk⟩ := iha h hga
        exact ⟨p, by simp [gates, hp], hk⟩
    · by_cases hgb : b = lf i
      · exact ⟨nd f a b, self_mem f a b, by simp [kids, hgb]⟩
      · obtain ⟨p, hp, hk⟩ := ihb h hgb
        exact ⟨p, by simp [gates, hp], hk⟩

theorem kids_card (g : Sk) : (kids g).card ≤ 2 := by
  cases g with
  | lf j => simp [kids]
  | nd f a b => simp only [kids]; exact Finset.card_le_two

theorem leaves_le (t : Sk) : (leaves t).card ≤ size t + 1 := by
  let U : Finset (Sk) := gates t ∪ (leaves t).image lf
  let S : Finset (Sk) := (gates t).biUnion kids
  have hdisj : Disjoint (gates t) ((leaves t).image lf) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx'
    exact leaf_not_mem t i hx
  have hU : U.card = (gates t).card + (leaves t).card := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun i j h => by injection h)]
  have hsub : U.erase t ⊆ S := by
    intro x hx
    obtain ⟨hne, hxU⟩ := Finset.mem_erase.mp hx
    rcases Finset.mem_union.mp hxU with h | h
    · obtain ⟨p, hp, hc⟩ := exists_parent h hne
      exact Finset.mem_biUnion.mpr ⟨p, hp, hc⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨p, hp, hc⟩ := leaf_parent i t hi (fun h' => hne h'.symm)
      exact Finset.mem_biUnion.mpr ⟨p, hp, hc⟩
  have hS : S.card ≤ (gates t).card * 2 :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun p _ => kids_card p)
  have h1 := Finset.card_le_card hsub
  have h2 : U.card - 1 ≤ (U.erase t).card := Finset.pred_card_le_card_erase
  unfold size
  omega

theorem eval_congr (t : Sk) (e e' : ℕ → Bool) (h : ∀ i ∈ leaves t, e i = e' i) :
    eval e t = eval e' t := by
  induction t with
  | lf j => exact h j (by simp [leaves])
  | nd f a b iha ihb =>
    simp only [eval]
    rw [iha (fun i hi => h i (by simp [leaves, hi])), ihb (fun i hi => h i (by simp [leaves, hi]))]

def evalS (e : ℕ → Bool) : Bool ⊕ (Bool × Sk) → Bool
  | Sum.inl c => c
  | Sum.inr (s, t) => xor s (eval e t)

noncomputable def gatesS : Bool ⊕ (Bool × Sk) → Finset (Sk)
  | Sum.inl _ => ∅
  | Sum.inr (_, t) => gates t

noncomputable def leavesS : Bool ⊕ (Bool × Sk) → Finset ℕ
  | Sum.inl _ => ∅
  | Sum.inr (_, t) => leaves t

def NormS (σ : Bool ⊕ (Bool × Sk)) : Prop := ∀ f a b, nd f a b ∈ gatesS σ → a ≠ b

def isC : Bool ⊕ (Bool × Sk) → Prop
  | Sum.inl _ => True
  | Sum.inr _ => False

def und (d : Sk) : Bool ⊕ (Bool × Sk) → Sk
  | Sum.inl _ => d
  | Sum.inr (_, t) => t

noncomputable def una (u0 u1 : Bool) (t : Sk) : Bool ⊕ (Bool × Sk) :=
  if u0 = u1 then Sum.inl u0 else Sum.inr (u0, t)

theorem una_eval (e : ℕ → Bool) (u0 u1 : Bool) (t : Sk) :
    evalS e (una u0 u1 t) = if eval e t = true then u1 else u0 := by
  unfold una
  split_ifs with h1 h2 h2
  · simp [evalS, h1]
  · simp [evalS]
  · simp only [evalS, h2, Bool.xor_true]
    cases u0 <;> cases u1 <;> simp_all
  · simp only [evalS]
    have : eval e t = false := by simpa using h2
    simp [this]

theorem una_gates (u0 u1 : Bool) (t : Sk) : gatesS (una u0 u1 t) ⊆ gates t := by
  unfold una
  split_ifs <;> simp [gatesS]

theorem una_leaves (u0 u1 : Bool) (t : Sk) : leavesS (una u0 u1 t) ⊆ leaves t := by
  unfold una
  split_ifs <;> simp [leavesS]

noncomputable def mk (f : Bool → Bool → Bool) :
    Bool ⊕ (Bool × Sk) → Bool ⊕ (Bool × Sk) → Bool ⊕ (Bool × Sk)
  | Sum.inl a, Sum.inl b => Sum.inl (f a b)
  | Sum.inl a, Sum.inr (s, t) => una (f a s) (f a (!s)) t
  | Sum.inr (s, t), Sum.inl b => una (f s b) (f (!s) b) t
  | Sum.inr (s1, t1), Sum.inr (s2, t2) =>
      if t1 = t2 then una (f s1 s2) (f (!s1) (!s2)) t1
      else Sum.inr (false, nd (pack (fun x y => f (xor s1 x) (xor s2 y))) t1 t2)

theorem mk_eval (e : ℕ → Bool) (f : Bool → Bool → Bool) (A B : Bool ⊕ (Bool × Sk)) :
    evalS e (mk f A B) = f (evalS e A) (evalS e B) := by
  rcases A with a | ⟨s1, t1⟩ <;> rcases B with b | ⟨s2, t2⟩
  · simp [mk, evalS]
  · simp only [mk]
    rw [una_eval]
    simp only [evalS]
    cases h : eval e t2 <;> simp
  · simp only [mk]
    rw [una_eval]
    simp only [evalS]
    cases h : eval e t1 <;> simp
  · simp only [mk]
    split_ifs with h
    · subst h
      rw [una_eval]
      simp only [evalS]
      cases h : eval e t1 <;> simp
    · simp [evalS, eval]

theorem mk_gates (f : Bool → Bool → Bool) (A B : Bool ⊕ (Bool × Sk)) :
    ∀ g ∈ gatesS (mk f A B), g ∈ gatesS A ∨ g ∈ gatesS B ∨
      (¬ isC A ∧ ¬ isC B ∧ und g A ≠ und g B ∧ (∃ f', g = nd f' (und g A) (und g B)) ∧
        mk f A B = Sum.inr (false, g)) := by
  intro g hg
  rcases A with a | ⟨s1, t1⟩ <;> rcases B with b | ⟨s2, t2⟩
  · simp [mk, gatesS] at hg
  · right; left
    exact una_gates _ _ _ hg
  · left
    exact una_gates _ _ _ hg
  · simp only [mk] at hg ⊢
    split_ifs at hg ⊢ with h
    · left; exact una_gates _ _ _ hg
    · simp only [gatesS, gates, Finset.mem_insert, Finset.mem_union] at hg
      rcases hg with hg | hg | hg
      · right; right
        refine ⟨by simp [isC], by simp [isC], by simpa [und] using h, ⟨_, by simpa [und] using hg⟩, by rw [hg]⟩
      · left; exact hg
      · right; left; exact hg

theorem mk_leaves (f : Bool → Bool → Bool) (A B : Bool ⊕ (Bool × Sk)) :
    leavesS (mk f A B) ⊆ leavesS A ∪ leavesS B := by
  rcases A with a | ⟨s1, t1⟩ <;> rcases B with b | ⟨s2, t2⟩
  · simp [mk, leavesS]
  · exact (una_leaves _ _ _).trans (by simp [leavesS])
  · exact (una_leaves _ _ _).trans (by simp [leavesS])
  · simp only [mk]
    split_ifs with h
    · exact (una_leaves _ _ _).trans (by simp [leavesS])
    · simp [leavesS, leaves]

noncomputable def sub (Z : Finset ℕ) : Sk → Bool ⊕ (Bool × Sk)
  | lf i => if i ∈ Z then Sum.inl false else Sum.inr (false, lf i)
  | nd f a b => mk (unpack f) (sub Z a) (sub Z b)

end T

open Classical
open T
open PEqualNP.CircuitLowerBounds

noncomputable def gateS (W : List (Bool ⊕ (Bool × Sk))) (g : Gate) : Bool ⊕ (Bool × Sk) :=
  match g.inputs with
  | [] => Sum.inl (g.op.eval [])
  | [a] => mk (fun x _ => g.op.eval [x]) (W.getD a (Sum.inl false)) (Sum.inl false)
  | [a, b] => mk (fun x y => g.op.eval [x, y]) (W.getD a (Sum.inl false)) (W.getD b (Sum.inl false))
  | _ => Sum.inl false

noncomputable def wiresS (gs : List Gate) (W : List (Bool ⊕ (Bool × Sk))) :
    List (Bool ⊕ (Bool × Sk)) :=
  gs.foldl (fun w g => w ++ [gateS w g]) W

theorem getD_map_evalS (e : ℕ → Bool) (W : List (Bool ⊕ (Bool × Sk))) (i : ℕ) :
    (W.map (evalS e)).getD i false = evalS e (W.getD i (Sum.inl false)) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases W[i]? <;> simp [evalS]

theorem gateS_eval (e : ℕ → Bool) (W : List (Bool ⊕ (Bool × Sk))) (g : Gate)
    (hlen : g.inputs.length ≤ 2) :
    evalS e (gateS W g) = g.op.eval (g.inputs.map fun i => (W.map (evalS e)).getD i false) := by
  obtain ⟨op, ins⟩ := g
  simp only [getD_map_evalS]
  match ins, hlen with
  | [], _ => simp [gateS, evalS]
  | [a], _ =>
    simp only [gateS]
    rw [mk_eval]
    simp [evalS]
  | [a, b], _ =>
    simp only [gateS]
    rw [mk_eval]
    simp

theorem wiresS_eval (e : ℕ → Bool) (gs : List Gate) (hF : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    ∀ W : List (Bool ⊕ (Bool × Sk)), (wiresS gs W).map (evalS e) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (W.map (evalS e)) := by
  induction gs with
  | nil => intro W; rfl
  | cons g gs ih =>
    intro W
    have h1 := hF g (by simp)
    have := ih (fun g' hg' => hF g' (by simp [hg'])) (W ++ [gateS W g])
    simp only [wiresS, List.foldl_cons] at this ⊢
    rw [this]
    simp [gateS_eval e W g h1]

def Cov (S : Finset (Sk)) (W : List (Bool ⊕ (Bool × Sk))) : Prop := ∀ σ ∈ W, gatesS σ ⊆ S

theorem cov_getD {S : Finset (Sk)} {W : List (Bool ⊕ (Bool × Sk))} (h : Cov S W) (a : ℕ) :
    gatesS (W.getD a (Sum.inl false)) ⊆ S := by
  rw [List.getD_eq_getElem?_getD]
  cases hq : W[a]? with
  | none => simp [gatesS]
  | some t => exact h t (List.mem_of_getElem? hq)

theorem gateS_gates {S : Finset (Sk)} {W : List (Bool ⊕ (Bool × Sk))} (h : Cov S W) (g : Gate) :
    ∃ S' : Finset (Sk), S'.card ≤ S.card + (if (g.inputs.length == 2) = true then 1 else 0) ∧
      S ⊆ S' ∧ gatesS (gateS W g) ⊆ S' := by
  obtain ⟨op, ins⟩ := g
  have h0 := cov_getD h
  match ins with
  | [] => exact ⟨S, by simp, subset_refl _, by simp [gateS, gatesS]⟩
  | [a] =>
    refine ⟨S, by simp, subset_refl _, ?_⟩
    intro x hx
    simp only [gateS] at hx
    rcases mk_gates _ _ _ x hx with h1 | h1 | ⟨-, h1, -⟩
    · exact h0 a h1
    · simp [gatesS] at h1
    · exact absurd trivial h1
  | [a, b] =>
    refine ⟨insert (und (lf 0) (gateS W ⟨op, [a, b]⟩)) S, ?_, Finset.subset_insert _ _, ?_⟩
    · have := Finset.card_insert_le (und (lf 0) (gateS W ⟨op, [a, b]⟩)) S
      simpa using this
    · intro x hx
      simp only [gateS] at hx ⊢
      rcases mk_gates _ _ _ x hx with h1 | h1 | ⟨-, -, -, -, h1⟩
      · exact Finset.mem_insert_of_mem (h0 a h1)
      · exact Finset.mem_insert_of_mem (h0 b h1)
      · rw [h1]
        simp [und]
  | _ :: _ :: _ :: _ => exact ⟨S, by simp, subset_refl _, by simp [gateS, gatesS]⟩

theorem wiresS_cov (gs : List Gate) : ∀ (W : List (Bool ⊕ (Bool × Sk))) (S : Finset (Sk)),
    Cov S W → ∃ S' : Finset (Sk),
      S'.card ≤ S.card + gs.countP (fun g => g.inputs.length == 2) ∧ Cov S' (wiresS gs W) := by
  induction gs with
  | nil => intro W S h; exact ⟨S, by simp, h⟩
  | cons g gs ih =>
    intro W S h
    obtain ⟨S1, hc1, hsub, hg⟩ := gateS_gates h g
    have hc : Cov S1 (W ++ [gateS W g]) := by
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact (h t ht).trans hsub
      · rw [List.mem_singleton.mp ht]; exact hg
    obtain ⟨S', hS', hcov⟩ := ih (W ++ [gateS W g]) _ hc
    refine ⟨S', ?_, hcov⟩
    rw [List.countP_cons]
    omega

theorem conv (m : ℕ) (C : Circuit) (hF : ∀ g ∈ C.gates, g.inputs.length ≤ 2) :
    ∃ σ : Bool ⊕ (Bool × Sk),
      (gatesS σ).card ≤ C.gates.countP (fun g => g.inputs.length == 2) ∧
      ∀ x : List Bool, x.length = m → evalS (fun i => x.getD i false) σ = C.eval x := by
  let W0 : List (Bool ⊕ (Bool × Sk)) := (List.range m).map (fun i => Sum.inr (false, lf i))
  refine ⟨(wiresS C.gates W0).getD C.output (Sum.inl false), ?_, ?_⟩
  · obtain ⟨S, hS, hcov⟩ := wiresS_cov C.gates W0 ∅ (by
      intro t ht
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
      simp [gatesS, gates])
    have := Finset.card_le_card (cov_getD hcov C.output)
    simp only [Finset.card_empty, zero_add] at hS
    exact this.trans hS
  · intro x hx
    have h0 : W0.map (evalS fun i => x.getD i false) = x := by
      apply List.ext_getElem
      · simp [W0, hx]
      · intro i h1 h2
        simp [W0, evalS, eval, h2]
    have := wiresS_eval (fun i => x.getD i false) C.gates hF W0
    rw [h0] at this
    unfold Circuit.eval Circuit.wires
    rw [← this, getD_map_evalS]

namespace T


noncomputable def subs : Sk → Finset (Sk)
  | lf i => {lf i}
  | nd f a b => insert (nd f a b) (subs a ∪ subs b)

theorem subs_self (t : Sk) : t ∈ subs t := by
  cases t <;> simp [subs]

theorem subs_sz {x : Sk} : ∀ {s : Sk}, x ∈ subs s → x = s ∨ sz x < sz s := by
  intro s
  induction s with
  | lf j =>
    intro h
    left
    simpa [subs] using h
  | nd f a b iha ihb =>
    intro h
    simp only [subs, Finset.mem_insert, Finset.mem_union] at h
    rcases h with h | h | h
    · left
      exact h
    · right
      rcases iha h with h1 | h1
      · subst h1
        simp only [sz]
        omega
      · simp only [sz]
        omega
    · right
      rcases ihb h with h1 | h1
      · subst h1
        simp only [sz]
        omega
      · simp only [sz]
        omega

theorem subs_trans {x s : Sk} (hx : x ∈ subs s) : ∀ {u : Sk}, s ∈ subs u → x ∈ subs u := by
  intro u
  induction u with
  | lf j =>
    intro h
    simp only [subs, Finset.mem_singleton] at h
    subst h
    exact hx
  | nd f a b iha ihb =>
    intro h
    simp only [subs, Finset.mem_insert, Finset.mem_union] at h
    rcases h with h | h | h
    · subst h
      exact hx
    · simp only [subs, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inl (iha h))
    · simp only [subs, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inr (ihb h))

theorem kid_subs {f : ℕ} {a b s : Sk} (h : nd f a b ∈ subs s) :
    a ∈ subs s ∧ b ∈ subs s :=
  ⟨subs_trans (by simp [subs, subs_self]) h, subs_trans (by simp [subs, subs_self]) h⟩

theorem leaves_subs {x : Sk} : ∀ {s : Sk}, x ∈ subs s → leaves x ⊆ leaves s := by
  intro s
  induction s with
  | lf j =>
    intro h
    simp only [subs, Finset.mem_singleton] at h
    subst h
    exact subset_refl _
  | nd f a b iha ihb =>
    intro h
    simp only [subs, Finset.mem_insert, Finset.mem_union] at h
    rcases h with h | h | h
    · subst h
      exact subset_refl _
    · exact (iha h).trans (by simp [leaves])
    · exact (ihb h).trans (by simp [leaves])

theorem leaf_subs (i : ℕ) : ∀ s : Sk, i ∈ leaves s → lf i ∈ subs s := by
  intro s
  induction s with
  | lf j =>
    intro h
    simp only [leaves, Finset.mem_singleton] at h
    subst h
    exact subs_self _
  | nd f a b iha ihb =>
    intro h
    simp only [leaves, Finset.mem_union] at h
    simp only [subs, Finset.mem_insert, Finset.mem_union]
    rcases h with h | h
    · exact Or.inr (Or.inl (iha h))
    · exact Or.inr (Or.inr (ihb h))

theorem parent {x : Sk} : ∀ {s : Sk}, x ∈ subs s → x ≠ s →
    ∃ f a b, nd f a b ∈ subs s ∧ (a = x ∨ b = x) := by
  intro s
  induction s with
  | lf j =>
    intro h hne
    simp only [subs, Finset.mem_singleton] at h
    exact absurd h hne
  | nd f a b iha ihb =>
    intro h hne
    simp only [subs, Finset.mem_insert, Finset.mem_union] at h
    rcases h with h | h | h
    · exact absurd h hne
    · by_cases hxa : x = a
      · exact ⟨f, a, b, subs_self _, Or.inl hxa.symm⟩
      · obtain ⟨f', p, q, hg, hpq⟩ := iha h hxa
        exact ⟨f', p, q, by simp [subs, hg], hpq⟩
    · by_cases hxb : x = b
      · exact ⟨f, a, b, subs_self _, Or.inr hxb.symm⟩
      · obtain ⟨f', p, q, hg, hpq⟩ := ihb h hxb
        exact ⟨f', p, q, by simp [subs, hg], hpq⟩

theorem not_sub_left {f : ℕ} {a b : Sk} : nd f a b ∉ subs a := by
  intro h
  rcases subs_sz h with q | q
  · have := congrArg sz q
    simp only [sz] at this
    omega
  · simp only [sz] at q
    omega

theorem not_sub_right {f : ℕ} {a b : Sk} : nd f a b ∉ subs b := by
  intro h
  rcases subs_sz h with q | q
  · have := congrArg sz q
    simp only [sz] at this
    omega
  · simp only [sz] at q
    omega

noncomputable def isRd (x : Sk) : Sk → ℕ
  | lf _ => 0
  | nd _ a b => (if a = x then 1 else 0) + (if b = x then 1 else 0)

noncomputable def rc (t x : Sk) : ℕ := ∑ g ∈ subs t, isRd x g

theorem isRd_pos {x : Sk} {f : ℕ} {a b : Sk} (h : a = x ∨ b = x) :
    0 < isRd x (nd f a b) := by
  simp only [isRd]
  rcases h with h | h
  · subst h
    simp
  · subst h
    simp

theorem rc_uniq {t x g g' : Sk} (h1 : rc t x = 1) (hg : g ∈ subs t) (hg' : g' ∈ subs t)
    (h : 0 < isRd x g) (h' : 0 < isRd x g') : g = g' := by
  by_contra hne
  have e := Finset.add_sum_erase (subs t) (fun g => isRd x g) hg
  have h2 : isRd x g' ≤ ∑ y ∈ (subs t).erase g, isRd x y :=
    Finset.single_le_sum (f := fun y => isRd x y) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.2 ⟨fun q => hne q.symm, hg'⟩)
  unfold rc at h1
  omega

theorem rc_pos {t x g : Sk} (hg : g ∈ subs t) (h : 0 < isRd x g) : 0 < rc t x :=
  lt_of_lt_of_le h (Finset.single_le_sum (f := fun y => isRd x y) (fun _ _ => Nat.zero_le _) hg)

def cd (isCode : ℕ → Prop) (x : Sk) : Prop := ∃ j ∈ leaves x, isCode j

noncomputable def own (t : Sk) (isRow isCode : ℕ → Prop) : Sk → Finset ℕ
  | lf j => if isRow j then {j} else ∅
  | nd _ a b => if (cd isCode a ∧ cd isCode b) then ∅ else
      (if rc t a = 1 then own t isRow isCode a else ∅) ∪
        (if rc t b = 1 then own t isRow isCode b else ∅)

def Dom (t : Sk) (i0 : ℕ) (x : Sk) : Prop :=
  ∀ f a b, nd f a b ∈ subs t → ∀ a', (a' = a ∨ a' = b) → i0 ∈ leaves a' →
    x ∈ subs a' ∨ nd f a b ∈ subs x

theorem dom_step {t : Sk} {i0 : ℕ} {c x : Sk} (hx : x ∈ subs t) (hk : 0 < isRd c x)
    (hc1 : rc t c = 1) (hcx : c ∈ subs x) (hd : Dom t i0 c) : Dom t i0 x := by
  intro f a b hs a' ha' hi
  rcases hd f a b hs a' ha' hi with h | h
  · by_cases hca : c = a'
    · right
      have hrd : 0 < isRd c (nd f a b) := isRd_pos (by
        rcases ha' with q | q
        · exact Or.inl (q ▸ hca.symm)
        · exact Or.inr (q ▸ hca.symm))
      rw [rc_uniq hc1 hs hx hrd hk]
      exact subs_self _
    · left
      obtain ⟨f', p, q, hg, hpq⟩ := parent h hca
      have hat : a' ∈ subs t := by
        rcases ha' with q' | q'
        · rw [q']
          exact (kid_subs hs).1
        · rw [q']
          exact (kid_subs hs).2
      have hgt := subs_trans hg hat
      rw [← rc_uniq hc1 hgt hx (isRd_pos hpq) hk]
      exact hg
  · exact Or.inr (subs_trans h hcx)

theorem dom_own {t : Sk} {isRow isCode : ℕ → Prop} {i0 : ℕ} :
    ∀ x : Sk, x ∈ subs t → i0 ∈ own t isRow isCode x → Dom t i0 x := by
  intro x
  induction x with
  | lf j =>
    intro _ hi
    simp only [own] at hi
    split_ifs at hi with hr
    · rw [Finset.mem_singleton] at hi
      subst hi
      intro f a b _ a' _ hl
      exact Or.inl (leaf_subs _ _ hl)
    · simp at hi
  | nd g c d ihc ihd =>
    intro hx hi
    simp only [own] at hi
    split_ifs at hi with hb h1 h2 h2
    · simp at hi
    · rcases Finset.mem_union.1 hi with h | h
      · exact dom_step hx (isRd_pos (Or.inl rfl)) h1 (by simp [subs, subs_self]) (ihc (kid_subs hx).1 h)
      · exact dom_step hx (isRd_pos (Or.inr rfl)) h2 (by simp [subs, subs_self]) (ihd (kid_subs hx).2 h)
    · rcases Finset.mem_union.1 hi with h | h
      · exact dom_step hx (isRd_pos (Or.inl rfl)) h1 (by simp [subs, subs_self]) (ihc (kid_subs hx).1 h)
      · simp at h
    · rcases Finset.mem_union.1 hi with h | h
      · simp at h
      · exact dom_step hx (isRd_pos (Or.inr rfl)) h2 (by simp [subs, subs_self]) (ihd (kid_subs hx).2 h)
    · simp at hi

noncomputable def evalO (τ : Sk) (v : Bool) (e : ℕ → Bool) : Sk → Bool
  | lf j => if lf j = τ then v else e j
  | nd f a b => if nd f a b = τ then v else unpack f (evalO τ v e a) (evalO τ v e b)

theorem evalO_self (τ : Sk) (e : ℕ → Bool) : ∀ s : Sk, evalO τ (eval e τ) e s = eval e s := by
  intro s
  induction s with
  | lf j =>
    simp only [evalO]
    split_ifs with h
    · rw [← h]
    · rfl
  | nd f a b iha ihb =>
    simp only [evalO]
    split_ifs with h
    · rw [← h]
    · rw [iha, ihb]
      rfl

theorem evalO_dom {t τ : Sk} {i0 : ℕ} (hd : Dom t i0 τ) (e1 e0 : ℕ → Bool)
    (he : ∀ j, j ≠ i0 → e1 j = e0 j) :
    ∀ s : Sk, s ∈ subs t → (τ ∈ subs s ∨ i0 ∉ leaves s) →
      eval e1 s = evalO τ (eval e1 τ) e0 s := by
  intro s
  induction s with
  | lf j =>
    intro _ hp
    simp only [evalO]
    split_ifs with h
    · rw [← h]
    · simp only [eval]
      apply he
      rintro rfl
      rcases hp with hp | hp
      · simp only [subs, Finset.mem_singleton] at hp
        exact h hp.symm
      · simp [leaves] at hp
  | nd f a b iha ihb =>
    intro hs hp
    simp only [evalO]
    split_ifs with h
    · rw [← h]
    · have key : ∀ a', (a' = a ∨ a' = b) → (τ ∈ subs a' ∨ i0 ∉ leaves a') := by
        intro a' ha'
        by_cases hi : i0 ∈ leaves a'
        · rcases hd f a b hs a' ha' hi with h1 | h1
          · exact Or.inl h1
          · exfalso
            rcases hp with hp | hp
            · rcases subs_sz h1 with q | q
              · exact h q
              · rcases subs_sz hp with q' | q'
                · exact h q'.symm
                · omega
            · apply hp
              rcases ha' with q | q
              · subst q
                simp [leaves, hi]
              · subst q
                simp [leaves, hi]
        · exact Or.inr hi
      simp only [eval]
      rw [iha (kid_subs hs).1 (key a (Or.inl rfl)), ihb (kid_subs hs).2 (key b (Or.inr rfl))]

end T

namespace T


noncomputable def chf (t : Sk) (isCode : ℕ → Prop) (e : ℕ → Bool) : Sk → Bool → Bool
  | lf j => fun v => if isCode j then v else e j
  | nd f a b => fun v =>
      if cd isCode a then
        (if cd isCode b then v
          else unpack f (if rc t a = 1 then chf t isCode e a v else v) (eval e b))
      else
        (if cd isCode b then unpack f (eval e a) (if rc t b = 1 then chf t isCode e b v else v)
          else unpack f (eval e a) (eval e b))

noncomputable def bval (t : Sk) (isCode : ℕ → Prop) (e : ℕ → Bool) : Sk → Bool
  | lf j => e j
  | nd f a b =>
      if cd isCode a then
        (if cd isCode b then eval e (nd f a b)
          else (if rc t a = 1 then bval t isCode e a else eval e a))
      else
        (if cd isCode b then (if rc t b = 1 then bval t isCode e b else eval e b)
          else false)

theorem chf_bval (t : Sk) (isCode : ℕ → Prop) (e : ℕ → Bool) :
    ∀ x : Sk, chf t isCode e x (bval t isCode e x) = eval e x := by
  intro x
  induction x with
  | lf j =>
    simp only [chf, bval, eval]
    split_ifs <;> rfl
  | nd f a b iha ihb =>
    simp only [chf, bval]
    by_cases h1 : cd isCode a
    · by_cases h2 : cd isCode b
      · simp only [h1, h2, ite_true]
      · simp only [h1, h2, ite_true, ite_false]
        by_cases hr : rc t a = 1
        · simp only [hr, ite_true, iha, eval]
        · simp only [hr, ite_false, eval]
    · by_cases h2 : cd isCode b
      · simp only [h1, h2, ite_true, ite_false]
        by_cases hr : rc t b = 1
        · simp only [hr, ite_true, ihb, eval]
        · simp only [hr, ite_false, eval]
      · simp only [h1, h2, ite_false, eval]

theorem chf_congr (t : Sk) (isCode : ℕ → Prop) (e e' : ℕ → Bool) :
    ∀ x : Sk, (∀ j ∈ leaves x, ¬ isCode j → e j = e' j) →
      chf t isCode e x = chf t isCode e' x := by
  intro x
  induction x with
  | lf j =>
    intro h
    funext v
    simp only [chf]
    split_ifs with hc
    · rfl
    · exact h j (by simp [leaves]) hc
  | nd f a b iha ihb =>
    intro h
    funext v
    have ha := iha (fun j hj => h j (by simp [leaves, hj]))
    have hb := ihb (fun j hj => h j (by simp [leaves, hj]))
    have ea : ¬ cd isCode a → eval e a = eval e' a := fun hc =>
      eval_congr a e e' (fun j hj => h j (by simp [leaves, hj]) (fun hcj => hc ⟨j, hj, hcj⟩))
    have eb : ¬ cd isCode b → eval e b = eval e' b := fun hc =>
      eval_congr b e e' (fun j hj => h j (by simp [leaves, hj]) (fun hcj => hc ⟨j, hj, hcj⟩))
    simp only [chf]
    by_cases h1 : cd isCode a
    · by_cases h2 : cd isCode b
      · simp only [h1, h2, ite_true]
      · simp only [h1, h2, ite_true, ite_false, ha, eb h2]
    · by_cases h2 : cd isCode b
      · simp only [h1, h2, ite_true, ite_false, hb, ea h1]
      · simp only [h1, h2, ite_false, ea h1, eb h2]

theorem sep_left {t : Sk} {i0 : ℕ} {f : ℕ} {a b : Sk} (hx : nd f a b ∈ subs t)
    (hab : a ≠ b) (h1 : rc t b = 1) (hd : Dom t i0 b) : i0 ∉ leaves a := by
  intro hi
  rcases hd f a b hx a (Or.inl rfl) hi with h | h
  · obtain ⟨f', p, q, hg, hpq⟩ := parent h (fun q => hab q.symm)
    have hgt := subs_trans hg (kid_subs hx).1
    have := rc_uniq h1 hgt hx (isRd_pos hpq) (isRd_pos (Or.inr rfl))
    rw [this] at hg
    exact not_sub_left hg
  · exact not_sub_right h

theorem sep_right {t : Sk} {i0 : ℕ} {f : ℕ} {a b : Sk} (hx : nd f a b ∈ subs t)
    (hab : a ≠ b) (h1 : rc t a = 1) (hd : Dom t i0 a) : i0 ∉ leaves b := by
  intro hi
  rcases hd f a b hx b (Or.inr rfl) hi with h | h
  · obtain ⟨f', p, q, hg, hpq⟩ := parent h hab
    have hgt := subs_trans hg (kid_subs hx).2
    have := rc_uniq h1 hgt hx (isRd_pos hpq) (isRd_pos (Or.inl rfl))
    rw [this] at hg
    exact not_sub_right hg
  · exact not_sub_left h

theorem chf_hot {t : Sk} {isRow isCode : ℕ → Prop} {i0 : ℕ} (hrc : ¬ isCode i0)
    (e1 e0 : ℕ → Bool) (he : ∀ j, j ≠ i0 → e1 j = e0 j) :
    ∀ x : Sk, x ∈ subs t → (i0 ∈ own t isRow isCode x ∨ i0 ∉ leaves x) →
      eval e1 x = chf t isCode e1 x (bval t isCode e0 x) := by
  have cong : ∀ z : Sk, i0 ∉ leaves z → eval e1 z = eval e0 z := fun z hz =>
    eval_congr z e1 e0 (fun j hj => he j (fun q => hz (q ▸ hj)))
  intro x
  induction x with
  | lf j =>
    intro _ _
    simp only [eval, chf, bval]
    split_ifs with hc
    · exact he j (fun q => hrc (q ▸ hc))
    · rfl
  | nd f a b iha ihb =>
    intro hx hp
    have hka := (kid_subs hx).1
    have hkb := (kid_subs hx).2
    by_cases h1 : cd isCode a
    · by_cases h2 : cd isCode b
      · simp only [chf, bval, h1, h2, ite_true]
        have hn : i0 ∉ leaves (nd f a b) := by
          rcases hp with hp | hp
          · simp [own, h1, h2] at hp
          · exact hp
        exact cong _ hn
      · have hab : a ≠ b := fun q => h2 (q ▸ h1)
        have hcase : (i0 ∈ own t isRow isCode a ∧ rc t a = 1) ∨ i0 ∉ leaves a := by
          rcases hp with hp | hp
          · simp only [own, h2, and_false, ite_false, Finset.mem_union] at hp
            rcases hp with hp | hp
            · by_cases hr : rc t a = 1
              · simp only [hr, ite_true] at hp
                exact Or.inl ⟨hp, hr⟩
              · simp [hr] at hp
            · by_cases hr : rc t b = 1
              · simp only [hr, ite_true] at hp
                exact Or.inr (sep_left hx hab hr (dom_own b hkb hp))
              · simp [hr] at hp
          · exact Or.inr (fun q => hp (by simp [leaves, q]))
        simp only [chf, bval, h1, h2, ite_true, ite_false, eval]
        by_cases hr : rc t a = 1
        · simp only [hr, ite_true]
          rcases hcase with ⟨hq, _⟩ | hq
          · rw [← iha hka (Or.inl hq)]
          · rw [← iha hka (Or.inr hq)]
        · simp only [hr, ite_false]
          rcases hcase with ⟨_, hq⟩ | hq
          · exact absurd hq hr
          · rw [cong a hq]
    · by_cases h2 : cd isCode b
      · have hab : a ≠ b := fun q => h1 (q ▸ h2)
        have hcase : (i0 ∈ own t isRow isCode b ∧ rc t b = 1) ∨ i0 ∉ leaves b := by
          rcases hp with hp | hp
          · simp only [own, h1, false_and, ite_false, Finset.mem_union] at hp
            rcases hp with hp | hp
            · by_cases hr : rc t a = 1
              · simp only [hr, ite_true] at hp
                exact Or.inr (sep_right hx hab hr (dom_own a hka hp))
              · simp [hr] at hp
            · by_cases hr : rc t b = 1
              · simp only [hr, ite_true] at hp
                exact Or.inl ⟨hp, hr⟩
              · simp [hr] at hp
          · exact Or.inr (fun q => hp (by simp [leaves, q]))
        simp only [chf, bval, h1, h2, ite_true, ite_false, eval]
        by_cases hr : rc t b = 1
        · simp only [hr, ite_true]
          rcases hcase with ⟨hq, _⟩ | hq
          · rw [← ihb hkb (Or.inl hq)]
          · rw [← ihb hkb (Or.inr hq)]
        · simp only [hr, ite_false]
          rcases hcase with ⟨_, hq⟩ | hq
          · exact absurd hq hr
          · rw [cong b hq]
      · simp only [chf, h1, h2, ite_false, eval]

theorem pairBool : ∀ (c0f c0t cif cit cjf cjt : Bool),
    (∀ pf pt b : Bool,
      ¬ ((bif (bif b then cit else cif) then pt else pf) ≠ (bif (bif b then c0t else c0f) then pt else pf) ∧
        (bif (bif b then cjt else cjf) then pt else pf) ≠ (bif (bif b then c0t else c0f) then pt else pf))) ∨
    (∀ pf pt b : Bool,
      (bif (bif b then cit else cif) then pt else pf) ≠ (bif (bif b then c0t else c0f) then pt else pf) →
        (bif (bif b then cjt else cjf) then pt else pf) ≠ (bif (bif b then c0t else c0f) then pt else pf)) ∨
    (∀ pf pt b : Bool,
      (bif (bif b then cjt else cjf) then pt else pf) ≠ (bif (bif b then c0t else c0f) then pt else pf) →
        (bif (bif b then cit else cif) then pt else pf) ≠ (bif (bif b then c0t else c0f) then pt else pf)) := by
  intro c0f c0t cif cit cjf cjt
  cases c0f <;> cases c0t <;> cases cif <;> cases cit <;> cases cjf <;> cases cjt <;> decide

theorem evalO_bif (τ : Sk) (e : ℕ → Bool) (t : Sk) (χ : Bool → Bool) (b : Bool) :
    evalO τ (χ b) e t =
      bif (bif b then χ true else χ false) then evalO τ true e t else evalO τ false e t := by
  cases b
  · cases χ false <;> simp
  · cases χ true <;> simp

theorem pair_nest {Y : Type} {t τ : Sk} {isRow isCode : ℕ → Prop} (hτ : τ ∈ subs t)
    (e0 : Y → ℕ → Bool) (E : ℕ → Y → ℕ → Bool) (i j : ℕ)
    (hE2 : ∀ i y k, k ≠ i → E i y k = e0 y k)
    (hE1 : ∀ i y y' k, ¬ isCode k → E i y k = E i y' k)
    (h01 : ∀ y y' k, ¬ isCode k → e0 y k = e0 y' k)
    (hci : ¬ isCode i) (hcj : ¬ isCode j)
    (hi : i ∈ own t isRow isCode τ) (hj : j ∈ own t isRow isCode τ) :
    (∀ y, ¬ (eval (E i y) t ≠ eval (e0 y) t ∧ eval (E j y) t ≠ eval (e0 y) t)) ∨
    (∀ y, eval (E i y) t ≠ eval (e0 y) t → eval (E j y) t ≠ eval (e0 y) t) ∨
    (∀ y, eval (E j y) t ≠ eval (e0 y) t → eval (E i y) t ≠ eval (e0 y) t) := by
  by_cases hY : Nonempty Y
  · obtain ⟨y0⟩ := hY
    have key : ∀ (k : ℕ), ¬ isCode k → k ∈ own t isRow isCode τ → ∀ y,
        eval (E k y) t = evalO τ (chf t isCode (E k y0) τ (bval t isCode (e0 y) τ)) (e0 y) t := by
      intro k hck hk y
      rw [evalO_dom (dom_own τ hτ hk) (E k y) (e0 y) (hE2 k y) t (subs_self t) (Or.inl hτ),
        chf_hot hck (E k y) (e0 y) (hE2 k y) τ hτ (Or.inl hk),
        chf_congr t isCode (E k y) (E k y0) τ (fun q _ hq => hE1 k y y0 q hq)]
    have key0 : ∀ y, eval (e0 y) t =
        evalO τ (chf t isCode (e0 y0) τ (bval t isCode (e0 y) τ)) (e0 y) t := by
      intro y
      rw [← chf_congr t isCode (e0 y) (e0 y0) τ (fun q _ hq => h01 y y0 q hq), chf_bval, evalO_self]
    have pb := pairBool (chf t isCode (e0 y0) τ false) (chf t isCode (e0 y0) τ true)
      (chf t isCode (E i y0) τ false) (chf t isCode (E i y0) τ true)
      (chf t isCode (E j y0) τ false) (chf t isCode (E j y0) τ true)
    rcases pb with h | h | h
    · left
      intro y
      rw [key i hci hi y, key j hcj hj y, key0 y, evalO_bif, evalO_bif, evalO_bif]
      exact h _ _ _
    · right
      left
      intro y
      rw [key i hci hi y, key j hcj hj y, key0 y, evalO_bif, evalO_bif, evalO_bif]
      exact h _ _ _
    · right
      right
      intro y
      rw [key i hci hi y, key j hcj hj y, key0 y, evalO_bif, evalO_bif, evalO_bif]
      exact h _ _ _
  · left
    intro y
    exact absurd ⟨y⟩ hY

end T

namespace T


theorem triBool : ∀ (cif cit cjf cjt ckf ckt : Bool), ∃ β1 β2 : Bool, ∀ pf pt b : Bool,
    ¬ (((bif (bif b then cit else cif) then pt else pf) !=
          (bif (bif b then cjt else cjf) then pt else pf)) = β1 ∧
        ((bif (bif b then cit else cif) then pt else pf) !=
          (bif (bif b then ckt else ckf) then pt else pf)) = β2) := by
  intro cif cit cjf cjt ckf ckt
  cases cif <;> cases cit <;> cases cjf <;> cases cjt <;> cases ckf <;> cases ckt <;> decide

theorem tri_miss {Y : Type} {t τ : Sk} {isRow isCode : ℕ → Prop} (hτ : τ ∈ subs t)
    (e0 : Y → ℕ → Bool) (E : ℕ → Y → ℕ → Bool) (i j k : ℕ)
    (hE2 : ∀ i y k, k ≠ i → E i y k = e0 y k)
    (hE1 : ∀ i y y' k, ¬ isCode k → E i y k = E i y' k)
    (hci : ¬ isCode i) (hcj : ¬ isCode j) (hck : ¬ isCode k)
    (hi : i ∈ own t isRow isCode τ) (hj : j ∈ own t isRow isCode τ) (hk : k ∈ own t isRow isCode τ) :
    ∃ β1 β2 : Bool, ∀ y, ¬ ((eval (E i y) t != eval (E j y) t) = β1 ∧
      (eval (E i y) t != eval (E k y) t) = β2) := by
  by_cases hY : Nonempty Y
  · obtain ⟨y0⟩ := hY
    have key : ∀ (q : ℕ), ¬ isCode q → q ∈ own t isRow isCode τ → ∀ y,
        eval (E q y) t = evalO τ (chf t isCode (E q y0) τ (bval t isCode (e0 y) τ)) (e0 y) t := by
      intro q hcq hq y
      rw [evalO_dom (dom_own τ hτ hq) (E q y) (e0 y) (hE2 q y) t (subs_self t) (Or.inl hτ),
        chf_hot hcq (E q y) (e0 y) (hE2 q y) τ hτ (Or.inl hq),
        chf_congr t isCode (E q y) (E q y0) τ (fun z _ hz => hE1 q y y0 z hz)]
    obtain ⟨β1, β2, h⟩ := triBool
      (chf t isCode (E i y0) τ false) (chf t isCode (E i y0) τ true)
      (chf t isCode (E j y0) τ false) (chf t isCode (E j y0) τ true)
      (chf t isCode (E k y0) τ false) (chf t isCode (E k y0) τ true)
    refine ⟨β1, β2, fun y => ?_⟩
    rw [key i hci hi y, key j hcj hj y, key k hck hk y, evalO_bif, evalO_bif, evalO_bif]
    exact h _ _ _
  · exact ⟨false, false, fun y => absurd ⟨y⟩ hY⟩

end T

namespace T


def isG : Sk → Prop
  | lf _ => False
  | nd _ _ _ => True

def br (isCode : ℕ → Prop) : Sk → Prop
  | lf _ => False
  | nd _ a b => cd isCode a ∧ cd isCode b

def cleaf (isCode : ℕ → Prop) : Sk → Prop
  | lf j => isCode j
  | nd _ _ _ => False

noncomputable def cnt (X : Finset (Sk)) : Sk → ℕ
  | lf _ => 0
  | nd _ a b => (if a ∈ X then 1 else 0) + (if b ∈ X then 1 else 0)

theorem swap (t : Sk) (X : Finset (Sk)) : ∑ x ∈ X, rc t x = ∑ g ∈ subs t, cnt X g := by
  unfold rc
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  cases g with
  | lf j => simp [isRd, cnt]
  | nd f a b =>
    simp only [isRd, cnt]
    rw [Finset.sum_add_distrib]
    simp

noncomputable def lw (t : Sk) (isRow : ℕ → Prop) : Sk → ℕ
  | lf i => if isRow i then (if rc t (lf i) = 1 then 1 else 2) else 0
  | nd _ _ _ => 0

noncomputable def rho (t : Sk) (isCode : ℕ → Prop) : Sk → ℕ
  | lf i => if isCode i then rc t (lf i) else 0
  | nd f a b => rc t (nd f a b)

theorem rc_ge1 {t x : Sk} (hx : x ∈ subs t) (hne : x ≠ t) : 1 ≤ rc t x := by
  obtain ⟨f, a, b, hg, hab⟩ := parent hx hne
  exact rc_pos hg (isRd_pos hab)

theorem subs_gates {x : Sk} : ∀ {s : Sk}, x ∈ subs s → isG x → x ∈ gates s := by
  intro s
  induction s with
  | lf j =>
    intro h hG
    simp only [subs, Finset.mem_singleton] at h
    subst h
    exact absurd hG (by simp [isG])
  | nd f a b iha ihb =>
    intro h hG
    simp only [subs, Finset.mem_insert, Finset.mem_union] at h
    simp only [gates, Finset.mem_insert, Finset.mem_union]
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (iha h hG))
    · exact Or.inr (Or.inr (ihb h hG))

theorem count_a (t : Sk) (isRow isCode : ℕ → Prop) (ht : isG t) (hRC : ∀ i, isRow i → ¬ isCode i) :
    ∑ x ∈ subs t, lw t isRow x + ∑ x ∈ subs t, rho t isCode x ≤ 2 * ((subs t).filter isG).card := by
  have h1 : ∑ x ∈ subs t, rc t x = 2 * ((subs t).filter isG).card := by
    rw [swap, Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun g hg => ?_)
    cases g with
    | lf j => simp [cnt, isG]
    | nd f a b => simp [cnt, isG, (kid_subs hg).1, (kid_subs hg).2]
  rw [← h1, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun x hx => ?_)
  cases x with
  | lf i =>
    have hne : lf i ≠ t := by
      intro q
      rw [← q] at ht
      exact ht
    have h2 := rc_ge1 hx hne
    by_cases hr : isRow i
    · have hc := hRC i hr
      simp only [lw, rho, hr, hc, ite_true, ite_false]
      split_ifs <;> omega
    · simp only [lw, rho, hr, ite_false]
      split_ifs <;> omega
  | nd f a b => simp [lw, rho]

theorem count_b (t : Sk) (isCode : ℕ → Prop) :
    ((subs t).filter isG).card + ((subs t).filter (br isCode)).card ≤ ∑ x ∈ subs t, rho t isCode x + 1 := by
  have hsw : ∑ x ∈ subs t, (if cd isCode x then rc t x else 0) =
      ∑ g ∈ subs t, cnt ((subs t).filter (cd isCode)) g := by
    rw [← swap, Finset.sum_filter]
  have p1 : ∀ x ∈ subs t, (if cd isCode x then rc t x else 0) +
      (if isG x ∧ ¬ cd isCode x ∧ x ≠ t then 1 else 0) ≤ rho t isCode x := by
    intro x hx
    cases x with
    | lf i =>
      have hcd : cd isCode (lf i) ↔ isCode i := by simp [cd, leaves]
      by_cases hc : isCode i
      · simp [rho, hcd, hc, isG]
      · simp [rho, hcd, hc, isG]
    | nd f a b =>
      by_cases hc : cd isCode (nd f a b)
      · simp [rho, hc]
      · by_cases ht : nd f a b = t
        · subst ht
          simp [rho, hc]
        · have := rc_ge1 hx ht
          simp [rho, hc, ht, isG]
          omega
  have p2 : ∀ g ∈ subs t, (if isG g then 1 else 0) + (if br isCode g then 1 else 0) ≤
      cnt ((subs t).filter (cd isCode)) g + (if isG g ∧ ¬ cd isCode g ∧ g ≠ t then 1 else 0) +
        (if g = t then 1 else 0) := by
    intro g hg
    cases g with
    | lf i => simp [isG, br, cnt]
    | nd f a b =>
      have hka := (kid_subs hg).1
      have hkb := (kid_subs hg).2
      have hcd : cd isCode (nd f a b) ↔ cd isCode a ∨ cd isCode b := by
        simp only [cd, leaves, Finset.mem_union]
        constructor
        · rintro ⟨j, hj | hj, hc⟩
          · exact Or.inl ⟨j, hj, hc⟩
          · exact Or.inr ⟨j, hj, hc⟩
        · rintro (⟨j, hj, hc⟩ | ⟨j, hj, hc⟩)
          · exact ⟨j, Or.inl hj, hc⟩
          · exact ⟨j, Or.inr hj, hc⟩
      by_cases h1 : cd isCode a <;> by_cases h2 : cd isCode b <;> by_cases h3 : nd f a b = t <;>
        simp [isG, br, cnt, hcd, h1, h2, h3, hka, hkb]
  have hone : ∑ g ∈ subs t, (if g = t then 1 else 0) = 1 := by
    rw [Finset.sum_ite_eq']
    simp [subs_self]
  have s1 := Finset.sum_le_sum p1
  have s2 := Finset.sum_le_sum p2
  rw [Finset.sum_add_distrib] at s1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hone, ← hsw] at s2
  rw [Finset.card_filter, Finset.card_filter]
  omega

theorem count_c (t : Sk) (isCode : ℕ → Prop) :
    ((subs t).filter isG).card + ((subs t).filter (fun g => isG g ∧ 2 ≤ rc t g)).card +
      ((subs t).filter (cleaf isCode)).card ≤ ∑ x ∈ subs t, rho t isCode x + 1 := by
  have p : ∀ x ∈ subs t, (if isG x then 1 else 0) + (if isG x ∧ 2 ≤ rc t x then 1 else 0) +
      (if cleaf isCode x then 1 else 0) ≤ rho t isCode x + (if x = t then 1 else 0) := by
    intro x hx
    cases x with
    | lf i =>
      by_cases hc : isCode i
      · by_cases ht : lf i = t
        · simp [isG, cleaf, rho, hc, ht]
        · have := rc_ge1 hx ht
          simp [isG, cleaf, rho, hc, ht]
          omega
      · simp [isG, cleaf, rho, hc]
    | nd f a b =>
      have e1 : (if isG (nd f a b) then 1 else 0) = 1 := by simp [isG]
      have e3 : (if cleaf isCode (nd f a b) then 1 else 0) = 0 := by simp [cleaf]
      by_cases h2 : 2 ≤ rc t (nd f a b)
      · have e2 : (if isG (nd f a b) ∧ 2 ≤ rc t (nd f a b) then 1 else 0) = 1 := by simp [isG, h2]
        rw [e1, e2, e3]
        simp only [rho]
        omega
      · have e2 : (if isG (nd f a b) ∧ 2 ≤ rc t (nd f a b) then 1 else 0) = 0 := by simp [isG, h2]
        rw [e1, e2, e3]
        simp only [rho]
        by_cases ht : nd f a b = t
        · have e4 : (if nd f a b = t then 1 else 0) = 1 := by simp [ht]
          rw [e4]
          omega
        · have := rc_ge1 hx ht
          omega
  have hone : ∑ g ∈ subs t, (if g = t then 1 else 0) = 1 := by
    rw [Finset.sum_ite_eq']
    simp [subs_self]
  have s := Finset.sum_le_sum p
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hone] at s
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  exact s

noncomputable def slots (t : Sk) (isCode : ℕ → Prop) : Finset (Sk) :=
  insert t ((((subs t).filter (br isCode)).biUnion kids) ∪
    (subs t).filter (fun g => isG g ∧ 2 ≤ rc t g))

theorem slots_card (t : Sk) (isCode : ℕ → Prop) :
    (slots t isCode).card ≤ 1 + 2 * ((subs t).filter (br isCode)).card +
      ((subs t).filter (fun g => isG g ∧ 2 ≤ rc t g)).card := by
  unfold slots
  refine (Finset.card_insert_le _ _).trans ?_
  have h1 := Finset.card_union_le (((subs t).filter (br isCode)).biUnion kids)
    ((subs t).filter (fun g => isG g ∧ 2 ≤ rc t g))
  have h2 : (((subs t).filter (br isCode)).biUnion kids).card ≤
      ((subs t).filter (br isCode)).card * 2 :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun p _ => kids_card p)
  omega

theorem cover {t : Sk} {isRow isCode : ℕ → Prop} {i : ℕ} (hr : isRow i) (h1 : rc t (lf i) = 1) :
    ∀ x : Sk, x ∈ subs t → i ∈ leaves x →
      ∃ τ, (τ = x ∨ τ ∈ slots t isCode) ∧ τ ∈ subs t ∧ i ∈ own t isRow isCode τ := by
  intro x
  induction x with
  | lf j =>
    intro hx hi
    simp only [leaves, Finset.mem_singleton] at hi
    subst hi
    exact ⟨lf i, Or.inl rfl, hx, by simp [own, hr]⟩
  | nd f a b iha ihb =>
    intro hx hi
    have step : ∀ c : Sk, (c = a ∨ c = b) →
        (∃ τ, (τ = c ∨ τ ∈ slots t isCode) ∧ τ ∈ subs t ∧ i ∈ own t isRow isCode τ) →
        ∃ τ, (τ = nd f a b ∨ τ ∈ slots t isCode) ∧ τ ∈ subs t ∧ i ∈ own t isRow isCode τ := by
      rintro c hc ⟨τ, hτ, hsub, hown⟩
      rcases hτ with hτ | hτ
      · subst hτ
        by_cases hb : cd isCode a ∧ cd isCode b
        · refine ⟨τ, Or.inr ?_, hsub, hown⟩
          unfold slots
          refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
          refine Finset.mem_biUnion.2 ⟨nd f a b, Finset.mem_filter.2 ⟨hx, hb⟩, ?_⟩
          rcases hc with q | q <;> simp [kids, q]
        · by_cases hr1 : rc t τ = 1
          · refine ⟨nd f a b, Or.inl rfl, hx, ?_⟩
            simp only [own, hb, ite_false, Finset.mem_union]
            rcases hc with q | q
            · left
              rw [← q]
              simp [hr1, hown]
            · right
              rw [← q]
              simp [hr1, hown]
          · refine ⟨τ, Or.inr ?_, hsub, hown⟩
            have hpos : 0 < rc t τ := rc_pos hx (isRd_pos (by
              rcases hc with q | q
              · exact Or.inl q.symm
              · exact Or.inr q.symm))
            have hG : isG τ := by
              cases τ with
              | lf j =>
                simp only [own] at hown
                split_ifs at hown with hj
                · rw [Finset.mem_singleton] at hown
                  subst hown
                  exact absurd h1 hr1
                · simp at hown
              | nd _ _ _ => trivial
            unfold slots
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_filter.2 ⟨hsub, hG, by omega⟩))
      · exact ⟨τ, Or.inr hτ, hsub, hown⟩
    simp only [leaves, Finset.mem_union] at hi
    rcases hi with hi | hi
    · exact step a (Or.inl rfl) (iha (kid_subs hx).1 hi)
    · exact step b (Or.inr rfl) (ihb (kid_subs hx).2 hi)

end T

namespace T


theorem count_b2 (t : Sk) (isCode : ℕ → Prop) :
    ((subs t).filter isG).card + ((subs t).filter (br isCode)).card +
      (if cd isCode t then 1 else 0) ≤ ∑ x ∈ subs t, rho t isCode x + 1 := by
  have hsw : ∑ x ∈ subs t, (if cd isCode x then rc t x else 0) =
      ∑ g ∈ subs t, cnt ((subs t).filter (cd isCode)) g := by
    rw [← swap, Finset.sum_filter]
  have p1 : ∀ x ∈ subs t, (if cd isCode x then rc t x else 0) +
      (if isG x ∧ ¬ cd isCode x ∧ x ≠ t then 1 else 0) ≤ rho t isCode x := by
    intro x hx
    cases x with
    | lf i =>
      have hcd : cd isCode (lf i) ↔ isCode i := by simp [cd, leaves]
      by_cases hc : isCode i
      · simp [rho, hcd, hc, isG]
      · simp [rho, hcd, hc, isG]
    | nd f a b =>
      by_cases hc : cd isCode (nd f a b)
      · simp [rho, hc]
      · by_cases ht : nd f a b = t
        · subst ht
          simp [rho, hc]
        · have := rc_ge1 hx ht
          simp [rho, hc, ht, isG]
          omega
  have p2 : ∀ g ∈ subs t, (if isG g then 1 else 0) + (if br isCode g then 1 else 0) +
      (if g = t ∧ cd isCode g then 1 else 0) ≤
      cnt ((subs t).filter (cd isCode)) g + (if isG g ∧ ¬ cd isCode g ∧ g ≠ t then 1 else 0) +
        (if g = t then 1 else 0) := by
    intro g hg
    cases g with
    | lf i =>
      by_cases h3 : lf i = t
      · subst h3
        by_cases h4 : cd isCode (lf i) <;> simp [isG, br, cnt, h4]
      · simp [isG, br, cnt, h3]
    | nd f a b =>
      have hka := (kid_subs hg).1
      have hkb := (kid_subs hg).2
      have hcd : cd isCode (nd f a b) ↔ cd isCode a ∨ cd isCode b := by
        simp only [cd, leaves, Finset.mem_union]
        constructor
        · rintro ⟨j, hj | hj, hc⟩
          · exact Or.inl ⟨j, hj, hc⟩
          · exact Or.inr ⟨j, hj, hc⟩
        · rintro (⟨j, hj, hc⟩ | ⟨j, hj, hc⟩)
          · exact ⟨j, Or.inl hj, hc⟩
          · exact ⟨j, Or.inr hj, hc⟩
      by_cases h3 : nd f a b = t
      · subst h3
        by_cases h1 : cd isCode a <;> by_cases h2 : cd isCode b <;>
          simp [isG, br, cnt, hcd, h1, h2, hka, hkb]
      · by_cases h1 : cd isCode a <;> by_cases h2 : cd isCode b <;>
          simp [isG, br, cnt, hcd, h1, h2, h3, hka, hkb]
  have hone : ∑ g ∈ subs t, (if g = t then 1 else 0) = 1 := by
    rw [Finset.sum_ite_eq']
    simp [subs_self]
  have htwo : ∑ g ∈ subs t, (if g = t ∧ cd isCode g then 1 else 0) = (if cd isCode t then 1 else 0) := by
    have : ∀ g ∈ subs t, (if g = t ∧ cd isCode g then 1 else 0) =
        (if g = t then (if cd isCode t then 1 else 0) else 0) := by
      intro g _
      by_cases h : g = t
      · subst h
        simp
      · simp [h]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
    simp [subs_self]
  have s1 := Finset.sum_le_sum p1
  have s2 := Finset.sum_le_sum p2
  rw [Finset.sum_add_distrib] at s1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    hone, htwo, ← hsw] at s2
  rw [Finset.card_filter, Finset.card_filter]
  omega

end T

open T

def EU (n p : ℕ) (u : ℕ) (cw : Fin p → Bool) : ℕ → Bool :=
  fun j => if j < n then decide (j = u) else if h : j - n < p then cw ⟨j - n, h⟩ else false

def E0 (n p : ℕ) (cw : Fin p → Bool) : ℕ → Bool :=
  fun j => if j < n then false else if h : j - n < p then cw ⟨j - n, h⟩ else false

theorem env_eq (n p : ℕ) (u : Fin n) (cw : Fin p → Bool) (j : ℕ) :
    (List.ofFn (fun i : Fin n => decide (i = u)) ++ List.ofFn cw).getD j false = EU n p u.val cw j := by
  unfold EU
  simp only [List.getD_eq_getElem?_getD]
  by_cases hj : j < n
  · rw [List.getElem?_append_left (by simpa using hj), List.getElem?_ofFn]
    simp [hj, Fin.ext_iff]
  · rw [List.getElem?_append_right (by simpa using hj), List.getElem?_ofFn]
    simp only [List.length_ofFn]
    by_cases hq : j - n < p <;> simp [hj, hq]

theorem xor_ne (s a b : Bool) : (xor s a ≠ xor s b) ↔ a ≠ b := by
  cases s <;> cases a <;> cases b <;> simp

theorem xor_bne (s a b : Bool) : ((xor s a) != (xor s b)) = (a != b) := by
  cases s <;> cases a <;> cases b <;> rfl

theorem struct (n m p : ℕ) (code : Fin m → Fin p → Bool)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hC : ∀ gate ∈ C.gates, gate.inputs.length ≤ 2)
    (Tf : Fin n → Fin m → Bool)
    (hTf : ∀ u x, Tf u x =
      C.eval (List.ofFn (fun i : Fin n => decide (i = u)) ++ List.ofFn (code x))) :
    ∃ S : Finset (Fin p),
      (∀ x y : Fin m, (∀ i ∈ S, code x i = code y i) → ∀ u : Fin n, Tf u x = Tf u y) ∧
      (((∀ (u : Fin n) (x y : Fin m), Tf u x = Tf u y) ∧ S.card = 0) ∨
        ∃ (B : Fin m → Bool) (Ls Us Rs : Finset (Fin n)) (slot : Fin n → Sk) (Sl : Finset (Sk)),
          n ≤ Ls.card + Us.card + Rs.card ∧ Disjoint Ls Us ∧ (∀ i ∈ Ls, slot i ∈ Sl) ∧
          (∀ i ∈ Us, ∀ x, Tf i x = B x) ∧
          (∀ i ∈ Ls, ∀ j ∈ Ls, i ≠ j → slot i = slot j →
            ((∀ x, ¬ (Tf i x ≠ B x ∧ Tf j x ≠ B x)) ∨ (∀ x, Tf i x ≠ B x → Tf j x ≠ B x) ∨
              (∀ x, Tf j x ≠ B x → Tf i x ≠ B x))) ∧
          (∀ i ∈ Ls, ∀ j ∈ Ls, ∀ k ∈ Ls, slot i = slot j → slot i = slot k →
            ∃ β1 β2 : Bool, ∀ x, ¬ ((Tf i x != Tf j x) = β1 ∧ (Tf i x != Tf k x) = β2)) ∧
          3 * Ls.card + 4 * Rs.card + S.card + Sl.card ≤
            3 * C.gates.countP (fun gate => gate.inputs.length == 2) + 2) := by
  classical
  obtain ⟨σ, hσc, hσe⟩ := conv (n + p) C hC
  generalize C.gates.countP (fun gate => gate.inputs.length == 2) = b at hσc ⊢
  have hT' : ∀ (u : Fin n) (x : Fin m), Tf u x = evalS (EU n p u.val (code x)) σ := by
    intro u x
    rw [hTf, ← hσe _ (by simp)]
    congr 1
    funext j
    exact env_eq n p u (code x) j
  clear hTf hσe
  have hE2 : ∀ (i : ℕ) (y : Fin m) (k : ℕ), k ≠ i → EU n p i (code y) k = E0 n p (code y) k := by
    intro i y k hk
    unfold EU E0
    by_cases hkn : k < n <;> simp [hkn, hk]
  rcases σ with c | ⟨s, t⟩
  · refine ⟨∅, ?_, Or.inl ⟨?_, by simp⟩⟩
    · intro x y _ u
      rw [hT', hT']
      rfl
    · intro u x y
      rw [hT', hT']
      rfl
  · have hTt : ∀ u x, Tf u x = xor s (eval (EU n p u.val (code x)) t) := fun u x => by
      rw [hT']
      rfl
    have hbq : ((subs t).filter isG).card ≤ b :=
      (Finset.card_le_card (fun x hx =>
        subs_gates (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2)).trans hσc
    obtain ⟨S, hS⟩ : ∃ S : Finset (Fin p), S = Finset.univ.filter (fun j : Fin p => n + j.val ∈ leaves t) :=
      ⟨_, rfl⟩
    refine ⟨S, ?_, ?_⟩
    · intro x y hxy u
      rw [hTt, hTt]
      congr 1
      apply eval_congr
      intro k hk
      unfold EU
      by_cases hkn : k < n
      · simp [hkn]
      · by_cases hq : k - n < p
        · have hmem : (⟨k - n, hq⟩ : Fin p) ∈ S := by
            rw [hS]
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            have : n + (k - n) = k := by omega
            simpa [this] using hk
          simp [hkn, hq, hxy _ hmem]
        · simp [hkn, hq]
    · obtain ⟨isRow, hRow⟩ : ∃ isRow : ℕ → Prop, ∀ j, isRow j ↔ j < n := ⟨_, fun _ => Iff.rfl⟩
      obtain ⟨isCode, hCode⟩ : ∃ isCode : ℕ → Prop, ∀ j, isCode j ↔ (n ≤ j ∧ j < n + p) :=
        ⟨_, fun _ => Iff.rfl⟩
      have hRC : ∀ i, isRow i → ¬ isCode i := by
        intro i hi hc
        have := (hRow i).1 hi
        have := (hCode i).1 hc
        omega
      have hE1 : ∀ (i : ℕ) (y y' : Fin m) (k : ℕ), ¬ isCode k →
          EU n p i (code y) k = EU n p i (code y') k := by
        intro i y y' k hk
        unfold EU
        by_cases hkn : k < n
        · simp [hkn]
        · have : ¬ (k - n < p) := by
            intro hq
            exact hk ((hCode k).2 ⟨by omega, by omega⟩)
          simp [hkn, this]
      have h01 : ∀ (y y' : Fin m) (k : ℕ), ¬ isCode k → E0 n p (code y) k = E0 n p (code y') k := by
        intro y y' k hk
        unfold E0
        by_cases hkn : k < n
        · simp [hkn]
        · have : ¬ (k - n < p) := by
            intro hq
            exact hk ((hCode k).2 ⟨by omega, by omega⟩)
          simp [hkn, this]
      obtain ⟨B, hB⟩ : ∃ B : Fin m → Bool, ∀ y, B y = xor s (eval (E0 n p (code y)) t) :=
        ⟨_, fun _ => rfl⟩
      have hTB : ∀ u x, (Tf u x ≠ B x) ↔
          (eval (EU n p u.val (code x)) t ≠ eval (E0 n p (code x)) t) := fun u x => by
        rw [hTt, hB]
        exact xor_ne _ _ _
      by_cases hcd : cd isCode t
      · by_cases hG : isG t
        · right
          obtain ⟨Ls, hLs⟩ : ∃ Ls : Finset (Fin n), Ls = Finset.univ.filter
              (fun u : Fin n => u.val ∈ leaves t ∧ rc t (lf u.val) = 1) := ⟨_, rfl⟩
          obtain ⟨Us, hUs⟩ : ∃ Us : Finset (Fin n), Us = Finset.univ.filter
              (fun u : Fin n => u.val ∉ leaves t) := ⟨_, rfl⟩
          obtain ⟨Rs, hRs⟩ : ∃ Rs : Finset (Fin n), Rs = Finset.univ.filter
              (fun u : Fin n => u.val ∈ leaves t ∧ rc t (lf u.val) ≠ 1) := ⟨_, rfl⟩
          have hn : n ≤ Ls.card + Us.card + Rs.card := by
            have hsub : (Finset.univ : Finset (Fin n)) ⊆ Ls ∪ Us ∪ Rs := by
              intro u _
              rw [hLs, hUs, hRs]
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases h1 : u.val ∈ leaves t <;> by_cases h2 : rc t (lf u.val) = 1 <;> simp [h1, h2]
            have c1 := Finset.card_le_card hsub
            have c2 := Finset.card_union_le (Ls ∪ Us) Rs
            have c3 := Finset.card_union_le Ls Us
            rw [Finset.card_univ, Fintype.card_fin] at c1
            omega
          have hdisj : Disjoint Ls Us := by
            rw [Finset.disjoint_left]
            intro u h1 h2
            rw [hLs] at h1
            rw [hUs] at h2
            exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2.1
          have hdLR : Disjoint Ls Rs := by
            rw [Finset.disjoint_left]
            intro u h1 h2
            rw [hLs] at h1
            rw [hRs] at h2
            exact (Finset.mem_filter.1 h2).2.2 (Finset.mem_filter.1 h1).2.2
          have hcov : ∀ u : Fin n, u ∈ Ls → ∃ τ, τ ∈ slots t isCode ∧ τ ∈ subs t ∧
              u.val ∈ own t isRow isCode τ := by
            intro u hu
            rw [hLs] at hu
            obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hu
            obtain ⟨τ, q1, q2, q3⟩ := cover (isRow := isRow) (isCode := isCode)
              ((hRow _).2 u.isLt) h2 t (subs_self t) h1
            refine ⟨τ, ?_, q2, q3⟩
            rcases q1 with q | q
            · rw [q]
              unfold slots
              exact Finset.mem_insert_self _ _
            · exact q
          obtain ⟨slot, hslot⟩ : ∃ slot : Fin n → Sk, ∀ u ∈ Ls, slot u ∈ slots t isCode ∧
              slot u ∈ subs t ∧ u.val ∈ own t isRow isCode (slot u) := by
            refine ⟨fun u => if h : u ∈ Ls then Classical.choose (hcov u h) else t, ?_⟩
            intro u hu
            simp only [hu, dite_true]
            exact Classical.choose_spec (hcov u hu)
          have hU : ∀ i ∈ Us, ∀ x, Tf i x = B x := by
            intro i hi x
            rw [hUs] at hi
            have hni := (Finset.mem_filter.1 hi).2
            rw [hTt, hB]
            congr 1
            apply eval_congr
            intro k hk
            exact hE2 _ _ _ (fun q => hni (q ▸ hk))
          have hpair : ∀ i ∈ Ls, ∀ j ∈ Ls, i ≠ j → slot i = slot j →
              ((∀ x, ¬ (Tf i x ≠ B x ∧ Tf j x ≠ B x)) ∨ (∀ x, Tf i x ≠ B x → Tf j x ≠ B x) ∨
                (∀ x, Tf j x ≠ B x → Tf i x ≠ B x)) := by
            intro i hi j hj _ hs
            have hi' := hslot i hi
            have hj' := hslot j hj
            rw [← hs] at hj'
            have nci : ¬ isCode i.val := hRC _ ((hRow _).2 i.isLt)
            have ncj : ¬ isCode j.val := hRC _ ((hRow _).2 j.isLt)
            have := pair_nest (isRow := isRow) (isCode := isCode) hi'.2.1 (fun y => E0 n p (code y))
              (fun i y => EU n p i (code y)) i.val j.val hE2 hE1 h01 nci ncj hi'.2.2 hj'.2.2
            simp only [hTB]
            exact this
          have htri : ∀ i ∈ Ls, ∀ j ∈ Ls, ∀ k ∈ Ls, slot i = slot j → slot i = slot k →
              ∃ β1 β2 : Bool, ∀ x, ¬ ((Tf i x != Tf j x) = β1 ∧ (Tf i x != Tf k x) = β2) := by
            intro i hi j hj k hk hs1 hs2
            have hi' := hslot i hi
            have hj' := hslot j hj
            have hk' := hslot k hk
            rw [← hs1] at hj'
            rw [← hs2] at hk'
            have nci : ¬ isCode i.val := hRC _ ((hRow _).2 i.isLt)
            have ncj : ¬ isCode j.val := hRC _ ((hRow _).2 j.isLt)
            have nck : ¬ isCode k.val := hRC _ ((hRow _).2 k.isLt)
            obtain ⟨β1, β2, h⟩ := tri_miss (isRow := isRow) (isCode := isCode) hi'.2.1
              (fun y => E0 n p (code y)) (fun i y => EU n p i (code y)) i.val j.val k.val hE2 hE1
              nci ncj nck hi'.2.2 hj'.2.2 hk'.2.2
            refine ⟨β1, β2, fun x => ?_⟩
            rw [hTt, hTt, hTt, xor_bne, xor_bne]
            exact h x
          have ca := count_a t isRow isCode hG hRC
          have cb := count_b2 t isCode
          have hcd1 : (if cd isCode t then 1 else 0) = 1 := by simp [hcd]
          rw [hcd1] at cb
          have cc := count_c t isCode
          have sc := slots_card t isCode
          have hLw : Ls.card + 2 * Rs.card ≤ ∑ x ∈ subs t, lw t isRow x := by
            have e1 : ∑ u ∈ Ls, lw t isRow (lf u.val) = Ls.card := by
              rw [Finset.card_eq_sum_ones]
              refine Finset.sum_congr rfl (fun u hu => ?_)
              rw [hLs] at hu
              have := (Finset.mem_filter.1 hu).2.2
              simp [lw, (hRow _).2 u.isLt, this]
            have e2 : ∑ u ∈ Rs, lw t isRow (lf u.val) = 2 * Rs.card := by
              rw [Finset.card_eq_sum_ones, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun u hu => ?_)
              rw [hRs] at hu
              have := (Finset.mem_filter.1 hu).2.2
              simp [lw, (hRow _).2 u.isLt, this]
            have e3 := Finset.sum_union hdLR (f := fun u : Fin n => lw t isRow (lf u.val))
            have e4 : ∑ x ∈ (Ls ∪ Rs).image (fun u : Fin n => (lf u.val : Sk)), lw t isRow x =
                ∑ u ∈ Ls ∪ Rs, lw t isRow (lf u.val) := by
              rw [Finset.sum_image]
              intro a _ b _ h
              injection h with h
              exact Fin.ext h
            have e5 : ∑ x ∈ (Ls ∪ Rs).image (fun u : Fin n => (lf u.val : Sk)), lw t isRow x ≤
                ∑ x ∈ subs t, lw t isRow x := by
              refine Finset.sum_le_sum_of_subset ?_
              intro x hx
              obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
              apply leaf_subs
              rw [hLs, hRs] at hu
              rcases Finset.mem_union.1 hu with h | h
              · exact (Finset.mem_filter.1 h).2.1
              · exact (Finset.mem_filter.1 h).2.1
            omega
          have hP : S.card ≤ ((subs t).filter (cleaf isCode)).card := by
            refine Finset.card_le_card_of_injOn (fun j : Fin p => (lf (n + j.val) : Sk)) ?_ ?_
            · intro j hj
              rw [hS] at hj
              refine Finset.mem_filter.2 ⟨leaf_subs _ _ (Finset.mem_filter.1 hj).2, ?_⟩
              exact (hCode _).2 ⟨by omega, by have := j.isLt; omega⟩
            · intro a _ b _ h
              simp only at h
              injection h with h
              exact Fin.ext (by omega)
          have hcount : 3 * Ls.card + 4 * Rs.card + S.card + (slots t isCode).card ≤ 3 * b + 2 := by
            omega
          exact ⟨B, Ls, Us, Rs, slot, slots t isCode, hn, hdisj, fun i hi => (hslot i hi).1, hU,
            hpair, htri, hcount⟩
        · right
          cases t with
          | nd f a b => exact absurd trivial hG
          | lf j0 =>
            have hj0 : isCode j0 := by
              obtain ⟨j, hj, hc⟩ := hcd
              simp only [leaves, Finset.mem_singleton] at hj
              exact hj ▸ hc
            have hj0' := (hCode j0).1 hj0
            have hU : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ x, Tf i x = B x := by
              intro i _ x
              rw [hTt, hB]
              simp only [eval]
              rw [hE2 _ _ _ (fun q => by have := i.isLt; omega)]
            have hS1 : S.card ≤ 1 := by
              refine Finset.card_le_one.2 (fun a ha b hb => ?_)
              rw [hS] at ha hb
              have h1 := (Finset.mem_filter.1 ha).2
              have h2 := (Finset.mem_filter.1 hb).2
              simp only [leaves, Finset.mem_singleton] at h1 h2
              exact Fin.ext (by omega)
            refine ⟨B, ∅, Finset.univ, ∅, fun _ => lf j0, ∅, by simp, Finset.disjoint_empty_left _,
              by simp, hU, by simp, by simp, ?_⟩
            simp only [Finset.card_empty]
            omega
      · left
        refine ⟨?_, ?_⟩
        · intro u x y
          rw [hTt, hTt]
          congr 1
          apply eval_congr
          intro k hk
          exact hE1 _ _ _ _ (fun hc => hcd ⟨k, hk, hc⟩)
        · rw [Finset.card_eq_zero, hS, Finset.filter_eq_empty_iff]
          intro j _ hj
          exact hcd ⟨n + j.val, hj, (hCode _).2 ⟨by omega, by have := j.isLt; omega⟩⟩

theorem err_rows (n m : ℕ) (F T : Fin n → Fin m → Bool) :
    ((Finset.univ : Finset (Fin n × Fin m)).filter (fun z => T z.1 z.2 ≠ F z.1 z.2)).card =
      ∑ i : Fin n, ((Finset.univ : Finset (Fin m)).filter (fun x => T i x ≠ F i x)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun z : Fin n × Fin m => z.1)
    (t := (Finset.univ : Finset (Fin n))) (fun z _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.card_bij' (fun z _ => z.2) (fun x _ => (i, x)) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    obtain ⟨h1, h2⟩ := hz
    subst h2
    exact h1
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx, trivial⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨h1, h2⟩ := hz
    subst h2
    rfl
  · intro x hx
    rfl

theorem stepIP (N m d : ℕ) (G Tf : Fin N → Fin m → Bool) (B : Fin m → Bool)
    (Ls Us : Finset (Fin N)) (hLU : Disjoint Ls Us)
    (σ : Type) (slot : Fin N → σ) (Sl : Finset σ) (hslot : ∀ i ∈ Ls, slot i ∈ Sl)
    (hU : ∀ i ∈ Us, ∀ x, Tf i x = B x)
    (hpair : ∀ i ∈ Ls, ∀ j ∈ Ls, i ≠ j → slot i = slot j →
      ((∀ x, ¬ (Tf i x ≠ B x ∧ Tf j x ≠ B x)) ∨ (∀ x, Tf i x ≠ B x → Tf j x ≠ B x) ∨
        (∀ x, Tf j x ≠ B x → Tf i x ≠ B x)))
    (htri : ∀ i ∈ Ls, ∀ j ∈ Ls, ∀ k ∈ Ls, slot i = slot j → slot i = slot k →
      ∃ β1 β2 : Bool, ∀ x, ¬ ((Tf i x != Tf j x) = β1 ∧ (Tf i x != Tf k x) = β2))
    (H1 : ∀ i j, i ≠ j → ∀ β : Bool,
      2 * d ≤ ((Finset.univ : Finset (Fin m)).filter (fun x => (G i x != G j x) = β)).card)
    (H2 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ β1 β2 : Bool,
      d ≤ ((Finset.univ : Finset (Fin m)).filter (fun x =>
        (G i x != G j x) = β1 ∧ (G i x != G k x) = β2)).card)
    (H3 : ∀ i j i' j' w w', i ≠ j → i' ≠ j' → i ≠ i' → i ≠ j' → j ≠ i' → j ≠ j' →
      (w = i ∨ w = j) → (w' = i' ∨ w' = j') → ∀ β1 β2 : Bool,
      d ≤ ((Finset.univ : Finset (Fin m)).filter (fun x =>
        (G i x != G j x) = β1 ∧ (G i' x != G j' x) = β2 ∧ G w x ≠ G w' x)).card ∨
      ∀ x, ((G i' x != G j' x) = β2) ↔ ¬ ((G i x != G j x) = β1))
    (hd : 0 < d) :
    d * (Ls.card + 4 * Us.card) ≤ d * (Sl.card + 6) +
      4 * ((Finset.univ : Finset (Fin N × Fin m)).filter (fun z => Tf z.1 z.2 ≠ G z.1 z.2)).card := by
  classical
  rw [err_rows]
  obtain ⟨err, herr⟩ : ∃ err : Fin N → ℕ, ∀ i, err i =
      ((Finset.univ : Finset (Fin m)).filter (fun x => Tf i x ≠ G i x)).card := ⟨_, fun _ => rfl⟩
  simp only [← herr]
  have W : ∀ (R : Finset (Fin N)) (P : Fin m → Prop) [DecidablePred P], R.card ≤ 4 → (∀ i ∈ R, 4 * err i < d) →
      d ≤ ((Finset.univ : Finset (Fin m)).filter P).card → ∃ x, P x ∧ ∀ i ∈ R, Tf i x = G i x := by
    intro R P _ hR hl hP
    by_contra hne
    have hsub : (Finset.univ : Finset (Fin m)).filter P ⊆
        R.biUnion (fun i => (Finset.univ : Finset (Fin m)).filter (fun x => Tf i x ≠ G i x)) := by
      intro x hx
      have hPx := (Finset.mem_filter.1 hx).2
      by_contra hx2
      apply hne
      refine ⟨x, hPx, fun i hi => ?_⟩
      by_contra hq
      exact hx2 (Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩⟩)
    have c1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    simp only [← herr] at c1
    have c2 : ∑ i ∈ R, 4 * err i ≤ R.card • (d - 1) :=
      Finset.sum_le_card_nsmul R (fun i => 4 * err i) (d - 1) (fun i hi => by
        have := hl i hi
        omega)
    rw [← Finset.mul_sum, smul_eq_mul] at c2
    have c3 : R.card * (d - 1) ≤ 4 * (d - 1) := Nat.mul_le_mul_right _ hR
    omega
  have hUpair : ∀ i ∈ Us, ∀ j ∈ Us, i ≠ j → 2 * d ≤ err i + err j := by
    intro i hi j hj hij
    have h1 := H1 i j hij true
    have hsub : (Finset.univ : Finset (Fin m)).filter (fun x => (G i x != G j x) = true) ⊆
        (Finset.univ : Finset (Fin m)).filter (fun x => Tf i x ≠ G i x) ∪
        (Finset.univ : Finset (Fin m)).filter (fun x => Tf j x ≠ G j x) := by
      intro x hx
      have hx' := (Finset.mem_filter.1 hx).2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      rw [← hcon.1, ← hcon.2, hU i hi x, hU j hj x] at hx'
      simp at hx'
    have c := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [← herr, ← herr] at c
    omega
  have hUcount : d * Us.card ≤ d + ∑ i ∈ Us, err i := by
    have h1 : (Us.filter (fun i => err i < d)).card ≤ 1 := by
      refine Finset.card_le_one.2 (fun a ha b hb => ?_)
      by_contra hab
      have h2 := hUpair a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hab
      have := (Finset.mem_filter.1 ha).2
      have := (Finset.mem_filter.1 hb).2
      omega
    have h2 : Us.card ≤ (Us.filter (fun i => err i < d)).card + (Us.filter (fun i => ¬ err i < d)).card := by
      refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
      intro i hi
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hq : err i < d
      · exact Or.inl ⟨hi, hq⟩
      · exact Or.inr ⟨hi, hq⟩
    have h3 : d * (Us.filter (fun i => ¬ err i < d)).card ≤ ∑ i ∈ Us, err i := by
      calc d * (Us.filter (fun i => ¬ err i < d)).card
          = ∑ _i ∈ Us.filter (fun i => ¬ err i < d), d := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ Us.filter (fun i => ¬ err i < d), err i :=
            Finset.sum_le_sum (fun i hi => by
              have := (Finset.mem_filter.1 hi).2
              omega)
        _ ≤ ∑ i ∈ Us, err i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h4 := Nat.mul_le_mul_left d h2
    have h5 := Nat.mul_le_mul_left d h1
    rw [Nat.mul_add] at h4
    omega
  obtain ⟨Ll, hLl⟩ : ∃ Ll : Finset (Fin N), Ll = Ls.filter (fun i => 4 * err i < d) := ⟨_, rfl⟩
  have hLlsub : ∀ i ∈ Ll, i ∈ Ls ∧ 4 * err i < d := fun i hi => by
    rw [hLl] at hi
    exact Finset.mem_filter.1 hi
  have hLcount : d * Ls.card ≤ d * Ll.card + 4 * ∑ i ∈ Ls, err i := by
    have h2 : Ls.card ≤ Ll.card + (Ls.filter (fun i => ¬ 4 * err i < d)).card := by
      refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
      intro i hi
      rw [hLl, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hq : 4 * err i < d
      · exact Or.inl ⟨hi, hq⟩
      · exact Or.inr ⟨hi, hq⟩
    have h3 : d * (Ls.filter (fun i => ¬ 4 * err i < d)).card ≤ 4 * ∑ i ∈ Ls, err i := by
      rw [Finset.mul_sum]
      calc d * (Ls.filter (fun i => ¬ 4 * err i < d)).card
          = ∑ _i ∈ Ls.filter (fun i => ¬ 4 * err i < d), d := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ Ls.filter (fun i => ¬ 4 * err i < d), 4 * err i :=
            Finset.sum_le_sum (fun i hi => by
              have := (Finset.mem_filter.1 hi).2
              omega)
        _ ≤ ∑ i ∈ Ls, 4 * err i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h4 := Nat.mul_le_mul_left d h2
    rw [Nat.mul_add] at h4
    omega
  have P2 : ∀ i ∈ Ll, ∀ j ∈ Ll, ∀ k ∈ Ll, i ≠ j → i ≠ k → j ≠ k → slot i = slot j →
      slot i = slot k → False := by
    intro i hi j hj k hk hij hik hjk h1 h2
    obtain ⟨β1, β2, hmiss⟩ := htri i (hLlsub i hi).1 j (hLlsub j hj).1 k (hLlsub k hk).1 h1 h2
    obtain ⟨x, hx, hc⟩ := W {i, j, k} (fun x => (G i x != G j x) = β1 ∧ (G i x != G k x) = β2)
      (Finset.card_le_three.trans (by norm_num)) (by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with q | q | q
        · rw [q]; exact (hLlsub i hi).2
        · rw [q]; exact (hLlsub j hj).2
        · rw [q]; exact (hLlsub k hk).2) (H2 i j k hij hik hjk β1 β2)
    apply hmiss x
    rw [hc i (by simp), hc j (by simp), hc k (by simp)]
    exact hx
  have NW : ∀ i ∈ Ls, ∀ j ∈ Ls, i ≠ j → slot i = slot j →
      ∃ δ : Bool, ∃ w, (w = i ∨ w = j) ∧ ∀ x, (Tf i x != Tf j x) = δ → B x = Tf w x := by
    intro i hi j hj hij hs
    rcases hpair i hi j hj hij hs with h | h | h
    · refine ⟨false, i, Or.inl rfl, ?_⟩
      intro x hx
      have := h x
      revert hx this
      cases Tf i x <;> cases Tf j x <;> cases B x <;> simp
    · refine ⟨true, i, Or.inl rfl, ?_⟩
      intro x hx
      have := h x
      revert hx this
      cases Tf i x <;> cases Tf j x <;> cases B x <;> simp
    · refine ⟨true, j, Or.inr rfl, ?_⟩
      intro x hx
      have := h x
      revert hx this
      cases Tf i x <;> cases Tf j x <;> cases B x <;> simp
  have comp : ∀ i ∈ Ll, ∀ j ∈ Ll, ∀ i' ∈ Ll, ∀ j' ∈ Ll, i ≠ j → i' ≠ j' → slot i = slot j →
      slot i' = slot j' → slot i ≠ slot i' → ∀ (δ δ' : Bool) (w w' : Fin N), (w = i ∨ w = j) →
      (w' = i' ∨ w' = j') → (∀ x, (Tf i x != Tf j x) = δ → B x = Tf w x) →
      (∀ x, (Tf i' x != Tf j' x) = δ' → B x = Tf w' x) →
      ∀ x, ((G i' x != G j' x) = δ') ↔ ¬ ((G i x != G j x) = δ) := by
    intro i hi j hj i' hi' j' hj' hij hij' hs hs' hss δ δ' w w' hw hw' hB hB'
    have n1 : i ≠ i' := fun q => hss (q ▸ rfl)
    have n2 : i ≠ j' := fun q => hss (by rw [hs', q])
    have n3 : j ≠ i' := fun q => hss (by rw [hs, q])
    have n4 : j ≠ j' := fun q => hss (by rw [hs, hs', q])
    rcases H3 i j i' j' w w' hij hij' n1 n2 n3 n4 hw hw' δ δ' with h | h
    · exfalso
      obtain ⟨x, hx, hc⟩ := W {i, j, i', j'}
        (fun x => (G i x != G j x) = δ ∧ (G i' x != G j' x) = δ' ∧ G w x ≠ G w' x)
        Finset.card_le_four (by
          intro r hr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with q | q | q | q
          · rw [q]; exact (hLlsub i hi).2
          · rw [q]; exact (hLlsub j hj).2
          · rw [q]; exact (hLlsub i' hi').2
          · rw [q]; exact (hLlsub j' hj').2) h
      have ci := hc i (by simp)
      have cj := hc j (by simp)
      have ci' := hc i' (by simp)
      have cj' := hc j' (by simp)
      have cw : Tf w x = G w x := by
        rcases hw with q | q
        · rw [q]; exact ci
        · rw [q]; exact cj
      have cw' : Tf w' x = G w' x := by
        rcases hw' with q | q
        · rw [q]; exact ci'
        · rw [q]; exact cj'
      have b1 := hB x (by rw [ci, cj]; exact hx.1)
      have b2 := hB' x (by rw [ci', cj']; exact hx.2.1)
      apply hx.2.2
      rw [← cw, ← cw', ← b1, ← b2]
    · exact h
  have P3 : ∀ i ∈ Ll, ∀ j ∈ Ll, ∀ i' ∈ Ll, ∀ j' ∈ Ll, ∀ i'' ∈ Ll, ∀ j'' ∈ Ll, i ≠ j → i' ≠ j' →
      i'' ≠ j'' → slot i = slot j → slot i' = slot j' → slot i'' = slot j'' → slot i ≠ slot i' →
      slot i ≠ slot i'' → slot i' ≠ slot i'' → False := by
    intro i hi j hj i' hi' j' hj' i'' hi'' j'' hj'' hij hij' hij'' hs hs' hs'' d1 d2 d3
    obtain ⟨δ, w, hw, hB⟩ := NW i (hLlsub i hi).1 j (hLlsub j hj).1 hij hs
    obtain ⟨δ', w', hw', hB'⟩ := NW i' (hLlsub i' hi').1 j' (hLlsub j' hj').1 hij' hs'
    obtain ⟨δ'', w'', hw'', hB''⟩ := NW i'' (hLlsub i'' hi'').1 j'' (hLlsub j'' hj'').1 hij'' hs''
    have c12 := comp i hi j hj i' hi' j' hj' hij hij' hs hs' d1 δ δ' w w' hw hw' hB hB'
    have c13 := comp i hi j hj i'' hi'' j'' hj'' hij hij'' hs hs'' d2 δ δ'' w w'' hw hw'' hB hB''
    have c23 := comp i' hi' j' hj' i'' hi'' j'' hj'' hij' hij'' hs' hs'' d3 δ' δ'' w' w'' hw' hw'' hB' hB''
    have hne : ((Finset.univ : Finset (Fin m)).filter (fun x => (G i x != G j x) = δ)).Nonempty := by
      rw [← Finset.card_pos]
      have := H1 i j hij δ
      omega
    obtain ⟨x, -⟩ := hne
    have a := c12 x
    have b := c13 x
    have c := c23 x
    tauto
  obtain ⟨D2, hD2⟩ : ∃ D2 : Finset (Fin N), D2 = Ll.filter (fun i => ∃ j ∈ Ll, j < i ∧ slot j = slot i) :=
    ⟨_, rfl⟩
  have hD2sub : D2 ⊆ Ll := by
    rw [hD2]
    exact Finset.filter_subset _ _
  have hD2mem : ∀ a ∈ D2, a ∈ Ll ∧ ∃ j ∈ Ll, j < a ∧ slot j = slot a := fun a ha => by
    rw [hD2] at ha
    exact Finset.mem_filter.1 ha
  have hfirst : (Ll \ D2).card ≤ Sl.card := by
    refine Finset.card_le_card_of_injOn slot ?_ ?_
    · intro a ha
      exact hslot a (hLlsub a (Finset.mem_sdiff.1 ha).1).1
    · intro a ha b hb hab
      have ha' := Finset.mem_sdiff.1 (Finset.mem_coe.1 ha)
      have hb' := Finset.mem_sdiff.1 (Finset.mem_coe.1 hb)
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · apply hb'.2
        rw [hD2]
        exact Finset.mem_filter.2 ⟨hb'.1, a, ha'.1, h, hab⟩
      · apply ha'.2
        rw [hD2]
        exact Finset.mem_filter.2 ⟨ha'.1, b, hb'.1, h, hab.symm⟩
  have noShare : ∀ a ∈ D2, ∀ b ∈ D2, a ≠ b → slot a ≠ slot b := by
    intro a ha b hb hab hs
    obtain ⟨haL, ja, hja, hlt, hsa⟩ := hD2mem a ha
    obtain ⟨hbL, jb, hjb, hltb, hsb⟩ := hD2mem b hb
    by_cases hq : ja = b
    · have h1 : jb ≠ a := fun q => by
        rw [q, ← hq] at hltb
        exact absurd hlt (not_lt.2 (le_of_lt hltb))
      exact P2 a haL b hbL jb hjb hab (fun q => h1 q.symm) (fun q => (ne_of_lt hltb) q.symm) hs
        (by rw [hsb, hs])
    · exact P2 a haL b hbL ja hja hab (fun q => (ne_of_lt hlt) q.symm) (fun q => hq q.symm) hs hsa.symm
  have hD2card : D2.card ≤ 2 := by
    by_contra hgt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 (by omega : 2 < D2.card)
    obtain ⟨haL, ja, hja, hlta, hsa⟩ := hD2mem a ha
    obtain ⟨hbL, jb, hjb, hltb, hsb⟩ := hD2mem b hb
    obtain ⟨hcL, jc, hjc, hltc, hsc⟩ := hD2mem c hc
    exact P3 ja hja a haL jb hjb b hbL jc hjc c hcL (ne_of_lt hlta) (ne_of_lt hltb) (ne_of_lt hltc)
      hsa hsb hsc (by rw [hsa, hsb]; exact noShare a ha b hb hab)
      (by rw [hsa, hsc]; exact noShare a ha c hc hac) (by rw [hsb, hsc]; exact noShare b hb c hc hbc)
  have hLl2 : Ll.card ≤ Sl.card + 2 := by
    have := Finset.card_sdiff_add_card_eq_card hD2sub
    omega
  have hsumLU : ∑ i ∈ Ls, err i + ∑ i ∈ Us, err i ≤ ∑ i : Fin N, err i := by
    rw [← Finset.sum_union hLU]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h6 := Nat.mul_le_mul_left d hLl2
  nlinarith [hLcount, hUcount, hsumLU, h6]

def dt {k : ℕ} (u v : Fin k → ZMod 2) : ZMod 2 := ∑ i : Fin k, u i * v i

theorem z2 (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

theorem z2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x
  decide

theorem z2_eq_of_add (x y : ZMod 2) (h : x + y = 0) : x = y := by
  revert x y
  decide

theorem dt_add_right {k : ℕ} (u q q' : Fin k → ZMod 2) : dt u (q + q') = dt u q + dt u q' := by
  unfold dt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [mul_add]

theorem dt_add_left {k : ℕ} (u v q : Fin k → ZMod 2) : dt (u + v) q = dt u q + dt v q := by
  unfold dt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [add_mul]

theorem dt_lin {k : ℕ} (u v q : Fin k → ZMod 2) (c : ZMod 2) :
    dt (fun i => u i + c * v i) q = dt u q + c * dt v q := by
  unfold dt
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem dt_single {k : ℕ} (u : Fin k → ZMod 2) (a : Fin k) (x : ZMod 2) :
    dt u (Pi.single a x) = u a * x := by
  unfold dt
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro h
    exact absurd (Finset.mem_univ a) h

noncomputable def lin3 {k : ℕ} (w1 w2 w3 : Fin k → ZMod 2) :
    (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
  { toFun := fun q => ![dt w1 q, dt w2 q, dt w3 q]
    map_add' := by
      intro q q'
      funext i
      fin_cases i <;> simp [dt_add_right]
    map_smul' := by
      intro c q
      funext i
      fin_cases i <;> simp [dt, Finset.mul_sum, mul_left_comm] }

theorem lin3_apply {k : ℕ} (w1 w2 w3 q : Fin k → ZMod 2) :
    lin3 w1 w2 w3 q = ![dt w1 q, dt w2 q, dt w3 q] := rfl

theorem tri_surj {k : ℕ} (w1 w2 w3 : Fin k → ZMod 2) (a1 a2 a3 : Fin k)
    (h11 : w1 a1 = 1) (h21 : w2 a1 = 0) (h22 : w2 a2 = 1) (h31 : w3 a1 = 0) (h32 : w3 a2 = 0)
    (h33 : w3 a3 = 1) : Function.Surjective (lin3 w1 w2 w3) := by
  intro t
  refine ⟨Pi.single a1 (t 0 - w1 a2 * (t 1 - w2 a3 * t 2) - w1 a3 * t 2) +
    Pi.single a2 (t 1 - w2 a3 * t 2) + Pi.single a3 (t 2), ?_⟩
  rw [lin3_apply]
  funext i
  fin_cases i
  · simp [dt_add_right, dt_single, h11]
    ring
  · simp [dt_add_right, dt_single, h21, h22]
  · simp [dt_add_right, dt_single, h31, h32, h33]

theorem exists_one {k : ℕ} (w : Fin k → ZMod 2) (h : w ≠ 0) : ∃ a, w a = 1 := by
  by_contra hne
  apply h
  funext a
  rcases z2 (w a) with q | q
  · exact q
  · exact absurd ⟨a, q⟩ hne

theorem fib3 {k m d : ℕ} (query : Fin m → Fin k → ZMod 2)
    (hden : ∀ (A : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2)), Function.Surjective A →
      ∀ t : Fin 3 → ZMod 2, d ≤ ((Finset.univ : Finset (Fin m)).filter (fun j => A (query j) = t)).card)
    (w1 w2 w3 : Fin k → ZMod 2) (h1 : w1 ≠ 0) (h2 : w2 ≠ 0) (h12 : w2 ≠ w1) (h3 : w3 ≠ 0)
    (h31 : w3 ≠ w1) (h32 : w3 ≠ w2) (h312 : w3 ≠ w1 + w2) (b1 b2 b3 : ZMod 2) :
    d ≤ ((Finset.univ : Finset (Fin m)).filter (fun j =>
      dt w1 (query j) = b1 ∧ dt w2 (query j) = b2 ∧ dt w3 (query j) = b3)).card := by
  obtain ⟨a1, ha1⟩ := exists_one w1 h1
  obtain ⟨c2, hc2⟩ : ∃ c2, c2 = w2 a1 := ⟨_, rfl⟩
  have hv2 : (fun i => w2 i + c2 * w1 i) ≠ 0 := by
    intro h0
    have hall : ∀ i, w2 i = c2 * w1 i := fun i => z2_eq_of_add _ _ (congrFun h0 i)
    rcases z2 c2 with q | q
    · apply h2
      funext i
      rw [hall i, q]
      simp
    · apply h12
      funext i
      rw [hall i, q]
      simp
  obtain ⟨a2, ha2⟩ := exists_one _ hv2
  have h21 : (fun i => w2 i + c2 * w1 i) a1 = 0 := by
    simp only [ha1, mul_one, hc2]
    exact z2_add_self _
  obtain ⟨c3, hc3⟩ : ∃ c3, c3 = w3 a1 := ⟨_, rfl⟩
  obtain ⟨c4, hc4⟩ : ∃ c4, c4 = w3 a2 + c3 * w1 a2 := ⟨_, rfl⟩
  have hv3 : (fun i => (w3 i + c3 * w1 i) + c4 * (w2 i + c2 * w1 i)) ≠ 0 := by
    intro h0
    have hall : ∀ i, w3 i = (c3 + c4 * c2) * w1 i + c4 * w2 i := by
      intro i
      have := z2_eq_of_add _ _ (by
        have q := congrFun h0 i
        simp only [Pi.zero_apply] at q
        rw [add_assoc] at q
        exact q)
      rw [this]
      ring
    rcases z2 (c3 + c4 * c2) with q | q <;> rcases z2 c4 with q' | q'
    · apply h3
      funext i
      rw [hall i, q, q']
      simp
    · apply h32
      funext i
      rw [hall i, q, q']
      simp
    · apply h31
      funext i
      rw [hall i, q, q']
      simp
    · apply h312
      funext i
      rw [hall i, q, q']
      simp
  obtain ⟨a3, ha3⟩ := exists_one _ hv3
  have h31' : (fun i => (w3 i + c3 * w1 i) + c4 * (w2 i + c2 * w1 i)) a1 = 0 := by
    have e1 : w2 a1 + c2 * w1 a1 = 0 := h21
    show (w3 a1 + c3 * w1 a1) + c4 * (w2 a1 + c2 * w1 a1) = 0
    rw [e1, mul_zero, add_zero, ha1, mul_one, hc3]
    exact z2_add_self _
  have h32' : (fun i => (w3 i + c3 * w1 i) + c4 * (w2 i + c2 * w1 i)) a2 = 0 := by
    have e1 : w2 a2 + c2 * w1 a2 = 1 := ha2
    simp only [e1, mul_one, ← hc4]
    exact z2_add_self _
  have hs := tri_surj w1 (fun i => w2 i + c2 * w1 i)
    (fun i => (w3 i + c3 * w1 i) + c4 * (w2 i + c2 * w1 i)) a1 a2 a3 ha1 h21 ha2 h31' h32' ha3
  have hd := hden _ hs ![b1, b2 + c2 * b1, b3 + c3 * b1 + c4 * (b2 + c2 * b1)]
  refine hd.trans (Finset.card_le_card ?_)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  rw [lin3_apply] at hj
  have e0 := congrFun hj 0
  have e1 := congrFun hj 1
  have e2 := congrFun hj 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at e0 e1 e2
  rw [dt_lin] at e1
  have f1 : dt w2 (query j) = b2 := by
    rw [e0] at e1
    exact add_right_cancel e1
  have e2' : dt (fun i => (w3 i + c3 * w1 i) + c4 * (w2 i + c2 * w1 i)) (query j) =
      dt w3 (query j) + c3 * dt w1 (query j) + c4 * (dt w2 (query j) + c2 * dt w1 (query j)) := by
    rw [dt_lin (fun i => w3 i + c3 * w1 i) (fun i => w2 i + c2 * w1 i), dt_lin, dt_lin]
  rw [e2', e0, f1] at e2
  refine ⟨e0, f1, ?_⟩
  have : dt w3 (query j) + (c3 * b1 + c4 * (b2 + c2 * b1)) = b3 + (c3 * b1 + c4 * (b2 + c2 * b1)) := by
    rw [← add_assoc, ← add_assoc]
    exact e2
  exact add_right_cancel this

theorem exists_out {k : ℕ} (hk : 3 ≤ k) (s : Finset (Fin k → ZMod 2)) (hs : s.card ≤ 4) :
    ∃ w, w ∉ s := by
  by_contra hne
  have hall : ∀ w, w ∈ s := fun w => by
    by_contra hw
    exact hne ⟨w, hw⟩
  have h1 : (Finset.univ : Finset (Fin k → ZMod 2)).card ≤ s.card :=
    Finset.card_le_card (fun w _ => hall w)
  have h2 : (Finset.univ : Finset (Fin k → ZMod 2)).card = 2 ^ k := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have h3 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  omega

theorem fib2 {k m d : ℕ} (hk : 3 ≤ k) (query : Fin m → Fin k → ZMod 2)
    (hden : ∀ (A : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2)), Function.Surjective A →
      ∀ t : Fin 3 → ZMod 2, d ≤ ((Finset.univ : Finset (Fin m)).filter (fun j => A (query j) = t)).card)
    (w1 w2 : Fin k → ZMod 2) (h1 : w1 ≠ 0) (h2 : w2 ≠ 0) (h12 : w2 ≠ w1) (b1 b2 : ZMod 2) :
    d ≤ ((Finset.univ : Finset (Fin m)).filter (fun j =>
      dt w1 (query j) = b1 ∧ dt w2 (query j) = b2)).card := by
  classical
  obtain ⟨w3, hw3⟩ := exists_out hk ({0, w1, w2, w1 + w2} : Finset (Fin k → ZMod 2))
    Finset.card_le_four
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw3
  refine (fib3 query hden w1 w2 w3 h1 h2 h12 hw3.1 hw3.2.1 hw3.2.2.1 hw3.2.2.2 b1 b2 0).trans
    (Finset.card_le_card ?_)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact ⟨hj.1, hj.2.1⟩

theorem fib1 {k m d : ℕ} (hk : 3 ≤ k) (query : Fin m → Fin k → ZMod 2)
    (hden : ∀ (A : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2)), Function.Surjective A →
      ∀ t : Fin 3 → ZMod 2, d ≤ ((Finset.univ : Finset (Fin m)).filter (fun j => A (query j) = t)).card)
    (w1 : Fin k → ZMod 2) (h1 : w1 ≠ 0) (b1 : ZMod 2) :
    2 * d ≤ ((Finset.univ : Finset (Fin m)).filter (fun j => dt w1 (query j) = b1)).card := by
  classical
  obtain ⟨w2, hw2⟩ := exists_out hk ({0, w1} : Finset (Fin k → ZMod 2))
    (Finset.card_le_two.trans (by norm_num))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw2
  have f0 := fib2 hk query hden w1 w2 h1 hw2.1 hw2.2 b1 0
  have f1 := fib2 hk query hden w1 w2 h1 hw2.1 hw2.2 b1 1
  have hdis : Disjoint ((Finset.univ : Finset (Fin m)).filter (fun j =>
      dt w1 (query j) = b1 ∧ dt w2 (query j) = 0)) ((Finset.univ : Finset (Fin m)).filter (fun j =>
      dt w1 (query j) = b1 ∧ dt w2 (query j) = 1)) := by
    rw [Finset.disjoint_left]
    intro j h h'
    have q := (Finset.mem_filter.1 h).2.2
    have q' := (Finset.mem_filter.1 h').2.2
    rw [q] at q'
    exact absurd q' (by decide)
  have hsub : ((Finset.univ : Finset (Fin m)).filter (fun j =>
      dt w1 (query j) = b1 ∧ dt w2 (query j) = 0)) ∪ ((Finset.univ : Finset (Fin m)).filter (fun j =>
      dt w1 (query j) = b1 ∧ dt w2 (query j) = 1)) ⊆
      (Finset.univ : Finset (Fin m)).filter (fun j => dt w1 (query j) = b1) := by
    intro j hj
    rcases Finset.mem_union.1 hj with h | h
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2.1⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2.1⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis] at this
  omega

theorem zd1 : ∀ (a b : ZMod 2) (ri rj cx β : Bool),
    (((Bool.xor (decide (a = 1)) (Bool.xor ri cx)) != (Bool.xor (decide (b = 1)) (Bool.xor rj cx))) = β) ↔
      a + b = (if Bool.xor β (Bool.xor ri rj) then 1 else 0) := by
  decide

theorem zd2 : ∀ (s b1 b2 : ZMod 2), b1 ≠ b2 → ((s = b2) ↔ ¬ (s = b1)) := by
  decide

theorem zv3 : ∀ a b c : ZMod 2, a + b = b + c → a = c := by
  decide

theorem zv4 : ∀ a b c e : ZMod 2, a + b = (a + c) + (b + e) → c = e := by
  decide

theorem constIP (N m d : ℕ) (G Tf : Fin N → Fin m → Bool) (hd : 0 < d)
    (hconst : ∀ (u : Fin N) (x y : Fin m), Tf u x = Tf u y)
    (H1 : ∀ i j, i ≠ j → ∀ β : Bool,
      2 * d ≤ ((Finset.univ : Finset (Fin m)).filter (fun x => (G i x != G j x) = β)).card) :
    d * N ≤ d + ((Finset.univ : Finset (Fin N × Fin m)).filter (fun z => Tf z.1 z.2 ≠ G z.1 z.2)).card := by
  classical
  rw [err_rows]
  obtain ⟨err, herr⟩ : ∃ err : Fin N → ℕ, ∀ i, err i =
      ((Finset.univ : Finset (Fin m)).filter (fun x => Tf i x ≠ G i x)).card := ⟨_, fun _ => rfl⟩
  simp only [← herr]
  have hpairs : ∀ i j : Fin N, i ≠ j → 2 * d ≤ err i + err j := by
    intro i j hij
    have hne : ((Finset.univ : Finset (Fin m)).filter (fun x => (G i x != G j x) = true)).Nonempty := by
      rw [← Finset.card_pos]
      have := H1 i j hij true
      omega
    obtain ⟨x0, -⟩ := hne
    have h1 := H1 i j hij (!(Tf i x0 != Tf j x0))
    have hsub : (Finset.univ : Finset (Fin m)).filter (fun x => (G i x != G j x) = !(Tf i x0 != Tf j x0)) ⊆
        (Finset.univ : Finset (Fin m)).filter (fun x => Tf i x ≠ G i x) ∪
        (Finset.univ : Finset (Fin m)).filter (fun x => Tf j x ≠ G j x) := by
      intro x hx
      have hx' := (Finset.mem_filter.1 hx).2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      rw [← hcon.1, ← hcon.2, hconst i x x0, hconst j x x0] at hx'
      revert hx'
      cases (Tf i x0 != Tf j x0) <;> simp
    have c := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [← herr, ← herr] at c
    omega
  have h1 : ((Finset.univ : Finset (Fin N)).filter (fun i => err i < d)).card ≤ 1 := by
    refine Finset.card_le_one.2 (fun a ha b hb => ?_)
    by_contra hab
    have h2 := hpairs a b hab
    have := (Finset.mem_filter.1 ha).2
    have := (Finset.mem_filter.1 hb).2
    omega
  have h2 : (Finset.univ : Finset (Fin N)).card ≤
      ((Finset.univ : Finset (Fin N)).filter (fun i => err i < d)).card +
      ((Finset.univ : Finset (Fin N)).filter (fun i => ¬ err i < d)).card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro i hi
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hq : err i < d
    · exact Or.inl ⟨hi, hq⟩
    · exact Or.inr ⟨hi, hq⟩
  have h3 : d * ((Finset.univ : Finset (Fin N)).filter (fun i => ¬ err i < d)).card ≤ ∑ i : Fin N, err i := by
    calc d * ((Finset.univ : Finset (Fin N)).filter (fun i => ¬ err i < d)).card
        = ∑ _i ∈ (Finset.univ : Finset (Fin N)).filter (fun i => ¬ err i < d), d := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i => ¬ err i < d), err i :=
          Finset.sum_le_sum (fun i hi => by
            have := (Finset.mem_filter.1 hi).2
            omega)
      _ ≤ ∑ i : Fin N, err i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  have h4 := Nat.mul_le_mul_left d h2
  have h5 := Nat.mul_le_mul_left d h1
  rw [Nat.mul_add] at h4
  omega

theorem main (k m d : ℕ) (hk : 3 ≤ k) (hd : 0 < d)
    (name : Fin (2 ^ k) ≃ (Fin k → ZMod 2)) (query : Fin m → Fin k → ZMod 2)
    (hden : ∀ (A : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2)), Function.Surjective A →
      ∀ t : Fin 3 → ZMod 2, d ≤ ((Finset.univ : Finset (Fin m)).filter (fun j => A (query j) = t)).card)
    (p : ℕ) (code : Fin m → Fin p → Bool) (r : Fin (2 ^ k) → Bool) (c : Fin m → Bool)
    (C : PEqualNP.CircuitLowerBounds.Circuit) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) :
    ∃ S : Finset (Fin p),
      (∀ i j : Fin m, (∀ x ∈ S, code i x = code j x) → ∀ u : Fin (2 ^ k),
        C.eval (List.ofFn (fun i : Fin (2 ^ k) => decide (i = u)) ++ List.ofFn (code i)) =
        C.eval (List.ofFn (fun i : Fin (2 ^ k) => decide (i = u)) ++ List.ofFn (code j))) ∧
      d * (4 * 2 ^ k + S.card) ≤ d * (3 * C.gates.countP (fun g => g.inputs.length == 2) + 8) +
        4 * ((Finset.univ : Finset (Fin (2 ^ k) × Fin m)).filter (fun z =>
          C.eval (List.ofFn (fun i : Fin (2 ^ k) => decide (i = z.1)) ++ List.ofFn (code z.2)) ≠
            Bool.xor (decide (dt (name z.1) (query z.2) = 1)) (Bool.xor (r z.1) (c z.2)))).card := by
  classical
  obtain ⟨Tf, hTf⟩ : ∃ Tf : Fin (2 ^ k) → Fin m → Bool, ∀ u x, Tf u x =
      C.eval (List.ofFn (fun i : Fin (2 ^ k) => decide (i = u)) ++ List.ofFn (code x)) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Fin (2 ^ k) → Fin m → Bool, ∀ u x, G u x =
      Bool.xor (decide (dt (name u) (query x) = 1)) (Bool.xor (r u) (c x)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨S, h1, h2⟩ := struct (2 ^ k) m p code C hC Tf hTf
  simp only [← hTf, ← hG]
  refine ⟨S, h1, ?_⟩
  generalize C.gates.countP (fun g => g.inputs.length == 2) = b at h2 ⊢
  have hinj : ∀ i j : Fin (2 ^ k), i ≠ j → name i + name j ≠ 0 := by
    intro i j hij h
    exact hij (name.injective (funext fun t => z2_eq_of_add _ _ (congrFun h t)))
  have gd : ∀ i j x β, ((G i x != G j x) = β) ↔
      dt (name i + name j) (query x) = (if Bool.xor β (Bool.xor (r i) (r j)) then 1 else 0) := by
    intro i j x β
    rw [hG, hG, dt_add_left]
    exact zd1 _ _ _ _ _ _
  have H1 : ∀ i j, i ≠ j → ∀ β : Bool,
      2 * d ≤ ((Finset.univ : Finset (Fin m)).filter (fun x => (G i x != G j x) = β)).card := by
    intro i j hij β
    refine (fib1 hk query hden (name i + name j) (hinj i j hij)
      (if Bool.xor β (Bool.xor (r i) (r j)) then 1 else 0)).trans (Finset.card_le_card ?_)
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, (gd i j x β).2 hx.2⟩
  have H2 : ∀ i j k', i ≠ j → i ≠ k' → j ≠ k' → ∀ β1 β2 : Bool,
      d ≤ ((Finset.univ : Finset (Fin m)).filter (fun x =>
        (G i x != G j x) = β1 ∧ (G i x != G k' x) = β2)).card := by
    intro i j k' hij hik hjk β1 β2
    have hne : name i + name k' ≠ name i + name j := fun q =>
      hjk (name.injective (add_left_cancel q)).symm
    refine (fib2 hk query hden (name i + name j) (name i + name k') (hinj i j hij) (hinj i k' hik)
      hne (if Bool.xor β1 (Bool.xor (r i) (r j)) then 1 else 0)
      (if Bool.xor β2 (Bool.xor (r i) (r k')) then 1 else 0)).trans (Finset.card_le_card ?_)
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, (gd i j x β1).2 hx.2.1, (gd i k' x β2).2 hx.2.2⟩
  have H3core : ∀ i j i' j', i ≠ j → i' ≠ j' → i ≠ i' → i ≠ j' → j ≠ i' → j ≠ j' → ∀ β1 β2 : Bool,
      d ≤ ((Finset.univ : Finset (Fin m)).filter (fun x =>
        (G i x != G j x) = β1 ∧ (G i' x != G j' x) = β2 ∧ G i x ≠ G i' x)).card ∨
      ∀ x, ((G i' x != G j' x) = β2) ↔ ¬ ((G i x != G j x) = β1) := by
    intro i j i' j' hij hij' n1 n2 n3 n4 β1 β2
    have hx0 : name i + name i' ≠ 0 := hinj i i' n1
    have hxv : name i + name i' ≠ name i + name j := fun q =>
      n3 (name.injective (add_left_cancel q)).symm
    have hxv' : name i + name i' ≠ name i' + name j' := fun q =>
      n2 (name.injective (funext fun t => by
        have q' := congrFun q t
        simp only [Pi.add_apply] at q'
        exact zv3 _ _ _ q'))
    have gne : ∀ x, G i x ≠ G i' x ↔ dt (name i + name i') (query x) =
        (if Bool.xor true (Bool.xor (r i) (r i')) then 1 else 0) := fun x => by
      rw [← gd i i' x true]
      simp
    by_cases hv : name i' + name j' = name i + name j
    · by_cases hb : (if Bool.xor β2 (Bool.xor (r i') (r j')) then (1 : ZMod 2) else 0) =
          (if Bool.xor β1 (Bool.xor (r i) (r j)) then 1 else 0)
      · left
        refine (fib2 hk query hden (name i + name j) (name i + name i') (hinj i j hij) hx0 hxv
          (if Bool.xor β1 (Bool.xor (r i) (r j)) then 1 else 0)
          (if Bool.xor true (Bool.xor (r i) (r i')) then 1 else 0)).trans (Finset.card_le_card ?_)
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨hx.1, (gd i j x β1).2 hx.2.1, (gd i' j' x β2).2 ?_, (gne x).2 hx.2.2⟩
        rw [hv, hb]
        exact hx.2.1
      · right
        intro x
        rw [gd i' j' x β2, gd i j x β1, hv]
        exact zd2 _ _ _ (fun q => hb q.symm)
    · left
      have hxvv : name i + name i' ≠ (name i + name j) + (name i' + name j') := fun q =>
        n4 (name.injective (funext fun t => by
          have q' := congrFun q t
          simp only [Pi.add_apply] at q'
          exact zv4 _ _ _ _ q'))
      refine (fib3 query hden (name i + name j) (name i' + name j') (name i + name i')
        (hinj i j hij) (hinj i' j' hij') hv hx0 hxv hxv' hxvv
        (if Bool.xor β1 (Bool.xor (r i) (r j)) then 1 else 0)
        (if Bool.xor β2 (Bool.xor (r i') (r j')) then 1 else 0)
        (if Bool.xor true (Bool.xor (r i) (r i')) then 1 else 0)).trans (Finset.card_le_card ?_)
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, (gd i j x β1).2 hx.2.1, (gd i' j' x β2).2 hx.2.2.1, (gne x).2 hx.2.2.2⟩
  have sw : ∀ (a b : Fin (2 ^ k)) (x : Fin m), (G a x != G b x) = (G b x != G a x) :=
    fun a b x => bne_comm
  have H3 : ∀ i j i' j' w w', i ≠ j → i' ≠ j' → i ≠ i' → i ≠ j' → j ≠ i' → j ≠ j' →
      (w = i ∨ w = j) → (w' = i' ∨ w' = j') → ∀ β1 β2 : Bool,
      d ≤ ((Finset.univ : Finset (Fin m)).filter (fun x =>
        (G i x != G j x) = β1 ∧ (G i' x != G j' x) = β2 ∧ G w x ≠ G w' x)).card ∨
      ∀ x, ((G i' x != G j' x) = β2) ↔ ¬ ((G i x != G j x) = β1) := by
    intro i j i' j' w w' hij hij' n1 n2 n3 n4 hw hw' β1 β2
    rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl
    · exact H3core w j w' j' hij hij' n1 n2 n3 n4 β1 β2
    · have := H3core w j w' i' hij (Ne.symm hij') n2 n1 n4 n3 β1 β2
      simpa only [sw w' i'] using this
    · have := H3core w i w' j' (Ne.symm hij) hij' n3 n4 n1 n2 β1 β2
      simpa only [sw w i] using this
    · have := H3core w i w' i' (Ne.symm hij) (Ne.symm hij') n4 n3 n2 n1 β1 β2
      simpa only [sw w i, sw w' i'] using this
  rcases h2 with ⟨hconst, hS0⟩ | ⟨B, Ls, Us, Rs, slot, Sl, hn, hdisj, hslot, hU, hpair, htri, hcount⟩
  · have hc := constIP (2 ^ k) m d G Tf hd hconst H1
    have h9 := Nat.mul_le_mul_left d (show 4 ≤ 3 * b + 8 by omega)
    rw [hS0]
    nlinarith [hc, h9]
  · have hA := stepIP (2 ^ k) m d G Tf B Ls Us hdisj (Sk) slot Sl hslot hU hpair htri H1 H2 H3 hd
    have h3 := Nat.mul_le_mul_left d
      (show 3 * Ls.card + 4 * Rs.card + S.card + Sl.card + 6 ≤ 3 * b + 8 by omega)
    have h4 := Nat.mul_le_mul_left d
      (show 4 * 2 ^ k + S.card ≤ 4 * (Ls.card + Us.card + Rs.card) + S.card by omega)
    nlinarith [hA, h3, h4]



variable {α : Type} [Fintype α] [DecidableEq α]

noncomputable def weight (p : ℝ) (s : Finset α) : ℝ :=
  p ^ s.card * (1 - p) ^ (Finset.univ \ s).card

theorem moment (p a : ℝ) (D : Finset α) :
    ∑ s ∈ (Finset.univ : Finset α).powerset, weight p s * a ^ (s ∩ D).card =
      (1 - p + p * a) ^ D.card := by
  let f := fun i : α => if i ∈ D then a else 1
  have hf (s : Finset α) : ∏ i ∈ s, f i = a ^ (s ∩ D).card := by
    rw [Finset.prod_ite_mem, Finset.prod_const]
  have h := Finset.prod_add (fun i : α => p * f i) (fun _ => 1 - p) Finset.univ
  simp only [Finset.prod_mul_distrib, Finset.prod_const, hf] at h
  calc
    _ = ∏ i : α, (p * f i + (1 - p)) := by
      rw [h]
      apply Finset.sum_congr rfl
      intro s _
      unfold weight
      ring
    _ = ∏ i : α, (if i ∈ D then 1 - p + p * a else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ D <;> simp [f, hi]; ring
    _ = _ := by rw [Finset.prod_ite_mem]; simp

theorem mass (p : ℝ) : ∑ s ∈ (Finset.univ : Finset α).powerset, weight p s = 1 := by
  simpa using moment p 1 (∅ : Finset α)

theorem meanCard (p : ℝ) :
    ∑ s ∈ (Finset.univ : Finset α).powerset, weight p s * (s.card : ℝ) =
      Fintype.card α * p := by
  classical
  have hp (x : α) :
      ∑ s ∈ (Finset.univ : Finset α).powerset, weight p s * (if x ∈ s then 1 else 0) = p := by
    have h := moment p 0 ({x} : Finset α)
    have eqv (s : Finset α) : (0 : ℝ) ^ (s ∩ {x}).card = 1 - (if x ∈ s then 1 else 0) := by
      by_cases hx : x ∈ s <;> simp [hx]
    simp only [eqv, mul_sub, mul_one, Finset.sum_sub_distrib, mass,
      Finset.card_singleton, pow_one, mul_zero, add_zero] at h
    linarith
  have card (s : Finset α) : (s.card : ℝ) = ∑ x : α, if x ∈ s then 1 else 0 := by
    rw [Finset.sum_boole]
    simp
  simp_rw [card, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem expBound (k : ℕ) :
    (2 : ℝ) ^ (16*k) * Real.exp (-(15 * (k : ℝ))) ≤ (1 / 32 : ℝ) ^ k := by
  have he := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have h15 : (2 : ℝ) ^ 21 ≤ Real.exp 15 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8/3) he 15
    rw [← Real.exp_nat_mul] at h
    norm_num at h ⊢
    linarith
  have hu : (2:ℝ)^16 * Real.exp (-15) ≤ 1/32 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    norm_num at h15 ⊢
    linarith
  convert pow_le_pow_left₀ (by positivity) hu k using 1
  rw [mul_pow, ← Real.exp_nat_mul, pow_mul]
  congr 2
  ring

theorem sample {β : Type} [Fintype β] (D : β → Finset α) (k : ℕ)
    (hk : 4 ≤ k) (hsize : 256*k ≤ Fintype.card α)
    (hd : ∀ j, 8 * (D j).card = Fintype.card α)
    (hb : Fintype.card β ≤ 8 * 8 ^ k) :
    ∃ s : Finset α, s.card = 256*k ∧ ∀ j, 16*k ≤ (s ∩ D j).card := by
  classical
  let n : ℝ := Fintype.card α
  let m : ℝ := 256 * (k : ℝ)
  let p : ℝ := 240 * (k : ℝ) / n
  have hmn : m ≤ n := by dsimp [m, n]; exact_mod_cast hsize
  have hm : 0 < m := by dsimp [m]; positivity
  have hn : 0 < n := lt_of_lt_of_le hm hmn
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]
    rw [div_le_iff₀ hn]
    dsimp [m] at hmn
    linarith
  have hpn : p * n = 240 * (k : ℝ) := by
    dsimp [p]
    field_simp
  let U := (Finset.univ : Finset α).powerset
  let q (s : Finset α) (j : β) := (2 : ℝ) ^ (16*k) * (1/2 : ℝ) ^ (s ∩ D j).card
  have hq (s : Finset α) (j : β) : 0 ≤ q s j := by dsimp [q]; positivity
  have hw (s : Finset α) : 0 ≤ weight p s := by
    unfold weight
    exact mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp1) _)
  have hj (j : β) : ∑ s ∈ U, weight p s * q s j ≤ (1/32 : ℝ)^k := by
    have he : 1 - p + p * (1/2) ≤ Real.exp (-(p/2)) := by
      linarith [Real.add_one_le_exp (-(p/2))]
    have hh := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - p + p * (1/2)) he (D j).card
    have hcard : 8 * ((D j).card : ℝ) = n := by dsimp [n]; exact_mod_cast hd j
    rw [← Real.exp_nat_mul] at hh
    have heq : ((D j).card : ℝ) * -(p/2) = -(15 * (k : ℝ)) := by
      nlinarith [congrArg (p * ·) hcard]
    rw [heq] at hh
    calc
      _ = (2:ℝ)^(16*k) * ∑ s ∈ U, weight p s * (1/2 : ℝ)^(s ∩ D j).card := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by dsimp [q]; ring
      _ = _ := congrArg ((2:ℝ)^(16*k) * ·) (moment p (1/2) (D j))
      _ ≤ _ := (mul_le_mul_of_nonneg_left hh (by positivity)).trans (expBound k)
  let cost (s : Finset α) := (s.card : ℝ)/m + ∑ j, q s j
  have hc : ∑ s ∈ U, weight p s * cost s < 1 := by
    have he : ∑ s ∈ U, weight p s * ((s.card : ℝ)/m) = 15 / 16 := by
      simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
      rw [← div_eq_mul_inv]
      rw [meanCard]
      change n * p / m = _
      rw [div_eq_iff hm.ne', mul_comm n p, hpn]
      dsimp [m]
      ring
    have ht : ∑ j, ∑ s ∈ U, weight p s * q s j ≤
        (Fintype.card β : ℝ) * (1/32 : ℝ)^k := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)
    have hb' : (Fintype.card β : ℝ) ≤ 8 * (8:ℝ)^k := by exact_mod_cast hb
    have hu := mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ (1/32:ℝ)^k)
    rw [mul_assoc, ← mul_pow] at hu
    norm_num at hu
    have hv := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) hk
    norm_num at hv
    dsimp only [cost]
    simp_rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    rw [he, Finset.sum_comm]
    linarith
  obtain ⟨s, hs⟩ : ∃ s, cost s < 1 := by
    by_contra! h
    have := Finset.sum_le_sum (s := U) fun s _ =>
      mul_le_mul_of_nonneg_left (h s) (hw s)
    simp only [mul_one] at this
    rw [show ∑ s ∈ U, weight p s = 1 from mass p] at this
    linarith
  have hsm : s.card ≤ 256*k := by
    have hz := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hq s j)
    have hlt : (s.card : ℝ)/m < 1 := by dsimp [cost] at hs; linarith
    rw [div_lt_iff₀ hm, one_mul] at hlt
    dsimp [m] at hlt
    exact_mod_cast hlt.le
  obtain ⟨t, hst, ht⟩ := Finset.exists_superset_card_eq hsm hsize
  refine ⟨t, ht, fun j => le_trans ?_ (Finset.card_le_card (Finset.inter_subset_inter_right hst))⟩
  by_contra! h
  have hj' := Finset.single_le_sum (f := q s) (fun i _ => hq s i) (Finset.mem_univ j)
  have hl := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h.le
  have hq1 : 1 ≤ q s j := by
    dsimp [q]
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
    exact hl
  have hz : 0 ≤ (s.card : ℝ)/m := by positivity
  dsimp [cost] at hs
  linarith

theorem fiberCount {G H : Type} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] [DecidableEq H] (f : G →+ H)
    (hf : Function.Surjective f) (t : H) :
    Fintype.card H * (Finset.univ.filter fun x => f x = t).card = Fintype.card G := by
  have eqv (u : H) : (Finset.univ.filter fun x => f x = u).card =
      (Finset.univ.filter fun x => f x = t).card := by
    obtain ⟨a, ha⟩ := hf (t - u)
    apply Finset.card_bij' (fun x _ => x + a) (fun x _ => x - a)
    · intro x hx
      simp_all
    · intro x hx
      simp_all
    · intro x _
      simp
    · intro x _
      simp
  have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [Finset.sum_congr rfl (fun u _ => eqv u), Finset.sum_const, Finset.card_univ, Finset.card_univ] at h
  exact h.symm

abbrev Vec (k : ℕ) := Fin k → ZMod 2

theorem cardVec (k : ℕ) : Fintype.card (Vec k) = 2^k := by
  simp [Vec, ZMod.card]

theorem querySet (k : ℕ) (hk : 4 ≤ k) :
    ∃ s : Finset (Vec k), s.card = min (256*k) (2^k) ∧
      ∀ (A : Vec k →ₗ[ZMod 2] Vec 3), Function.Surjective A → ∀ t,
        s.card ≤ 16 * (s.filter fun x => A x = t).card := by
  classical
  have F (A : Vec k →ₗ[ZMod 2] Vec 3) (hA : Function.Surjective A) (t : Vec 3) :
      8 * (Finset.univ.filter fun x => A x = t).card = 2^k := by
    calc
      _ = Fintype.card (Vec 3) * (Finset.univ.filter fun x => A x = t).card := by
        rw [cardVec]
        rfl
      _ = Fintype.card (Vec k) := fiberCount A.toAddMonoidHom hA t
      _ = _ := cardVec k
  by_cases ha : 256*k ≤ 2^k
  · rw [min_eq_left ha]
    let L := Vec k →ₗ[ZMod 2] Vec 3
    let e : L ≃ Matrix (Fin 3) (Fin k) (ZMod 2) := LinearMap.toMatrix'.toEquiv
    let _ : Fintype L := Fintype.ofEquiv _ e.symm
    let B := {A : L // Function.Surjective A} × Vec 3
    let D (j : B) := Finset.univ.filter fun x => j.1.val x = j.2
    have hb : Fintype.card B ≤ 8 * 8 ^ k := by
      dsimp only [B]
      rw [Fintype.card_prod, cardVec]
      have hL : Fintype.card L = (2^k)^3 := by
        rw [Fintype.card_congr e]
        exact (Fintype.card_congr (Equiv.refl (Fin 3 → Vec k))).trans (by rw [Fintype.card_fun, cardVec, Fintype.card_fin])
      have h := Fintype.card_subtype_le (fun A : L => Function.Surjective A)
      rw [hL] at h
      calc
        _ ≤ (2^k)^3 * 2^3 := Nat.mul_le_mul_right _ h
        _ = _ := by rw [← pow_mul, mul_comm k 3, pow_mul]; ring
    obtain ⟨s, hs, hd⟩ := sample D k hk (by rwa [cardVec]) (fun j => by
      rw [cardVec]; exact F _ j.1.property _) hb
    refine ⟨s, hs, fun A hA t => ?_⟩
    have h := hd (⟨A, hA⟩, t)
    have he : s ∩ D (⟨A, hA⟩, t) = s.filter (fun x => A x = t) := by
      ext x
      simp [D]
    rw [he] at h
    omega
  · rw [min_eq_right (by omega)]
    refine ⟨Finset.univ, by rw [Finset.card_univ, cardVec], fun A hA t => ?_⟩
    rw [Finset.card_univ, cardVec]
    have := F A hA t
    omega

theorem queries (k : ℕ) (hk : 4 ≤ k) :
    ∃ q : Fin (min (256*k) (2^k)) ↪ Vec k,
      ∀ (A : Vec k →ₗ[ZMod 2] Vec 3), Function.Surjective A → ∀ t,
        min (256*k) (2^k) ≤ 16 * (Finset.univ.filter fun j => A (q j) = t).card := by
  classical
  obtain ⟨s, hs, hA⟩ := querySet k hk
  rw [← hs]
  let e := s.equivFin.symm
  refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _), fun A h t => ?_⟩
  have hc : (Finset.univ.filter (fun j => A (e j).val = t)).card =
      (s.filter (fun x => A x = t)).card := by
    refine Finset.card_bij (fun j _ => (e j).val) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨(e j).property, (Finset.mem_filter.mp hj).2⟩
    · intro i _ j _ hij
      exact e.injective (Subtype.ext hij)
    · intro x hx
      obtain ⟨hx, ht⟩ := Finset.mem_filter.mp hx
      refine ⟨e.symm ⟨x, hx⟩, ?_, ?_⟩ <;> simp [ht]
  change s.card ≤ 16 * (Finset.univ.filter (fun j => A (e j).val = t)).card
  rw [hc]
  exact hA A h t

theorem err_sum (n m : ℕ) (F T : Fin n → Fin m → Bool) :
    ((Finset.univ : Finset (Fin n × Fin m)).filter (fun z => T z.1 z.2 ≠ F z.1 z.2)).card =
      ∑ x : Fin m, ((Finset.univ : Finset (Fin n)).filter (fun u => T u x ≠ F u x)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun z : Fin n × Fin m => z.2)
    (t := (Finset.univ : Finset (Fin m))) (fun z _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  refine Finset.card_bij' (fun z _ => z.1) (fun u _ => (u, x)) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    obtain ⟨h1, h2⟩ := hz
    subst h2
    exact h1
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨hu, trivial⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨h1, h2⟩ := hz
    subst h2
    rfl
  · intro u hu
    rfl

theorem clause3 (n m p : ℕ) (F T : Fin n → Fin m → Bool) (code : Fin m → Fin p → Bool)
    (S : Finset (Fin p))
    (h1 : ∀ x y : Fin m, (∀ i ∈ S, code x i = code y i) → ∀ u : Fin n, T u x = T u y)
    (δ : ℕ)
    (hδ : ∀ x y : Fin m, x ≠ y →
      δ ≤ ((Finset.univ : Finset (Fin n)).filter (fun u => F u x ≠ F u y)).card) :
    δ * m ≤ δ * 2 ^ S.card +
      2 * ((Finset.univ : Finset (Fin n × Fin m)).filter (fun z => T z.1 z.2 ≠ F z.1 z.2)).card := by
  classical
  rw [err_sum]
  set err : Fin m → ℕ := fun x => ((Finset.univ : Finset (Fin n)).filter (fun u => T u x ≠ F u x)).card
    with herr
  set Reps : Finset (Fin m) := Finset.univ.filter (fun x => ∀ y : Fin m,
    (∀ i ∈ S, code x i = code y i) → err x < err y ∨ (err x = err y ∧ x ≤ y)) with hReps
  have hcard : Reps.card ≤ 2 ^ S.card := by
    have h2 : Fintype.card (S → Bool) = 2 ^ S.card := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    rw [← h2, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun x => fun i : S => code x i.1) (fun x _ => Finset.mem_univ _) ?_
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
    have hy' := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
    have hk : ∀ i ∈ S, code x i = code y i := fun i hi => congrFun hxy ⟨i, hi⟩
    have a := hx' y hk
    have b := hy' x (fun i hi => (hk i hi).symm)
    rcases a with a | ⟨a1, a2⟩
    · rcases b with b | ⟨b1, b2⟩ <;> omega
    · rcases b with b | ⟨b1, b2⟩
      · omega
      · exact le_antisymm a2 b2
  have hpt : ∀ x : Fin m, x ∉ Reps → δ ≤ 2 * err x := by
    intro x hx
    have hx2 : ¬ ∀ y : Fin m, (∀ i ∈ S, code x i = code y i) →
        err x < err y ∨ (err x = err y ∧ x ≤ y) := by
      intro h
      exact hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    push Not at hx2
    obtain ⟨y, hk, hlt, himp⟩ := hx2
    have hne : x ≠ y := by
      intro hxy
      subst hxy
      exact absurd (himp rfl) (by simp)
    have hle : err y ≤ err x := by omega
    have hT := h1 x y hk
    have hsub : ((Finset.univ : Finset (Fin n)).filter (fun u => F u x ≠ F u y)) ⊆
        ((Finset.univ : Finset (Fin n)).filter (fun u => T u x ≠ F u x)) ∪
        ((Finset.univ : Finset (Fin n)).filter (fun u => T u y ≠ F u y)) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hu ⊢
      by_contra hcon
      push Not at hcon
      exact hu (by rw [← hcon.1, ← hcon.2, hT u])
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hd := hδ x y hne
    have e1 : err x = ((Finset.univ : Finset (Fin n)).filter (fun u => T u x ≠ F u x)).card := rfl
    have e2 : err y = ((Finset.univ : Finset (Fin n)).filter (fun u => T u y ≠ F u y)).card := rfl
    omega
  have hsum : δ * (Finset.univ \ Reps).card ≤ ∑ x : Fin m, 2 * err x := by
    calc δ * (Finset.univ \ Reps).card = ∑ _x ∈ Finset.univ \ Reps, δ := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ Finset.univ \ Reps, 2 * err x :=
          Finset.sum_le_sum (fun x hx => hpt x (Finset.mem_sdiff.1 hx).2)
      _ ≤ ∑ x : Fin m, 2 * err x :=
          Finset.sum_le_sum_of_subset (Finset.sdiff_subset)
  have hm : (Finset.univ \ Reps).card + Reps.card = m := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  rw [← Finset.mul_sum] at hsum
  have h3 : δ * m = δ * (Finset.univ \ Reps).card + δ * Reps.card := by
    rw [← mul_add, hm]
  have h4 : δ * Reps.card ≤ δ * 2 ^ S.card := Nat.mul_le_mul_left _ hcard
  rw [h3, add_comm (δ * 2 ^ S.card)]
  exact Nat.add_le_add hsum h4

theorem colBool : ∀ (a b : ZMod 2) (r c d : Bool),
    (Bool.xor (decide (a = 1)) (Bool.xor r c) ≠
      Bool.xor (decide (b = 1)) (Bool.xor r d)) ↔
      a + b = (if c = d then 1 else 0) := by decide

theorem colDistance {k m : ℕ} (name : Fin (2^k) ≃ Vec k) (q : Fin m ↪ Vec k)
    (r : Fin (2^k) → Bool) (c : Fin m → Bool) (x y : Fin m) (hxy : x ≠ y) :
    2 * (Finset.univ.filter (fun u =>
      Bool.xor (decide (dt (name u) (q x) = 1)) (Bool.xor (r u) (c x)) ≠
      Bool.xor (decide (dt (name u) (q y) = 1)) (Bool.xor (r u) (c y)))).card = 2^k := by
  classical
  let w := q x + q y
  have hw : w ≠ 0 := fun h => hxy (q.injective (funext fun i => z2_eq_of_add _ _ (congrFun h i)))
  obtain ⟨a, ha⟩ := exists_one w hw
  let f : Vec k →+ ZMod 2 :=
    { toFun := fun u => dt w u
      map_zero' := by simp [dt]
      map_add' := dt_add_right w }
  have hf : Function.Surjective f := fun t =>
    ⟨Pi.single a t, by change dt w _ = _; rw [dt_single, ha, one_mul]⟩
  let t : ZMod 2 := if c x = c y then 1 else 0
  have hh := fiberCount f hf t
  rw [ZMod.card, cardVec] at hh
  refine Eq.trans ?_ hh
  apply congrArg (2 * ·)
  have hdt (z : Vec k) : dt w z = dt z (q x) + dt z (q y) := by
    change dt (q x + q y) z = _
    rw [show dt (q x + q y) z = dt z (q x + q y) by unfold dt; simp_rw [mul_comm]]
    exact dt_add_right _ _ _
  apply Finset.card_bij' (fun u _ => name u) (fun z _ => name.symm z)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    change dt w (name u) = t
    rw [hdt]
    exact (colBool _ _ _ _ _).mp hu
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hz ⊢
    apply (colBool _ _ _ _ _).mpr
    rw [← hdt]
    exact hz
  · simp
  · simp

end PEqualNP.Outside.L_meta_25791_aux

theorem PEqualNP.Outside.L_meta_25791 :
∀ k : ℕ, 4 ≤ k →
  let F := ZMod 2
  let V := Fin k → F
  let N := 2^k
  let m := min (256*k) N
  let dot := fun (u v : V) => ∑ i : Fin k, u i * v i
  ∃ query : Fin m ↪ V,
    (∀ (A : V →ₗ[F] (Fin 3 → F)), Function.Surjective A →
      ∀ t : Fin 3 → F, m ≤ 16*((Finset.univ : Finset (Fin m)).filter (fun j => A (query j) = t)).card) ∧
    ∀ (name : Fin N ≃ V) (p : ℕ) (code : Fin m → Fin p → Bool)
        (r : Fin N → Bool) (c : Fin m → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit),
      (∀ g ∈ C.gates, g.inputs.length ≤ 2) →
      let T := fun (u : Fin N) (j : Fin m) =>
        C.eval (List.ofFn (fun i : Fin N => decide (i = u)) ++ List.ofFn (code j))
      let e := ((Finset.univ : Finset (Fin N × Fin m)).filter (fun z =>
        T z.1 z.2 ≠ Bool.xor (decide (dot (name z.1) (query z.2) = 1)) (Bool.xor (r z.1) (c z.2)))).card
      let b := C.gates.countP (fun g => g.inputs.length == 2)
      ∃ S : Finset (Fin p),
        (∀ i j : Fin m, (∀ x ∈ S, code i x = code j x) → ∀ u : Fin N, T u i = T u j) ∧
        m*(4*N+S.card) ≤ m*(3*b+12)+96*e ∧ N*m ≤ N*2^S.card+4*e := by
  intro k hk F V N m dot
  obtain ⟨q, hq⟩ := PEqualNP.Outside.L_meta_25791_aux.queries k hk
  refine ⟨q, hq, ?_⟩
  intro name p code r c C hC T e b
  have hdv : 16 ∣ m := by
    dsimp [m, N]
    rcases le_total (256*k) (2^k) with h | h
    · rw [min_eq_left h]
      exact ⟨16*k, by ring⟩
    · rw [min_eq_right h]
      exact Nat.pow_dvd_pow 2 hk
  obtain ⟨d, hd⟩ := hdv
  have hmp : 0 < m := by dsimp [m, N]; positivity
  have hden (A : V →ₗ[F] (Fin 3 → F)) (hA : Function.Surjective A) (t : Fin 3 → F) :
      d ≤ (Finset.univ.filter (fun j => A (q j) = t)).card := by
    have h : m ≤ 16 * _ := hq A hA t
    omega
  obtain ⟨S, h1, h2⟩ := PEqualNP.Outside.L_meta_25791_aux.main k m d (by omega)
    (by omega) name q hden p code r c C hC
  refine ⟨S, h1, ?_, ?_⟩
  · change d * (4*N+S.card) ≤ d * (3*b+8) + 4*e at h2
    rw [hd]
    nlinarith
  · let G (u : Fin N) (j : Fin m) :=
      Bool.xor (decide (dot (name u) (q j) = 1)) (Bool.xor (r u) (c j))
    have hN : 2 * (N / 2) = N := by
      dsimp [N]
      obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      rw [pow_succ]; omega
    have hsep (x y : Fin m) (hxy : x ≠ y) :
        N / 2 ≤ (Finset.univ.filter fun u => G u x ≠ G u y).card := by
      have h : 2 * (Finset.univ.filter fun u => G u x ≠ G u y).card = N :=
        PEqualNP.Outside.L_meta_25791_aux.colDistance name q r c x y hxy
      omega
    have h := PEqualNP.Outside.L_meta_25791_aux.clause3 N m p G T code S h1 (N / 2) hsep
    change (N/2)*m ≤ (N/2)*2^S.card + 2*e at h
    calc
      N*m = 2*((N/2)*m) := by rw [← Nat.mul_assoc, hN]
      _ ≤ 2*((N/2)*2^S.card + 2*e) := Nat.mul_le_mul_left _ h
      _ = N*2^S.card + 4*e := by rw [Nat.mul_add, ← Nat.mul_assoc, hN]; ring
