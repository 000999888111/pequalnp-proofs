import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3123

def sg (s : Bool) : ZMod 3 := if s then -1 else 1

theorem inj3 : ∀ p q r : ZMod 3, p ≠ q → p ≠ r → q ≠ r →
    ∃ s : Bool, q = p + sg s * 1 ∧ r = p + sg s * 2 := by decide

theorem z3_cases : ∀ j : ZMod 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide

theorem inj_form (g : ZMod 3 → ZMod 3) (hg : Function.Injective g) :
    ∃ s : Bool, ∀ j, g j = g 0 + sg s * j := by
  obtain ⟨s, h1, h2⟩ := inj3 (g 0) (g 1) (g 2)
    (fun h => absurd (hg h) (by decide)) (fun h => absurd (hg h) (by decide))
    (fun h => absurd (hg h) (by decide))
  refine ⟨s, fun j => ?_⟩
  rcases z3_cases j with rfl | rfl | rfl
  · simp
  · exact h1
  · exact h2

theorem slope : ∀ b b' sh : ZMod 3, ∀ s s' fl : Bool,
    (∀ j : ZMod 3, b + sg s * j ≠ b' + sg s' * (sh + sg fl * j)) → s = Bool.xor s' fl := by
  decide

theorem ren_inj : ∀ t : Bool, ∀ b y y' : ZMod 3,
    sg t * (y - b) = sg t * (y' - b) → y = y' := by decide

theorem ren_form : ∀ sa si : Bool, ∀ p q j : ZMod 3,
    sg sa * (p + sg si * j - q) = sg sa * (p - q) + sg (Bool.xor sa si) * j := by decide

theorem eqv_inv {α β : Type} (r : α → α → Prop) (w : α → β) (hr : ∀ i j, r i j → w i = w j)
    {i j : α} (h : Relation.EqvGen r i j) : w i = w j := by
  induction h with
  | rel x y hxy => exact hr x y hxy
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

theorem fwd (n m : ℕ) (u v : Fin m → Fin n) (K : Finset (Fin m)) (flip : Fin m → Bool)
    (shift : Fin m → ZMod 3) (tag : Fin n → Fin n) (S : Finset (Fin n))
    (htag : ∀ i j, tag i = tag j → Relation.EqvGen (fun i j => ∃ e ∈ K, u e = i ∧ v e = j) i j)
    (a : Fin n) (h : Fin n → Bool) (ha : a ∈ S)
    (hh : ∀ e ∈ K, Bool.xor (h (u e)) (h (v e)) = flip e)
    (x : Fin (9 * m) → Bool) (c : Fin n → ZMod 3 → ZMod 3)
    (hc : (∀ i, Function.Injective (c i)) ∧
      (∀ e ∈ K, ∀ j : ZMod 3, c (u e) j ≠ c (v e) (shift e + sg (flip e) * j)) ∧
      ∀ (e : Fin m) (j k : ZMod 3), c (u e) j = c (v e) k →
        (List.ofFn x).getD (9 * e.val + 3 * j.val + k.val) false = true) :
    ∃ f : Fin n → Bool × ZMod 3, (f a = (false, 0) ∧ (∀ i, i ∉ S → f i = (false, 0)) ∧
      ∀ i ∈ S, ∀ j ∈ S, tag i = tag j → Bool.xor (f i).1 (h i) = Bool.xor (f j).1 (h j)) ∧
      ∃ c' : Fin n → ZMod 3 → ZMod 3, ((∀ i, Function.Injective (c' i)) ∧
      (∀ e ∈ K, ∀ j : ZMod 3, c' (u e) j ≠ c' (v e) (shift e + sg (flip e) * j)) ∧
      ∀ (e : Fin m) (j k : ZMod 3), c' (u e) j = c' (v e) k →
        (List.ofFn x).getD (9 * e.val + 3 * j.val + k.val) false = true) ∧
      ∀ i ∈ S, ∀ j, c' i j = (f i).2 + sg (f i).1 * j := by
  obtain ⟨hinj, hK, hx⟩ := hc
  choose s hs using fun i => inj_form (c i) (hinj i)
  have hw : ∀ i j, tag i = tag j → Bool.xor (s i) (h i) = Bool.xor (s j) (h j) := by
    intro i j hij
    refine eqv_inv _ (fun i => Bool.xor (s i) (h i)) ?_ (htag i j hij)
    rintro _ _ ⟨e, he, rfl, rfl⟩
    have h1 := slope (c (u e) 0) (c (v e) 0) (shift e) (s (u e)) (s (v e)) (flip e) (by
      intro j
      rw [← hs (u e) j, ← hs (v e) (shift e + sg (flip e) * j)]
      exact hK e he j)
    show Bool.xor (s (u e)) (h (u e)) = Bool.xor (s (v e)) (h (v e))
    rw [h1, ← hh e he]
    generalize s (v e) = p
    generalize h (u e) = q
    generalize h (v e) = r
    revert p q r
    decide
  refine ⟨fun i => if i ∈ S then (Bool.xor (s a) (s i), sg (s a) * (c i 0 - c a 0))
      else (false, 0), ⟨?_, ?_, ?_⟩, fun i j => sg (s a) * (c i j - c a 0), ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [ha]
  · intro i hi
    simp [hi]
  · intro i hi j hj hij
    simp only [hi, hj, ↓reduceIte]
    rw [Bool.xor_assoc, Bool.xor_assoc, hw i j hij]
  · intro i j j' hjj
    exact hinj i (ren_inj _ _ _ _ hjj)
  · intro e he j hj
    exact hK e he j (ren_inj _ _ _ _ hj)
  · intro e j k hjk
    exact hx e j k (ren_inj _ _ _ _ hjk)
  · intro i hi j
    simp only [hi, ↓reduceIte]
    rw [hs i j]
    exact ren_form _ _ _ _ _

theorem count (n : ℕ) (tag : Fin n → Fin n) (S : Finset (Fin n)) (a : Fin n)
    (h : Fin n → Bool) (ha : a ∈ S) (keep : Finset (Fin n → Bool × ZMod 3))
    (hkeep : ∀ f, f ∈ keep ↔ (f a = (false, 0) ∧ (∀ i, i ∉ S → f i = (false, 0)) ∧
      ∀ i ∈ S, ∀ j ∈ S, tag i = tag j → Bool.xor (f i).1 (h i) = Bool.xor (f j).1 (h j)))
    (T : Finset (Fin n)) (hT : ∀ y, y ∈ T ↔ ∃ i ∈ S, tag i = y) :
    keep.card = 2 ^ (T.card - 1) * 3 ^ (S.card - 1) := by
  have htaT : tag a ∈ T := (hT _).2 ⟨a, ha, rfl⟩
  choose rep hrepS hrep using fun t : {t // t ∈ T.erase (tag a)} =>
    (hT t.1).1 (Finset.mem_of_mem_erase t.2)
  let G : ({t // t ∈ T.erase (tag a)} → Bool) → Fin n → Bool :=
    fun g t => if ht : t ∈ T.erase (tag a) then g ⟨t, ht⟩ else false
  let O : ({i // i ∈ S.erase a} → ZMod 3) → Fin n → ZMod 3 :=
    fun o i => if hi : i ∈ S.erase a then o ⟨i, hi⟩ else 0
  let φ : ({t // t ∈ T.erase (tag a)} → Bool) × ({i // i ∈ S.erase a} → ZMod 3) →
      Fin n → Bool × ZMod 3 :=
    fun p i => if i ∈ S then (Bool.xor (h i) (Bool.xor (h a) (G p.1 (tag i))), O p.2 i)
      else (false, 0)
  have hGa : ∀ g, G g (tag a) = false := fun g => dif_neg (Finset.notMem_erase (tag a) T)
  have hOa : ∀ o, O o a = 0 := fun o => dif_neg (Finset.notMem_erase a S)
  have hinj : Function.Injective φ := by
    rintro ⟨g, o⟩ ⟨g', o'⟩ hp
    simp only [Prod.mk.injEq]
    constructor
    · funext t
      have e := congrFun hp (rep t)
      simp only [φ, hrepS t, ↓reduceIte, Prod.mk.injEq] at e
      obtain ⟨e1, -⟩ := e
      have hG : ∀ g, G g t.1 = g t := fun g => dif_pos t.2
      rw [hrep t, hG, hG] at e1
      revert e1
      generalize g t = p
      generalize g' t = q
      generalize h (rep t) = r
      generalize h a = w
      revert p q r w
      decide
    · funext i
      have e := congrFun hp i.1
      simp only [φ, Finset.mem_of_mem_erase i.2, ↓reduceIte, Prod.mk.injEq] at e
      obtain ⟨-, e2⟩ := e
      have hO : ∀ o, O o i.1 = o i := fun o => dif_pos i.2
      rw [hO, hO] at e2
      exact e2
  have hφ : keep = Finset.univ.image φ := by
    ext f
    rw [hkeep, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(fun t => Bool.xor (Bool.xor (f (rep t)).1 (h (rep t))) (h a),
        fun i => (f i.1).2), Finset.mem_univ _, ?_⟩
      funext i
      by_cases hi : i ∈ S
      · simp only [φ, hi, ↓reduceIte]
        refine Prod.ext ?_ ?_
        · dsimp only
          by_cases hta : tag i = tag a
          · rw [hta]
            refine (congrArg (fun z => Bool.xor (h i) (Bool.xor (h a) z)) (hGa (fun t => Bool.xor (Bool.xor (f (rep t)).1 (h (rep t))) (h a)))).trans ?_
            have e1 := h3 i hi a ha hta
            rw [h1] at e1
            revert e1
            generalize (f i).1 = p
            generalize h i = q
            generalize h a = r
            revert p q r
            decide
          · have ht : tag i ∈ T.erase (tag a) := Finset.mem_erase.2 ⟨hta, (hT _).2 ⟨i, hi, rfl⟩⟩
            have hG : G (fun t => Bool.xor (Bool.xor (f (rep t)).1 (h (rep t))) (h a)) (tag i)
                = Bool.xor (Bool.xor (f (rep ⟨tag i, ht⟩)).1 (h (rep ⟨tag i, ht⟩))) (h a) :=
              dif_pos ht
            rw [hG, h3 _ (hrepS _) i hi (hrep _)]
            generalize (f i).1 = p
            generalize h i = q
            generalize h a = r
            revert p q r
            decide
        · dsimp only
          by_cases hia : i = a
          · rw [hia]
            exact (hOa (fun i => (f i.1).2)).trans (congrArg Prod.snd h1).symm
          · exact dif_pos (Finset.mem_erase.2 ⟨hia, hi⟩)
      · simp only [φ, hi, ↓reduceIte]
        exact (h2 i hi).symm
    · rintro ⟨p, -, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [φ, ha, ↓reduceIte, hGa, hOa]
        generalize h a = r
        revert r
        decide
      · intro i hi
        simp only [φ, hi, ↓reduceIte]
      · intro i hi j hj hij
        simp only [φ, hi, hj, ↓reduceIte]
        rw [hij]
        generalize G p.1 (tag j) = q
        generalize h i = r
        generalize h j = w
        generalize h a = z
        revert q r w z
        decide
  rw [hφ, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Fintype.card_bool,
    ZMod.card, Finset.card_erase_of_mem htaT, Finset.card_erase_of_mem ha]

theorem mem_filter_univ_g {α : Type} {F : Fintype α} {p : α → Prop} {d : DecidablePred p}
    (x : α) : x ∈ @Finset.filter α p d (@Finset.univ α F) ↔ p x := by
  simp

theorem mem_image_g {α β : Type} {d : DecidableEq β} {g : α → β} {s : Finset α} (y : β) :
    y ∈ @Finset.image α β d g s ↔ ∃ i ∈ s, g i = y := Finset.mem_image

theorem main (n m : ℕ) (sign : Bool → ZMod 3) (hs1 : sign true = -1) (hs2 : sign false = 1)
    (u v : Fin m → Fin n) (K : Finset (Fin m)) (flip : Fin m → Bool) (shift : Fin m → ZMod 3)
    (tag : Fin n → Fin n) (S : Finset (Fin n))
    (htag : ∀ i j, tag i = tag j ↔ Relation.EqvGen (fun i j => ∃ e ∈ K, u e = i ∧ v e = j) i j)
    (a : Fin n) (h : Fin n → Bool) (ha : a ∈ S)
    (hh : ∀ e ∈ K, Bool.xor (h (u e)) (h (v e)) = flip e)
    (keep : Finset (Fin n → Bool × ZMod 3))
    (hkeep : ∀ f, f ∈ keep ↔ (f a = (false, 0) ∧ (∀ i, i ∉ S → f i = (false, 0)) ∧
      ∀ i ∈ S, ∀ j ∈ S, tag i = tag j → Bool.xor (f i).1 (h i) = Bool.xor (f j).1 (h j)))
    (T : Finset (Fin n)) (hT : ∀ y, y ∈ T ↔ ∃ i ∈ S, tag i = y) :
    keep.card = 2 ^ (T.card - 1) * 3 ^ (S.card - 1) ∧
    ∀ x : Fin (9 * m) → Bool, (∃ c : Fin n → ZMod 3 → ZMod 3,
      (∀ i, Function.Injective (c i)) ∧
      (∀ e ∈ K, ∀ j : ZMod 3, c (u e) j ≠ c (v e) (shift e + sign (flip e) * j)) ∧
      ∀ (e : Fin m) (j k : ZMod 3), c (u e) j = c (v e) k →
        (List.ofFn x).getD (9 * e.val + 3 * j.val + k.val) false = true) ↔
      ∃ f ∈ keep, ∃ c : Fin n → ZMod 3 → ZMod 3, ((∀ i, Function.Injective (c i)) ∧
      (∀ e ∈ K, ∀ j : ZMod 3, c (u e) j ≠ c (v e) (shift e + sign (flip e) * j)) ∧
      ∀ (e : Fin m) (j k : ZMod 3), c (u e) j = c (v e) k →
        (List.ofFn x).getD (9 * e.val + 3 * j.val + k.val) false = true) ∧
        ∀ i ∈ S, ∀ j, c i j = (f i).2 + sign (f i).1 * j := by
  have e : sign = sg := funext fun s => by cases s <;> simp [sg, hs1, hs2]
  subst e
  refine ⟨count n tag S a h ha keep hkeep T hT, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨c, hc⟩
    obtain ⟨f, hf, c', hc', hcf⟩ := fwd n m u v K flip shift tag S
      (fun i j hij => (htag i j).1 hij) a h ha hh x c hc
    exact ⟨f, (hkeep f).2 hf, c', hc', hcf⟩
  · rintro ⟨f, -, c, hc, -⟩
    exact ⟨c, hc⟩

end PEqualNP.Outside.L_lib_3123

theorem PEqualNP.Outside.L_lib_3123 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n m : Nat,
  let V := Fin n
  let E := Fin m
  let Q := ZMod 3
  let U := (Finset.univ : Finset V)
  let sign := fun (s : Bool) => if s then (-1 : Q) else 1
  ∀ (u v : E → V) (K : Finset E) (flip : E → Bool) (shift : E → Q)
    (tag : V → V) (S : Finset V),
    let linked := fun (i j : V) => ∃ e ∈ K, u e = i ∧ v e = j
    let proper := fun (x : Fin (9 * m) → Bool) (c : V → Q → Q) =>
      (∀ i : V, Function.Injective (c i)) ∧
      (∀ e ∈ K, ∀ j : Q, c (u e) j ≠ c (v e) (shift e + sign (flip e) * j)) ∧
      ∀ (e : E) (j k : Q), c (u e) j = c (v e) k →
        (List.ofFn x).getD (9 * e.val + 3 * j.val + k.val) false = true
    (∀ i j : V, tag i = tag j ↔ Relation.EqvGen linked i j) →
    ∀ (a : V) (h : V → Bool), a ∈ S →
    (∀ e ∈ K, Bool.xor (h (u e)) (h (v e)) = flip e) →
    let keep := (Finset.univ : Finset (V → Bool × Q)).filter (fun f =>
      f a = (false, 0) ∧ (∀ i : V, i ∉ S → f i = (false, 0)) ∧
      ∀ i ∈ S, ∀ j ∈ S, tag i = tag j →
        Bool.xor (f i).1 (h i) = Bool.xor (f j).1 (h j))
    keep.card = 2 ^ ((S.image tag).card - 1) * 3 ^ (S.card - 1) ∧
    ∀ x : Fin (9 * m) → Bool, (∃ c : V → Q → Q, proper x c) ↔
      ∃ f ∈ keep, ∃ c : V → Q → Q, proper x c ∧
        ∀ i ∈ S, ∀ j : Q, c i j = (f i).2 + sign (f i).1 * j) := by
  intro n m V E Q U sign u v K flip shift tag S linked proper htag a h ha hh keep
  exact PEqualNP.Outside.L_lib_3123.main n m sign (if_pos rfl) (if_neg Bool.false_ne_true)
    u v K flip shift tag S htag a h ha hh keep
    (fun f => PEqualNP.Outside.L_lib_3123.mem_filter_univ_g f)
    (@Finset.image _ _ (fun a b => Classical.propDecidable (a = b)) tag S) (fun y => PEqualNP.Outside.L_lib_3123.mem_image_g y)
