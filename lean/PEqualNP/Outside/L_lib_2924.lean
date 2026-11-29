import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2924_aux

noncomputable section
open Classical Finset
abbrev Col := Fin 3
abbrev W (k : ℕ) := Fin k → Col
abbrev L (k : ℕ) := Fin k → Col → Col
abbrev Tr (q : ℕ) := Fin q → Bool
abbrev Ask (k q : ℕ) := Fin q → Tr q → Option (Fin k × Col)
abbrev D (a b : ℕ) := (Fin a → Col) × (Fin b → Fin 2)
abbrev Ix (a b c : ℕ) := Fin a ⊕ (Fin b ⊕ Fin c)
def loss {k} (h : L k) (w : W k) :=
  (univ.filter fun i => ∃ e, e ≠ w i ∧ h i e ≠ w i).card
def valid {k} (h : L k) := ∀ i e, h i e ≠ e
def reply {k} (w : W k) (z : Option (Fin k × Col)) :=
  z.elim false (fun p => decide (w p.1 = p.2))
def Causal {k q} (ask : Ask k q) := ∀ j a b, (∀ i, i < j → a i = b i) → ask j a = ask j b
def Policy (k q s B : ℕ) := ∃ (ask : Ask k q) (menu : Tr q → Finset (L k)),
  Causal ask ∧ (∀ t, (menu t).card ≤ B ∧ ∀ h ∈ menu t, valid h) ∧
  ∀ w t, (∀ j, t j = reply w (ask j t)) → ∃ h ∈ menu t, loss h w ≤ s
def Cover (a b s B : ℕ) := ∃ C : Finset (D a b), C.card ≤ B ∧ ∀ x : D a b, ∃ y ∈ C,
  hammingDist x.1 y.1 + hammingDist x.2 y.2 ≤ s

def Good (f : Col → Col) (x : Col) := ∀ e, e ≠ x → f e = x
lemma unique_good : ∀ (f : Col → Col) (x y : Col), Good f x → Good f y → x = y := by
  intro f x y hx hy
  obtain ⟨e, h₁, h₂⟩ : ∃ e : Col, e ≠ x ∧ e ≠ y := by
    fin_cases x <;> fin_cases y <;> decide
  exact (hx e h₁).symm.trans (hy e h₂)
def sink (f : Col → Col) : Col := if h : ∃ x, Good f x then h.choose else 0
lemma sink_eq {f : Col → Col} {x : Col} (hx : Good f x) : sink f = x := by
  rw [sink, dite_eq_left ⟨x, hx⟩]
  exact unique_good _ _ _ (Classical.choose_spec _) hx
lemma sink_dist {k} (h : L k) (w : W k) :
    hammingDist w (fun i => sink (h i)) ≤ loss h w := by
  apply Finset.card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  by_contra! hh
  exact hi (sink_eq hh).symm

def orient (x e : Col) : Col := if e = x then x + 1 else x
lemma orient_valid : ∀ x e, orient x e ≠ e := by decide
lemma orient_loss {k} (v w : W k) :
    loss (fun i => orient (v i)) w ≤ hammingDist w v := by
  apply Finset.card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  obtain ⟨e, he, hf⟩ := hi
  intro h
  exact hf (by simp [orient, ← h, he])

def assemble {k a b c} (E : Ix a b c ≃ Fin k) (f : Fin a → Col)
    (g : Fin b → Col) (h : Fin c → Col) : W k :=
  fun i => Sum.elim f (Sum.elim g h) (E.symm i)

lemma split_dist {k a b c} (E : Ix a b c ≃ Fin k) (v w : W k) :
    hammingDist v w =
    hammingDist (fun i => v (E (.inl i))) (fun i => w (E (.inl i))) +
    hammingDist (fun i => v (E (.inr (.inl i)))) (fun i => w (E (.inr (.inl i)))) +
    hammingDist (fun i => v (E (.inr (.inr i)))) (fun i => w (E (.inr (.inr i)))) := by
  simp only [hammingDist, Finset.card_filter]
  rw [← E.sum_comp (fun i => if v i ≠ w i then 1 else 0)]
  simp [Fintype.sum_sum_type, add_assoc]

lemma cover_zero (a b B : ℕ) : Cover a b 0 B ↔ 3^a * 2^b ≤ B := by
  classical
  have hc : (univ : Finset (D a b)).card = 3^a * 2^b := by simp [D, Fintype.card_prod]
  constructor
  · rintro ⟨C, hC, near⟩
    have hall : univ ⊆ C := by
      intro x _
      obtain ⟨y, hy, h⟩ := near x
      have h₁ : hammingDist x.1 y.1 = 0 := by omega
      have h₂ : hammingDist x.2 y.2 = 0 := by omega
      have : x = y := Prod.ext (hammingDist_eq_zero.mp h₁) (hammingDist_eq_zero.mp h₂)
      simpa [this] using hy
    exact hc ▸ (Finset.card_le_card hall).trans hC
  · intro h
    exact ⟨univ, hc ▸ h, fun x => ⟨x, mem_univ _, by simp⟩⟩

abbrev Box (k : ℕ) := Fin k → Finset Col
def cost {k} (S : Box k) := ∑ i, (3 - (S i).card)
def Inside {k} (S : Box k) (w : W k) := ∀ i, w i ∈ S i

lemma cut {k} (S : Box k) (non : ∀ i, (S i).Nonempty) (z : Option (Fin k × Col)) :
    ∃ (d : Bool) (T : Box k), (∀ i, (T i).Nonempty) ∧ cost T ≤ cost S + 1 ∧
      ∀ w, Inside T w → Inside S w ∧ d = reply w z := by
  classical
  cases z with
  | none => exact ⟨false, S, non, by omega, fun _ hw => ⟨hw, rfl⟩⟩
  | some z =>
    obtain ⟨j, v⟩ := z
    by_cases hn : ((S j).erase v).Nonempty
    · let T := Function.update S j ((S j).erase v)
      have hj : T j = (S j).erase v := Function.update_self ..
      have ho (i) (hi : i ≠ j) : T i = S i := Function.update_of_ne hi ..
      refine ⟨false, T, fun i => ?_, ?_, fun w hw => ⟨fun i => ?_, ?_⟩⟩
      · by_cases hi : i = j
        · simpa [hi, hj] using hn
        · simpa [ho i hi] using non i
      · have hjc : (S j).card ≤ ((S j).erase v).card + 1 := by
          by_cases hv : v ∈ S j
          · rw [Finset.card_erase_of_mem hv]; omega
          · simp [Finset.erase_eq_of_notMem hv]
        unfold cost
        rw [← Finset.add_sum_erase _ _ (mem_univ j), ← Finset.add_sum_erase _ (fun i => 3 - (S i).card) (mem_univ j)]
        rw [hj]
        have eq : (∑ i ∈ univ.erase j, (3 - (T i).card)) =
            ∑ i ∈ univ.erase j, (3 - (S i).card) :=
          sum_congr rfl (fun i hi => by rw [ho i (mem_erase.mp hi).1])
        omega
      · by_cases hi : i = j
        · subst i
          exact (mem_erase.mp (hj ▸ hw j)).2
        · exact ho i hi ▸ hw i
      · have hne := (mem_erase.mp (hj ▸ hw j)).1
        simp [reply, hne]
    · refine ⟨true, S, non, by omega, fun w hw => ⟨hw, ?_⟩⟩
      have heq : w j = v := by
        by_contra h
        exact hn ⟨w j, mem_erase.mpr ⟨h, hw j⟩⟩
      simp [reply, heq]

lemma adversary {k q} (ask : Ask k q) (causal : Causal ask) :
    ∃ (t : Tr q) (S : Box k), (∀ i, (S i).Nonempty) ∧ cost S ≤ q ∧
      ∀ w, Inside S w → ∀ j, t j = reply w (ask j t) := by
  classical
  have step (n : ℕ) (hn : n ≤ q) :
      ∃ (t : Tr q) (S : Box k), (∀ i, (S i).Nonempty) ∧ cost S ≤ n ∧
        ∀ w, Inside S w → ∀ j : Fin q, j.val < n → t j = reply w (ask j t) := by
    induction n with
    | zero =>
      exact ⟨fun _ => false, fun _ => univ, fun _ => univ_nonempty,
        by simp [cost], fun _ _ _ h => by omega⟩
    | succ n ih =>
      obtain ⟨t, S, non, hc, history⟩ := ih (by omega)
      let j : Fin q := ⟨n, by omega⟩
      obtain ⟨d, T, nonT, hcT, resp⟩ := cut S non (ask j t)
      let u := Function.update t j d
      have same (i : Fin q) (hi : i < j) : u i = t i := Function.update_of_ne (ne_of_lt hi) ..
      refine ⟨u, T, nonT, by omega, fun w hw i hi => ?_⟩
      obtain ⟨hwS, hd⟩ := resp w hw
      have hij : i ≤ j := Nat.le_of_lt_succ hi
      rw [causal i u t (fun l hl => same l (lt_of_lt_of_le hl hij))]
      rcases lt_or_eq_of_le hij with h | rfl
      · exact (same i h).trans (history w hwS i h)
      · exact (Function.update_self ..).trans hd
  obtain ⟨t, S, hn, hc, h⟩ := step q le_rfl
  exact ⟨t, S, hn, hc, fun w hw j => h w hw j j.isLt⟩

lemma shape {k} (S : Box k) (non : ∀ i, (S i).Nonempty) :
    ∃ a b c, ∃ E : Ix a b c ≃ Fin k,
      a+b+c = k ∧ 2*c+b = cost S ∧
      (∀ i, (S (E (.inl i))).card = 3) ∧
      (∀ i, (S (E (.inr (.inl i)))).card = 2) := by
  classical
  let P (i : Fin k) := (S i).card = 3
  let Q (i : {i // ¬ P i}) := (S i.val).card = 2
  let eA := (Fintype.equivFin {i // P i}).symm
  let eB := (Fintype.equivFin {i // Q i}).symm
  let eC := (Fintype.equivFin {i // ¬ Q i}).symm
  let E := ((Equiv.sumCongr eA (Equiv.sumCongr eB eC)).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCompl Q))).trans (Equiv.sumCompl P)
  let a := Fintype.card {i // P i}
  let b := Fintype.card {i // Q i}
  let c := Fintype.card {i // ¬ Q i}
  have hA (i : Fin a) : (S (E (.inl i))).card = 3 := (eA i).property
  have hB (i : Fin b) : (S (E (.inr (.inl i)))).card = 2 := (eB i).property
  have hC (i : Fin c) : (S (E (.inr (.inr i)))).card = 1 := by
    let j := E (.inr (.inr i))
    have h₁ : (S j).card ≠ 3 := (eC i).val.property
    have h₂ : (S j).card ≠ 2 := (eC i).property
    have h₃ := Finset.card_pos.mpr (non j)
    have h₄ : (S j).card ≤ 3 := by simpa using (Finset.card_le_univ (S j))
    change (S j).card = 1
    omega
  refine ⟨a, b, c, E, ?_, ?_, hA, hB⟩
  · simpa only [Fintype.card_sum, Fintype.card_fin, add_assoc] using Fintype.card_congr E
  · unfold cost
    rw [← E.sum_comp (fun i => 3 - (S i).card)]
    simp [Fintype.sum_sum_type, hA, hB, hC, Nat.mul_comm, Nat.add_comm, a, b, c] at *

def alphabet {n : ℕ} (A : Finset Col) (hc : A.card = n+1) : Fin (n+1) ≃ A :=
  (Fintype.equivFinOfCardEq (by simpa using hc : Fintype.card A = n+1)).symm
def readColor {n : ℕ} (A : Finset Col) (hc : A.card = n+1) (v : Col) : Fin (n+1) :=
  if h : v ∈ A then (alphabet A hc).symm ⟨v,h⟩ else 0
lemma read_write {n : ℕ} (A : Finset Col) (hc : A.card = n+1) (v : Fin (n+1)) :
    readColor A hc (alphabet A hc v).val = v := by
  simp [readColor, (alphabet A hc v).property]

lemma lower {k q s B} (p : Policy k q s B) :
    ∃ c b, c+b ≤ k ∧ 2*c+b ≤ q ∧ Cover (k-c-b) b s B := by
  classical
  obtain ⟨ask, menu, caus, hm, hp⟩ := p
  obtain ⟨t, S, non, hc, ht⟩ := adversary ask caus
  obtain ⟨a,b,c,E,hk,hcost,hA,hB⟩ := shape S non
  refine ⟨c,b,by omega,by omega,?_⟩
  have ha : k-c-b = a := by omega
  rw [ha]
  let A (i : Fin a) := S (E (.inl i))
  let F (i : Fin b) := S (E (.inr (.inl i)))
  let project (w : W k) : D a b :=
    (fun i => readColor (A i) (hA i) (w (E (.inl i))),
     fun i => readColor (F i) (hB i) (w (E (.inr (.inl i)))))
  let lift (x : D a b) := assemble E
    (fun i => (alphabet (A i) (hA i) (x.1 i)).val)
    (fun i => (alphabet (F i) (hB i) (x.2 i)).val)
    (fun i => (non (E (.inr (.inr i)))).choose)
  have inside (x : D a b) : Inside S (lift x) := by
    intro i
    obtain ⟨j,rfl⟩ := E.surjective i
    rcases j with j | (j | j)
    · simp [lift, assemble, A]
    · simp [lift, assemble, F]
    · simpa [lift, assemble] using (non (E (.inr (.inr j)))).choose_spec
  have back (x : D a b) : project (lift x) = x := by
    apply Prod.ext <;> funext i <;> simp [project, lift, assemble, read_write]
  have contraction (v w : W k) : hammingDist (project v).1 (project w).1 +
      hammingDist (project v).2 (project w).2 ≤ hammingDist v w := by
    rw [split_dist E]
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    exact Nat.add_le_add
      (hammingDist_comp_le_hammingDist (fun i => readColor (A i) (hA i)))
      (hammingDist_comp_le_hammingDist (fun i => readColor (F i) (hB i)))
  let center (h : L k) := project (fun i => sink (h i))
  refine ⟨(menu t).image center, card_image_le.trans (hm t).1, fun x => ?_⟩
  obtain ⟨h, hh, near⟩ := hp (lift x) t (ht _ (inside x))
  refine ⟨center h, mem_image_of_mem _ hh, ?_⟩
  have hd := (contraction (lift x) (fun i => sink (h i))).trans ((sink_dist h _).trans near)
  simpa only [back, center] using hd

def binRead (v : Col) : Fin 2 := if v = 2 then 1 else 0
def binWrite (bit : Bool) (v : Fin 2) : Col := if bit then 0 else if v = 1 then 2 else 1
def fixedWrite (first second : Bool) : Col := if first then 0 else if second then 1 else 2
lemma bin_round : ∀ v : Col, binWrite (decide (v = 0)) (binRead v) = v := by decide
lemma fixed_round : ∀ v : Col, fixedWrite (decide (v = 0)) (decide (v = 1)) = v := by decide

lemma upper {k q s B c b} (hk : c+b ≤ k) (hq : 2*c+b ≤ q)
    (cover : Cover (k-c-b) b s B) : Policy k q s B := by
  classical
  let a := k-c-b
  have hs : a+(b+c) = k := by dsimp [a]; omega
  let E : Ix a b c ≃ Fin k := Fintype.equivOfCardEq (by simp [Ix,hs])
  let T := Fin c ⊕ (Fin c ⊕ Fin b)
  let addresses : T ≃ Fin (2*c+b) := Fintype.equivOfCardEq (by simp [T]; omega)
  let slot : T ↪ Fin q := addresses.toEmbedding.trans (Fin.castLEEmb hq)
  let fa (i : Fin a) : Fin k := E (.inl i)
  let bi (i : Fin b) : Fin k := E (.inr (.inl i))
  let fx (i : Fin c) : Fin k := E (.inr (.inr i))
  let probe : T → Option (Fin k × Col) := Sum.elim (fun i => some (fx i, 0))
    (Sum.elim (fun i => some (fx i, 1)) (fun i => some (bi i, 0)))
  let query := Function.extend slot probe (fun _ => none)
  let ask : Ask k q := fun j _ => query j
  have atSlot (j : T) : query (slot j) = probe j := slot.injective.extend_apply _ _ _
  let paint (t : Tr q) (x : D a b) := assemble E x.1
    (fun i => binWrite (t (slot (.inr (.inr i)))) (x.2 i))
    (fun i => fixedWrite (t (slot (.inl i))) (t (slot (.inr (.inl i)))))
  let layout (t : Tr q) (x : D a b) : L k := fun i => orient (paint t x i)
  obtain ⟨C, hC, near⟩ := cover
  refine ⟨ask, fun t => C.image (layout t), fun _ _ _ _ => rfl, fun t => ⟨card_image_le.trans hC, ?_⟩, ?_⟩
  · intro h hh
    obtain ⟨x, _, rfl⟩ := mem_image.mp hh
    exact fun i e => orient_valid _ _
  · intro w t ok
    have bits (j : T) : t (slot j) = reply w (probe j) := by
      simpa only [ask, atSlot] using ok (slot j)
    let x : D a b := (fun i => w (fa i), fun i => binRead (w (bi i)))
    have reconstruct : paint t x = w := by
      funext i
      obtain ⟨j,rfl⟩ := E.surjective i
      rcases j with j | (j | j)
      · simp [paint, assemble, x, fa]
      · simpa [paint, assemble, x, bits, probe, reply, bi] using bin_round (w (bi j))
      · simpa [paint, assemble, bits, probe, reply, fx] using fixed_round (w (fx j))
    obtain ⟨y,hy,hd⟩ := near x
    refine ⟨layout t y, mem_image_of_mem _ hy, (orient_loss (paint t y) w).trans ?_⟩
    rw [← reconstruct]
    rw [split_dist E]
    simp only [paint, assemble, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
      hammingDist_self, add_zero]
    exact (Nat.add_le_add_left
      (hammingDist_comp_le_hammingDist (x := x.2) (y := y.2)
        (fun i => binWrite (t (slot (.inr (.inr i)))))) _).trans hd

def optimum (k m : ℕ) := 2^(m % 2) * 3^(k-m/2-m % 2)

lemma next_le {k m : ℕ} (hm : m < 2*k) : optimum k (m+1) ≤ optimum k m := by
  unfold optimum
  by_cases he : m % 2 = 0
  · have h₁ : (m+1) % 2 = 1 := by omega
    have h₂ : k-m/2 = (k-(m+1)/2-1)+1 := by omega
    rw [he, h₁, Nat.sub_zero, h₂, pow_succ]
    simp only [pow_zero, one_mul]
    omega
  · have h₀ : m % 2 = 1 := by omega
    have h₁ : (m+1) % 2 = 0 := by omega
    have h₂ : k-(m+1)/2 = k-m/2-1 := by omega
    rw [h₀,h₁,Nat.sub_zero,h₂]
    simp only [pow_one, pow_zero, one_mul]
    omega

lemma later_le {k m r : ℕ} (hm : m ≤ r) (hr : r ≤ 2*k) : optimum k r ≤ optimum k m := by
  induction r, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (next_le (by omega)).trans (ih (by omega))

lemma pair_singles {k c b : ℕ} (hc : c+b ≤ k) :
    optimum k (2*c+b) ≤ 3^(k-c-b) * 2^b := by
  let d := b/2
  let p := b % 2
  have hp : (2*c+b) % 2 = p := by dsimp [p]; omega
  have he : k-(2*c+b)/2-p = (k-c-b)+d := by dsimp [p,d]; omega
  have hb : 2^b = 2^p * 4^d := by
    calc 2^b = 2^(p+2*d) := by congr 1; dsimp [p,d]; omega
         _ = 2^p * 4^d := by rw [pow_add, pow_mul]; rfl
  have hpow : 3^d ≤ 4^d := Nat.pow_le_pow_left (by decide) _
  unfold optimum
  rw [hp,he,pow_add,hb]
  calc 2^p * (3^(k-c-b) * 3^d) = 3^(k-c-b) * (2^p * 3^d) := by ac_rfl
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)

lemma least_zero (k q : ℕ) : IsLeast {B : ℕ | Policy k q 0 B} (optimum k (min q (2*k))) := by
  let r := min q (2*k)
  have hrq : r ≤ q := min_le_left _ _
  have hrk : r ≤ 2*k := min_le_right _ _
  constructor
  · apply upper (c := r/2) (b := r % 2) (by omega) (by omega)
    apply (cover_zero ..).mpr
    exact le_of_eq (Nat.mul_comm _ _)
  · intro B hB
    obtain ⟨c,b,hk,hq,hcov⟩ := lower hB
    have hm : 2*c+b ≤ r := le_min hq (by omega)
    exact (later_le hm hrk).trans ((pair_singles hk).trans ((cover_zero ..).mp hcov))

end
end PEqualNP.Outside.L_lib_2924_aux

open PEqualNP.Outside.L_lib_2924_aux
theorem PEqualNP.Outside.L_lib_2924 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k q s : Nat,
  let Site := Fin k
  let Color := Fin 3
  let Word := Site → Color
  let Layout := Site → Color → Color
  let Tr := Fin q → Bool
  let valid := fun (h : Layout) => ∀ i e, h i e ≠ e
  let loss := fun (h : Layout) (w : Word) =>
    ((Finset.univ : Finset Site).filter (fun i => ∃ e : Color, e ≠ w i ∧ h i e ≠ w i)).card
  let policy := fun (B : Nat) =>
    ∃ (ask : Fin q → Tr → Option (Site × Color)) (menu : Tr → Finset Layout),
      (∀ j a b, (∀ i, i < j → a i = b i) → ask j a = ask j b) ∧
      (∀ tr, (menu tr).card ≤ B ∧ ∀ h ∈ menu tr, valid h) ∧
      ∀ (w : Word) (tr : Tr),
        (∀ j, tr j = (ask j tr).elim false (fun z => decide (w z.1 = z.2))) →
        ∃ h ∈ menu tr, loss h w ≤ s
  let cover := fun (a b B : Nat) =>
    let D := (Fin a → Fin 3) × (Fin b → Fin 2)
    ∃ C : Finset D, C.card ≤ B ∧ ∀ x : D, ∃ y ∈ C,
      ((Finset.univ : Finset (Fin a)).filter (fun i => x.1 i ≠ y.1 i)).card +
      ((Finset.univ : Finset (Fin b)).filter (fun i => x.2 i ≠ y.2 i)).card ≤ s
  let r := min q (2*k)
  (∀ B, (policy B ↔ ∃ c b : Nat, c+b ≤ k ∧ 2*c+b ≤ q ∧ cover (k-c-b) b B)) ∧
  (s = 0 → IsLeast {B : Nat | policy B} (2^(r % 2)*3^(k-r/2-r % 2)))) := by
  classical
  intro k q s Site Color Word Layout Transcript val loc pol cov r
  have pEq (B : ℕ) : pol B = Policy k q s B := by
    dsimp only [pol, val, loc, Policy, Causal, reply, loss, valid, Site, Color, Word, Layout, Transcript]
    congr!
  have cEq (a b B : ℕ) : cov a b B = Cover a b s B := by
    dsimp only [cov, Cover, hammingDist, D]
    congr!
  simp only [pEq,cEq]
  constructor
  · exact fun _ => ⟨lower, fun ⟨_,_,hk,hq,h⟩ => upper hk hq h⟩
  · rintro rfl
    exact least_zero k q
