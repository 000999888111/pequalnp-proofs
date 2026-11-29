import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.BigOperators

namespace PEqualNP.Outside.L_lib_3189

open scoped BigOperators

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

def answer {V : Type} {h : Nat} (G : SimpleGraph (V ⊕ Fin h)) (x : V → Bool) : Prop :=
  ∃ f : (V ⊕ Fin h) → Bool, (∀ v, f (Sum.inl v) = x v) ∧
    ∀ u v, G.Adj u v → f u ≠ f v

def separates {V : Type} (x y : V → Bool) : Prop :=
  ∃ u v, ¬ ((x u = x v) ↔ (y u = y v))

def delta (a b : Bool) : Bool := Bool.xor a b

theorem delta_ne_iff (a b c e : Bool) :
    delta a b ≠ delta c e ↔ ¬ ((a = c) ↔ (b = e)) := by
  cases a <;> cases b <;> cases c <;> cases e <;> decide

def cut {ι : Type} [Fintype ι] (p : ι → Prop) : Finset ι :=
  Finset.univ.filter p

theorem mem_cut {ι : Type} [Fintype ι] (p : ι → Prop) (i : ι) :
    i ∈ cut p ↔ p i := by simp [cut]

def edgeQuery {V : Type} (a b : V) : SimpleGraph (V ⊕ Fin 0) :=
  SimpleGraph.edge (Sum.inl a) (Sum.inl b)

theorem answer_edge {V : Type} (x : V → Bool) {a b : V} (hab : a ≠ b) :
    answer (edgeQuery a b) x ↔ x a ≠ x b := by
  constructor
  · rintro ⟨f, hx, hf⟩ he
    apply hf (Sum.inl a) (Sum.inl b) ((SimpleGraph.edge_adj ..).mpr
      ⟨Or.inl ⟨rfl, rfl⟩, fun h => hab (Sum.inl.inj h)⟩)
    rw [hx, hx, he]
  · intro hx
    refine ⟨Sum.elim x (fun i => Fin.elim0 i), fun _ => rfl, ?_⟩
    intro u v huv
    rcases ((SimpleGraph.edge_adj ..).mp huv).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hx
    · exact Ne.symm hx

theorem edge_changes {V : Type} (x y : V → Bool) {a b : V} (hab : a ≠ b) :
    (decide (answer (edgeQuery a b) x) ≠ decide (answer (edgeQuery a b) y)) ↔
      delta (x a) (y a) ≠ delta (x b) (y b) := by
  rw [delta_ne_iff]
  simp only [ne_eq, decide_eq_decide, answer_edge _ hab]
  exact not_congr not_iff_not

theorem card_cut_le {ι κ : Type} [Fintype ι] [Fintype κ] {p : ι → Prop} {q : κ → Prop}
    (f : ι → κ) (hf : Function.Injective f) (hm : ∀ i, p i → q (f i)) :
    (cut p).card ≤ (cut q).card := by
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    exact (mem_cut q _).mpr (hm _ ((mem_cut p _).mp hi))
  · exact hf.injOn

theorem bank_of_pairs {n d m : Nat} {ι : Type} [Fintype ι] (hm : Fintype.card ι ≤ m)
    (a b : ι → Fin n) (hab : ∀ i, a i ≠ b i)
    (good : ∀ s : Fin n → Bool, (∃ u v, s u ≠ s v) →
      d ≤ (cut fun i => s (a i) ≠ s (b i)).card) :
    ∃ (h : Nat) (bank : Fin m → SimpleGraph (Fin n ⊕ Fin h)),
      ∀ x y : Fin n → Bool, separates x y →
        d ≤ (cut fun i => decide (answer (bank i) x) ≠ decide (answer (bank i) y)).card := by
  classical
  let e := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hm)
  let bank : Fin m → SimpleGraph (Fin n ⊕ Fin 0) :=
    fun j => if hj : ∃ i, e i = j then edgeQuery (a (Classical.choose hj)) (b (Classical.choose hj))
      else ⊥
  have hb (i : ι) : bank (e i) = edgeQuery (a i) (b i) := by
    have hi : ∃ k, e k = e i := ⟨i, rfl⟩
    have he : Classical.choose hi = i := e.injective (Classical.choose_spec hi)
    simp only [bank, dif_pos hi, he]
  refine ⟨0, bank, fun x y hxy => ?_⟩
  let s := fun i => delta (x i) (y i)
  have hs : ∃ u v, s u ≠ s v := by
    obtain ⟨u, v, huv⟩ := hxy
    exact ⟨u, v, (delta_ne_iff ..).mpr huv⟩
  refine (good s hs).trans (card_cut_le e e.injective fun i hi => ?_)
  rw [hb]
  exact (edge_changes x y (hab i)).mpr hi

theorem star_pairs {n m : Nat} (hn : 3 ≤ n) (hm : n - 1 ≤ m) :
    ∃ (h : Nat) (bank : Fin m → SimpleGraph (Fin n ⊕ Fin h)),
      ∀ x y : Fin n → Bool, separates x y →
        1 ≤ (cut fun i => decide (answer (bank i) x) ≠ decide (answer (bank i) y)).card := by
  let z : Fin n := ⟨0, by omega⟩
  let b (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, by have := i.isLt; omega⟩
  apply bank_of_pairs (ι := Fin (n - 1)) (by simpa using hm) (fun _ => z) b
  · intro i hi
    have := congrArg Fin.val hi
    simp [z, b] at this
  · intro s hs
    obtain ⟨v, hv⟩ : ∃ v, s z ≠ s v := by
      obtain ⟨u, v, huv⟩ := hs
      by_cases hu : s z = s u
      · exact ⟨v, hu.trans_ne huv⟩
      · exact ⟨u, hu⟩
    have hz : v.val ≠ 0 := by
      intro he
      exact hv (congrArg s (Fin.ext he.symm))
    let i : Fin (n - 1) := ⟨v.val - 1, by have := v.isLt; omega⟩
    have hi : b i = v := Fin.ext (by change v.val - 1 + 1 = v.val; omega)
    exact Finset.card_pos.mpr ⟨i, (mem_cut _ _).mpr (by simpa only [hi] using hv)⟩

theorem find_change (s : Nat → Bool) {a b : Nat} (hab : a ≤ b) (h : s a ≠ s b) :
    ∃ i, a ≤ i ∧ i < b ∧ s i ≠ s (i + 1) := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    exact (h rfl).elim
  | succ b ih =>
    by_cases he : a = b + 1
    · subst a
      exact (h rfl).elim
    have hab' : a ≤ b := by omega
    by_cases hc : s b = s (b + 1)
    · obtain ⟨i, hi, hib, his⟩ := ih hab' (fun hs => h (hs.trans hc))
      exact ⟨i, hi, by omega, his⟩
    · exact ⟨b, hab', by omega, hc⟩

def pos (n : Nat) (hn : 0 < n) (i : Nat) : Fin n :=
  ⟨i % n, Nat.mod_lt _ hn⟩

theorem pos_val {n : Nat} (hn : 0 < n) {i : Nat} (hi : i < n) :
    (pos n hn i).val = i := Nat.mod_eq_of_lt hi

theorem pos_distinct {n : Nat} (hn : 3 ≤ n) (i : Fin n) :
    pos n (by omega) i.val ≠ pos n (by omega) (i.val + 1) := by
  intro he
  have h := congrArg Fin.val he
  rw [pos_val _ i.isLt] at h
  have hil := i.isLt
  by_cases hi : i.val + 1 < n
  · rw [pos_val _ hi] at h
    omega
  · have heq : i.val + 1 = n := by omega
    simp [heq, pos] at h
    omega

theorem card_cycle {n : Nat} (hn : 3 ≤ n) (s : Fin n → Bool)
    (hs : ∃ u v, s u ≠ s v) :
    2 ≤ (cut fun i : Fin n => s (pos n (by omega) i.val) ≠
      s (pos n (by omega) (i.val + 1))).card := by
  let t := fun j : Nat => s (pos n (by omega) j)
  obtain ⟨u, v, huv⟩ := hs
  have ht (j : Fin n) : t j.val = s j := by
    exact congrArg s (Fin.ext (pos_val _ j.isLt))
  have htn : t n = t 0 := by simp [t, pos]
  obtain ⟨w, hw, hwt⟩ : ∃ w : Nat, w < n ∧ t 0 ≠ t w := by
    by_cases hu : t 0 = t u.val
    · exact ⟨v.val, v.isLt, hu.trans_ne (by simpa only [ht] using huv)⟩
    · exact ⟨u.val, u.isLt, hu⟩
  obtain ⟨a, _, ha, hta⟩ := find_change t (Nat.zero_le w) hwt
  obtain ⟨b, hb, hbn, htb⟩ := find_change t (Nat.le_of_lt hw) (by rwa [htn, ne_comm])
  let i : Fin n := ⟨a, by omega⟩
  let j : Fin n := ⟨b, hbn⟩
  have hij : i ≠ j := fun he => by have := congrArg Fin.val he; change a = b at this; omega
  have hsub : ({i, j} : Finset (Fin n)) ⊆ cut (fun i : Fin n => t i.val ≠ t (i.val + 1)) := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact (mem_cut _ _).mpr hta
    · exact (mem_cut _ _).mpr htb
  simpa [hij] using Finset.card_le_card hsub

theorem card_cycle_four {n : Nat} (hn : 3 ≤ n) (s : Fin n → Bool)
    (hs : ∃ u v, s u ≠ s v)
    (hc : ∀ i : Fin ((n + 1) / 2), s (pos n (by omega) i.val) =
      s (pos n (by omega) (i.val + n / 2))) :
    4 ≤ (cut fun i : Fin n => s (pos n (by omega) i.val) ≠
      s (pos n (by omega) (i.val + 1))).card := by
  let t := fun j : Nat => s (pos n (by omega) j)
  let k := n / 2
  let q := (n + 1) / 2
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hq : k ≤ q := by dsimp [k, q]; omega
  have hqk : q + k = n := by dsimp [k, q]; omega
  have ht (j : Fin n) : t j.val = s j := congrArg s (Fin.ext (pos_val _ j.isLt))
  have htn : t n = t 0 := by simp [t, pos]
  have shift (i : Nat) (hi : i < q) : t i = t (i + k) := hc ⟨i, hi⟩
  have hz : t 0 = t k := by simpa only [Nat.zero_add] using shift 0 (by omega)
  have shift' (i : Nat) (hi : i ≤ k) : t i = t (i + k) := by
    by_cases h : i < q
    · exact shift i h
    · have he : i = k := by omega
      have he' : i + k = n := by omega
      rw [he', htn, he]
      exact hz.symm
  obtain ⟨u, v, huv⟩ := hs
  obtain ⟨w, hw, hwt⟩ : ∃ w : Nat, w < n ∧ t 0 ≠ t w := by
    by_cases hu : t 0 = t u.val
    · exact ⟨v.val, v.isLt, hu.trans_ne (by simpa only [ht] using huv)⟩
    · exact ⟨u.val, u.isLt, hu⟩
  obtain ⟨r, hr, hrt⟩ : ∃ r : Nat, r < k ∧ t 0 ≠ t r := by
    by_cases h : w < k
    · exact ⟨w, h, hwt⟩
    · have hshift := shift (w - k) (by omega)
      have he : w - k + k = w := by omega
      rw [he] at hshift
      have hne : w - k ≠ k := fun he' => hwt (hz.trans (he' ▸ hshift))
      have : q ≤ k + 1 := by dsimp [q, k]; omega
      exact ⟨w - k, by omega, fun he' => hwt (he'.trans hshift)⟩
  obtain ⟨a, _, har, hta⟩ := find_change t (Nat.zero_le r) hrt
  obtain ⟨b, hrb, hbk, htb⟩ := find_change t (Nat.le_of_lt hr) (by rwa [← hz, ne_comm])
  have later (i : Nat) (hi : i < k) (hi' : t i ≠ t (i + 1)) :
      t (i + k) ≠ t (i + k + 1) := by
    rw [← shift' i (by omega), show i + k + 1 = (i + 1) + k by omega, ← shift' (i + 1) (by omega)]
    exact hi'
  let i : Fin n := ⟨a, by omega⟩
  let j : Fin n := ⟨b, by omega⟩
  let l : Fin n := ⟨a + k, by omega⟩
  let u : Fin n := ⟨b + k, by omega⟩
  have hab : a < b := by omega
  have hsub : ({i, j, l, u} : Finset (Fin n)) ⊆ cut (fun i : Fin n => t i.val ≠ t (i.val + 1)) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact (mem_cut _ _).mpr hta
    · exact (mem_cut _ _).mpr htb
    · exact (mem_cut _ _).mpr (later a (by omega) hta)
    · exact (mem_cut _ _).mpr (later b hbk htb)
  have hij : i ≠ j := fun he => by have := congrArg Fin.val he; change a = b at this; omega
  have hil : i ≠ l := fun he => by have := congrArg Fin.val he; change a = a + k at this; omega
  have hiu : i ≠ u := fun he => by have := congrArg Fin.val he; change a = b + k at this; omega
  have hjl : j ≠ l := fun he => by have := congrArg Fin.val he; change b = a + k at this; omega
  have hju : j ≠ u := fun he => by have := congrArg Fin.val he; change b = b + k at this; omega
  have hlu : l ≠ u := fun he => by have := congrArg Fin.val he; change a + k = b + k at this; omega
  simpa [hij, hil, hiu, hjl, hju, hlu] using Finset.card_le_card hsub

theorem card_pair_blocks {ι κ : Type} [Fintype ι] [Fintype κ] (p : κ → Prop) :
    (cut fun i : ι × κ => p i.2).card = Fintype.card ι * (cut p).card := by
  have h : cut (fun i : ι × κ => p i.2) = Finset.univ ×ˢ cut p := by
    ext i
    simp [mem_cut]
  rw [h, Finset.card_product, Finset.card_univ]

theorem card_block_sum {ι κ : Type} [Fintype ι] [Fintype κ] (p : ι → Prop) (q : κ → Prop) :
    (cut (Sum.elim p q)).card = (cut p).card + (cut q).card := by
  have h : cut (Sum.elim p q) = (cut p).disjSum (cut q) := by
    ext i
    cases i <;> simp [mem_cut]
  rw [h, Finset.card_disjSum]

theorem cyclic_pairs {n d m : Nat} (hn : 3 ≤ n) (hd : 2 ≤ d) (hm : (n * d + 1) / 2 ≤ m) :
    ∃ (h : Nat) (bank : Fin m → SimpleGraph (Fin n ⊕ Fin h)),
      ∀ x y : Fin n → Bool, separates x y →
        d ≤ (cut fun i => decide (answer (bank i) x) ≠ decide (answer (bank i) y)).card := by
  let k := d / 2
  have hk : 1 ≤ k := by dsimp [k]; omega
  let a (i : Fin n) := pos n (by omega) i.val
  let b (i : Fin n) := pos n (by omega) (i.val + 1)
  by_cases he : d % 2 = 0
  · have hde : d = 2 * k := by dsimp [k]; omega
    have hm' : Fintype.card (Fin k × Fin n) ≤ m := by
      have h : n * d = 2 * (k * n) := by rw [hde]; ac_rfl
      rw [h] at hm
      simpa [Fintype.card_prod, Fintype.card_fin] using (show k * n ≤ m by omega)
    apply bank_of_pairs hm' (fun i => a i.2) (fun i => b i.2)
    · exact fun i => pos_distinct hn i.2
    · intro s hs
      rw [card_pair_blocks (ι := Fin k) (fun i : Fin n => s (a i) ≠ s (b i)),
        Fintype.card_fin, hde, Nat.mul_comm 2]
      exact Nat.mul_le_mul_left k (card_cycle hn s hs)
  · have hde : d = 2 * k + 1 := by dsimp [k]; omega
    let q := (n + 1) / 2
    let c (i : Fin q) := pos n (by omega) i.val
    let e (i : Fin q) := pos n (by omega) (i.val + n / 2)
    have hqk : q + n / 2 = n := by dsimp [q]; omega
    have hm' : Fintype.card ((Fin k × Fin n) ⊕ Fin q) ≤ m := by
      have h : n * d = 2 * (k * n) + n := by
        rw [hde, Nat.mul_add, Nat.mul_one]
        congr 1
        ac_rfl
      rw [h] at hm
      simpa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using
        (show k * n + q ≤ m by dsimp [q]; omega)
    apply bank_of_pairs hm' (Sum.elim (fun i => a i.2) c) (Sum.elim (fun i => b i.2) e)
    · intro i
      cases i with
      | inl i => exact pos_distinct hn i.2
      | inr i =>
        intro H
        have hi := i.isLt
        have h := congrArg Fin.val H
        change (c i).val = (e i).val at h
        dsimp only [c, e] at h
        rw [pos_val _ (show i.val < n by omega),
          pos_val _ (show i.val + n / 2 < n by omega)] at h
        omega
    · intro s hs
      have hsplit :
          (fun i : (Fin k × Fin n) ⊕ Fin q =>
            s (Sum.elim (fun j => a j.2) c i) ≠ s (Sum.elim (fun j => b j.2) e i)) =
          Sum.elim (fun i => s (a i.2) ≠ s (b i.2)) (fun i => s (c i) ≠ s (e i)) := by
        funext i
        cases i <;> rfl
      rw [hsplit, card_block_sum,
        card_pair_blocks (ι := Fin k) (fun i : Fin n => s (a i) ≠ s (b i)), Fintype.card_fin]
      by_cases hc : ∃ i, s (c i) ≠ s (e i)
      · obtain ⟨i, hi⟩ := hc
        have hpos : 1 ≤ (cut fun i => s (c i) ≠ s (e i)).card :=
          Finset.card_pos.mpr ⟨i, (mem_cut _ _).mpr hi⟩
        have htwo := Nat.mul_le_mul_left k (card_cycle hn s hs)
        change k * 2 ≤ k * (cut fun i => s (a i) ≠ s (b i)).card at htwo
        omega
      · have hfour := Nat.mul_le_mul_left k (card_cycle_four hn s hs (fun i =>
          Classical.not_not.mp (fun hi => hc ⟨i, hi⟩)))
        change k * 4 ≤ k * (cut fun i => s (a i) ≠ s (b i)).card at hfour
        omega

def flip {V : Type} [DecidableEq V] (v : V) (x : V → Bool) (u : V) : Bool :=
  if u = v then !(x u) else x u

theorem flip_twice {V : Type} [DecidableEq V] (v : V) (x : V → Bool) :
    flip v (flip v x) = x := by
  funext u
  by_cases hu : u = v <;> simp [flip, hu]

theorem flip_separates {n : Nat} (hn : 3 ≤ n) (v : Fin n) (x : Fin n → Bool) :
    separates x (flip v x) := by
  let w : Fin n := pos n (by omega) (v.val + 1)
  have hw : v ≠ w := by
    have he : pos n (by omega) v.val = v := Fin.ext (pos_val _ v.isLt)
    exact fun h => pos_distinct hn v (he.trans h)
  refine ⟨v, w, ?_⟩
  simp only [flip, if_pos rfl, if_neg hw.symm]
  cases hv : x v <;> cases hw' : x w <;> simp [hv, hw']

def cluster {n h : Nat} (G : SimpleGraph (Fin n ⊕ Fin h)) (v : Fin n) : Finset (Fin n) :=
  cut fun w => G.Reachable (Sum.inl v) (Sum.inl w)

theorem mem_cluster {n h : Nat} (G : SimpleGraph (Fin n ⊕ Fin h)) (v w : Fin n) :
    w ∈ cluster G v ↔ G.Reachable (Sum.inl v) (Sum.inl w) := mem_cut _ _

def rep {n h : Nat} (G : SimpleGraph (Fin n ⊕ Fin h)) (v : Fin n) : Fin n :=
  (cluster G v).min' ⟨v, (mem_cluster G v v).mpr SimpleGraph.Reachable.rfl⟩

theorem rep_reachable {n h : Nat} (G : SimpleGraph (Fin n ⊕ Fin h)) (v : Fin n) :
    G.Reachable (Sum.inl v) (Sum.inl (rep G v)) :=
  (mem_cluster ..).mp (Finset.min'_mem ..)

theorem rep_eq {n h : Nat} {G : SimpleGraph (Fin n ⊕ Fin h)} {v w : Fin n}
    (hr : G.Reachable (Sum.inl v) (Sum.inl w)) : rep G v = rep G w := by
  have he : cluster G v = cluster G w := by
    ext u
    rw [mem_cluster, mem_cluster]
    exact ⟨hr.symm.trans, hr.trans⟩
  apply le_antisymm
  · apply Finset.min'_le
    rw [he]
    exact Finset.min'_mem ..
  · apply Finset.min'_le
    rw [← he]
    exact Finset.min'_mem ..

theorem edge_delta {a b c e : Bool} (h₁ : a ≠ c) (h₂ : b ≠ e) :
    delta a b = delta c e := by
  by_contra h
  exact (delta_ne_iff ..).mp h ⟨fun he => (h₁ he).elim, fun he => (h₂ he).elim⟩

theorem walk_delta {α : Type} {G : SimpleGraph α} {f g : α → Bool}
    (hf : ∀ u v, G.Adj u v → f u ≠ f v) (hg : ∀ u v, G.Adj u v → g u ≠ g v)
    {u v : α} (w : G.Walk u v) : delta (f u) (g u) = delta (f v) (g v) := by
  induction w with
  | nil => rfl
  | cons h _ ih => exact (edge_delta (hf _ _ h) (hg _ _ h)).trans ih

theorem flip_preserves {n h : Nat} (G : SimpleGraph (Fin n ⊕ Fin h)) (v : Fin n)
    (hv : ∀ w, G.Reachable (Sum.inl v) (Sum.inl w) → w = v) (x : Fin n → Bool) :
    answer G x ↔ answer G (flip v x) := by
  suffices forward : ∀ x, answer G x → answer G (flip v x) by
    exact ⟨forward x, fun h => by simpa only [flip_twice] using forward (flip v x) h⟩
  rintro y ⟨f, hy, hf⟩
  let g := fun u => if G.Reachable (Sum.inl v) u then !(f u) else f u
  refine ⟨g, ?_, ?_⟩
  · intro w
    by_cases hw : w = v
    · subst w
      simp [g, flip, hy, SimpleGraph.Reachable.rfl]
    · have hn : ¬ G.Reachable (Sum.inl v) (Sum.inl w) := fun hr => hw (hv w hr)
      simp [g, flip, hw, hn, hy]
  · intro u w hadj
    have hr : G.Reachable (Sum.inl v) u ↔ G.Reachable (Sum.inl v) w :=
      ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
    by_cases hu : G.Reachable (Sum.inl v) u
    · have hw := hr.mp hu
      simpa [g, hu, hw] using hf u w hadj
    · have hw : ¬ G.Reachable (Sum.inl v) w := fun h => hu (hr.mpr h)
      simpa [g, hu, hw] using hf u w hadj

theorem accepted_bound {n h : Nat} (G : SimpleGraph (Fin n ⊕ Fin h)) :
    (cut (answer G)).card ≤ 2 ^ (cut fun v => rep G v = v).card := by
  let R := cut fun v => rep G v = v
  have h :
      (cut (answer G)).card ≤ (Finset.univ : Finset (R → Bool)).card := by
    apply Finset.card_le_card_of_injOn (fun (x : Fin n → Bool) (v : R) => x v.val)
    · exact fun _ _ => Finset.mem_univ _
    · intro x hx y hy he
      obtain ⟨f, hxf, hf⟩ := (mem_cut _ _).mp hx
      obtain ⟨g, hyg, hg⟩ := (mem_cut _ _).mp hy
      funext v
      let r := rep G v
      have hr : rep G r = r := (rep_eq (rep_reachable G v)).symm
      have hsame : x r = y r := congrFun he ⟨r, (mem_cut _ _).mpr hr⟩
      obtain ⟨w⟩ := rep_reachable G v
      have hw := walk_delta hf hg w
      change delta (f (Sum.inl v)) (g (Sum.inl v)) =
        delta (f (Sum.inl r)) (g (Sum.inl r)) at hw
      rw [hxf, hyg, hxf, hyg, hsame] at hw
      simpa [delta] using hw
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] using h

theorem twice_le_pow (c : Nat) : 2 * c ≤ 2 ^ c := by
  induction c with
  | zero => simp
  | succ c ih =>
    by_cases hc : c = 0
    · subst c
      simp
    · rw [pow_succ]
      have h := Nat.mul_le_mul_right 2 ih
      omega

theorem sum_cut {ι : Type} [Fintype ι] (p : ι → Prop) :
    (∑ i, (if p i then 1 else 0 : Nat)) = (cut p).card := by
  rw [cut, Finset.card_eq_sum_ones, Finset.sum_filter]

theorem sum_le_nat {ι : Type} (s : Finset ι) {f g : ι → Nat}
    (h : ∀ i ∈ s, f i ≤ g i) : (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact Nat.add_le_add (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

def changes {n h : Nat} (G : SimpleGraph (Fin n ⊕ Fin h)) (v : Fin n) (x : Fin n → Bool) :
    Prop :=
  decide (answer G x) ≠ decide (answer G (flip v x))

theorem influence {n h : Nat} (G : SimpleGraph (Fin n ⊕ Fin h)) :
    (∑ v : Fin n, (cut (changes G v)).card) ≤ 2 * 2 ^ n := by
  let B := cut (answer G)
  let A := cut fun v => ∃ w, w ≠ v ∧ G.Reachable (Sum.inl v) (Sum.inl w)
  let U := cut fun v => rep G v ≠ v
  let R := cut fun v => rep G v = v
  have hpartition : R.card + U.card = n := by
    have hdisj : Disjoint R U := by
      rw [Finset.disjoint_left]
      intro v hv hu
      exact ((mem_cut (fun w => rep G w ≠ w) v).mp hu)
        ((mem_cut (fun w => rep G w = w) v).mp hv)
    have hall : R ∪ U = Finset.univ := by
      ext v
      simp [R, U, mem_cut]
      exact Classical.em _
    rw [← Finset.card_union_of_disjoint hdisj, hall, Finset.card_univ, Fintype.card_fin]
  have hA : A.card ≤ 2 * U.card := by
    have hsub : A ⊆ U ∪ U.image (rep G) := by
      intro v hv
      by_cases he : rep G v = v
      · obtain ⟨w, hw, hr⟩ := (mem_cut _ _).mp hv
        have he' : rep G w = v := (rep_eq hr).symm.trans he
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨w, (mem_cut _ _).mpr (fun h => hw (h.symm.trans he')), he'⟩)
      · exact Finset.mem_union_left _ ((mem_cut _ _).mpr he)
    have h₁ := Finset.card_le_card hsub
    have h₂ := Finset.card_union_le U (U.image (rep G))
    have h₃ := Finset.card_image_le (s := U) (f := rep G)
    omega
  have only_active (v : Fin n) (hv : v ∉ A) : (cut (changes G v)).card = 0 := by
    apply Finset.card_eq_zero.mpr
    ext x
    have h := flip_preserves G v (fun w hr => Classical.not_not.mp fun he =>
      hv ((mem_cut _ _).mpr ⟨w, he, hr⟩)) x
    simp [mem_cut, changes, decide_eq_decide.mpr h]
  have per_name (v : Fin n) : (cut (changes G v)).card ≤ 2 * B.card := by
    have hsub : cut (changes G v) ⊆ B ∪ B.image (flip v) := by
      intro x hx
      by_cases he : answer G x
      · exact Finset.mem_union_left _ ((mem_cut _ _).mpr he)
      · have hy : answer G (flip v x) := by
          by_contra hy
          have hd := (mem_cut _ _).mp hx
          simp [changes, he, hy] at hd
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨flip v x, (mem_cut _ _).mpr hy, flip_twice v x⟩)
    have h₁ := Finset.card_le_card hsub
    have h₂ := Finset.card_union_le B (B.image (flip v))
    have h₃ := Finset.card_image_le (s := B) (f := flip v)
    omega
  calc
    (∑ v : Fin n, (cut (changes G v)).card)
      ≤ ∑ v : Fin n, (if v ∈ A then 2 * B.card else 0 : Nat) := by
        apply sum_le_nat
        intro v _
        by_cases hv : v ∈ A
        · simpa only [if_pos hv] using per_name v
        · simp [hv, only_active v hv]
    _ = A.card * (2 * B.card) := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ 2 ^ U.card * (2 * 2 ^ R.card) := by
      exact Nat.mul_le_mul (hA.trans (twice_le_pow _)) (Nat.mul_le_mul_left 2 (accepted_bound G))
    _ = 2 * 2 ^ n := by
      calc
        _ = 2 * 2 ^ (R.card + U.card) := by rw [pow_add]; ac_rfl
        _ = _ := congrArg (fun r : Nat => 2 * 2 ^ r) hpartition

theorem lower_distance {n d m h : Nat} (hn : 3 ≤ n)
    (bank : Fin m → SimpleGraph (Fin n ⊕ Fin h))
    (good : ∀ x y : Fin n → Bool, separates x y →
      d ≤ (cut fun i => decide (answer (bank i) x) ≠ decide (answer (bank i) y)).card) :
    (n * d + 1) / 2 ≤ m := by
  let a (v : Fin n) (x : Fin n → Bool) (i : Fin m) : Nat :=
    if changes (bank i) v x then 1 else 0
  have hlow : n * (2 ^ n * d) ≤ ∑ v, ∑ x, ∑ i, a v x i := by
    have h := sum_le_nat (Finset.univ : Finset (Fin n)) (fun v _ =>
      sum_le_nat (Finset.univ : Finset (Fin n → Bool)) (fun x _ =>
        show d ≤ ∑ i, a v x i by
          rw [show (∑ i, a v x i) = (cut fun i => changes (bank i) v x).card from sum_cut _]
          exact good x (flip v x) (flip_separates hn v x)))
    simpa only [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin] using h
  have hhigh : (∑ i, ∑ v, ∑ x, a v x i) ≤ m * (2 * 2 ^ n) := by
    have h := sum_le_nat (Finset.univ : Finset (Fin m)) (fun i _ =>
      show (∑ v, ∑ x, a v x i) ≤ 2 * 2 ^ n by
        simp_rw [show ∀ v, (∑ x, a v x i) = (cut (changes (bank i) v)).card from
          fun v => sum_cut _]
        exact influence (bank i))
    simpa only [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] using h
  have hswap : (∑ v, ∑ x, ∑ i, a v x i) = ∑ i, ∑ v, ∑ x, a v x i := by
    calc
      _ = ∑ v, ∑ i, ∑ x, a v x i := by
        apply Finset.sum_congr rfl
        intro v _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap] at hlow
  have h : (n * d) * 2 ^ n ≤ (2 * m) * 2 ^ n := by
    calc
      _ = n * (2 ^ n * d) := by ac_rfl
      _ ≤ m * (2 * 2 ^ n) := hlow.trans hhigh
      _ = _ := by ac_rfl
  have hc : n * d ≤ 2 * m := Nat.le_of_mul_le_mul_right h (Nat.pow_pos (by omega))
  omega

theorem lower_partitions {n d m h : Nat} (hn : 3 ≤ n) (hd : 1 ≤ d)
    (bank : Fin m → SimpleGraph (Fin n ⊕ Fin h))
    (good : ∀ x y : Fin n → Bool, separates x y →
      d ≤ (cut fun i => decide (answer (bank i) x) ≠ decide (answer (bank i) y)).card) :
    n - 1 ≤ m := by
  let z : Fin n := ⟨0, by omega⟩
  let u (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, by have := i.isLt; omega⟩
  let word (a : Fin (n - 1) → Bool) (v : Fin n) : Bool :=
    if h : 0 < v.val then a ⟨v.val - 1, by have := v.isLt; omega⟩ else false
  have hz (a : Fin (n - 1) → Bool) : word a z = false := by simp [word, z]
  have hu (a : Fin (n - 1) → Bool) (i : Fin (n - 1)) : word a (u i) = a i := by
    simp [word, u]
  let code (a : Fin (n - 1) → Bool) (i : Fin m) := decide (answer (bank i) (word a))
  have hi : Function.Injective code := by
    intro a b he
    funext j
    by_contra hj
    have hs : separates (word a) (word b) := by
      refine ⟨z, u j, ?_⟩
      rw [hz, hz, hu, hu]
      cases ha : a j <;> cases hb : b j <;> simp_all
    have hempty : (cut fun i => decide (answer (bank i) (word a)) ≠
        decide (answer (bank i) (word b))) = ∅ := by
      ext i
      have hei := congrFun he i
      change decide (answer (bank i) (word a)) = decide (answer (bank i) (word b)) at hei
      simp only [mem_cut, Finset.notMem_empty, iff_false]
      exact fun hn => hn hei
    have hg := good (word a) (word b) hs
    rw [hempty, Finset.card_empty] at hg
    omega
  have hc : 2 ^ (n - 1) ≤ 2 ^ m := by
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using
      Fintype.card_le_of_injective code hi
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hc

end

end PEqualNP.Outside.L_lib_3189

open PEqualNP.Outside.L_lib_3189 in
theorem PEqualNP.Outside.L_lib_3189 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n d : Nat, 3 ≤ n → 1 ≤ d →
  let V := Fin n
  let reply := fun {h : Nat} (J : SimpleGraph (V ⊕ Fin h)) (x : V → Bool) =>
    ∃ f : (V ⊕ Fin h) → Bool, (∀ v, f (Sum.inl v) = x v) ∧
      ∀ u v, J.Adj u v → f u ≠ f v
  let works := fun (m : Nat) =>
    ∃ (h : Nat) (bank : Fin m → SimpleGraph (V ⊕ Fin h)),
      ∀ x y : V → Bool, (∃ u v, ¬ ((x u = x v) ↔ (y u = y v))) →
        d ≤ (Finset.univ.filter (fun i =>
          decide (reply (bank i) x) ≠ decide (reply (bank i) y))).card
  ∀ m : Nat, works m ↔ (if d = 1 then n-1 else (n*d+1)/2) ≤ m := by
  intro n d hn hd V reply works m
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  change (∃ (h : Nat) (bank : Fin m → SimpleGraph (Fin n ⊕ Fin h)),
    ∀ x y : Fin n → Bool, separates x y →
      d ≤ (cut fun i => decide (answer (bank i) x) ≠ decide (answer (bank i) y)).card) ↔
    (if d = 1 then n - 1 else (n * d + 1) / 2) ≤ m
  by_cases h : d = 1
  · rw [if_pos h]
    subst d
    exact ⟨fun ⟨_, bank, good⟩ => lower_partitions hn hd bank good, star_pairs hn⟩
  · rw [if_neg h]
    have hd' : 2 ≤ d := Nat.lt_of_le_of_ne hd (Ne.symm h)
    exact ⟨fun ⟨_, bank, good⟩ => lower_distance hn bank good, cyclic_pairs hn hd'⟩
