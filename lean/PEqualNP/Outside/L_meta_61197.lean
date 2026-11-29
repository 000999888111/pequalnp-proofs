import PEqualNP.Defs
import Mathlib.Algebra.BigOperators.Fin


namespace PEqualNP.Outside.L_meta_61197_aux
namespace Encoding

variable {N P : Type} [DecidableEq N]

def Private (s : N → P → Bool) (p : P) (u : N) : Prop :=
  ∀ a, a ≠ u → s a p ≠ s u p

def encode (tag : P → N) (phase : P → Bool) (u : N) (p : P) : Bool :=
  if u = tag p then phase p else !(phase p)

theorem encode_private (tag : P → N) (phase : P → Bool) (p : P) :
    Private (encode tag phase) p (tag p) := by
  intro a ha
  cases hp : phase p <;> simp [encode, ha, hp]

theorem private_unique (three : ∀ u v : N, ∃ w, w ≠ u ∧ w ≠ v)
    {s : N → P → Bool} {p : P} {u v : N}
    (hu : Private s p u) (hv : Private s p v) : u = v := by
  by_contra h
  obtain ⟨w, hwu, hwv⟩ := three u v
  have h₁ := hu v (fun e => h e.symm)
  have h₂ := hu w hwu
  have h₃ := hv w hwv
  cases hU : s u p <;> cases hV : s v p <;> cases hW : s w p <;>
    simp_all

theorem encode_recover {s : N → P → Bool} {tag : P → N}
    (priv : ∀ p, Private s p (tag p)) :
    encode tag (fun p => s (tag p) p) = s := by
  funext u p
  by_cases h : u = tag p
  · simp [encode, h]
  · have hn := priv p u h
    cases hu : s u p <;> cases ht : s (tag p) p <;> simp_all [encode]

theorem threeFin {q : ℕ} (hq : 3 ≤ q) :
    ∀ u v : Fin q, ∃ w, w ≠ u ∧ w ≠ v := by
  intro u v
  let zero : Fin q := ⟨0, by omega⟩
  let one : Fin q := ⟨1, by omega⟩
  let two : Fin q := ⟨2, by omega⟩
  by_contra hn
  have hits (w : Fin q) : w.val = u.val ∨ w.val = v.val := by
    by_contra h
    exact hn ⟨w, fun hwu => h (Or.inl (congrArg Fin.val hwu)),
      fun hwv => h (Or.inr (congrArg Fin.val hwv))⟩
  have h₀ := hits zero
  have h₁ := hits one
  have h₂ := hits two
  change 0 = u.val ∨ 0 = v.val at h₀
  change 1 = u.val ∨ 1 = v.val at h₁
  change 2 = u.val ∨ 2 = v.val at h₂
  omega

noncomputable def equiv {S : (N → P → Bool) → Prop} {Good : (P → N) → Prop}
    (total : ∀ s, S s → ∀ p, ∃ u, Private s p u)
    (three : ∀ u v : N, ∃ w, w ≠ u ∧ w ≠ v)
    (iffGood : ∀ (tag : P → N) (phase : P → Bool), S (encode tag phase) ↔ Good tag) :
    {s // S s} ≃ {tag // Good tag} × (P → Bool) := by
  classical
  let tagOf (s : {s // S s}) : P → N := fun p => Classical.choose (total s.1 s.2 p)
  have htag (s : {s // S s}) (p : P) : Private s.1 p (tagOf s p) :=
    Classical.choose_spec (total s.1 s.2 p)
  let phaseOf (s : {s // S s}) : P → Bool := fun p => s.1 (tagOf s p) p
  have he (s : {s // S s}) : encode (tagOf s) (phaseOf s) = s.1 :=
    encode_recover (htag s)
  refine
    { toFun := fun s =>
        (⟨tagOf s, (iffGood (tagOf s) (phaseOf s)).mp (he s ▸ s.2)⟩, phaseOf s)
      invFun := fun data => ⟨encode data.1.1 data.2,
        (iffGood data.1.1 data.2).mpr data.1.2⟩
      left_inv := fun s => Subtype.ext (he s)
      right_inv := ?_ }
  intro data
  let s : {s // S s} := ⟨encode data.1.1 data.2, (iffGood data.1.1 data.2).mpr data.1.2⟩
  have ht : tagOf s = data.1.1 := by
    funext p
    exact private_unique three (htag s p) (encode_private data.1.1 data.2 p)
  refine Prod.ext (Subtype.ext ht) ?_
  change phaseOf s = data.2
  funext p
  change s.1 (tagOf s p) p = data.2 p
  rw [ht]
  simp [s, encode]

theorem card [Fintype N] [Fintype P] [DecidableEq P] {S : (N → P → Bool) → Prop}
    {Good : (P → N) → Prop} [DecidablePred S] [DecidablePred Good]
    (total : ∀ s, S s → ∀ p, ∃ u, Private s p u)
    (three : ∀ u v : N, ∃ w, w ≠ u ∧ w ≠ v)
    (iffGood : ∀ (tag : P → N) (phase : P → Bool), S (encode tag phase) ↔ Good tag) :
    (Finset.univ.filter S).card = 2 ^ Fintype.card P * (Finset.univ.filter Good).card := by
  classical
  have h := Fintype.card_congr (equiv total three iffGood)
  simp only [Fintype.card_subtype, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool] at h
  exact h.trans (Nat.mul_comm _ _)

end Encoding
end PEqualNP.Outside.L_meta_61197_aux

namespace PEqualNP.Outside.L_meta_61197_aux
namespace PrivatePins

variable {P T : Type*} {q : Nat}

def maj (a b d : Bool) : Bool := (a && b) || (a && d) || (b && d)

def Private (s : Fin q → P → Bool) (p : P) (u : Fin q) : Prop :=
  ∀ v, v ≠ u → s v p ≠ s u p

def Serves (view : T → Finset P) (live : T → Prop) (s : Fin q → P → Bool) : Prop :=
  ∀ g : Fin q → T → Bool, ∃ R : T → (P → Bool) → Bool → Prop,
    (∀ i a b d x y z, R i a x → R i b y → R i d z →
      R i (fun p => maj (a p) (b p) (d p)) (maj x y z)) ∧
    ∀ i, live i → ∀ u z,
      (∃ w, R i w z ∧ ∀ p ∈ view i, w p = s u p) ↔ z = g u i

private theorem maj_eq_iff (a b d k : Bool) :
    maj a b d = k ↔ (a = k ∧ b = k) ∨ (a = k ∧ d = k) ∨ (b = k ∧ d = k) := by
  cases a <;> cases b <;> cases d <;> cases k <;> decide

private theorem exists_third (hq : 3 ≤ q) (u v : Fin q) :
    ∃ w : Fin q, w ≠ u ∧ w ≠ v := by
  have hpair : ({u, v} : Finset (Fin q)).card ≤ 2 := Finset.card_le_two
  have hlt : ({u, v} : Finset (Fin q)).card < (Finset.univ : Finset (Fin q)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨w, fun h => hw (by simp [h]), fun h => hw (by simp [h])⟩

theorem serves_iff_private (hq : 3 ≤ q) {view : T → Finset P} {live : T → Prop}
    {s : Fin q → P → Bool} :
    Serves view live s ↔ ∀ i, live i → ∀ u, ∃ p ∈ view i, Private s p u := by
  classical
  constructor
  · intro hs i hi u
    apply Classical.byContradiction
    intro hnone
    let g : Fin q → T → Bool := fun v _ => if v = u then true else false
    obtain ⟨R, hclosed, hread⟩ := hs g
    obtain ⟨a, ha, haview⟩ := (hread i hi u true).2 (by simp [g])
    have zeroWitness (v : Fin q) (hv : v ≠ u) :
        ∃ w, R i w false ∧ ∀ p ∈ view i, w p = s v p :=
      (hread i hi v false).2 (by simp [g, hv])
    have cover (p : P) (hp : p ∈ view i) : ∃ v, v ≠ u ∧ s v p = s u p := by
      apply Classical.byContradiction
      intro hmissing
      exact hnone ⟨p, hp, fun v hv heq => hmissing ⟨v, hv, heq⟩⟩
    
    have build (S : Finset P) : S ⊆ view i →
        ∃ w, R i w false ∧ ∀ p ∈ S, w p = s u p := by
      induction S using Finset.induction_on with
      | empty =>
        intro _
        obtain ⟨v, hv, _⟩ := exists_third hq u u
        obtain ⟨w, hw, _⟩ := zeroWitness v hv
        exact ⟨w, hw, by simp⟩
      | @insert p S hpS ih =>
        intro hsub
        have hp : p ∈ view i := hsub (Finset.mem_insert_self p S)
        obtain ⟨v, hv, hvp⟩ := cover p hp
        obtain ⟨b, hb, hbS⟩ := ih (fun _ hx => hsub (Finset.mem_insert_of_mem hx))
        obtain ⟨d, hd, hdview⟩ := zeroWitness v hv
        refine ⟨fun x => maj (a x) (b x) (d x), hclosed i a b d true false false ha hb hd, ?_⟩
        intro x hx
        apply (maj_eq_iff (a x) (b x) (d x) (s u x)).2
        rcases Finset.mem_insert.mp hx with hxp | hxS
        · subst x
          exact Or.inr (Or.inl ⟨haview p hp, (hdview p hp).trans hvp⟩)
        · exact Or.inl ⟨haview x (hsub hx), hbS x hxS⟩
    have hzero := (hread i hi u false).1 (build (view i) (fun _ hp => hp))
    simpa [g] using hzero
  · intro hprivate g
    
    let R (i : T) (w : P → Bool) (z : Bool) : Prop :=
      ∀ u p, p ∈ view i → Private s p u → w p = s u p → z = g u i
    refine ⟨R, ?_, ?_⟩
    · intro i a b d x y z ha hb hd u p hp hpriv hmatch
      apply (maj_eq_iff x y z (g u i)).2
      rcases (maj_eq_iff (a p) (b p) (d p) (s u p)).1 hmatch with
        ⟨ha', hb'⟩ | ⟨ha', hd'⟩ | ⟨hb', hd'⟩
      · exact Or.inl ⟨ha u p hp hpriv ha', hb u p hp hpriv hb'⟩
      · exact Or.inr (Or.inl ⟨ha u p hp hpriv ha', hd u p hp hpriv hd'⟩)
      · exact Or.inr (Or.inr ⟨hb u p hp hpriv hb', hd u p hp hpriv hd'⟩)
    · intro i hi u z
      constructor
      · rintro ⟨w, hw, hfit⟩
        obtain ⟨p, hp, hpriv⟩ := hprivate i hi u
        exact hw u p hp hpriv (hfit p hp)
      · intro hz
        refine ⟨s u, ?_, fun _ _ => rfl⟩
        intro v p _ hpriv hmatch
        have huv : u = v := Classical.byContradiction (fun h => hpriv u h hmatch)
        simpa only [← huv] using hz

theorem private_unique (hq : 3 ≤ q) {s : Fin q → P → Bool} {p : P} {u v : Fin q}
    (hu : Private s p u) (hv : Private s p v) : u = v := by
  by_contra huv
  obtain ⟨w, hwu, hwv⟩ := exists_third hq u v
  have hvu := hu v (Ne.symm huv)
  have hwu' := hu w hwu
  have hwv' := hv w hwv
  cases hbu : s u p <;> cases hbv : s v p <;> cases hw : s w p <;> simp_all

theorem unique_name_of_mem (hq : 3 ≤ q) {s : Fin q → P → Bool} {V : Finset P}
    (hcard : V.card = q) (hall : ∀ u, ∃ p ∈ V, Private s p u)
    {p : P} (hp : p ∈ V) : ∃! u, Private s p u := by
  classical
  choose pin hpin using hall
  have hinj : Function.Injective pin := by
    intro u v huv
    apply private_unique hq (hpin u).2
    rw [huv]
    exact (hpin v).2
  have himage : Finset.univ.image pin = V := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hpin u).1
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hcard]
  rw [← himage] at hp
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp
  exact ⟨u, (hpin u).2, fun v hv => private_unique hq hv (hpin u).2⟩

end PrivatePins
end PEqualNP.Outside.L_meta_61197_aux

namespace PEqualNP.Outside.L_meta_61197_aux.P61197Layout

open scoped BigOperators

noncomputable section
open Classical

variable {v m : ℕ} (tail head : Fin m → Fin v)

abbrev End (m : ℕ) := Fin m × Bool

def vertex (a : End m) : Fin v :=
  if a.2 then head a.1 else tail a.1

abbrev Fiber (x : Fin v) := { a : End m // vertex tail head a = x }

def degree (x : Fin v) : ℕ := Fintype.card (Fiber tail head x)

def rank (x : Fin v) : Fiber tail head x ≃ Fin (degree tail head x) :=
  Fintype.equivFin _

def links (x : Fin v) : ℕ := degree tail head x + 1

theorem degree_sum : (∑ x, degree tail head x) = 2 * m := by
  calc
    (∑ x, degree tail head x) = Fintype.card (Σ x, Fiber tail head x) :=
      Fintype.card_sigma.symm
    _ = Fintype.card (End m) := Fintype.card_congr (Equiv.sigmaFiberEquiv (vertex tail head))
    _ = 2 * m := by simp [End, Nat.mul_comm]

theorem links_sum : (∑ x, links tail head x) = v + 2 * m := by
  simp [links, Finset.sum_add_distrib, degree_sum, Nat.add_comm]

variable (q : ℕ)

theorem copies_sum : (∑ x, (links tail head x + 1)) = 2 * v + 2 * m := by
  simp only [Finset.sum_add_distrib, links_sum]
  have hc : (∑ _ : Fin v, (1 : ℕ)) = v := by simp
  omega

theorem padding_sum : (∑ x, links tail head x * (q - 1)) = (v + 2 * m) * (q - 1) := by
  rw [← Finset.sum_mul, links_sum]

abbrev Region (v m : ℕ) := Fin v ⊕ Fin m

def width : Region v m → ℕ
  | .inl x => links tail head x * q + 1
  | .inr _ => q

def vertexTotal : ℕ := ∑ x : Fin v, width tail head q (.inl x)

abbrev P (q v m : ℕ) := Fin ((q + 1) * v + 3 * q * m)

theorem vertexTotal_eq : vertexTotal tail head q = (q + 1) * v + 2 * q * m := by
  simp only [vertexTotal, width, Finset.sum_add_distrib, ← Finset.sum_mul, links_sum]
  simp
  <;> ring

theorem pin_budget : vertexTotal tail head q + m * q = (q + 1) * v + 3 * q * m := by
  rw [vertexTotal_eq]
  ring

structure LocalPin where
  region : Region v m
  offset : ℕ
  bound : offset < width tail head q region

theorem localPin_eq {p r : LocalPin tail head q}
    (hr : p.region = r.region) (hk : p.offset = r.offset) : p = r := by
  cases p
  cases r
  cases hr
  cases hk
  rfl

def pin : LocalPin tail head q ≃ P q v m :=
  let toSigma : LocalPin tail head q ≃ (Σ r, Fin (width tail head q r)) :=
    ⟨fun p => ⟨p.region, p.offset, p.bound⟩, fun p => ⟨p.1, p.2.val, p.2.isLt⟩,
      fun ⟨_, _, _⟩ => rfl, fun ⟨_, ⟨_, _⟩⟩ => rfl⟩
  toSigma.trans <| (Equiv.sumSigmaDistrib _).trans <|
    (finSigmaFinEquiv.sumCongr ((Equiv.sigmaEquivProd _ _).trans finProdFinEquiv)).trans <|
    finSumFinEquiv.trans (finCongr (pin_budget tail head q))

def base : Region v m → ℕ
  | .inl x => ∑ i : Fin x.val, width tail head q (.inl (Fin.castLE x.isLt.le i))
  | .inr e => vertexTotal tail head q + q * e.val

theorem pin_val (p : LocalPin tail head q) :
    (pin tail head q p).val = base tail head q p.region + p.offset := by
  rcases p with ⟨x | e, k, hk⟩
  · change (finSigmaFinEquiv (n := fun x : Fin v => width tail head q (.inl x))
        ⟨x, ⟨k,hk⟩⟩).val = _ 
    rw [finSigmaFinEquiv_apply]
    rfl
  · change vertexTotal tail head q + (k + q * e.val) = vertexTotal tail head q + q * e.val + k
    omega

theorem base_fits (r : Region v m) (hw : 0 < width tail head q r) :
    base tail head q r + width tail head q r ≤ (q + 1) * v + 3 * q * m := by
  let p : LocalPin tail head q := ⟨r, width tail head q r - 1, by omega⟩
  have hp := (pin tail head q p).isLt
  rw [pin_val] at hp
  change base tail head q r + (width tail head q r - 1) < _ at hp
  omega

abbrev Link := Σ x : Fin v, Fin (links tail head x)
abbrev BaseView := (Link tail head × Bool) ⊕ (Fin m × Bool)
abbrev View := BaseView tail head ⊕ Fin m

def chain (x : Fin v) (j : Fin (links tail head x)) (right : Bool) : View tail head :=
  .inl (.inl (⟨x, j⟩, right))

def edge (e : Fin m) (withTail : Bool) : View tail head :=
  .inl (.inr (e, withTail))

def active (e : Fin m) : View tail head := .inr e

theorem baseView_card : Fintype.card (BaseView tail head) = 2 * v + 6 * m := by
  simp only [BaseView, Link, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma,
    Fintype.card_fin, Fintype.card_bool, links_sum]
  omega

def baseIndex : BaseView tail head ≃ Fin (2 * v + 6 * m) :=
  Fintype.equivFinOfCardEq (baseView_card tail head)

def viewIndex : View tail head ≃ (Fin (2 * v + 6 * m) ⊕ Fin m) :=
  (baseIndex tail head).sumCongr (Equiv.refl _)

def copy (x : Fin v) (j : Fin (links tail head x + 1)) : LocalPin tail head q :=
  ⟨.inl x, j.val * q, by
    have hj := Nat.mul_le_mul_right q (show j.val ≤ links tail head x by have := j.isLt; omega)
    change j.val * q < links tail head x * q + 1
    omega⟩

def linkPad (x : Fin v) (j : Fin (links tail head x))
    (k : Fin (q - 1)) : LocalPin tail head q :=
  ⟨.inl x, j.val * q + 1 + k.val, by
    have hj := Nat.mul_le_mul_right q j.isLt
    rw [Nat.succ_mul] at hj
    have hk := k.isLt
    change j.val * q + 1 + k.val < links tail head x * q + 1
    omega⟩

def edgePin (e : Fin m) (k : Fin q) : LocalPin tail head q := ⟨.inr e, k.val, k.isLt⟩

def root (x : Fin v) : P q v m :=
  pin tail head q (copy tail head q x ⟨0, by omega⟩)

theorem root_injective : Function.Injective (root tail head q) := by
  intro x y h
  have hh := congrArg LocalPin.region ((pin tail head q).injective h)
  exact Sum.inl.inj hh

def incidenceCopy (a : End m) : LocalPin tail head q :=
  let x := vertex tail head a
  let j := rank tail head x ⟨a, rfl⟩
  copy tail head q x ⟨j.val + 1, by
    have hj := j.isLt
    change j.val + 1 < degree tail head x + 1 + 1
    omega⟩

private theorem same_rank {q j k : ℕ} (hq : 0 < q) (h : j * q = k * q) : j = k := by
  rcases lt_trichotomy j k with hj | hj | hj
  · exact (ne_of_lt (Nat.mul_lt_mul_of_pos_right hj hq) h).elim
  · exact hj
  · exact (ne_of_gt (Nat.mul_lt_mul_of_pos_right hj hq) h).elim

theorem incidenceCopy_injective (hq : 0 < q) :
    Function.Injective (incidenceCopy tail head q) := by
  intro a b h
  have hx : vertex tail head a = vertex tail head b :=
    Sum.inl.inj (congrArg LocalPin.region h)
  have hk := congrArg LocalPin.offset h
  change ((rank tail head (vertex tail head a) ⟨a, rfl⟩).val + 1) * q =
    ((rank tail head (vertex tail head b) ⟨b, rfl⟩).val + 1) * q at hk
  replace hk := same_rank hq hk
  change (rank tail head (vertex tail head a) ⟨a, rfl⟩).val + 1 =
    (rank tail head (vertex tail head b) ⟨b, rfl⟩).val + 1 at hk
  have h' : ∀ (x y : Fin v) (ha : vertex tail head a = x) (hb : vertex tail head b = y),
      x = y → (rank tail head x ⟨a, ha⟩).val + 1 =
        (rank tail head y ⟨b, hb⟩).val + 1 → a = b := by
    intro x y ha hb hxy he
    cases hxy
    exact congrArg Subtype.val ((rank tail head x).injective (Fin.ext (Nat.add_right_cancel he)))
  exact h' _ _ rfl rfl hx hk

def extraPin : View tail head → Option (LocalPin tail head q)
  | .inl (.inl _) => none
  | .inl (.inr (e, false)) => none
  | .inl (.inr (e, true)) => some (incidenceCopy tail head q (e, false))
  | .inr e => some (incidenceCopy tail head q (e, true))

def extra (i : View tail head) : Finset (P q v m) :=
  match extraPin tail head q i with
  | none => ∅
  | some p => {pin tail head q p}

theorem mem_extra {p : LocalPin tail head q} {i : View tail head} :
    pin tail head q p ∈ extra tail head q i ↔ extraPin tail head q i = some p := by
  unfold extra
  cases h : extraPin tail head q i with
  | none => simp
  | some a =>
    rw [Finset.mem_singleton, Option.some.injEq]
    exact ⟨fun hpa => ((pin tail head q).injective hpa).symm,
      fun hap => congrArg (pin tail head q) hap.symm⟩

theorem extra_card_le (i : View tail head) : (extra tail head q i).card ≤ 1 := by
  unfold extra
  cases extraPin tail head q i <;> simp

theorem extra_unique (hq : 0 < q) {i j : View tail head} {p : P q v m}
    (hi : p ∈ extra tail head q i) (hj : p ∈ extra tail head q j) : i = j := by
  obtain ⟨p, rfl⟩ := (pin tail head q).surjective p
  rw [mem_extra] at hi hj
  have hh := hi.trans hj.symm
  rcases i with ((a | ⟨e, b⟩) | e)
  · simp [extraPin] at hi
  · cases b
    · simp [extraPin] at hi
    rcases j with ((a | ⟨f, b⟩) | f)
    · simp [extraPin] at hj
    · cases b
      · simp [extraPin] at hj
      · have h := incidenceCopy_injective tail head q hq (Option.some.inj hh)
        cases congrArg Prod.fst h
        rfl
    · have h := incidenceCopy_injective tail head q hq (Option.some.inj hh)
      cases congrArg Prod.snd h
  · rcases j with ((a | ⟨f, b⟩) | f)
    · simp [extraPin] at hj
    · cases b
      · simp [extraPin] at hj
      · have h := incidenceCopy_injective tail head q hq (Option.some.inj hh)
        cases congrArg Prod.snd h
    · have h := incidenceCopy_injective tail head q hq (Option.some.inj hh)
      cases congrArg Prod.fst h
      rfl

def readRegion : View tail head → Region v m
  | .inl (.inl (l, _)) => .inl l.1
  | .inl (.inr (e, _)) => .inr e
  | .inr e => .inr e

def left : View tail head → ℕ
  | .inl (.inl (l, b)) => l.2.val * q + (if b then 1 else 0)
  | .inl (.inr _) => 0
  | .inr _ => 1

def len (i : View tail head) : ℕ := q - (extra tail head q i).card

def start (i : View tail head) : ℕ :=
  base tail head q (readRegion tail head i) + left tail head q i

def block (i : View tail head) : Finset (P q v m) :=
  Finset.univ.filter (fun p => start tail head q i ≤ p.val ∧
    p.val < start tail head q i + len tail head q i)

def view (i : View tail head) : Finset (P q v m) :=
  block tail head q i ∪ extra tail head q i

@[simp] theorem len_chain (x : Fin v) (j : Fin (links tail head x)) (b : Bool) :
    len tail head q (chain tail head x j b) = q := by
  simp [len, extra, extraPin, chain]

@[simp] theorem len_edge (e : Fin m) (b : Bool) :
    len tail head q (edge tail head e b) = q - (if b then 1 else 0) := by
  cases b <;> simp [len, extra, extraPin, edge]

@[simp] theorem len_active (e : Fin m) :
    len tail head q (active tail head e) = q - 1 := by
  simp [len, extra, extraPin, active]

theorem read_fits (hq : 0 < q) (i : View tail head) :
    left tail head q i + len tail head q i ≤ width tail head q (readRegion tail head i) := by
  rcases i with ((⟨⟨x, j⟩, b⟩ | ⟨e, b⟩) | e)
  · have h := Nat.mul_le_mul_right q j.isLt
    rw [Nat.succ_mul] at h
    change j.val * q + (if b then 1 else 0) + len tail head q (chain tail head x j b) ≤ _
    rw [len_chain]
    change j.val * q + (if b then 1 else 0) + q ≤ links tail head x * q + 1
    cases b <;> simp <;> omega
  · change 0 + len tail head q (edge tail head e b) ≤ q
    rw [len_edge]
    omega
  · change 1 + len tail head q (active tail head e) ≤ q
    rw [len_active]
    omega

theorem mem_block (hq : 0 < q) (i : View tail head) (p : LocalPin tail head q) :
    pin tail head q p ∈ block tail head q i ↔
      p.region = readRegion tail head i ∧ left tail head q i ≤ p.offset ∧
        p.offset < left tail head q i + len tail head q i := by
  rw [block, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  change (base tail head q (readRegion tail head i) + left tail head q i ≤
    (pin tail head q p).val ∧
    (pin tail head q p).val < base tail head q (readRegion tail head i) +
      left tail head q i + len tail head q i) ↔ _
  constructor
  · rintro ⟨ha, hb⟩
    let k := (pin tail head q p).val - base tail head q (readRegion tail head i)
    have hk : left tail head q i ≤ k ∧ k < left tail head q i + len tail head q i := by
      dsimp [k]
      omega
    let r : LocalPin tail head q := ⟨readRegion tail head i, k,
      lt_of_lt_of_le hk.2 (read_fits tail head q hq i)⟩
    have he : p = r := (pin tail head q).injective (Fin.ext (by
      rw [pin_val tail head q r]
      change (pin tail head q p).val = base tail head q (readRegion tail head i) + k
      dsimp [k]
      omega))
    exact ⟨congrArg LocalPin.region he, by rw [he]; exact hk⟩
  · rintro ⟨hr, ha, hb⟩
    rw [pin_val, hr]
    omega

theorem mem_view (hq : 0 < q) (i : View tail head) (p : LocalPin tail head q) :
    pin tail head q p ∈ view tail head q i ↔
      (p.region = readRegion tail head i ∧ left tail head q i ≤ p.offset ∧
        p.offset < left tail head q i + len tail head q i) ∨
        extraPin tail head q i = some p := by
  rw [view, Finset.mem_union, mem_block tail head q hq, mem_extra]

theorem extra_disjoint (hq : 0 < q) (i : View tail head) :
    Disjoint (extra tail head q i) (block tail head q i) := by
  apply Finset.disjoint_left.mpr
  intro p hp hb
  obtain ⟨p, rfl⟩ := (pin tail head q).surjective p
  rw [mem_extra] at hp
  rw [mem_block tail head q hq] at hb
  rcases i with ((a | ⟨e, b⟩) | e)
  · simp [extraPin] at hp
  · cases b
    · simp [extraPin] at hp
    · have he := Option.some.inj hp
      subst p
      have he' := hb.1
      change Sum.inl (vertex tail head (e, false)) = Sum.inr e at he'
      cases he'
  · have he := Option.some.inj hp
    subst p
    have he' := hb.1
    change Sum.inl (vertex tail head (e, true)) = Sum.inr e at he'
    cases he'

theorem block_card (hq : 0 < q) (i : View tail head) :
    (block tail head q i).card = len tail head q i := by
  let localAt : Fin (len tail head q i) → LocalPin tail head q := fun k =>
    ⟨readRegion tail head i, left tail head q i + k.val,
      lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) (read_fits tail head q hq i)⟩
  let emb : Fin (len tail head q i) ↪ P q v m :=
    ⟨fun k => pin tail head q (localAt k), by
      intro k j h
      have he := congrArg LocalPin.offset ((pin tail head q).injective h)
      change left tail head q i + k.val = left tail head q i + j.val at he
      exact Fin.ext (by omega)⟩
  have he : block tail head q i = Finset.univ.map emb := by
    ext p
    obtain ⟨p, rfl⟩ := (pin tail head q).surjective p
    rw [mem_block tail head q hq, Finset.mem_map]
    constructor
    · rintro ⟨hr, ha, hb⟩
      let k : Fin (len tail head q i) := ⟨p.offset - left tail head q i, by omega⟩
      refine ⟨k, Finset.mem_univ _, congrArg (pin tail head q) ?_⟩
      apply localPin_eq _ _ _
      · exact hr.symm
      · change left tail head q i + (p.offset - left tail head q i) = p.offset
        omega
    · rintro ⟨k, _, he⟩
      have hk := k.isLt
      have hp : localAt k = p := (pin tail head q).injective he
      rw [← hp]
      change readRegion tail head i = readRegion tail head i ∧
        left tail head q i ≤ left tail head q i + k.val ∧
        left tail head q i + k.val < left tail head q i + len tail head q i
      exact ⟨rfl, by omega, by omega⟩
  rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem view_card (hq : 0 < q) (i : View tail head) : (view tail head q i).card = q := by
  rw [view, Finset.card_union_of_disjoint (extra_disjoint tail head q hq i).symm,
    block_card tail head q hq]
  have := extra_card_le tail head q i
  unfold len
  omega

private theorem band_div {q j b k : ℕ} (hq : 0 < q)
    (ha : j * q + b ≤ k) (hb : k < j * q + b + q) : (k - b) / q = j := by
  have hlow := (Nat.le_div_iff_mul_le hq).2 (show j * q ≤ k - b by omega)
  have hhigh := (Nat.div_lt_iff_lt_mul hq).2
    (show k - b < (j + 1) * q by rw [Nat.succ_mul]; omega)
  omega

private theorem vertex_view (hq : 0 < q) (x : Fin v) (p : LocalPin tail head q)
    (hr : p.region = Sum.inl x) (i : View tail head)
    (hi : pin tail head q p ∈ view tail head q i) :
    (∃ (j : Fin (links tail head x)) (b : Bool),
      i = chain tail head x j b ∧ j.val = (p.offset - (if b then 1 else 0)) / q) ∨
      pin tail head q p ∈ extra tail head q i := by
  rcases (mem_view tail head q hq i p).mp hi with h | h
  · rcases i with ((⟨⟨y, j⟩, b⟩ | ⟨e, b⟩) | e)
    · have hy : x = y := Sum.inl.inj (hr.symm.trans h.1)
      subst y
      left
      refine ⟨j, b, rfl, (band_div hq h.2.1 ?_).symm⟩
      have hb := h.2.2
      change p.offset < j.val * q + (if b then 1 else 0) +
        len tail head q (chain tail head x j b) at hb
      rwa [len_chain] at hb
    · have hh : Sum.inl x = Sum.inr e := hr.symm.trans h.1
      cases hh
    · have hh : Sum.inl x = Sum.inr e := hr.symm.trans h.1
      cases hh
  · exact Or.inr ((mem_extra tail head q).mpr h)

private theorem extra_region {p : LocalPin tail head q} {i : View tail head}
    (h : extraPin tail head q i = some p) : ∃ x : Fin v, p.region = Sum.inl x := by
  rcases i with ((a | ⟨e, b⟩) | e)
  · simp [extraPin] at h
  · cases b
    · simp [extraPin] at h
    · have he := Option.some.inj h
      subst p
      exact ⟨vertex tail head (e, false), rfl⟩
  · have he := Option.some.inj h
    subst p
    exact ⟨vertex tail head (e, true), rfl⟩

private theorem edge_view (hq : 0 < q) (e : Fin m) (p : LocalPin tail head q)
    (hr : p.region = Sum.inr e) (i : View tail head)
    (hi : pin tail head q p ∈ view tail head q i) :
    i = edge tail head e false ∨ i = edge tail head e true ∨ i = active tail head e := by
  rcases (mem_view tail head q hq i p).mp hi with h | h
  · rcases i with ((⟨l, b⟩ | ⟨f, b⟩) | f)
    · have hh : Sum.inr e = Sum.inl l.1 := hr.symm.trans h.1
      cases hh
    · have he : e = f := Sum.inr.inj (hr.symm.trans h.1)
      subst f
      cases b
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have he : e = f := Sum.inr.inj (hr.symm.trans h.1)
      subst f
      exact Or.inr (Or.inr rfl)
  · obtain ⟨x, hx⟩ := extra_region tail head q h
    have hh : Sum.inr e = Sum.inl x := hr.symm.trans hx
    cases hh

def vertexSlot : View tail head → Fin 3
  | .inl (.inl (_, false)) => 0
  | .inl (.inl (_, true)) => 1
  | _ => 2

def edgeSlot : View tail head → Fin 3
  | .inl (.inr (_, true)) => 1
  | .inr _ => 2
  | _ => 0

private theorem extra_vertexSlot {p : P q v m} {i : View tail head}
    (hi : p ∈ extra tail head q i) : vertexSlot tail head i = 2 := by
  rcases i with ((a | ⟨e, b⟩) | e)
  · simp [extra, extraPin] at hi
  · cases b
    · simp [extra, extraPin] at hi
    · rfl
  · rfl

theorem pin_capacity (hq : 0 < q) (p : P q v m) :
    (Finset.univ.filter (fun i : View tail head => p ∈ view tail head q i)).card ≤ 3 := by
  obtain ⟨p, rfl⟩ := (pin tail head q).surjective p
  let users : Finset (View tail head) :=
    Finset.univ.filter (fun i => pin tail head q p ∈ view tail head q i)
  have mem_users {i : View tail head} (h : i ∈ users) :
      pin tail head q p ∈ view tail head q i := (Finset.mem_filter.mp h).2
  change users.card ≤ 3
  cases hr : p.region with
  | inl x =>
    have hinj : (↑users : Set (View tail head)).InjOn (vertexSlot tail head) := by
      intro i hi j hj h
      rcases vertex_view tail head q hq x p hr i (mem_users hi) with ⟨a, b, rfl, ha⟩ | ha
      · rcases vertex_view tail head q hq x p hr j (mem_users hj) with ⟨a', b', rfl, ha'⟩ | ha'
        · have hb : b = b' := by
            cases b <;> cases b' <;> first | rfl | norm_num [vertexSlot, chain] at h
          subst b'
          have he : a = a' := Fin.ext (ha.trans ha'.symm)
          subst a'
          rfl
        · rw [extra_vertexSlot tail head q ha'] at h
          cases b <;> norm_num [vertexSlot, chain] at h
      · rcases vertex_view tail head q hq x p hr j (mem_users hj) with ⟨a, b, rfl, ha'⟩ | ha'
        · rw [extra_vertexSlot tail head q ha] at h
          cases b <;> norm_num [vertexSlot, chain] at h
        · exact extra_unique tail head q hq ha ha'
    simpa using Finset.card_le_card_of_injOn (vertexSlot tail head)
      (t := (Finset.univ : Finset (Fin 3))) (fun _ _ => Finset.mem_univ _) hinj
  | inr e =>
    have hinj : (↑users : Set (View tail head)).InjOn (edgeSlot tail head) := by
      intro i hi j hj h
      rcases edge_view tail head q hq e p hr i (mem_users hi) with rfl | rfl | rfl <;>
        rcases edge_view tail head q hq e p hr j (mem_users hj) with rfl | rfl | rfl <;>
        first | rfl | norm_num [edgeSlot, edge, active] at h
    simpa using Finset.card_le_card_of_injOn (edgeSlot tail head)
      (t := (Finset.univ : Finset (Fin 3))) (fun _ _ => Finset.mem_univ _) hinj

theorem base_covers (hq : 0 < q) (p : P q v m) :
    ∃ b : BaseView tail head, p ∈ view tail head q (.inl b) := by
  obtain ⟨p, rfl⟩ := (pin tail head q).surjective p
  cases hr : p.region with
  | inr e =>
    refine ⟨.inr (e, false), (mem_view tail head q hq _ _).mpr (Or.inl ⟨hr, Nat.zero_le _, ?_⟩)⟩
    have hb := p.bound
    rw [hr] at hb
    change p.offset < q at hb
    change p.offset < 0 + len tail head q (edge tail head e false)
    simpa using hb
  | inl x =>
    have hp := p.bound
    rw [hr] at hp
    change p.offset < links tail head x * q + 1 at hp
    by_cases h : p.offset < links tail head x * q
    · let j : Fin (links tail head x) := ⟨p.offset / q, (Nat.div_lt_iff_lt_mul hq).2 h⟩
      have ha := (Nat.le_div_iff_mul_le hq).1 (le_refl (p.offset / q))
      have hb := (Nat.div_lt_iff_lt_mul hq).1 (Nat.lt_succ_self (p.offset / q))
      rw [Nat.succ_mul] at hb
      refine ⟨.inl (⟨x, j⟩, false), (mem_view tail head q hq _ _).mpr (Or.inl ⟨hr, ?_, ?_⟩)⟩
      · simpa [left, j] using ha
      · change p.offset < j.val * q + 0 + len tail head q (chain tail head x j false)
        simpa [j] using hb
    · have hl : 0 < links tail head x := Nat.succ_pos _
      let j : Fin (links tail head x) := ⟨links tail head x - 1, by omega⟩
      have he : j.val + 1 = links tail head x := by
        change (links tail head x - 1) + 1 = links tail head x
        omega
      have hh := congrArg (fun n : ℕ => n * q) he
      change (j.val + 1) * q = links tail head x * q at hh
      rw [Nat.succ_mul] at hh
      refine ⟨.inl (⟨x, j⟩, true), (mem_view tail head q hq _ _).mpr (Or.inl ⟨hr, ?_, ?_⟩)⟩
      · change j.val * q + 1 ≤ p.offset
        omega
      · change p.offset < j.val * q + 1 + len tail head q (chain tail head x j true)
        rw [len_chain]
        omega

abbrev RowView (v m : ℕ) := Fin (2 * v + 6 * m) ⊕ Fin m

def rowStart (i : RowView v m) : ℕ := start tail head q ((viewIndex tail head).symm i)

def rowExtra (i : RowView v m) : Finset (P q v m) :=
  extra tail head q ((viewIndex tail head).symm i)

def rowBlock (i : RowView v m) : Finset (P q v m) :=
  Finset.univ.filter (fun p => rowStart tail head q i ≤ p.val ∧
    p.val < rowStart tail head q i + (q - (rowExtra tail head q i).card))

def rowView (i : RowView v m) : Finset (P q v m) :=
  rowBlock tail head q i ∪ rowExtra tail head q i

theorem row_shape (hq : 0 < q) (i : RowView v m) :
    (rowExtra tail head q i).card ≤ 1 ∧
    Disjoint (rowExtra tail head q i) (rowBlock tail head q i) ∧
    (rowView tail head q i).card = q :=
  ⟨extra_card_le tail head q _, extra_disjoint tail head q hq _, view_card tail head q hq _⟩

theorem row_extra_unique (hq : 0 < q) {i j : RowView v m} {p : P q v m}
    (hi : p ∈ rowExtra tail head q i) (hj : p ∈ rowExtra tail head q j) : i = j :=
  (viewIndex tail head).symm.injective (extra_unique tail head q hq hi hj)

theorem row_covers (hq : 0 < q) (p : P q v m) :
    ∃ b : Fin (2 * v + 6 * m), p ∈ rowView tail head q (.inl b) := by
  obtain ⟨b, hb⟩ := base_covers tail head q hq p
  refine ⟨baseIndex tail head b, ?_⟩
  change p ∈ view tail head q ((viewIndex tail head).symm (.inl (baseIndex tail head b)))
  have hi : viewIndex tail head (.inl b) = .inl (baseIndex tail head b) := rfl
  rw [← hi, Equiv.symm_apply_apply]
  exact hb

theorem row_capacity (hq : 0 < q) (p : P q v m) :
    (Finset.univ.filter (fun i : RowView v m => p ∈ rowView tail head q i)).card ≤ 3 := by
  apply le_trans _ (pin_capacity tail head q hq p)
  apply Finset.card_le_card_of_injOn (viewIndex tail head).symm
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · exact (viewIndex tail head).symm.injective.injOn

theorem geometry (hq : 3 ≤ q) :
    Function.Injective (root tail head q) ∧
    (∀ i : RowView v m, (rowExtra tail head q i).card ≤ 1 ∧
      Disjoint (rowExtra tail head q i) (rowBlock tail head q i) ∧
      (rowView tail head q i).card = q) ∧
    (∀ (i j : RowView v m) (p : P q v m),
      p ∈ rowExtra tail head q i → p ∈ rowExtra tail head q j → i = j) ∧
    (∀ p : P q v m, (∃ b : Fin (2 * v + 6 * m), p ∈ rowView tail head q (.inl b)) ∧
      (Finset.univ.filter (fun i : RowView v m => p ∈ rowView tail head q i)).card ≤ 3) := by
  have hq' : 0 < q := by omega
  exact ⟨root_injective tail head q, row_shape tail head q hq',
    fun _ _ _ => row_extra_unique tail head q hq',
    fun p => ⟨row_covers tail head q hq' p, row_capacity tail head q hq' p⟩⟩

end
end PEqualNP.Outside.L_meta_61197_aux.P61197Layout

namespace PEqualNP.Outside.L_meta_61197_aux.P61197Layout

noncomputable section

variable {v m q : ℕ} (tail head : Fin m → Fin v)

abbrev Copies := Σ x : Fin v, Fin (links tail head x + 1)
abbrev PinParts := Copies tail head ⊕ ((Link tail head × Fin (q - 1)) ⊕ (Fin m × Fin q))

def gapPin (j : Link tail head) (i : Fin (q - 1)) : LocalPin tail head q :=
  ⟨.inl j.1, j.2.val * q + (i.val + 1), by
    have hj : j.2.val + 1 ≤ links tail head j.1 := j.2.isLt
    have hprod := Nat.mul_le_mul_right q hj
    rw [Nat.add_mul, Nat.one_mul] at hprod
    have hi := i.isLt
    change j.2.val * q + (i.val + 1) < links tail head j.1 * q + 1
    omega⟩

def partLocal : PinParts tail head (q := q) → LocalPin tail head q
  | .inl x => copy tail head q x.1 x.2
  | .inr (.inl ji) => gapPin tail head ji.1 ji.2
  | .inr (.inr ei) => edgePin tail head q ei.1 ei.2

private theorem offset_unique {a b r s : ℕ} (hr : r < q) (hs : s < q)
    (h : a * q + r = b * q + s) : a = b ∧ r = s := by
  have mono {i j : ℕ} (hij : i < j) : i * q + q ≤ j * q := by
    have h := Nat.mul_le_mul_right q (show i + 1 ≤ j from hij)
    simpa only [Nat.add_mul, Nat.one_mul] using h
  have ab : a = b := by
    rcases lt_trichotomy a b with hlt | heq | hgt
    · have hsmall := mono hlt
      omega
    · exact heq
    · have hsmall := mono hgt
      omega
  subst b
  omega

theorem partLocal_inj (hq : 0 < q) : Function.Injective (partLocal tail head (q := q)) := by
  intro a b hab
  have hRegion := congrArg (fun p : LocalPin tail head q => p.region) hab
  have hOffset := congrArg (fun p : LocalPin tail head q => p.offset) hab
  rcases a with ⟨x,j⟩ | (⟨⟨x,j⟩,i⟩ | ⟨e,i⟩) <;>
    rcases b with ⟨y,k⟩ | (⟨⟨y,k⟩,l⟩ | ⟨f,l⟩)
  · change Sum.inl x = (Sum.inl y : Region v m) at hRegion
    cases Sum.inl.inj hRegion
    change j.val * q = k.val * q at hOffset
    have hj : j = k := Fin.ext ((offset_unique hq hq (by simpa using hOffset)).1)
    subst k
    rfl
  · change Sum.inl x = (Sum.inl y : Region v m) at hRegion
    cases Sum.inl.inj hRegion
    change j.val * q = k.val * q + (l.val + 1) at hOffset
    have hl := l.isLt
    have he := (offset_unique hq (show l.val + 1 < q by omega) (by simpa using hOffset)).2
    omega
  · change Sum.inl x = (Sum.inr f : Region v m) at hRegion
    cases hRegion
  · change Sum.inl x = (Sum.inl y : Region v m) at hRegion
    cases Sum.inl.inj hRegion
    change j.val * q + (i.val + 1) = k.val * q at hOffset
    have hi := i.isLt
    have he := (offset_unique (show i.val + 1 < q by omega) hq (by simpa using hOffset)).2
    omega
  · change Sum.inl x = (Sum.inl y : Region v m) at hRegion
    cases Sum.inl.inj hRegion
    change j.val * q + (i.val + 1) = k.val * q + (l.val + 1) at hOffset
    have hi := i.isLt
    have hl := l.isLt
    obtain ⟨hj, hi'⟩ := offset_unique (show i.val + 1 < q by omega)
      (show l.val + 1 < q by omega) hOffset
    have hj' : j = k := Fin.ext hj
    have hi'' : i = l := Fin.ext (by omega)
    subst k
    subst l
    rfl
  · change Sum.inl x = (Sum.inr f : Region v m) at hRegion
    cases hRegion
  · change Sum.inr e = (Sum.inl y : Region v m) at hRegion
    cases hRegion
  · change Sum.inr e = (Sum.inl y : Region v m) at hRegion
    cases hRegion
  · change Sum.inr e = (Sum.inr f : Region v m) at hRegion
    cases Sum.inr.inj hRegion
    change i.val = l.val at hOffset
    have hi : i = l := Fin.ext hOffset
    subst l
    rfl

theorem partsCard (hq : 0 < q) :
    Fintype.card (PinParts tail head (q := q)) = Fintype.card (P q v m) := by
  simp only [PinParts, Copies, Link, P, Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_prod, Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Nat.mul_one, links_sum]
  calc
    v + 2 * m + v + ((v + 2 * m) * (q - 1) + m * q)
        = v + (v + 2 * m) * ((q - 1) + 1) + m * q := by
          rw [Nat.mul_add]
          ring
    _ = (q + 1) * v + 3 * q * m := by
      rw [show q - 1 + 1 = q by omega]
      ring

def parts (hq : 0 < q) : P q v m ≃ PinParts tail head (q := q) :=
  (Equiv.ofBijective (fun a => pin tail head q (partLocal tail head a))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(pin tail head q).injective.comp (partLocal_inj tail head hq), partsCard tail head hq⟩)).symm

theorem parts_symm_apply (hq : 0 < q) (i : PinParts tail head (q := q)) :
    (parts tail head hq).symm i = pin tail head q (partLocal tail head i) := rfl

end

end PEqualNP.Outside.L_meta_61197_aux.P61197Layout

namespace PEqualNP.Outside.L_meta_61197_aux.Count

open scoped BigOperators Classical

private theorem card_transport {X : Type} {F G : Fintype X} {n : ℕ}
    (h : @Fintype.card X F = n) : @Fintype.card X G = n :=
  (@Fintype.card_congr X X G F (Equiv.refl X)).trans h

noncomputable def ordinaryBlock {I N : Type} [Fintype I] [Fintype N]
    (hcard : Fintype.card I = Fintype.card N) :
    {g : I → N // Function.Injective g} ≃ (I ≃ N) where
  toFun g := Equiv.ofBijective g.1
    ((Fintype.bijective_iff_injective_and_card g.1).2 ⟨g.2, hcard⟩)
  invFun e := ⟨e, e.injective⟩
  left_inv _ := rfl
  right_inv e := Equiv.ext fun _ => rfl

theorem card_equiv {I N : Type} [Fintype I] [Fintype N]
    (hcard : Fintype.card I = Fintype.card N) :
    Fintype.card (I ≃ N) = (Fintype.card I).factorial :=
  Fintype.card_equiv (Fintype.equivOfCardEq hcard)

theorem card_ordinaryBlock {I N : Type} [Fintype I] [Fintype N]
    (hcard : Fintype.card I = Fintype.card N) :
    Fintype.card {g : I → N // Function.Injective g} = (Fintype.card I).factorial := by
  rw [Fintype.card_congr (ordinaryBlock hcard), card_equiv hcard]

abbrev LinkBlock (q : ℕ) (a : Fin q) :=
  {g : Fin (q - 1) → Fin q // Function.Injective g ∧ ∀ i, g i ≠ a}

theorem card_missing {N : Type} [Fintype N] (a : N) :
    Fintype.card {b : N // b ≠ a} = Fintype.card N - 1 :=
  Set.card_ne_eq a

private theorem card_missing_fin {q : ℕ} (a : Fin q) [Fintype {b : Fin q // b ≠ a}] :
    Fintype.card {b : Fin q // b ≠ a} = q - 1 :=
  card_transport ((card_missing a).trans (congrArg (fun n => n - 1) (Fintype.card_fin q)))

noncomputable def missingBlock {q : ℕ} (a : Fin q) :
    LinkBlock q a ≃ (Fin (q - 1) ≃ {b : Fin q // b ≠ a}) := by
  let lift : LinkBlock q a ≃ {g : Fin (q - 1) → {b : Fin q // b ≠ a} //
      Function.Injective g} :=
    { toFun := fun g => ⟨fun i => ⟨g.1 i, g.2.2 i⟩,
        fun _ _ h => g.2.1 (congrArg Subtype.val h)⟩
      invFun := fun g => ⟨fun i => (g.1 i).1,
        ⟨fun _ _ h => g.2 (Subtype.ext h), fun i => (g.1 i).2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact lift.trans (ordinaryBlock ((Fintype.card_fin (q - 1)).trans (card_missing_fin a).symm))

theorem card_linkBlock {q : ℕ} (a : Fin q) :
    Fintype.card (LinkBlock q a) = (q - 1).factorial := by
  calc
    _ = Fintype.card (Fin (q - 1) ≃ {b : Fin q // b ≠ a}) :=
      Fintype.card_congr (missingBlock a)
    _ = (Fintype.card (Fin (q - 1))).factorial := Fintype.card_equiv
      (Fintype.equivOfCardEq ((Fintype.card_fin (q - 1)).trans (card_missing_fin a).symm))
    _ = (q - 1).factorial := congrArg Nat.factorial (Fintype.card_fin (q - 1))

noncomputable def prescribedPerm {N : Type} [Fintype N]
    (s : Finset N) (f : N → N) (hf : Set.InjOn f (↑s : Set N)) :
    {σ : Equiv.Perm N // ∀ i ∈ s, σ i = f i} ≃
      Equiv.Perm {i : N // i ∉ s} := by
  classical
  let e : {i // i ∈ s} ≃ {j // j ∈ s.image f} :=
    Equiv.ofBijective (fun i => ⟨f i, Finset.mem_image_of_mem f i.2⟩)
      ⟨fun i j h => Subtype.ext (hf i.2 j.2 (congrArg Subtype.val h)), fun j => by
        obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp j.2
        exact ⟨⟨i, hi⟩, Subtype.ext hij⟩⟩
  let τ : Equiv.Perm N := e.extendSubtype
  have hτ (i) (hi : i ∈ s) : τ i = f i :=
    Equiv.extendSubtype_apply_of_mem e i hi
  let normalize :
      {σ : Equiv.Perm N // ∀ i ∈ s, σ i = f i} ≃
        {ρ : Equiv.Perm N // ∀ i, ¬ (i ∉ s) → ρ i = i} :=
    { toFun := fun σ => ⟨σ.1.trans τ.symm, fun i hi => by
        change τ.symm (σ.1 i) = i
        rw [σ.2 i (not_not.mp hi), ← hτ i (not_not.mp hi), τ.symm_apply_apply]⟩
      invFun := fun ρ => ⟨ρ.1.trans τ, fun i hi => by
        change τ (ρ.1 i) = f i
        rw [ρ.2 i (not_not.mpr hi), hτ i hi]⟩
      left_inv := fun σ => Subtype.ext (Equiv.ext fun i => τ.apply_symm_apply (σ.1 i))
      right_inv := fun ρ => Subtype.ext (Equiv.ext fun i => τ.symm_apply_apply (ρ.1 i)) }
  exact normalize.trans (Equiv.Perm.subtypeEquivSubtypePerm (fun i : N => i ∉ s)).symm

theorem card_prescribedPerm {N : Type} [Fintype N]
    (s : Finset N) (f : N → N) (hf : Set.InjOn f (↑s : Set N)) :
    Fintype.card {σ : Equiv.Perm N // ∀ i ∈ s, σ i = f i} =
      (Fintype.card N - s.card).factorial := by
  rw [Fintype.card_congr (prescribedPerm s f hf), Fintype.card_perm,
    Fintype.card_subtype_compl, Fintype.card_coe]

noncomputable def oneFixed {N : Type} [Fintype N] (r a : N) :
    {σ : Equiv.Perm N // σ r = a} ≃ Equiv.Perm {i : N // i ∉ ({r} : Finset N)} := by
  classical
  have hinj : Set.InjOn (fun _ : N => a) (↑({r} : Finset N) : Set N) := by
    intro i hi j hj _
    have hir : i = r := Finset.mem_singleton.mp hi
    have hjr : j = r := Finset.mem_singleton.mp hj
    exact hir.trans hjr.symm
  exact (Equiv.subtypeEquivRight (fun σ => by simp)).trans
    (prescribedPerm {r} (fun _ => a) hinj)

theorem card_oneFixed {N : Type} [Fintype N] (r a : N) :
    Fintype.card {σ : Equiv.Perm N // σ r = a} = (Fintype.card N - 1).factorial := by
  rw [Fintype.card_congr (oneFixed r a), Fintype.card_perm, Fintype.card_subtype_compl,
    Fintype.card_coe, Finset.card_singleton]

noncomputable def twoFixed {N : Type} [Fintype N] {r l a b : N} (hrl : r ≠ l) (hab : a ≠ b) :
    {σ : Equiv.Perm N // σ r = a ∧ σ l = b} ≃
      Equiv.Perm {i : N // i ∉ ({r, l} : Finset N)} := by
  classical
  let f (i : N) := if i = r then a else b
  have hinj : Set.InjOn f (↑({r, l} : Finset N) : Set N) := by
    intro i hi j hj hij
    have hi' : i = r ∨ i = l := by simpa using hi
    have hj' : j = r ∨ j = l := by simpa using hj
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · rfl
    · exact (hab (by simpa [f, Ne.symm hrl] using hij)).elim
    · exact (hab (by simpa [f, Ne.symm hrl] using hij.symm)).elim
    · rfl
  refine (Equiv.subtypeEquivRight (fun σ => ?_)).trans (prescribedPerm {r, l} f hinj)
  constructor
  · rintro ⟨hr, hl⟩ i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simpa [f] using hr
    · obtain rfl := Finset.mem_singleton.mp hi
      simpa [f, Ne.symm hrl] using hl
  · intro hs
    constructor
    · simpa [f] using (hs r (Finset.mem_insert_self _ _))
    · simpa [f, Ne.symm hrl] using
        (hs l (Finset.mem_insert_of_mem (Finset.mem_singleton_self l)))

theorem card_twoFixed {N : Type} [Fintype N] {r l a b : N} (hrl : r ≠ l) (hab : a ≠ b) :
    Fintype.card {σ : Equiv.Perm N // σ r = a ∧ σ l = b} =
      (Fintype.card N - 2).factorial := by
  rw [Fintype.card_congr (twoFixed hrl hab), Fintype.card_perm, Fintype.card_subtype_compl,
    Fintype.card_coe, Finset.card_pair hrl]

abbrev EdgeBlock {q : ℕ} (r l a b : Fin q) (active : Prop) :=
  {g : Fin q → Fin q // Function.Injective g ∧ g r = a ∧ (active → g l = b)}

noncomputable def edgeToPerm {q : ℕ} (r l a b : Fin q) (active : Prop) :
    EdgeBlock r l a b active ≃ {σ : Equiv.Perm (Fin q) // σ r = a ∧ (active → σ l = b)} where
  toFun g := ⟨Equiv.ofBijective g.1
      ((Fintype.bijective_iff_injective_and_card g.1).2 ⟨g.2.1, rfl⟩), g.2.2⟩
  invFun σ := ⟨σ.1, σ.1.injective, σ.2⟩
  left_inv _ := rfl
  right_inv σ := Subtype.ext (Equiv.ext fun _ => rfl)

noncomputable def edgeInactive {q : ℕ} (r l a b : Fin q) {active : Prop} (h : ¬ active) :
    EdgeBlock r l a b active ≃ {σ : Equiv.Perm (Fin q) // σ r = a} :=
  (edgeToPerm r l a b active).trans (Equiv.subtypeEquivRight (fun σ => by simp [h]))

noncomputable def edgeActive {q : ℕ} (r l a b : Fin q) {active : Prop} (h : active) :
    EdgeBlock r l a b active ≃ {σ : Equiv.Perm (Fin q) // σ r = a ∧ σ l = b} :=
  (edgeToPerm r l a b active).trans (Equiv.subtypeEquivRight (fun σ => by simp [h]))

theorem card_edgeInactive {q : ℕ} (r l a b : Fin q) {active : Prop} (h : ¬ active) :
    Fintype.card (EdgeBlock r l a b active) = (q - 1).factorial := by
  rw [Fintype.card_congr (edgeInactive r l a b h)]
  exact card_transport ((card_oneFixed r a).trans
    (congrArg (fun n => (n - 1).factorial) (Fintype.card_fin q)))

theorem card_edgeActive {q : ℕ} {r l a b : Fin q} {active : Prop}
    (h : active) (hrl : r ≠ l) (hab : a ≠ b) :
    Fintype.card (EdgeBlock r l a b active) = (q - 2).factorial := by
  rw [Fintype.card_congr (edgeActive r l a b h)]
  exact card_transport ((card_twoFixed hrl hab).trans
    (congrArg (fun n => (n - 2).factorial) (Fintype.card_fin q)))

theorem card_pi_pow {I : Type} [Fintype I] {X : I → Type} [∀ i, Fintype (X i)]
    (n : ℕ) (h : ∀ i, Fintype.card (X i) = n) :
    Fintype.card (∀ i, X i) = n ^ Fintype.card I := by
  rw [Fintype.card_pi]
  simp_rw [h]
  rw [Finset.prod_const, Finset.card_univ]

private theorem card_unprescribed {N : Type} [Fintype N] (s : Finset N)
    [Fintype {i : N // i ∉ s}] :
    Fintype.card {i : N // i ∉ s} = Fintype.card N - s.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

private theorem card_freeSingleton {N : Type} [Fintype N] (r : N) :
    Fintype.card {i : N // i ∉ ({r} : Finset N)} = Fintype.card N - 1 :=
  (card_unprescribed ({r} : Finset N)).trans
    (congrArg (fun n => Fintype.card N - n) (Finset.card_singleton r))

private theorem card_freePair {N : Type} [Fintype N] {r l : N} (hrl : r ≠ l) :
    Fintype.card {i : N // i ∉ ({r, l} : Finset N)} = Fintype.card N - 2 :=
  (card_unprescribed ({r, l} : Finset N)).trans
    (congrArg (fun n => Fintype.card N - n) (Finset.card_pair hrl))

private noncomputable def permFin {N : Type} [Fintype N] {n : ℕ}
    (h : Fintype.card N = n) : Equiv.Perm N ≃ Equiv.Perm (Fin n) :=
  let e := Fintype.equivFinOfCardEq h
  Equiv.equivCongr e e

section LayoutInterface

variable {P C L E V : Type} {q : ℕ}

abbrev PinParts (C L E : Type) (q : ℕ) :=
  C ⊕ ((L × Fin (q - 1)) ⊕ (E × Fin q))

variable (parts : P ≃ PinParts C L E q) (f : V → Fin q)
  (ownerC : C → V) (ownerL : L → V) (tail head : E → V)
  (r l : Fin q) (A : Finset E)

def linkAt (g : P → Fin q) (j : L) (i : Fin (q - 1)) : Fin q :=
  g (parts.symm (Sum.inr (Sum.inl (j, i))))

def edgeAt (g : P → Fin q) (e : E) (i : Fin q) : Fin q :=
  g (parts.symm (Sum.inr (Sum.inr (e, i))))

def ValidNames (g : P → Fin q) : Prop :=
  (∀ x, g (parts.symm (Sum.inl x)) = f (ownerC x)) ∧
    (∀ j, Function.Injective (linkAt parts g j) ∧
      ∀ i, linkAt parts g j i ≠ f (ownerL j)) ∧
    (∀ e, Function.Injective (edgeAt parts g e) ∧
      edgeAt parts g e r = f (tail e) ∧ (e ∈ A → edgeAt parts g e l = f (head e)))

noncomputable def assignmentEquiv :
    {g // ValidNames parts f ownerC ownerL tail head r l A g} ≃
      (∀ j, LinkBlock q (f (ownerL j))) ×
      (∀ e, EdgeBlock r l (f (tail e)) (f (head e)) (e ∈ A)) := by
  let rebuild (links : ∀ j, LinkBlock q (f (ownerL j)))
      (edges : ∀ e, EdgeBlock r l (f (tail e)) (f (head e)) (e ∈ A))
      (p : P) : Fin q :=
    match parts p with
    | .inl x => f (ownerC x)
    | .inr (.inl ji) => (links ji.1).1 ji.2
    | .inr (.inr ei) => (edges ei.1).1 ei.2
  have hlink (links) (edges) (j) :
      linkAt parts (rebuild links edges) j = (links j).1 := by
    funext i
    simp [linkAt, rebuild]
  have hedge (links) (edges) (e) :
      edgeAt parts (rebuild links edges) e = (edges e).1 := by
    funext i
    simp [edgeAt, rebuild]
  refine
    { toFun := fun g => (fun j => ⟨linkAt parts g.1 j, g.2.2.1 j⟩,
        fun e => ⟨edgeAt parts g.1 e, g.2.2.2 e⟩)
      invFun := fun d => ⟨rebuild d.1 d.2, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · refine ⟨fun x => by simp [rebuild], fun j => ?_, fun e => ?_⟩
    · rw [hlink]
      exact (d.1 j).2
    · rw [hedge]
      exact (d.2 e).2
  · intro g
    apply Subtype.ext
    funext p
    rcases h : parts p with x | (⟨j, i⟩ | ⟨e, i⟩)
    · have hp : parts.symm (Sum.inl x) = p := by
        rw [← h]
        exact parts.symm_apply_apply p
      simpa [rebuild, h, hp] using (g.2.1 x).symm
    · have hp : parts.symm (Sum.inr (Sum.inl (j, i))) = p := by
        rw [← h]
        exact parts.symm_apply_apply p
      simp [rebuild, h, linkAt, hp]
    · have hp : parts.symm (Sum.inr (Sum.inr (e, i))) = p := by
        rw [← h]
        exact parts.symm_apply_apply p
      simp [rebuild, h, edgeAt, hp]
  · intro d
    apply Prod.ext
    · funext j
      exact Subtype.ext (hlink d.1 d.2 j)
    · funext e
      exact Subtype.ext (hedge d.1 d.2 e)

noncomputable def assignmentPermutationEquiv (hrl : r ≠ l)
    (h : ∀ e ∈ A, f (tail e) ≠ f (head e)) :
    {g // ValidNames parts f ownerC ownerL tail head r l A g} ≃
      (L → Equiv.Perm (Fin (q - 1))) ×
        ({e : E // e ∈ A} → Equiv.Perm (Fin (q - 2))) ×
        ({e : E // e ∉ A} → Equiv.Perm (Fin (q - 1))) := by
  let block (e : E) := EdgeBlock r l (f (tail e)) (f (head e)) (e ∈ A)
  let links : (∀ j, LinkBlock q (f (ownerL j))) ≃ (L → Equiv.Perm (Fin (q - 1))) :=
    Equiv.piCongrRight fun j =>
      (missingBlock (f (ownerL j))).trans (Equiv.equivCongr (Equiv.refl _)
        (Fintype.equivFinOfCardEq (card_missing_fin (f (ownerL j)))))
  let active : (∀ e : {e : E // e ∈ A}, block e) ≃
      ({e : E // e ∈ A} → Equiv.Perm (Fin (q - 2))) :=
    Equiv.piCongrRight fun e =>
      (edgeActive r l (f (tail e)) (f (head e)) e.2).trans
        ((twoFixed hrl (h e.1 e.2)).trans
          (permFin (card_transport ((card_freePair hrl).trans
            (congrArg (fun n => n - 2) (Fintype.card_fin q))))))
  let inactive : (∀ e : {e : E // e ∉ A}, block e) ≃
      ({e : E // e ∉ A} → Equiv.Perm (Fin (q - 1))) :=
    Equiv.piCongrRight fun e =>
      (edgeInactive r l (f (tail e)) (f (head e)) e.2).trans
        ((oneFixed r (f (tail e))).trans
          (permFin (card_transport ((card_freeSingleton r).trans
            (congrArg (fun n => n - 1) (Fintype.card_fin q))))))
  exact (assignmentEquiv parts f ownerC ownerL tail head r l A).trans
    (links.prodCongr ((Equiv.piEquivPiSubtypeProd (fun e => e ∈ A) block).trans
      (active.prodCongr inactive)))

noncomputable def rowPermutationEquiv {Good : (Fin q → P → Bool) → Prop}
    (orient : {s // Good s} ≃
      {g // ValidNames parts f ownerC ownerL tail head r l A g} × (P → Bool))
    (hrl : r ≠ l) (h : ∀ e ∈ A, f (tail e) ≠ f (head e)) :
    {s // Good s} ≃
      (P → Bool) × (L → Equiv.Perm (Fin (q - 1))) ×
        ({e : E // e ∈ A} → Equiv.Perm (Fin (q - 2))) ×
        ({e : E // e ∉ A} → Equiv.Perm (Fin (q - 1))) :=
  orient.trans ((Equiv.prodComm _ _).trans ((Equiv.refl _).prodCongr
    (assignmentPermutationEquiv parts f ownerC ownerL tail head r l A hrl h)))

variable [Fintype P] [Fintype L] [Fintype E]

theorem card_validNames (hrl : r ≠ l) :
    Fintype.card {g // ValidNames parts f ownerC ownerL tail head r l A g} =
      if ∀ e ∈ A, f (tail e) ≠ f (head e) then
        (q - 1).factorial ^ (Fintype.card L + Fintype.card E - A.card) *
          (q - 2).factorial ^ A.card
      else 0 := by
  classical
  by_cases h : ∀ e ∈ A, f (tail e) ≠ f (head e)
  · rw [if_pos h, Fintype.card_congr
      (assignmentPermutationEquiv parts f ownerC ownerL tail head r l A hrl h)]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
      card_unprescribed, Fintype.card_coe]
    rw [mul_left_comm, ← pow_add]
    have hle : A.card ≤ Fintype.card E := by
      simpa using (Finset.card_le_card (Finset.subset_univ A))
    rw [show Fintype.card L + (Fintype.card E - A.card) =
      Fintype.card L + Fintype.card E - A.card by omega]
    ac_rfl
  · rw [if_neg h]
    push_neg at h
    obtain ⟨e, he, heq⟩ := h
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun g => hrl ((g.2.2.2 e).1 ?_)⟩
    exact (g.2.2.2 e).2.1.trans (heq.trans ((g.2.2.2 e).2.2 he).symm)

theorem card_filter_of_normalForm {Good : (P → Fin q) → Prop} [DecidablePred Good]
    (hnormal : ∀ g, Good g ↔ ValidNames parts f ownerC ownerL tail head r l A g)
    (hrl : r ≠ l) :
    (Finset.univ.filter Good).card =
      if ∀ e ∈ A, f (tail e) ≠ f (head e) then
        (q - 1).factorial ^ (Fintype.card L + Fintype.card E - A.card) *
          (q - 2).factorial ^ A.card
      else 0 := by
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeEquivRight hnormal)]
  exact card_validNames parts f ownerC ownerL tail head r l A hrl

theorem card_rows {Good : (Fin q → P → Bool) → Prop} [DecidablePred Good]
    (orient : {s // Good s} ≃
      {g // ValidNames parts f ownerC ownerL tail head r l A g} × (P → Bool))
    (hrl : r ≠ l) {v m : ℕ}
    (hP : Fintype.card P = (q + 1) * v + 3 * q * m)
    (hL : Fintype.card L = v + 2 * m) (hE : Fintype.card E = m) :
    (Finset.univ.filter Good).card =
      if ∀ e ∈ A, f (tail e) ≠ f (head e) then
        2 ^ ((q + 1) * v + 3 * q * m) *
          (q - 1).factorial ^ (v + 3 * m - A.card) * (q - 2).factorial ^ A.card
      else 0 := by
  rw [← Fintype.card_subtype, Fintype.card_congr orient, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_bool, hP, card_validNames parts f ownerC ownerL tail head r l A hrl,
    hL, hE, show v + 2 * m + m = v + 3 * m by omega]
  split
  · ac_rfl
  · exact Nat.zero_mul _

end LayoutInterface
end PEqualNP.Outside.L_meta_61197_aux.Count

namespace PEqualNP.Outside.L_meta_61197_aux
namespace Integration

abbrev Pin (q v m : Nat) := Fin ((q + 1) * v + 3 * q * m)
abbrev Base (v m : Nat) := Fin (2 * v + 6 * m)
abbrev View (v m : Nat) := Sum (Base v m) (Fin m)

noncomputable def interval {q v m : Nat} (start : View v m → Nat)
    (extra : View v m → Finset (Pin q v m)) (i : View v m) :
    Finset (Pin q v m) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  Finset.univ.filter (fun p => start i ≤ p.val ∧
    p.val < start i + (q - (extra i).card))

def live {v m : Nat} (A : Finset (Fin m)) (i : View v m) : Prop :=
  Sum.elim (fun _ : Base v m => True) (fun e => e ∈ A) i

structure Layout (q v m : Nat) where
  root : Fin v → Pin q v m
  start : View v m → Nat
  extra : View v m → Finset (Pin q v m)
  root_injective : Function.Injective root
  view_shape : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    ∀ i, (extra i).card ≤ 1 ∧ Disjoint (extra i) (interval start extra i) ∧
      (interval start extra i ∪ extra i).card = q
  extra_unique : ∀ i j p, p ∈ extra i → p ∈ extra j → i = j
  cover_and_degree :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    ∀ p : Pin q v m,
      (∃ b : Base v m, p ∈ interval start extra (Sum.inl b) ∪ extra (Sum.inl b)) ∧
      (Finset.univ.filter (fun i : View v m => p ∈ interval start extra i ∪ extra i)).card ≤ 3

variable {q v m : Nat}

noncomputable def Layout.readout (L : Layout q v m) (i : View v m) : Finset (Pin q v m) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  interval L.start L.extra i ∪ L.extra i

noncomputable def fromLinear (hq : 0 < q) (tail head : Fin m → Fin v) : Layout q v m := by
  have blocks (i : View v m) :
      interval (PEqualNP.Outside.L_meta_61197_aux.P61197Layout.rowStart tail head q) (PEqualNP.Outside.L_meta_61197_aux.P61197Layout.rowExtra tail head q) i =
        PEqualNP.Outside.L_meta_61197_aux.P61197Layout.rowBlock tail head q i := by
    ext p
    simp only [interval, PEqualNP.Outside.L_meta_61197_aux.P61197Layout.rowBlock, Finset.mem_filter]
  have views (i : View v m) :
      letI : ∀ p : Prop, Decidable p := Classical.propDecidable
      (interval (PEqualNP.Outside.L_meta_61197_aux.P61197Layout.rowStart tail head q) (PEqualNP.Outside.L_meta_61197_aux.P61197Layout.rowExtra tail head q) i ∪
        PEqualNP.Outside.L_meta_61197_aux.P61197Layout.rowExtra tail head q i) = PEqualNP.Outside.L_meta_61197_aux.P61197Layout.rowView tail head q i := by
    ext p
    simp only [Finset.mem_union, blocks, PEqualNP.Outside.L_meta_61197_aux.P61197Layout.rowView]
  let decideMembership (p : Pin q v m) (i : View v m) :
      Decidable (p ∈ PEqualNP.Outside.L_meta_61197_aux.P61197Layout.rowView tail head q i) := inferInstance
  refine
    { root := PEqualNP.Outside.L_meta_61197_aux.P61197Layout.root tail head q
      start := PEqualNP.Outside.L_meta_61197_aux.P61197Layout.rowStart tail head q
      extra := PEqualNP.Outside.L_meta_61197_aux.P61197Layout.rowExtra tail head q
      root_injective := PEqualNP.Outside.L_meta_61197_aux.P61197Layout.root_injective tail head q
      view_shape := ?_
      extra_unique := fun _ _ _ => PEqualNP.Outside.L_meta_61197_aux.P61197Layout.row_extra_unique tail head q hq
      cover_and_degree := ?_ }
  · intro i
    have h := PEqualNP.Outside.L_meta_61197_aux.P61197Layout.row_shape tail head q hq i
    refine ⟨h.1, ?_, ?_⟩
    · rw [blocks]
      exact h.2.1
    · rw [views]
      exact h.2.2
  · letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    intro p
    constructor
    · obtain ⟨b, hb⟩ := PEqualNP.Outside.L_meta_61197_aux.P61197Layout.row_covers tail head q hq p
      exact ⟨b, by rw [views]; exact hb⟩
    · have viewFilter :
          Finset.univ.filter (fun i : View v m => p ∈
            interval (PEqualNP.Outside.L_meta_61197_aux.P61197Layout.rowStart tail head q) (PEqualNP.Outside.L_meta_61197_aux.P61197Layout.rowExtra tail head q) i ∪
              PEqualNP.Outside.L_meta_61197_aux.P61197Layout.rowExtra tail head q i) =
          Finset.univ.filter (fun i : View v m => p ∈ PEqualNP.Outside.L_meta_61197_aux.P61197Layout.rowView tail head q i) := by
        ext i
        simp [views]
      rw [viewFilter]
      have eqFilter := @Finset.filter_congr_decidable (View v m) Finset.univ
        (fun i => p ∈ PEqualNP.Outside.L_meta_61197_aux.P61197Layout.rowView tail head q i) (decideMembership p) (fun i => this _)
      rw [← eqFilter]
      exact PEqualNP.Outside.L_meta_61197_aux.P61197Layout.row_capacity tail head q hq p

def serves (L : Layout q v m) (A : Finset (Fin m)) (s : Fin q → Pin q v m → Bool) : Prop :=
  let maj := fun a b d : Bool => (a && b) || (a && d) || (b && d)
  ∀ g : Fin q → View v m → Bool,
    ∃ R : View v m → (Pin q v m → Bool) → Bool → Prop,
      (∀ i a b d x y z, R i a x → R i b y → R i d z →
        R i (fun p => maj (a p) (b p) (d p)) (maj x y z)) ∧
      ∀ i, live A i → ∀ u z, (∃ w, R i w z ∧ ∀ p ∈ L.readout i, w p = s u p) ↔ z = g u i

def names (L : Layout q v m) (s : Fin q → Pin q v m → Bool) (f : Fin v → Fin q) : Prop :=
  ∀ x, Encoding.Private s (L.root x) (f x)

def PrivateCriterion (q v m : Nat) : Prop :=
  ∀ (L : Layout q v m) (A : Finset (Fin m)) (s : Fin q → Pin q v m → Bool),
    serves L A s ↔
      ∀ i, live A i → ∃ localTag : ↥(L.readout i) → Fin q,
        Function.Bijective localTag ∧ ∀ p : ↥(L.readout i), Encoding.Private s (p : Pin q v m) (localTag p)

def validTags (L : Layout q v m) (A : Finset (Fin m)) (f : Fin v → Fin q)
    (tag : Pin q v m → Fin q) : Prop :=
  (∀ i, live A i → Function.Bijective (fun p : ↥(L.readout i) => tag p)) ∧
    ∀ x, tag (L.root x) = f x

noncomputable def tagBudget (tail head : Fin m → Fin v) (A : Finset (Fin m))
    (f : Fin v → Fin q) : Nat :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  if ∀ e ∈ A, f (tail e) ≠ f (head e) then
    (q - 1).factorial ^ (v + 3 * m - A.card) * (q - 2).factorial ^ A.card
  else 0

def TagCount (L : Layout q v m) (tail head : Fin m → Fin v) : Prop :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ∀ A f, (Finset.univ.filter (validTags L A f)).card = tagBudget tail head A f

theorem tagCountOfNormal {Copies Links : Type} [Fintype Links]
    (L : Layout q v m) (tail head : Fin m → Fin v)
    (parts : Pin q v m ≃ Count.PinParts Copies Links (Fin m) q)
    (ownerCopy : Copies → Fin v) (ownerLink : Links → Fin v)
    (right left : Fin q) (differentSlots : right ≠ left)
    (linkCount : Fintype.card Links = v + 2 * m)
    (normal : ∀ A f tag, validTags L A f tag ↔
      Count.ValidNames parts f ownerCopy ownerLink tail head right left A tag) :
    TagCount L tail head := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  intro A f
  simpa only [tagBudget, linkCount, Fintype.card_fin,
    show v + 2 * m + m = v + 3 * m by ring] using
      (Count.card_filter_of_normalForm parts f ownerCopy ownerLink tail head right left A
        (normal A f) differentSlots)

theorem same_missing_name {N X : Type} (common : X → N) {left right : N}
    (covers : ∀ a, a = left ∨ a ∈ Set.range common)
    (rightMissing : right ∉ Set.range common) : left = right := by
  rcases covers right with h | h
  · exact h.symm
  · exact (rightMissing h).elim

theorem exchange {P N : Type} [DecidableEq P] (tag : P → N)
    (common : Finset P) {left right : P} (hr : right ∉ common)
    (covers : Function.Surjective (fun p : ↥(insert left common) => tag p))
    (separates : Function.Injective (fun p : ↥(insert right common) => tag p)) :
    tag left = tag right := by
  apply same_missing_name (fun p : ↥common => tag p)
  · intro a
    obtain ⟨p, hp⟩ := covers a
    rcases Finset.mem_insert.mp p.property with heq | hmem
    · exact Or.inl (hp.symm.trans (congrArg tag heq))
    · exact Or.inr ⟨⟨p, hmem⟩, hp⟩
  · rintro ⟨p, hp⟩
    let p' : ↥(insert right common) := ⟨p, Finset.mem_insert_of_mem p.property⟩
    let right' : ↥(insert right common) := ⟨right, Finset.mem_insert_self _ _⟩
    have heq : p' = right' := separates hp
    have heq' : (p : P) = right := congrArg Subtype.val heq
    exact hr (heq' ▸ p.property)

theorem privatePinsCriterion (hq : 3 ≤ q) : PrivateCriterion q v m := by
  classical
  intro L A s
  change PrivatePins.Serves L.readout (live A) s ↔ _
  rw [PrivatePins.serves_iff_private hq]
  constructor
  · intro hall i hi
    choose pin hpin using hall i hi
    let choosePin : Fin q → ↥(L.readout i) := fun u => ⟨pin u, (hpin u).1⟩
    have hinj : Function.Injective choosePin := by
      intro u v huv
      have heq : pin u = pin v := congrArg Subtype.val huv
      exact PrivatePins.private_unique hq (hpin u).2 (heq.symm ▸ (hpin v).2)
    have hbij : Function.Bijective choosePin :=
      (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by
        rw [Fintype.card_fin, Fintype.card_coe]
        exact (L.view_shape i).2.2.symm⟩
    let e := Equiv.ofBijective choosePin hbij
    refine ⟨e.symm, e.symm.bijective, fun p => ?_⟩
    have hp := (hpin (e.symm p)).2
    change PrivatePins.Private s ((e (e.symm p) : ↥(L.readout i)) : Pin q v m)
      (e.symm p) at hp
    simpa only [e.apply_symm_apply, Encoding.Private, PrivatePins.Private] using hp
  · intro hall i hi u
    obtain ⟨localTag, hb, hp⟩ := hall i hi
    obtain ⟨p, heq⟩ := hb.2 u
    exact ⟨p, p.property, heq ▸ hp p⟩

private theorem totalPrivate (localCore : PrivateCriterion q v m)
    (L : Layout q v m) {A : Finset (Fin m)} {s : Fin q → Pin q v m → Bool}
    (hs : serves L A s) (p : Pin q v m) : ∃ u, Encoding.Private s p u := by
  obtain ⟨b, hb⟩ := (L.cover_and_degree p).1
  change p ∈ L.readout (Sum.inl b) at hb
  obtain ⟨localTag, _, hpriv⟩ := (localCore L A s).mp hs (Sum.inl b) trivial
  exact ⟨localTag ⟨p, hb⟩, hpriv ⟨p, hb⟩⟩

private theorem uniqueNames (hq : 3 ≤ q) (localCore : PrivateCriterion q v m)
    (L : Layout q v m) (A : Finset (Fin m)) (s : Fin q → Pin q v m → Bool)
    (hs : serves L A s) : ∃! f, names L s f := by
  let f : Fin v → Fin q := fun x => Classical.choose (totalPrivate localCore L hs (L.root x))
  have hf : names L s f := fun x => Classical.choose_spec (totalPrivate localCore L hs (L.root x))
  refine ⟨f, hf, ?_⟩
  intro g hg
  funext x
  exact Encoding.private_unique (Encoding.threeFin hq) (hg x) (hf x)

private theorem encode_iff (hq : 3 ≤ q) (localCore : PrivateCriterion q v m)
    (L : Layout q v m) (A : Finset (Fin m)) (f : Fin v → Fin q)
    (tag : Pin q v m → Fin q) (phase : Pin q v m → Bool) :
    (serves L A (Encoding.encode tag phase) ∧ names L (Encoding.encode tag phase) f) ↔
      validTags L A f tag := by
  constructor
  · rintro ⟨hs, hf⟩
    refine ⟨?_, fun x => Encoding.private_unique (Encoding.threeFin hq)
      (Encoding.encode_private tag phase (L.root x)) (hf x)⟩
    intro i hi
    obtain ⟨localTag, hb, hp⟩ := (localCore L A _).mp hs i hi
    have he : (fun p : ↥(L.readout i) => tag p) = localTag := by
      funext p
      exact Encoding.private_unique (Encoding.threeFin hq)
        (Encoding.encode_private tag phase p) (hp p)
    rw [he]
    exact hb
  · rintro ⟨hp, hf⟩
    refine ⟨(localCore L A _).mpr ?_, ?_⟩
    · intro i hi
      exact ⟨fun p => tag p, hp i hi, fun p => Encoding.encode_private tag phase p⟩
    · intro x
      rw [← hf x]
      exact Encoding.encode_private tag phase (L.root x)

private theorem fiberCount (hq : 3 ≤ q) (localCore : PrivateCriterion q v m)
    (L : Layout q v m) (tail head : Fin m → Fin v) (count : TagCount L tail head)
    (A : Finset (Fin m)) (f : Fin v → Fin q) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    (Finset.univ.filter (fun s => serves L A s ∧ names L s f)).card =
      if ∀ e ∈ A, f (tail e) ≠ f (head e) then
        2 ^ ((q + 1) * v + 3 * q * m) * (q - 1).factorial ^ (v + 3 * m - A.card) *
          (q - 2).factorial ^ A.card
      else 0 := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let S (s : Fin q → Pin q v m → Bool) := serves L A s ∧ names L s f
  let Good := validTags L A f
  have hc := @Encoding.card (Fin q) (Pin q v m) (instDecidableEqFin q) _ _ _ S Good _ _
    (fun _ hs => totalPrivate localCore L hs.1) (Encoding.threeFin hq)
    (encode_iff hq localCore L A f)
  have h : (Finset.univ.filter S).card = 2 ^ Fintype.card (Pin q v m) *
      (Finset.univ.filter Good).card := by
    convert hc using 1
    apply congrArg Finset.card
    ext s
    simp
  change (Finset.univ.filter S).card = _
  rw [h]
  change 2 ^ Fintype.card (Pin q v m) *
    (Finset.univ.filter (validTags L A f)).card = _
  rw [count A f]
  simp only [tagBudget, Fintype.card_fin]
  split <;> simp [Nat.mul_assoc]

end Integration
end PEqualNP.Outside.L_meta_61197_aux

namespace PEqualNP.Outside.L_meta_61197_aux.Integration

theorem assembleExact
    (privateCore : ∀ q v m, 3 ≤ q → PrivateCriterion q v m)
    (build : ∀ q v m, 3 ≤ q → ∀ tail head : Fin m → Fin v,
      ∃ L : Layout q v m, TagCount L tail head) :
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ∀ q v m : Nat, 3 ≤ q → ∀ tail head : Fin m → Fin v,
    let c := (q + 1) * v + 3 * q * m
    let P := Fin c
    let B := Fin (2 * v + 6 * m)
    let T := Sum B (Fin m)
    let N := Fin q
    let maj := fun a b d : Bool => (a && b) || (a && d) || (b && d)
    ∃ (root : Fin v → P) (start : T → Nat) (extra : T → Finset P),
      let block := fun i : T => Finset.univ.filter (fun p : P =>
        start i ≤ p.val ∧ p.val < start i + (q - (extra i).card))
      let view := fun i : T => block i ∪ extra i
      let serves := fun (A : Finset (Fin m)) (s : N → P → Bool) =>
        let live := fun i : T => Sum.elim (fun _ : B => True) (fun e => e ∈ A) i
        ∀ g : N → T → Bool, ∃ R : T → (P → Bool) → Bool → Prop,
          (∀ i a b d x y z, R i a x → R i b y → R i d z →
            R i (fun p => maj (a p) (b p) (d p)) (maj x y z)) ∧
          ∀ i, live i → ∀ u z, (∃ w, R i w z ∧ ∀ p ∈ view i, w p = s u p) ↔ z = g u i
      let names := fun (s : N → P → Bool) (f : Fin v → N) =>
        ∀ x a, a ≠ f x → s a (root x) ≠ s (f x) (root x)
      Function.Injective root ∧
      (∀ i, (extra i).card ≤ 1 ∧ Disjoint (extra i) (block i) ∧ (view i).card = q) ∧
      (∀ i j p, p ∈ extra i → p ∈ extra j → i = j) ∧
      (∀ p : P, (∃ b : B, p ∈ view (Sum.inl b)) ∧
        (Finset.univ.filter (fun i : T => p ∈ view i)).card ≤ 3) ∧
      ∀ A : Finset (Fin m),
        (∀ s, serves A s → ∃! f, names s f) ∧
        ∀ f : Fin v → N,
          (Finset.univ.filter (fun s : N → P → Bool => serves A s ∧ names s f)).card =
            if ∀ e ∈ A, f (tail e) ≠ f (head e) then
              2 ^ c * (q - 1).factorial ^ (v + 3 * m - A.card) *
                (q - 2).factorial ^ A.card
            else 0 := by
  dsimp only
  intro q v m hq tail head
  obtain ⟨L, hcount⟩ := build q v m hq tail head
  refine ⟨L.root, L.start, L.extra, L.root_injective, L.view_shape,
    L.extra_unique, L.cover_and_degree, ?_⟩
  intro A
  refine ⟨uniqueNames hq (privateCore q v m hq) L A, ?_⟩
  exact fiberCount hq (privateCore q v m hq) L tail head hcount A

end PEqualNP.Outside.L_meta_61197_aux.Integration

namespace PEqualNP.Outside.L_meta_61197_aux.Integration

open PEqualNP.Outside.L_meta_61197_aux.P61197Layout

noncomputable section

variable {q v m : ℕ}

private def replaceSlot {I X : Type} [DecidableEq I]
    (a : I → X) (slot : I) (value : X) (i : I) : X :=
  if i = slot then value else a i

private theorem replaceSlot_injective {I X : Type} [DecidableEq I]
    {a : I → X} {slot : I} {value : X} (ha : Function.Injective a)
    (hne : ∀ i, i ≠ slot → a i ≠ value) :
    Function.Injective (replaceSlot a slot value) := by
  intro i j hij
  by_cases hi : i = slot
  · by_cases hj : j = slot
    · exact hi.trans hj.symm
    · exact (hne j hj (by simpa [replaceSlot, hi, hj] using hij.symm)).elim
  · by_cases hj : j = slot
    · exact (hne i hi (by simpa [replaceSlot, hi, hj] using hij)).elim
    · exact ha (by simpa [replaceSlot, hi, hj] using hij)

private theorem name_at_replaced_slot {I X : Type} [DecidableEq I]
    {a : I → X} {slot : I} {value : X} (ha : Function.Surjective a)
    (hb : Function.Injective (replaceSlot a slot value)) : a slot = value := by
  obtain ⟨i, hi⟩ := ha value
  by_cases hs : i = slot
  · simpa only [hs] using hi
  · have heq : replaceSlot a slot value i = replaceSlot a slot value slot := by
      simp [replaceSlot, hs, hi]
    exact (hs (hb heq)).elim

private theorem option_injective_iff {I X : Type} (a : I → X) (c : X) :
    Function.Injective (fun i : Option I => i.elim c a) ↔
      Function.Injective a ∧ ∀ i, a i ≠ c := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i j hij
      have heq : some i = some j := h hij
      exact Option.some.inj heq
    · intro i hi
      have heq : (some i : Option I) = none := h hi
      cases heq
  · rintro ⟨ha, hc⟩ i j hij
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact (hc j hij.symm).elim
    | some i =>
      cases j with
      | none => exact (hc i hij).elim
      | some j => exact congrArg some (ha hij)

private theorem option_name_eq {I X : Type} {a : I → X} {c d : X}
    (hc : Function.Surjective (fun i : Option I => i.elim c a))
    (hd : ∀ i, a i ≠ d) : c = d := by
  obtain ⟨i, hi⟩ := hc d
  cases i with
  | none => exact hi
  | some j => exact (hd j hi).elim

private theorem view_bijective_iff {I P : Type} [Fintype I] [DecidableEq P]
    (W : Finset P) (atPin : I → P) (hcard : Fintype.card I = W.card)
    (hinj : Function.Injective atPin) (hmem : ∀ i, atPin i ∈ W) (tag : P → Fin q) :
    Function.Bijective (fun p : ↥W => tag p) ↔
      Function.Bijective (fun i => tag (atPin i)) := by
  let lift (i : I) : ↥W := ⟨atPin i, hmem i⟩
  have hlift : Function.Bijective lift :=
    (Fintype.bijective_iff_injective_and_card lift).2
      ⟨fun i j hij => hinj (congrArg Subtype.val hij), by
        rw [Fintype.card_coe]; exact hcard⟩
  constructor
  · intro h
    exact ⟨h.1.comp hlift.1, h.2.comp hlift.2⟩
  · intro h
    constructor
    · intro p r heq
      obtain ⟨i, hi⟩ := hlift.2 p
      obtain ⟨j, hj⟩ := hlift.2 r
      have hij : i = j := h.1 (show tag (lift i) = tag (lift j) by
        simpa only [hi, hj] using heq)
      exact hi.symm.trans ((congrArg lift hij).trans hj)
    · intro a
      obtain ⟨i, hi⟩ := h.2 a
      exact ⟨lift i, hi⟩

variable (tail head : Fin m → Fin v)

private def chainCopy (j : Link tail head) (right : Bool) : Copies tail head :=
  ⟨j.1, ⟨j.2.val + (if right then 1 else 0), by
    have hj := j.2.isLt
    cases right <;> simp <;> omega⟩⟩

private def incident (a : End m) : Copies tail head :=
  ⟨vertex tail head a, ⟨(rank tail head (vertex tail head a) ⟨a, rfl⟩).val + 1, by
    have ha := (rank tail head (vertex tail head a) ⟨a, rfl⟩).isLt
    unfold links
    omega⟩⟩

private def chainPart (j : Link tail head) (right : Bool) :
    Option (Fin (q - 1)) → PEqualNP.Outside.L_meta_61197_aux.P61197Layout.PinParts tail head (q := q) :=
  fun i => i.elim (.inl (chainCopy tail head j right)) (fun k => .inr (.inl (j, k)))

private def edgePart (e : Fin m) (i : Fin q) : PEqualNP.Outside.L_meta_61197_aux.P61197Layout.PinParts tail head (q := q) :=
  .inr (.inr (e, i))

private def lastSlot (hq : 0 < q) : Fin q := ⟨q - 1, by omega⟩

private def firstSlot (hq : 0 < q) : Fin q := ⟨0, hq⟩

private def swappedPart (e : Fin m) (right : Bool) (slot : Fin q) :
    Fin q → PEqualNP.Outside.L_meta_61197_aux.P61197Layout.PinParts tail head (q := q) :=
  replaceSlot (edgePart tail head e) slot (.inl (incident tail head (e, right)))

private theorem chainPart_injective (j : Link tail head) (right : Bool) :
    Function.Injective (chainPart tail head (q := q) j right) := by
  change Function.Injective (fun i : Option (Fin (q - 1)) =>
    i.elim (Sum.inl (chainCopy tail head j right) : PEqualNP.Outside.L_meta_61197_aux.P61197Layout.PinParts tail head (q := q))
      (fun k => Sum.inr (Sum.inl (j, k))))
  apply (option_injective_iff _ _).2
  refine ⟨fun _ _ h => congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj h)), ?_⟩
  intro k h
  cases h

private theorem edgePart_injective (e : Fin m) :
    Function.Injective (edgePart tail head (q := q) e) := by
  intro i j h
  exact congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj h))

private theorem swappedPart_injective (e : Fin m) (right : Bool) (slot : Fin q) :
    Function.Injective (swappedPart tail head e right slot) := by
  apply replaceSlot_injective (edgePart_injective tail head e)
  intro i _ h
  cases h

private theorem readout_index (hq : 0 < q) (i : PEqualNP.Outside.L_meta_61197_aux.P61197Layout.View tail head) :
    (fromLinear hq tail head).readout (viewIndex tail head i) = view tail head q i := by
  have hmem (p : Pin q v m) :
      p ∈ block tail head q i ↔
        start tail head q i ≤ p.val ∧
          p.val < start tail head q i + (q - (extra tail head q i).card) := by
    rw [block, Finset.mem_filter]
    simp [len]
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ext p
  change p ∈ interval (rowStart tail head q) (rowExtra tail head q) (viewIndex tail head i) ∪
    rowExtra tail head q (viewIndex tail head i) ↔ _
  simp only [interval, rowStart, rowExtra, Equiv.symm_apply_apply, view, hmem,
    Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem chainPart_mem (hq : 0 < q) (j : Link tail head) (right : Bool)
    (i : Option (Fin (q - 1))) :
    (parts tail head hq).symm (chainPart tail head j right i) ∈
      view tail head q (chain tail head j.1 j.2 right) := by
  rw [parts_symm_apply, mem_view tail head q hq]
  left
  cases i with
  | none =>
    cases right
    · refine ⟨rfl, ?_, ?_⟩
      · change j.2.val * q + 0 ≤ (j.2.val + 0) * q
        simp
      · rw [len_chain]
        change (j.2.val + 0) * q < j.2.val * q + 0 + q
        simp only [Nat.add_zero]
        omega
    · refine ⟨rfl, ?_, ?_⟩
      · change j.2.val * q + 1 ≤ (j.2.val + 1) * q
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · rw [len_chain]
        change (j.2.val + 1) * q < j.2.val * q + 1 + q
        rw [Nat.add_mul, Nat.one_mul]
        omega
  | some k =>
    have hk := k.isLt
    refine ⟨rfl, ?_, ?_⟩
    · change j.2.val * q + (if right then 1 else 0) ≤ j.2.val * q + (k.val + 1)
      cases right <;> simp <;> omega
    · rw [len_chain]
      change j.2.val * q + (k.val + 1) < j.2.val * q + (if right then 1 else 0) + q
      cases right <;> simp <;> omega

private theorem edgePart_mem (hq : 0 < q) (e : Fin m) (i : Fin q) :
    (parts tail head hq).symm (edgePart tail head e i) ∈ view tail head q (edge tail head e false) := by
  rw [parts_symm_apply, mem_view tail head q hq]
  left
  refine ⟨rfl, Nat.zero_le _, ?_⟩
  change i.val < 0 + len tail head q (edge tail head e false)
  simpa [len_edge] using i.isLt

private theorem tailPart_mem (hq : 0 < q) (e : Fin m) (i : Fin q) :
    (parts tail head hq).symm (swappedPart tail head e false (lastSlot hq) i) ∈
      view tail head q (edge tail head e true) := by
  rw [parts_symm_apply, mem_view tail head q hq]
  by_cases hi : i = lastSlot hq
  · right
    simp only [swappedPart, replaceSlot, if_pos hi] <;> rfl
  · left
    simp only [swappedPart, replaceSlot, if_neg hi]
    refine ⟨rfl, Nat.zero_le _, ?_⟩
    have hne : i.val ≠ q - 1 := fun h => hi (Fin.ext h)
    have hib := i.isLt
    rw [len_edge]
    change i.val < 0 + (q - 1)
    omega

private theorem headPart_mem (hq : 0 < q) (e : Fin m) (i : Fin q) :
    (parts tail head hq).symm (swappedPart tail head e true (firstSlot hq) i) ∈
      view tail head q (active tail head e) := by
  rw [parts_symm_apply, mem_view tail head q hq]
  by_cases hi : i = firstSlot hq
  · right
    simp only [swappedPart, replaceSlot, if_pos hi] <;> rfl
  · left
    simp only [swappedPart, replaceSlot, if_neg hi]
    have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have hib := i.isLt
    rw [len_active]
    change (Sum.inr e : Region v m) = Sum.inr e ∧ 1 ≤ i.val ∧ i.val < 1 + (q - 1)
    exact ⟨rfl, by omega, by omega⟩

variable {tail head}

private theorem indexed_bijective_iff (hq : 0 < q) {I : Type} [Fintype I]
    (i : PEqualNP.Outside.L_meta_61197_aux.P61197Layout.View tail head) (coord : I → PEqualNP.Outside.L_meta_61197_aux.P61197Layout.PinParts tail head (q := q))
    (hcard : Fintype.card I = q) (hinj : Function.Injective coord)
    (hmem : ∀ k, (parts tail head hq).symm (coord k) ∈ view tail head q i)
    (tag : Pin q v m → Fin q) :
    Function.Bijective
        (fun p : ↥((fromLinear hq tail head).readout (viewIndex tail head i)) => tag p) ↔
      Function.Bijective (fun k => tag ((parts tail head hq).symm (coord k))) := by
  have heq := readout_index (tail := tail) (head := head) hq i
  apply view_bijective_iff _ _
    (hcard.trans (show ((fromLinear hq tail head).readout (viewIndex tail head i)).card = q by
      rw [heq]
      exact view_card tail head q hq i).symm)
    ((parts tail head hq).symm.injective.comp hinj) _ tag
  intro k
  rw [heq]
  exact hmem k

variable (hq : 0 < q) (tag : Pin q v m → Fin q)

private abbrev copyTag (x : Copies tail head) : Fin q :=
  tag ((parts tail head hq).symm (.inl x))

private abbrev gapTag (j : Link tail head) : Fin (q - 1) → Fin q :=
  Count.linkAt (parts tail head hq) tag j

private abbrev edgeTag (e : Fin m) : Fin q → Fin q :=
  Count.edgeAt (parts tail head hq) tag e

private theorem chain_tags (j : Link tail head) (right : Bool) :
    Function.Bijective (fun p : ↥((fromLinear hq tail head).readout
        (viewIndex tail head (chain tail head j.1 j.2 right))) => tag p) ↔
      Function.Bijective (fun i : Option (Fin (q - 1)) =>
        i.elim (copyTag hq tag (chainCopy tail head j right)) (gapTag hq tag j)) := by
  have hc : Fintype.card (Option (Fin (q - 1))) = q := by
    rw [Fintype.card_option, Fintype.card_fin]
    omega
  have ht : (fun i => tag ((parts tail head hq).symm (chainPart tail head j right i))) =
      (fun i : Option (Fin (q - 1)) =>
        i.elim (copyTag hq tag (chainCopy tail head j right)) (gapTag hq tag j)) := by
    funext i
    cases i <;> rfl
  rw [← ht]
  exact indexed_bijective_iff hq _ _ hc
    (chainPart_injective tail head j right) (chainPart_mem tail head hq j right) tag

private theorem edge_tags (e : Fin m) :
    Function.Bijective (fun p : ↥((fromLinear hq tail head).readout
        (viewIndex tail head (edge tail head e false))) => tag p) ↔
      Function.Bijective (edgeTag (tail := tail) (head := head) hq tag e) :=
  indexed_bijective_iff hq _ _ (Fintype.card_fin q)
    (edgePart_injective tail head e) (edgePart_mem tail head hq e) tag

private theorem swapped_tags (e : Fin m) (right : Bool) (slot : Fin q)
    (i : PEqualNP.Outside.L_meta_61197_aux.P61197Layout.View tail head)
    (hmem : ∀ k, (parts tail head hq).symm (swappedPart tail head e right slot k) ∈ view tail head q i) :
    Function.Bijective (fun p : ↥((fromLinear hq tail head).readout (viewIndex tail head i)) => tag p) ↔
      Function.Bijective (replaceSlot (edgeTag (tail := tail) (head := head) hq tag e) slot
        (copyTag hq tag (incident tail head (e, right)))) := by
  have ht : (fun k => tag ((parts tail head hq).symm (swappedPart tail head e right slot k))) =
      replaceSlot (edgeTag (tail := tail) (head := head) hq tag e) slot (copyTag hq tag (incident tail head (e, right))) := by
    funext k
    by_cases hk : k = slot
    · simp only [swappedPart, replaceSlot, if_pos hk] <;> rfl
    · simp only [swappedPart, replaceSlot, if_neg hk] <;> rfl
  rw [← ht]
  exact indexed_bijective_iff hq i _ (Fintype.card_fin q)
    (swappedPart_injective tail head e right slot) hmem tag

private theorem finite_bijective {I : Type} [Fintype I] {g : I → Fin q}
    (hc : Fintype.card I = q) (hi : Function.Injective g) : Function.Bijective g :=
  (Fintype.bijective_iff_injective_and_card g).2 ⟨hi, hc.trans (Fintype.card_fin q).symm⟩

private theorem root_tag (x : Fin v) :
    copyTag hq tag (⟨x, ⟨0, by omega⟩⟩ : Copies tail head) =
      tag ((fromLinear hq tail head).root x) := by
  change tag ((parts tail head hq).symm (.inl ⟨x, ⟨0, by omega⟩⟩)) = _
  rw [parts_symm_apply] <;> rfl

private theorem propagate (f : Fin v → Fin q)
    (hroot : ∀ x, tag ((fromLinear hq tail head).root x) = f x)
    (hnext : ∀ j : Link tail head, copyTag hq tag (chainCopy tail head j false) =
      copyTag hq tag (chainCopy tail head j true)) :
    ∀ x : Copies tail head, copyTag hq tag x = f x.1 := by
  rintro ⟨x, i⟩
  have all : ∀ n : ℕ, ∀ hn : n < links tail head x + 1,
      copyTag hq tag (⟨x, ⟨n, hn⟩⟩ : Copies tail head) = f x := by
    intro n
    induction n with
    | zero =>
      intro hn
      exact (root_tag hq tag x).trans (hroot x)
    | succ n ih =>
      intro hn
      let j : Link tail head := ⟨x, ⟨n, by omega⟩⟩
      have hleft : chainCopy tail head j false = ⟨x, ⟨n, by omega⟩⟩ := by
        have hj : (chainCopy tail head j false).2 = (⟨n, by omega⟩ : Fin (links tail head x + 1)) :=
          Fin.ext (Nat.add_zero n)
        exact congrArg (fun k => (⟨x, k⟩ : Copies tail head)) hj
      have hright : chainCopy tail head j true = ⟨x, ⟨n + 1, hn⟩⟩ := rfl
      calc
        _ = copyTag hq tag (chainCopy tail head j true) := by rw [hright]
        _ = copyTag hq tag (chainCopy tail head j false) := (hnext j).symm
        _ = f x := by rw [hleft]; exact ih (by omega)
  exact all i.val i.isLt

theorem linear_normal (A : Finset (Fin m)) (f : Fin v → Fin q) :
    validTags (fromLinear hq tail head) A f tag ↔
      Count.ValidNames (parts tail head hq) f Sigma.fst Sigma.fst
        tail head (lastSlot hq) (firstSlot hq) A tag := by
  have optcard : Fintype.card (Option (Fin (q - 1))) = q := by
    rw [Fintype.card_option, Fintype.card_fin]
    omega
  have tail_live (e : Fin m) :
      live A (viewIndex tail head (edge tail head e true)) := trivial
  have active_live (e : Fin m) :
      live A (viewIndex tail head (active tail head e)) ↔ e ∈ A := Iff.rfl
  have tail_tags (e : Fin m) := swapped_tags hq tag e false (lastSlot hq)
    (edge tail head e true) (tailPart_mem tail head hq e)
  have head_tags (e : Fin m) := swapped_tags hq tag e true (firstSlot hq)
    (active tail head e) (headPart_mem tail head hq e)
  unfold validTags Count.ValidNames
  constructor
  · rintro ⟨hviews, hroot⟩
    have hchain (j : Link tail head) (right : Bool) :=
      (chain_tags hq tag j right).mp (hviews _ trivial)
    have hcopy := propagate hq tag f hroot (fun j =>
      option_name_eq (hchain j false).2 ((option_injective_iff _ _).mp (hchain j true).1).2)
    refine ⟨hcopy, ?_, ?_⟩
    · intro j
      have hl := (option_injective_iff _ _).mp (hchain j false).1
      have hleft : copyTag hq tag (chainCopy tail head j false) = f j.1 :=
        hcopy (chainCopy tail head j false)
      simpa only [hleft] using hl
    · intro e
      have hfull := (edge_tags hq tag e).mp (hviews _ trivial)
      have htail := (tail_tags e).mp (hviews _ (tail_live e))
      refine ⟨hfull.1, (name_at_replaced_slot hfull.2 htail.1).trans ?_, ?_⟩
      · exact hcopy (incident tail head (e, false))
      · intro he
        have hhead := (head_tags e).mp (hviews _ ((active_live e).2 he))
        exact (name_at_replaced_slot hfull.2 hhead.1).trans
          (hcopy (incident tail head (e, true)))
  · rintro ⟨hcopy, hgap, hedge⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      obtain ⟨i, rfl⟩ := (viewIndex tail head).surjective i
      rcases i with ((⟨⟨x, j⟩, right⟩ | ⟨e, b⟩) | e)
      · change Function.Bijective (fun p : ↥((fromLinear hq tail head).readout
          (viewIndex tail head (chain tail head x j right))) => tag p)
        apply (chain_tags hq tag ⟨x, j⟩ right).2
        apply finite_bijective optcard
        apply (option_injective_iff _ _).2
        have hc : copyTag hq tag (chainCopy tail head ⟨x, j⟩ right) = f x :=
          hcopy (chainCopy tail head ⟨x, j⟩ right)
        rw [hc]
        exact hgap ⟨x, j⟩
      · cases b
        · exact (edge_tags hq tag e).2 (finite_bijective (Fintype.card_fin q) (hedge e).1)
        · apply (tail_tags e).2
          apply finite_bijective (Fintype.card_fin q)
          apply replaceSlot_injective (hedge e).1
          have hc : copyTag hq tag (incident tail head (e, false)) = f (tail e) :=
            hcopy (incident tail head (e, false))
          intro k hk heq
          exact hk ((hedge e).1 (heq.trans (hc.trans (hedge e).2.1.symm)))
      · apply (head_tags e).2
        apply finite_bijective (Fintype.card_fin q)
        apply replaceSlot_injective (hedge e).1
        have hc : copyTag hq tag (incident tail head (e, true)) = f (head e) :=
          hcopy (incident tail head (e, true))
        have he := (hedge e).2.2 ((active_live e).1 hi)
        intro k hk heq
        exact hk ((hedge e).1 (heq.trans (hc.trans he.symm)))
    · intro x
      exact (root_tag hq tag x).symm.trans (hcopy ⟨x, ⟨0, by omega⟩⟩)

theorem linear_tagCount (hq3 : 3 ≤ q) (tail head : Fin m → Fin v) :
    TagCount (fromLinear (show 0 < q from Nat.lt_of_lt_of_le (by decide : 0 < 3) hq3) tail head) tail head := by
  have hq : 0 < q := by omega
  have hslots : lastSlot hq ≠ firstSlot hq := by
    intro he
    have hv : q - 1 = 0 := congrArg Fin.val he
    omega
  have hlinks : Fintype.card (Link tail head) = v + 2 * m := by
    simpa only [Link, Fintype.card_sigma, Fintype.card_fin] using links_sum tail head
  exact tagCountOfNormal (fromLinear hq tail head) tail head (parts tail head hq)
    Sigma.fst Sigma.fst (lastSlot hq) (firstSlot hq) hslots hlinks
    (fun A f tag => linear_normal hq tag A f)

end

end PEqualNP.Outside.L_meta_61197_aux.Integration

theorem PEqualNP.Outside.L_meta_61197 :
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ∀ q v m : Nat, 3 ≤ q → ∀ tail head : Fin m → Fin v,
    let c := (q + 1) * v + 3 * q * m
    let P := Fin c
    let B := Fin (2 * v + 6 * m)
    let T := Sum B (Fin m)
    let N := Fin q
    let maj := fun a b d : Bool => (a && b) || (a && d) || (b && d)
    ∃ (root : Fin v → P) (start : T → Nat) (extra : T → Finset P),
      let block := fun i : T => Finset.univ.filter (fun p : P =>
        start i ≤ p.val ∧ p.val < start i + (q - (extra i).card))
      let view := fun i : T => block i ∪ extra i
      let serves := fun (A : Finset (Fin m)) (s : N → P → Bool) =>
        let live := fun i : T => Sum.elim (fun _ : B => True) (fun e => e ∈ A) i
        ∀ g : N → T → Bool, ∃ R : T → (P → Bool) → Bool → Prop,
          (∀ i a b d x y z, R i a x → R i b y → R i d z →
            R i (fun p => maj (a p) (b p) (d p)) (maj x y z)) ∧
          ∀ i, live i → ∀ u z, (∃ w, R i w z ∧ ∀ p ∈ view i, w p = s u p) ↔ z = g u i
      let names := fun (s : N → P → Bool) (f : Fin v → N) =>
        ∀ x a, a ≠ f x → s a (root x) ≠ s (f x) (root x)
      Function.Injective root ∧
      (∀ i, (extra i).card ≤ 1 ∧ Disjoint (extra i) (block i) ∧ (view i).card = q) ∧
      (∀ i j p, p ∈ extra i → p ∈ extra j → i = j) ∧
      (∀ p : P, (∃ b : B, p ∈ view (Sum.inl b)) ∧
        (Finset.univ.filter (fun i : T => p ∈ view i)).card ≤ 3) ∧
      ∀ A : Finset (Fin m),
        (∀ s, serves A s → ∃! f, names s f) ∧
        ∀ f : Fin v → N,
          (Finset.univ.filter (fun s : N → P → Bool => serves A s ∧ names s f)).card =
            if ∀ e ∈ A, f (tail e) ≠ f (head e) then
              2 ^ c * (q - 1).factorial ^ (v + 3 * m - A.card) *
                (q - 2).factorial ^ A.card
            else 0 := by
  exact PEqualNP.Outside.L_meta_61197_aux.Integration.assembleExact
    (fun q v m hq => PEqualNP.Outside.L_meta_61197_aux.Integration.privatePinsCriterion hq)
    (fun q v m hq tail head =>
      ⟨PEqualNP.Outside.L_meta_61197_aux.Integration.fromLinear (by omega) tail head,
        PEqualNP.Outside.L_meta_61197_aux.Integration.linear_tagCount hq tail head⟩)
