import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128046__k12
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

def hintWord (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, w => Nat.mod w base :: hintWord base n (Nat.div w base)

def hintWords (base width : Nat) (words : List Nat) : List Nat :=
  words.flatMap (hintWord base width)

def rowEq (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (rowOf vs 0 r) src then Nat.lor (rowOf vs 0 r) (Nat.pow 2 dst) else rowOf vs 0 r
theorem rowEq_lt (vs : List Nat) (src dst r : Nat) (hv : ∀ v ∈ vs, v < 6) (hd : dst < 6) :
    rowEq vs src dst r < 64 := by
  have hq : rowOf vs 0 r < 2 ^ 6 := rowOf_lt vs 0 r (by decide) hv
  unfold rowEq
  split_ifs
  · exact Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by omega) hd)
  · exact hq
theorem rowEq_tb_mem (vs : List Nat) (src dst r i : Nat) (hi : i ≠ dst) :
    (rowEq vs src dst r).testBit i = (rowOf vs 0 r).testBit i := by
  unfold rowEq
  split_ifs
  · rw [tb_lor]
    have hp : (Nat.pow 2 dst).testBit i = false := by
      have htb := tb_bit_add dst i true
      simp only [↓reduceIte, Bool.true_and, decide_eq_false hi] at htb
      exact htb
    rw [hp, Bool.or_false]
  · rfl
theorem rowEq_tb_dst (vs : List Nat) (src dst r : Nat) (hd : dst ∉ vs) :
    (rowEq vs src dst r).testBit dst = (rowOf vs 0 r).testBit src := by
  have h0 : (rowOf vs 0 r).testBit dst = false := by
    rw [rowOf_tb_not_mem vs 0 r dst hd]; exact Nat.zero_testBit dst
  unfold rowEq
  rw [tbF_eq]
  cases hb : (rowOf vs 0 r).testBit src
  · simp only [Bool.false_eq_true, ↓reduceIte, h0]
  · simp only [↓reduceIte, tb_lor]
    change ((rowOf vs 0 r).testBit dst || (2 ^ dst).testBit dst) = true
    rw [h0, Bool.false_or, Nat.testBit_two_pow_self]
def eqSliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat)
    (src dst : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt dst 6 &&
  vs.contains src &&
  !(vs.contains dst) &&
  R.all (fun i => Nat.blt i 6 && (vs.contains i || i == dst)) &&
  vs.all (fun v => R.contains v) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowEq vs src dst r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkEqSlice {u R T E R' E' G d L vs src dst flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : eqSliceChk u R T R' G d vs src dst flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [eqSliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfu, hdst⟩, hsrc⟩, hndst⟩, hR⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => (hR v (hvs v hv')).1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowEq vs src dst r.val, rowEq_lt vs src dst r.val hv6 hdst⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi6, hid⟩ := hR i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have hneq : vs[j] ≠ dst := fun e => hndst (e ▸ List.getElem_mem hj)
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        change (rowEq vs src dst r.val).testBit vs[j] = r.val.testBit j
        rw [rowEq_tb_mem vs src dst r.val vs[j] hneq]
        exact rowOf_tb_get vs 0 r.val j hj nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have hidst : i = dst := by
        rcases hid with hm | he
        · exact absurd hm hiv
        · exact he
      obtain ⟨js, hjs, hs_eq⟩ := List.mem_iff_getElem.mp hsrc
      obtain ⟨hjs6, hjsR'⟩ := hR' js hjs
      have e : restrictRows f (observe (W (xN i))) = observe (W (xN js)) := by
        funext r
        change bit (f r) (W (xN i)) = bit r (W (xN js))
        rw [fe, bit_W, xN_tb ⟨i, hi6⟩ (f r), xN_tb ⟨js, hjs6⟩ r]
        change (rowEq vs src dst r.val).testBit i = r.val.testBit js
        rw [hidst, rowEq_tb_dst vs src dst r.val hndst, ← hs_eq]
        exact rowOf_tb_get vs 0 r.val js hjs nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjsR'))
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => hvs v hv'⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'


def w0 : Nat := 0xf0f0f0f0

def w1 : Nat := 0xffff0000

def w2 : Nat := 0xffffaaaa

def w3 : Nat := 0xaaaa0000aaaa

def w4 : Nat := 0xf0f000000000

def w5 : Nat := 0xf0f000005050

def w6 : Nat := 0xf0f00000f0f0

def w7 : Nat := 0xf0f0f0f0f0f0

def w8 : Nat := 0xffee0000ffee

def w9 : Nat := 0xfffc0000ffcc

def w10 : Nat := 0xffff00000000

def w11 : Nat := 0xc000c000c000c

def w12 : Nat := 0x22002200220022

def w13 : Nat := 0x22003200220032

def w14 : Nat := 0x22f0f20022f0f2

def w15 : Nat := 0x30003000000000

def w16 : Nat := 0x30003000300030

def w17 : Nat := 0x33000000330000

def w18 : Nat := 0xaa00aa00aa00aa

def w19 : Nat := 0xaa00fa00aa00fa

def w20 : Nat := 0xcc00cc00cc00cc

def w21 : Nat := 0xf000f000f000f0

def w22 : Nat := 0xfc00fc00fc00fc

def w23 : Nat := 0xff000000ff0000

def w24 : Nat := 0x300030003000300

def w25 : Nat := 0x700070007000700

def w26 : Nat := 0x80a080a080a080a

def w27 : Nat := 0xa000a000a000a00

def w28 : Nat := 0xa0a0a0a0a0a0a0a

def w29 : Nat := 0xa0a0a0aaaaaaaaa

def w30 : Nat := 0xa0aaaaaaaaaaaaa

def w31 : Nat := 0xa0afafaaaaafafa

def w32 : Nat := 0xaaa0aaa0aaa0aaa

def w33 : Nat := 0xace0ace0ace0ace

def w34 : Nat := 0xc000c000c000c00

def w35 : Nat := 0xc0c0c0c0c0c0c0c

def w36 : Nat := 0xcae0cae0cae0cae

def w37 : Nat := 0xccc0ccc0ccc0ccc

def w38 : Nat := 0xcf00cf00cf00cf0

def w39 : Nat := 0xcfc0cfc0cfc0cfc

def w40 : Nat := 0xd000d000d000d00

def w41 : Nat := 0xf000f000f000f00

def w42 : Nat := 0xf020f020f020f02

def w43 : Nat := 0xf080f080f080f08

def w44 : Nat := 0xf0c0f0c0f0c0f0c

def w45 : Nat := 0xf0e0f0effeeffee

def w46 : Nat := 0xf0effee0f0effee

def w47 : Nat := 0xf0f0000ffff0000

def w48 : Nat := 0xf0f0002ffff0022

def w49 : Nat := 0xf0f0a0affffaaaa

def w50 : Nat := 0xf0f0f0cffffffcc

def w51 : Nat := 0xf0ffafafffffafa

def w52 : Nat := 0xfcc0fcc0fcc0fcc

def w53 : Nat := 0xff00ff00ff00ff0

def w54 : Nat := 0x1144114411441144

def w55 : Nat := 0x2020202020202020

def w56 : Nat := 0x2222222222222222

def w57 : Nat := 0x222a222a222a222a

def w58 : Nat := 0x2288228822882288

def w59 : Nat := 0x22a222a222a222a2

def w60 : Nat := 0x22aa22aa22aa22aa

def w61 : Nat := 0x22f222f222f222f2

def w62 : Nat := 0x2a2a2a2a2a2a2a2a

def w63 : Nat := 0x2e2e2e2e2e2e2e2e

def w64 : Nat := 0x2f222f222f222f22

def w65 : Nat := 0x3030303030303030

def w66 : Nat := 0x30ba30ba30ba30ba

def w67 : Nat := 0x30f030f030f030f0

def w68 : Nat := 0x30fc30fc30fc30fc

def w69 : Nat := 0x3232323232323232

def w70 : Nat := 0x3300330033003300

def w71 : Nat := 0x3330333033303330

def w72 : Nat := 0x33cc33cc33cc33cc

def w73 : Nat := 0x33f033f033f033f0

def w74 : Nat := 0x3b003b003b003b00

def w75 : Nat := 0x3b0a3b0a3b0a3b0a

def w76 : Nat := 0x3f003f003f003f00

def w77 : Nat := 0x3f0c3f0c3f0c3f0c

def w78 : Nat := 0x3f303f303f303f30

def w79 : Nat := 0x4444444444444444

def w80 : Nat := 0x44cc44cc44cc44cc

def w81 : Nat := 0x4c4c4c4c4c4c4c4c

def w82 : Nat := 0x5050505050505050

def w83 : Nat := 0x5050f0f05050f0f0

def w84 : Nat := 0x50f050f050f050f0

def w85 : Nat := 0x54fc54fc54fc54fc

def w86 : Nat := 0x5555000055550000

def w87 : Nat := 0x5f005f005f005f00

def w88 : Nat := 0x5f4c5f4c5f4c5f4c

def w89 : Nat := 0x7700770077007700

def w90 : Nat := 0x7770777077707770

def w91 : Nat := 0x8888888888888888

def w92 : Nat := 0x88aa88aa88aa88aa

def w93 : Nat := 0x88f888f888f888f8

def w94 : Nat := 0x8a8a8a8a8a8a8a8a

def w95 : Nat := 0x8f888f888f888f88

def w96 : Nat := 0xa0a0a0a000000000

def w97 : Nat := 0xa0a0a0a0a0a0a0a0

def w98 : Nat := 0xa0a0f0f0a0a0f0f0

def w99 : Nat := 0xa0aaa0aaa0aaa0aa

def w100 : Nat := 0xa0eca0eca0eca0ec

def w101 : Nat := 0xa2a0a2a0a2a0a2a0

def w102 : Nat := 0xa2a2a2a2a2a2a2a2

def w103 : Nat := 0xa2aaa2aaa2aaa2aa

def w104 : Nat := 0xa8a8a8a8a8a8a8a8

def w105 : Nat := 0xaa00aa00aa00aa00

def w106 : Nat := 0xaa08aa08aa08aa08

def w107 : Nat := 0xaa0aaa0aaa0aaa0a

def w108 : Nat := 0xaa22aa22aa22aa22

def w109 : Nat := 0xaa88aa88aa88aa88

def w110 : Nat := 0xaaa0aaa0aaa0aaa0

def w111 : Nat := 0xaaaa0000aaaa0000

def w112 : Nat := 0xaaaa0a0aaaaa0a0a

def w113 : Nat := 0xaaaaaaaaaaaaaaaa

def w114 : Nat := 0xaaaafafaaaaafafa

def w115 : Nat := 0xae0cae0cae0cae0c

def w116 : Nat := 0xb0b0b0b0b0b0b0b0

def w117 : Nat := 0xb300b300b300b300

def w118 : Nat := 0xb3a0b3a0b3a0b3a0

def w119 : Nat := 0xba30ba30ba30ba30

def w120 : Nat := 0xc0c0c0c0c0c0c0c0

def w121 : Nat := 0xc0ccc0ccc0ccc0cc

def w122 : Nat := 0xc0eac0eac0eac0ea

def w123 : Nat := 0xc0f0c0f0c0f0c0f0

def w124 : Nat := 0xc3ccc3ccc3ccc3cc

def w125 : Nat := 0xc4c4c4c4c4c4c4c4

def w126 : Nat := 0xc4ccc4ccc4ccc4cc

def w127 : Nat := 0xcc00cc00cc00cc00

def w128 : Nat := 0xcc08cc08cc08cc08

def w129 : Nat := 0xcc0ccc0ccc0ccc0c

def w130 : Nat := 0xcc44cc44cc44cc44

def w131 : Nat := 0xccc0ccc0ccc0ccc0

def w132 : Nat := 0xcccccccccccccccc

def w133 : Nat := 0xccf0ccf0ccf0ccf0

def w134 : Nat := 0xccfcccfcccfcccfc

def w135 : Nat := 0xce0ace0ace0ace0a

def w136 : Nat := 0xcecccecccecccecc

def w137 : Nat := 0xcececececececece

def w138 : Nat := 0xcf00cf00cf00cf00

def w139 : Nat := 0xcfcccfcccfcccfcc

def w140 : Nat := 0xd0d0d0d0d0d0d0d0

def w141 : Nat := 0xdcdcdcdcdcdcdcdc

def w142 : Nat := 0xdd00dd00dd00dd00

def w143 : Nat := 0xddd0ddd0ddd0ddd0

def w144 : Nat := 0xe0e0e0e0e0e0e0e0

def w145 : Nat := 0xeac0eac0eac0eac0

def w146 : Nat := 0xeaeaeaeaeaeaeaea

def w147 : Nat := 0xeca0eca0eca0eca0

def w148 : Nat := 0xecececececececec

def w149 : Nat := 0xee22ee22ee22ee22

def w150 : Nat := 0xee88ee88ee88ee88

def w151 : Nat := 0xeeaaeeaaeeaaeeaa

def w152 : Nat := 0xeecceecceecceecc

def w153 : Nat := 0xeeeeeeeeeeeeeeee

def w154 : Nat := 0xf000f000f000f000

def w155 : Nat := 0xf030f030f030f030

def w156 : Nat := 0xf0c0f0c0f0c0f0c0

def w157 : Nat := 0xf0c0f0f0f0c0f0f0

def w158 : Nat := 0xf0ccf0ccf0ccf0cc

def w159 : Nat := 0xf0d0f0d0f0d0f0d0

def w160 : Nat := 0xf0e0f0e0f0e0f0e0

def w161 : Nat := 0xf0f0000000000000

def w162 : Nat := 0xf0f00000f0f00000

def w163 : Nat := 0xf0f05050f0f05050

def w164 : Nat := 0xf0f0a0a0f0f0a0a0

def w165 : Nat := 0xf0f0f0c0f0f0f0c0

def w166 : Nat := 0xf0f0f0f000000000

def w167 : Nat := 0xf0f0f0f000005050

def w168 : Nat := 0xf0f0f0f00000f0f0

def w169 : Nat := 0xf0f0f0f0f0c0f0c0

def w170 : Nat := 0xf0f0f0f0f0f00000

def w171 : Nat := 0xf0f0f0f0f0f0f0f0

def w172 : Nat := 0xf0f0fafa0000aaaa

def w173 : Nat := 0xf0f20022f0f20022

def w174 : Nat := 0xf0f2f0f200220022

def w175 : Nat := 0xf0f3f0f000330000

def w176 : Nat := 0xf0faf0faf0faf0fa

def w177 : Nat := 0xf0fcf0fcf0fcf0fc

def w178 : Nat := 0xf200f200f200f200

def w179 : Nat := 0xf222f222f222f222

def w180 : Nat := 0xf2f2f2f2f2f2f2f2

def w181 : Nat := 0xf300f300f300f300

def w182 : Nat := 0xf3f0f3f0f3f0f3f0

def w183 : Nat := 0xf4fcf4fcf4fcf4fc

def w184 : Nat := 0xf500f500f500f500

def w185 : Nat := 0xf5c4f5c4f5c4f5c4

def w186 : Nat := 0xf5f5000055550000

def w187 : Nat := 0xf5f5f0f055550000

def w188 : Nat := 0xf700f700f700f700

def w189 : Nat := 0xf7f0f7f0f7f0f7f0

def w190 : Nat := 0xf800f800f800f800

def w191 : Nat := 0xf888f888f888f888

def w192 : Nat := 0xf8f8f8f8f8f8f8f8

def w193 : Nat := 0xfaf0faf0faf0faf0

def w194 : Nat := 0xfafaaaaafafaaaaa

def w195 : Nat := 0xfafaf0f0aaaa0000

def w196 : Nat := 0xfafafafaaaaaaaaa

def w197 : Nat := 0xfafafafafafafafa

def w198 : Nat := 0xfc00fc00fc00fc00

def w199 : Nat := 0xfc54fc54fc54fc54

def w200 : Nat := 0xfcccfcccfcccfccc

def w201 : Nat := 0xfcf0fcf0fcf0fcf0

def w202 : Nat := 0xfcf4fcf4fcf4fcf4

def w203 : Nat := 0xfcfcfcfcfcfcfcfc

def w204 : Nat := 0xfdf0fdf0fdf0fdf0

def w205 : Nat := 0xff00ff00ff00ff00

def w206 : Nat := 0xff0aff0aff0aff0a

def w207 : Nat := 0xff0cff0cff0cff0c

def w208 : Nat := 0xff22ff22ff22ff22

def w209 : Nat := 0xff30ff30ff30ff30

def w210 : Nat := 0xff55ff00ff55ff00

def w211 : Nat := 0xff88ff88ff88ff88

def w212 : Nat := 0xffa0ffa0ffa0ffa0

def w213 : Nat := 0xffc0ffc0ffc0ffc0

def w214 : Nat := 0xffccaa88ffccaa88

def w215 : Nat := 0xffccffccffccffcc

def w216 : Nat := 0xffccfffcffccfffc

def w217 : Nat := 0xffddaa88ffddaa88

def w218 : Nat := 0xffddffccffddffcc

def w219 : Nat := 0xffecffecffccffcc

def w220 : Nat := 0xffee0f0effee0f0e

def w221 : Nat := 0xffeeffeeffeeffee

def w222 : Nat := 0xfff0fff0fff0fff0

def w223 : Nat := 0xfffcfffcffccffcc

def w224 : Nat := 0xffff000000000000

def w225 : Nat := 0xffff0000ffff0000

def w226 : Nat := 0xffff002200000000

def w227 : Nat := 0xffff0022ffff0022

def w228 : Nat := 0xffff003000000000

def w229 : Nat := 0xffff0030ffff0030

def w230 : Nat := 0xffff00aaffff00aa

def w231 : Nat := 0xffff0a0affffaaaa

def w232 : Nat := 0xffff0f0f00000000

def w233 : Nat := 0xffff5050ffff5050

def w234 : Nat := 0xffffa0a0ffffa0a0

def w235 : Nat := 0xffffaaaa00000000

def w236 : Nat := 0xffffaaaa0f0f0a0a

def w237 : Nat := 0xffffaaaaffffaaaa

def w238 : Nat := 0xffffccccffffcccc

def w239 : Nat := 0xfffff0f0ffff0000

def w240 : Nat := 0xffffffccffffffcc

def w241 : Nat := 0xffffffff00000000

def w242 : Nat := 0xffffffffcccccccc

def w243 : Nat := 0xffffffffffccffcc

def w244 : Nat := 0xffffffffffff0000

def n5_T : Nat := 0x6e6e6e6e6e6e6e6e
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := []
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by simp [n5_Z]
def n5_C : List (Nat × List (Nat × Nat × Nat)) := []
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,4,8,32,64]
def n5_QM : List Nat := [1,16,0x80]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 0 0 7 5 3 8 0x1249 0x7fff n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_d1_0 : List (List Nat) := [[w102,w132]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l1_0 : LevelN true n5_T 1 n5_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n5_cfg (LevelN_nil true n5_T 0) rfl rfl (by decide +kernel)
def n5_d1 : List (List Nat) := n5_d1_0
theorem n5_l1 : LevelN true n5_T 1 n5_d1 := n5_l1_0
def n5_x1 := toC16 n5_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len1 : 1 = n5_d1.length := by decide +kernel
def n5_d2_0 : List (List Nat) := [[w97,w113,w132],[w28,w113,w132]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l2_0 : LevelN true n5_T 2 n5_d2_0 :=
  levelStep_fast (nl := 1) (nx := n5_x1) (hintWords 2 64 [1]) n5_cfg n5_l1 n5_len1 rfl (by decide +kernel)
def n5_d2 : List (List Nat) := n5_d2_0
theorem n5_l2 : LevelN true n5_T 2 n5_d2 := n5_l2_0
def n5_x2 := toC16 n5_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len2 : 2 = n5_d2.length := by decide +kernel
def n5_d3_0 : List (List Nat) := [[w113,w132,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3_0 : LevelN true n5_T 3 n5_d3_0 :=
  levelStep_fast (nl := 2) (nx := n5_x2) (hintWords 4 32 [0xe4]) n5_cfg n5_l2 n5_len2 rfl (by decide +kernel)
def n5_d3 : List (List Nat) := n5_d3_0
theorem n5_l3 : LevelN true n5_T 3 n5_d3 := n5_l3_0
def n5_x3 := toC16 n5_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len3 : 1 = n5_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 4 :=
  lowSearch n5_B n5_l3 (by decide +kernel)

def n6_T : Nat := 0x2e2e2e2e2e2e2e2e
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,4,8,32]
def n6_QM : List Nat := [1,16,64,0x80]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 15 4 4 16 0x1111 0xffff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_d2_0 : List (List Nat) := [[w113,w132,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l2_0 : LevelN true n6_T 2 n6_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n6_cfg (LevelN_nil true n6_T 1) rfl rfl (by decide +kernel)
def n6_d2 : List (List Nat) := n6_d2_0
theorem n6_l2 : LevelN true n6_T 2 n6_d2 := n6_l2_0
def n6_x2 := toC16 n6_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len2 : 1 = n6_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 3 :=
  lowSearch n6_B n6_l2 (by decide +kernel)

def n8_T : Nat := 0x2c2c2c2c2c2c2c2c
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [4,8,32]
def n8_QM : List Nat := [1,2,16,64,0x80]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 31 3 5 32 0x421 0x7fff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_d1_0 : List (List Nat) := [[w132,w144],[w141,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l1_0 : LevelN true n8_T 1 n8_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n8_cfg (LevelN_nil true n8_T 0) rfl rfl (by decide +kernel)
def n8_d1 : List (List Nat) := n8_d1_0
theorem n8_l1 : LevelN true n8_T 1 n8_d1 := n8_l1_0
def n8_x1 := toC16 n8_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len1 : 2 = n8_d1.length := by decide +kernel
def n8_d2_0 : List (List Nat) := [[w132,w153,w171],[w56,w132,w171],[w97,w132,w171],[w82,w132,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l2_0 : LevelN true n8_T 2 n8_d2_0 :=
  levelStep_fast (nl := 2) (nx := n8_x1) (hintWords 2 64 [2]) n8_cfg n8_l1 n8_len1 rfl (by decide +kernel)
def n8_d2 : List (List Nat) := n8_d2_0
theorem n8_l2 : LevelN true n8_T 2 n8_d2 := n8_l2_0
def n8_x2 := toC16 n8_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len2 : 4 = n8_d2.length := by decide +kernel
def n8_d3_0 : List (List Nat) := [[w113,w132,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3_0 : LevelN true n8_T 3 n8_d3_0 :=
  levelStep_fast (nl := 4) (nx := n8_x2) (hintWords 4 32 [0xe4]) n8_cfg n8_l2 n8_len2 rfl (by decide +kernel)
def n8_d3 : List (List Nat) := n8_d3_0
theorem n8_l3 : LevelN true n8_T 3 n8_d3 := n8_l3_0
def n8_x3 := toC16 n8_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len3 : 1 = n8_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 4 :=
  lowSearch n8_B n8_l3 (by decide +kernel)

def n9_T : Nat := 0x2cec2cec2cec2cec
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s0 : SliceProp true n9_R n9_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n9_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s1 : SliceProp true n9_R n9_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n9_B n6_B n6_L (by decide +kernel)
def n9_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n9_s0
  · exact n9_s1
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(0,[(2,0,2)])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000]
def n9_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_d4_0 : List (List Nat) := [[w113,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l4_0 : LevelN true n9_T 4 n9_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x5e50]) n9_cfg (LevelN_nil true n9_T 3) rfl rfl (by decide +kernel)
def n9_d4 : List (List Nat) := n9_d4_0
theorem n9_l4 : LevelN true n9_T 4 n9_d4 := n9_l4_0
def n9_x4 := toC16 n9_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len4 : 1 = n9_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 5 :=
  lowSearch n9_B n9_l4 (by decide +kernel)

def n13_T : Nat := 0xefe0efe0efe0efe
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s0 : SliceProp true n13_R n13_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n13_B n6_B n6_L (by decide +kernel)
def n13_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n13_s0
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def n13_QM : List Nat := [1,0x100,0x1000,0x2000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_d3_0 : List (List Nat) := [[w113,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3_0 : LevelN true n13_T 3 n13_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n13_cfg (LevelN_nil true n13_T 2) rfl rfl (by decide +kernel)
def n13_d3 : List (List Nat) := n13_d3_0
theorem n13_l3 : LevelN true n13_T 3 n13_d3 := n13_l3_0
def n13_x3 := toC16 n13_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len3 : 1 = n13_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 4 :=
  lowSearch n13_B n13_l3 (by decide +kernel)

def n15_T : Nat := 0xef00ef00ef00ef0
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s0 : SliceProp true n15_R n15_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n15_B n8_B n8_L (by decide +kernel)
def n15_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n15_s0
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[4,5,6,7,9,10,11],[0,1,2,3,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [16,32,64,0x80,0x200,0x400,0x800]
def n15_QM : List Nat := [1,2,4,8,0x100,0x1000,0x2000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_d4_0 : List (List Nat) := [[w113,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4_0 : LevelN true n15_T 4 n15_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n15_cfg (LevelN_nil true n15_T 3) rfl rfl (by decide +kernel)
def n15_d4 : List (List Nat) := n15_d4_0
theorem n15_l4 : LevelN true n15_T 4 n15_d4 := n15_l4_0
def n15_x4 := toC16 n15_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len4 : 1 = n15_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 5 :=
  lowSearch n15_B n15_l4 (by decide +kernel)

def n16_T : Nat := 0xef0fef00ef0fef0
def n16_R : List Nat := [0,1,2,3,4]
def n16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9),(4,12,28)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s0 : SliceProp true n16_R n16_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n16_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s1 : SliceProp true n16_R n16_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n16_B n13_B n13_L (by decide +kernel)
def n16_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xff00ff00,4,[0,1,2,4],false)]
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n16_s0
  · exact n16_s1
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,1,3)]),(0,[(2,1,3)])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[4,5,6,7,9,10,11,12,13,14,15,20,21,22,23,25,26,27],[0,1,2,3,8,16,17,18,19,24,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000]
def n16_QM : List Nat := [1,2,4,8,0x100,0x10000,0x20000,0x40000,0x80000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 6 6 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_d5_0 : List (List Nat) := [[w113,w132,w171,w205,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l5_0 : LevelN true n16_T 5 n16_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x13612d1200000]) n16_cfg (LevelN_nil true n16_T 4) rfl rfl (by decide +kernel)
def n16_d5 : List (List Nat) := n16_d5_0
theorem n16_l5 : LevelN true n16_T 5 n16_d5 := n16_l5_0
def n16_x5 := toC16 n16_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len5 : 1 = n16_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 6 :=
  lowSearch n16_B n16_l5 (by decide +kernel)

def n19_T : Nat := 0x2aea2aea2aea2aea
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s0 : SliceProp true n19_R n19_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n19_B n6_B n6_L (by decide +kernel)
def n19_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n19_s0
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,8,32,64,0x80,0x200,0x800,0x2000]
def n19_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x4000,0x8000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_d3_0 : List (List Nat) := [[w113,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3_0 : LevelN true n19_T 3 n19_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n19_cfg (LevelN_nil true n19_T 2) rfl rfl (by decide +kernel)
def n19_d3 : List (List Nat) := n19_d3_0
theorem n19_l3 : LevelN true n19_T 3 n19_d3 := n19_l3_0
def n19_x3 := toC16 n19_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len3 : 1 = n19_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 4 :=
  lowSearch n19_B n19_l3 (by decide +kernel)

def n22_T : Nat := 0xeeefeee0eeefeee
def n22_R : List Nat := [0,1,2,3,4]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,12,28)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n22_B n19_B n19_L (by decide +kernel)
def n22_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n22_s0
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13,14,15,17,18,19,21,22,23,25,26,27],[0,4,8,16,20,24,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000]
def n22_QM : List Nat := [1,16,0x100,0x10000,0x100000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 2 2 1023 22 10 1024 0x40100401004010040100401004010040100401004010040100401 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_d4_0 : List (List Nat) := [[w113,w132,w171,w205,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4_0 : LevelN true n22_T 4 n22_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [2]) n22_cfg (LevelN_nil true n22_T 3) rfl rfl (by decide +kernel)
def n22_d4 : List (List Nat) := n22_d4_0
theorem n22_l4 : LevelN true n22_T 4 n22_d4 := n22_l4_0
def n22_x4 := toC16 n22_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len4 : 1 = n22_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 5 :=
  lowSearch n22_B n22_l4 (by decide +kernel)

def n23_T : Nat := 0x1818181818181818
def n23_R : List Nat := [0,1,2]
def n23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := []
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by simp [n23_Z]
def n23_C : List (Nat × List (Nat × Nat × Nat)) := []
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [8,16]
def n23_QM : List Nat := [1,2,4,32,64,0x80]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 0 0 63 2 6 64 65 0xfff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_d2_0 : List (List Nat) := [[w91,w153,w171],[w113,w132,w180],[w113,w116,w132],[w113,w148,w171],[w62,w132,w171],[w104,w132,w171],[w69,w113,w171],[w28,w82,w132]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l2_0 : LevelN true n23_T 2 n23_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n23_cfg (LevelN_nil true n23_T 1) rfl rfl (by decide +kernel)
def n23_d2 : List (List Nat) := n23_d2_0
theorem n23_l2 : LevelN true n23_T 2 n23_d2 := n23_l2_0
def n23_x2 := toC16 n23_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len2 : 8 = n23_d2.length := by decide +kernel
def n23_d3_0 : List (List Nat) := [[w91,w113,w132,w171],[w113,w132,w153,w171],[w56,w113,w132,w171],[w97,w113,w132,w171],[w113,w132,w171,w197],[w28,w113,w132,w171],[w65,w113,w132,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_0 : LevelN true n23_T 3 n23_d3_0 :=
  levelStep_fast (nl := 8) (nx := n23_x2) (hintWords 16 16 [0xf76dc3a100]) n23_cfg n23_l2 n23_len2 rfl (by decide +kernel)
def n23_d3 : List (List Nat) := n23_d3_0
theorem n23_l3 : LevelN true n23_T 3 n23_d3 := n23_l3_0
def n23_x3 := toC16 n23_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len3 : 7 = n23_d3.length := by decide +kernel
def n23_d4_0 : List (List Nat) := [[w113,w132,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_0 : LevelN true n23_T 4 n23_d4_0 :=
  levelStep_fast (nl := 7) (nx := n23_x3) (hintWords 16 16 [0x6cbad5439210]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4 : List (List Nat) := n23_d4_0
theorem n23_l4 : LevelN true n23_T 4 n23_d4 := n23_l4_0
def n23_x4 := toC16 n23_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len4 : 1 = n23_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 5 :=
  lowSearch n23_B n23_l4 (by decide +kernel)

def n24_T : Nat := 0x780078007800780
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0xaaaa,5,[1,2,3],false) :=
  mkSlice (w := 1) n24_B n23_B n23_L (by decide +kernel)
def n24_Z : List SliceD := [(0xaaaa,5,[1,2,3],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n24_s0
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[7,8,9,10],[0,1,2,3,4,5,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [0x80,0x100,0x200,0x400]
def n24_QM : List Nat := [1,2,4,8,16,32,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 13 13 4095 4 12 4096 0x1001001001 0xffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_d5_0 : List (List Nat) := [[w113,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l5_0 : LevelN true n24_T 5 n24_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0,0xcba9876543210]) n24_cfg (LevelN_nil true n24_T 4) rfl rfl (by decide +kernel)
def n24_d5 : List (List Nat) := n24_d5_0
theorem n24_l5 : LevelN true n24_T 5 n24_d5 := n24_l5_0
def n24_x5 := toC16 n24_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len5 : 1 = n24_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 6 :=
  lowSearch n24_B n24_l5 (by decide +kernel)

def n25_T : Nat := 0x3e3e3e3e3e3e3e3e
def n25_R : List Nat := [0,1,2]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,4,8,16,32]
def n25_QM : List Nat := [1,64,0x80]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 0 7 5 3 8 0x1249 0x7fff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d1_0 : List (List Nat) := [[w132,w180]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l1_0 : LevelN true n25_T 1 n25_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n25_cfg (LevelN_nil true n25_T 0) rfl rfl (by decide +kernel)
def n25_d1 : List (List Nat) := n25_d1_0
theorem n25_l1 : LevelN true n25_T 1 n25_d1 := n25_l1_0
def n25_x1 := toC16 n25_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len1 : 1 = n25_d1.length := by decide +kernel
def n25_d2_0 : List (List Nat) := [[w132,w153,w171],[w28,w132,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l2_0 : LevelN true n25_T 2 n25_d2_0 :=
  levelStep_fast (nl := 1) (nx := n25_x1) (hintWords 2 64 [1]) n25_cfg n25_l1 n25_len1 rfl (by decide +kernel)
def n25_d2 : List (List Nat) := n25_d2_0
theorem n25_l2 : LevelN true n25_T 2 n25_d2 := n25_l2_0
def n25_x2 := toC16 n25_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len2 : 2 = n25_d2.length := by decide +kernel
def n25_d3_0 : List (List Nat) := [[w113,w132,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 :=
  levelStep_fast (nl := 2) (nx := n25_x2) (hintWords 4 32 [0x6c]) n25_cfg n25_l2 n25_len2 rfl (by decide +kernel)
def n25_d3 : List (List Nat) := n25_d3_0
theorem n25_l3 : LevelN true n25_T 3 n25_d3 := n25_l3_0
def n25_x3 := toC16 n25_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len3 : 1 = n25_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 4 :=
  lowSearch n25_B n25_l3 (by decide +kernel)

def n26_T : Nat := 0x3efe3efe3efe3efe
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n26_B n5_B n5_L (by decide +kernel)
def n26_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n26_s0
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n26_QM : List Nat := [1,0x100,0x4000,0x8000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 5 5 15 12 4 16 0x111111111111 0xffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d4_0 : List (List Nat) := [[w113,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_0 : LevelN true n26_T 4 n26_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8d1000]) n26_cfg (LevelN_nil true n26_T 3) rfl rfl (by decide +kernel)
def n26_d4 : List (List Nat) := n26_d4_0
theorem n26_l4 : LevelN true n26_T 4 n26_d4 := n26_l4_0
def n26_x4 := toC16 n26_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len4 : 1 = n26_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 5 :=
  lowSearch n26_B n26_l4 (by decide +kernel)

def n27_T : Nat := 0xacacacacacacacac
def n27_R : List Nat := [0,1,2]
def n27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := []
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by simp [n27_Z]
def n27_C : List (Nat × List (Nat × Nat × Nat)) := []
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [4,8,32,0x80]
def n27_QM : List Nat := [1,2,16,64]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 0 0 15 4 4 16 0x1111 0xffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d2_0 : List (List Nat) := [[w113,w132,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l2_0 : LevelN true n27_T 2 n27_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n27_cfg (LevelN_nil true n27_T 1) rfl rfl (by decide +kernel)
def n27_d2 : List (List Nat) := n27_d2_0
theorem n27_l2 : LevelN true n27_T 2 n27_d2 := n27_l2_0
def n27_x2 := toC16 n27_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len2 : 1 = n27_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 3 :=
  lowSearch n27_B n27_l2 (by decide +kernel)

def n29_T : Nat := 0xbea0bea0bea0bea
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0x5555,5,[1,2,3],false) :=
  mkSlice (w := 0) n29_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s1 : SliceProp true n29_R n29_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n29_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s2 : SliceProp true n29_R n29_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n29_B n6_B n6_L (by decide +kernel)
def n29_Z : List SliceD := [(0x5555,5,[1,2,3],false),(0x3333,3,[0,3,2],false),(0xcccc,3,[0,2,3],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n29_s0
  · exact n29_s1
  · exact n29_s2
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[1,3,5,6,7,8,9,11],[0,2,4,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,8,32,64,0x80,0x100,0x200,0x800]
def n29_QM : List Nat := [1,4,16,0x400,0x1000,0x2000,0x4000,0x8000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 7 7 255 8 8 256 0x101010101010101 0xffffffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_d5_0 : List (List Nat) := [[w113,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_0 : LevelN true n29_T 5 n29_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1041052492491081,0x6b18]) n29_cfg (LevelN_nil true n29_T 4) rfl rfl (by decide +kernel)
def n29_d5 : List (List Nat) := n29_d5_0
theorem n29_l5 : LevelN true n29_T 5 n29_d5 := n29_l5_0
def n29_x5 := toC16 n29_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len5 : 1 = n29_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 6 :=
  lowSearch n29_B n29_l5 (by decide +kernel)

def n31_T : Nat := 0xe8e8e8e8e8e8e8e8
def n31_R : List Nat := [0,1,2]
def n31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := []
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by simp [n31_Z]
def n31_C : List (Nat × List (Nat × Nat × Nat)) := []
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[3,5,6,7],[0,1,2,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [8,32,64,0x80]
def n31_QM : List Nat := [1,2,4,16]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 0 0 15 4 4 16 0x1111 0xffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d3_0 : List (List Nat) := [[w113,w132,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3_0 : LevelN true n31_T 3 n31_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n31_cfg (LevelN_nil true n31_T 2) rfl rfl (by decide +kernel)
def n31_d3 : List (List Nat) := n31_d3_0
theorem n31_l3 : LevelN true n31_T 3 n31_d3 := n31_l3_0
def n31_x3 := toC16 n31_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len3 : 1 = n31_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 4 :=
  lowSearch n31_B n31_l3 (by decide +kernel)

def n33_T : Nat := 0xe8a8e8a8e8a8e8a8
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n33_B n31_B n31_L (by decide +kernel)
def n33_Z : List SliceD := [(0xff00,4,[0,1,2],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n33_s0
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[3,5,7,11,13,14,15],[0,1,2,4,6,8,9,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [8,32,0x80,0x800,0x2000,0x4000,0x8000]
def n33_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x1000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d4_0 : List (List Nat) := [[w113,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4_0 : LevelN true n33_T 4 n33_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n33_cfg (LevelN_nil true n33_T 3) rfl rfl (by decide +kernel)
def n33_d4 : List (List Nat) := n33_d4_0
theorem n33_l4 : LevelN true n33_T 4 n33_d4 := n33_l4_0
def n33_x4 := toC16 n33_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len4 : 1 = n33_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 5 :=
  lowSearch n33_B n33_l4 (by decide +kernel)

def n37_T : Nat := 0xeee2eee2eee2eee2
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n37_B n27_B n27_L (by decide +kernel)
def n37_Z : List SliceD := [(0xf0f,3,[3,0,1],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n37_s0
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [2,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n37_QM : List Nat := [1,4,8,16,0x100,0x1000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d3_0 : List (List Nat) := [[w113,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3_0 : LevelN true n37_T 3 n37_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n37_cfg (LevelN_nil true n37_T 2) rfl rfl (by decide +kernel)
def n37_d3 : List (List Nat) := n37_d3_0
theorem n37_l3 : LevelN true n37_T 3 n37_d3 := n37_l3_0
def n37_x3 := toC16 n37_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len3 : 1 = n37_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 4 :=
  lowSearch n37_B n37_l3 (by decide +kernel)

def n43_T : Nat := 0xeee8eee8eee8eee8
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n43_B n31_B n31_L (by decide +kernel)
def n43_Z : List SliceD := [(0xf0f,4,[0,1,3],false)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n43_s0
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[],[3,5,6,7,9,10,11,13,14,15],[0,1,2,4,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [8,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n43_QM : List Nat := [1,2,4,16,0x100,0x1000]
def n43_C16 := toC16 n43_t.cuts
def n43_K16 := toC16 (n43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n43_PM n43_QM n43_C16 n43_K16 := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_d4_0 : List (List Nat) := [[w113,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4_0 : LevelN true n43_T 4 n43_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n43_cfg (LevelN_nil true n43_T 3) rfl rfl (by decide +kernel)
def n43_d4 : List (List Nat) := n43_d4_0
theorem n43_l4 : LevelN true n43_T 4 n43_d4 := n43_l4_0
def n43_x4 := toC16 n43_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len4 : 1 = n43_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 5 :=
  lowSearch n43_B n43_l4 (by decide +kernel)

def n44_T : Nat := 0xeee8eee0eee8eee0
def n44_R : List Nat := [0,1,2,3,4]
def n44_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0xf0f0f0f,5,[3,0,1,4],false) :=
  mkSlice (w := 0) n44_B n33_B n33_L (by decide +kernel)
def n44_Z : List SliceD := [(0xf0f0f0f,5,[3,0,1,4],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n44_s0
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,3)]),(0,[(2,1,3)]),(0,[(0,2,3)]),(0,[(2,2,3)]),(0,[(1,0,3)]),(0,[(3,0,3)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[5,6,7,9,10,11,13,14,15,19,21,22,23,25,26,27,29,30,31],[0,1,2,3,4,8,12,16,17,18,20,24,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n44_QM : List Nat := [1,2,4,8,16,0x100,0x1000,0x10000,0x20000,0x40000,0x100000,0x1000000,0x10000000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 7 7 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d5_0 : List (List Nat) := [[w113,w132,w171,w205,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_0 : LevelN true n44_T 5 n44_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x6a000008d1]) n44_cfg (LevelN_nil true n44_T 4) rfl rfl (by decide +kernel)
def n44_d5 : List (List Nat) := n44_d5_0
theorem n44_l5 : LevelN true n44_T 5 n44_d5 := n44_l5_0
def n44_x5 := toC16 n44_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len5 : 1 = n44_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 6 :=
  lowSearch n44_B n44_l5 (by decide +kernel)

def n52_T : Nat := 0x2ef02ef02ef02ef0
def n52_R : List Nat := [0,1,2,3]
def n52_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n52_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s1 : SliceProp true n52_R n52_T (0xaaaa,4,[2,3,1],false) :=
  mkSlice (w := 1) n52_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s2 : SliceProp true n52_R n52_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n52_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s3 : SliceProp true n52_R n52_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n52_B n6_B n6_L (by decide +kernel)
def n52_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,3,1],false),(0x3333,3,[0,2,3],false),(0xff00,3,[0,1,2],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n52_s0
  · exact n52_s1
  · exact n52_s2
  · exact n52_s3
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(0,[(1,0,1)]),(1,[(2,0,2)]),(0,[(3,0,2),(1,1,3)]),(1,[(2,1,2),(2,0,3)]),(1,[(2,1,2)]),(0,[(3,0,2)])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[[]],[4,5,6,7,9,10,11,13],[0,1,2,3,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [16,32,64,0x80,0x200,0x400,0x800,0x2000]
def n52_QM : List Nat := [1,2,4,8,0x100,0x1000,0x4000,0x8000]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d3_0 : List (List Nat) := [[w113,w132,w182,w205],[w113,w123,w132,w205],[w70,w113,w182,w205],[w70,w113,w123,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l3_0 : LevelN true n52_T 3 n52_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xfbe]) n52_cfg (LevelN_nil true n52_T 2) rfl rfl (by decide +kernel)
def n52_d3 : List (List Nat) := n52_d3_0
theorem n52_l3 : LevelN true n52_T 3 n52_d3 := n52_l3_0
def n52_x3 := toC16 n52_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len3 : 4 = n52_d3.length := by decide +kernel
def n52_d4_0 : List (List Nat) := [[w113,w132,w171,w203,w205],[w65,w113,w132,w171,w205],[w113,w127,w171,w205],[w70,w113,w132,w171,w205],[w70,w113,w171,w205],[w113,w132,w154,w171,w205],[w41,w113,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l4_0 : LevelN true n52_T 4 n52_d4_0 :=
  levelStep_fast (nl := 4) (nx := n52_x3) (hintWords 16 16 [0x9098ba2310110054,0x1100dc8]) n52_cfg n52_l3 n52_len3 rfl (by decide +kernel)
def n52_d4 : List (List Nat) := n52_d4_0
theorem n52_l4 : LevelN true n52_T 4 n52_d4 := n52_l4_0
def n52_x4 := toC16 n52_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len4 : 7 = n52_d4.length := by decide +kernel
def n52_d5_0 : List (List Nat) := [[w113,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l5_0 : LevelN true n52_T 5 n52_d5_0 :=
  levelStep_fast (nl := 7) (nx := n52_x4) (hintWords 32 12 [0x188421080310840,0x5805814010821,0x2010bdcd]) n52_cfg n52_l4 n52_len4 rfl (by decide +kernel)
def n52_d5 : List (List Nat) := n52_d5_0
theorem n52_l5 : LevelN true n52_T 5 n52_d5 := n52_l5_0
def n52_x5 := toC16 n52_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len5 : 1 = n52_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 6 :=
  lowSearch n52_B n52_l5 (by decide +kernel)

def n55_T : Nat := 0xefeff000efeff00
def n55_R : List Nat := [0,1,2,3,4]
def n55_E : List (Nat × Nat × Nat) := [(0,16,17),(1,16,18),(2,16,20),(3,0,8),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s0 : SliceProp true n55_R n55_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n55_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s1 : SliceProp true n55_R n55_T (0x22222222,4,[3,4,2],false) :=
  mkSlice (w := 1) n55_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s2 : SliceProp true n55_R n55_T (0x44444444,4,[3,4,2],false) :=
  mkSlice (w := 2) n55_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s3 : SliceProp true n55_R n55_T (0xf0f0f0f,4,[3,4,0,1],false) :=
  mkSlice (w := 0) n55_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s4 : SliceProp true n55_R n55_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n55_B n13_B n13_L (by decide +kernel)
def n55_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0x22222222,4,[3,4,2],false),(0x44444444,4,[3,4,2],false),(0xf0f0f0f,4,[3,4,0,1],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n55_Z_ok : ∀ s ∈ n55_Z, SliceProp true n55_R n55_T s := by
  simp only [n55_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n55_s0
  · exact n55_s1
  · exact n55_s2
  · exact n55_s3
  · exact n55_s4
def n55_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(4,[]),(0,[]),(2,[]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(3,2,3)])]
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[],[],[8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,25,26,27],[0,1,2,3,4,5,6,7,16,24,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t :=
  mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000]
def n55_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x10000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n55_C16 := toC16 n55_t.cuts
def n55_K16 := toC16 (n55_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 11 11 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n55_PM n55_QM n55_C16 n55_K16 := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_d6_0 : List (List Nat) := [[w113,w132,w171,w205,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l6_0 : LevelN true n55_T 6 n55_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x140001000030000,0x100401002240000,0x2716151402200000,0xa229881]) n55_cfg (LevelN_nil true n55_T 5) rfl rfl (by decide +kernel)
def n55_d6 : List (List Nat) := n55_d6_0
theorem n55_l6 : LevelN true n55_T 6 n55_d6 := n55_l6_0
def n55_x6 := toC16 n55_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len6 : 1 = n55_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_L : LowN true n55_R n55_T 7 :=
  lowSearch n55_B n55_l6 (by decide +kernel)

def n60_T : Nat := 0x7e7e7e7e7e7e7e7e
def n60_R : List Nat := [0,1,2]
def n60_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_B : baseOK n60_T n60_R n60_E = true := by decide +kernel
def n60_Z : List SliceD := []
theorem n60_Z_ok : ∀ s ∈ n60_Z, SliceProp true n60_R n60_T s := by simp [n60_Z]
def n60_C : List (Nat × List (Nat × Nat × Nat)) := []
def n60_t : Tabs := (n60_C.map (mkCut true n60_Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_tp : TabsP true n60_R n60_T n60_t :=
  mkTabsP (cutsGood n60_Z_ok (by decide +kernel)) (by decide +kernel)
def n60_PM : List Nat := [2,4,8,16,32,64]
def n60_QM : List Nat := [1,0x80]
def n60_C16 := toC16 n60_t.cuts
def n60_K16 := toC16 (n60_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_cfg : DagCfg true n60_R n60_T n60_E n60_t 0 0 3 6 2 4 0x555 0xfff n60_PM n60_QM n60_C16 n60_K16 := mkDagCfg n60_B n60_tp (by decide +kernel)
def n60_d2_0 : List (List Nat) := [[w91,w153,w171],[w113,w132,w180],[w94,w132,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l2_0 : LevelN true n60_T 2 n60_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n60_cfg (LevelN_nil true n60_T 1) rfl rfl (by decide +kernel)
def n60_d2 : List (List Nat) := n60_d2_0
theorem n60_l2 : LevelN true n60_T 2 n60_d2 := n60_l2_0
def n60_x2 := toC16 n60_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len2 : 3 = n60_d2.length := by decide +kernel
def n60_d3_0 : List (List Nat) := [[w91,w113,w132,w171],[w113,w132,w153,w171],[w28,w113,w132,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l3_0 : LevelN true n60_T 3 n60_d3_0 :=
  levelStep_fast (nl := 3) (nx := n60_x2) (hintWords 16 16 [0xb400]) n60_cfg n60_l2 n60_len2 rfl (by decide +kernel)
def n60_d3 : List (List Nat) := n60_d3_0
theorem n60_l3 : LevelN true n60_T 3 n60_d3 := n60_l3_0
def n60_x3 := toC16 n60_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len3 : 3 = n60_d3.length := by decide +kernel
def n60_d4_0 : List (List Nat) := [[w113,w132,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l4_0 : LevelN true n60_T 4 n60_d4_0 :=
  levelStep_fast (nl := 3) (nx := n60_x3) (hintWords 32 12 [0x8a1497088359420]) n60_cfg n60_l3 n60_len3 rfl (by decide +kernel)
def n60_d4 : List (List Nat) := n60_d4_0
theorem n60_l4 : LevelN true n60_T 4 n60_d4 := n60_l4_0
def n60_x4 := toC16 n60_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len4 : 1 = n60_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_L : LowN true n60_R n60_T 5 :=
  lowSearch n60_B n60_l4 (by decide +kernel)

def n61_T : Nat := 0x2ef82ef82ef82ef8
def n61_R : List Nat := [0,1,2,3]
def n61_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_B : baseOK n61_T n61_R n61_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s0 : SliceProp true n61_R n61_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n61_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s1 : SliceProp true n61_R n61_T (0xaaaa,5,[1,2,3],false) :=
  mkSlice (w := 1) n61_B n60_B n60_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s2 : SliceProp true n61_R n61_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n61_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s3 : SliceProp true n61_R n61_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n61_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s4 : SliceProp true n61_R n61_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n61_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s5 : SliceProp true n61_R n61_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n61_B n6_B n6_L (by decide +kernel)
def n61_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,5,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff00,3,[0,1,2],false)]
theorem n61_Z_ok : ∀ s ∈ n61_Z, SliceProp true n61_R n61_T s := by
  simp only [n61_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n61_s0
  · exact n61_s1
  · exact n61_s2
  · exact n61_s3
  · exact n61_s4
  · exact n61_s5
def n61_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(4,[]),(1,[]),(5,[]),(1,[(2,0,1)]),(1,[(0,0,2)]),(0,[]),(1,[(2,0,2)]),(1,[(1,1,2)]),(1,[(3,1,2)]),(3,[(1,0,1)]),(1,[(1,0,1)]),(3,[(1,0,2)]),(1,[(1,0,2)]),(1,[(3,0,2)]),(1,[(3,0,1)]),(0,[(1,0,1)]),(0,[(1,0,1),(0,2,3)]),(1,[(2,0,1),(2,2,3)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2),(1,1,3)]),(1,[(3,0,2),(1,1,3)]),(0,[(3,0,2)]),(1,[(3,1,2),(2,0,3)]),(1,[(0,0,1)]),(1,[(2,1,2)]),(3,[(2,0,1),(1,2,3)]),(1,[(0,1,2)]),(3,[(2,0,1)]),(3,[(2,0,2)]),(3,[(2,0,2),(1,1,3)]),(1,[(2,0,1),(1,2,3)]),(1,[(3,0,1),(1,2,3)]),(1,[(3,0,1),(2,2,3)]),(1,[(0,0,2),(1,0,2)]),(1,[(2,0,2),(1,1,3)]),(1,[(3,0,2),(2,1,3)]),(1,[(0,1,2),(1,1,2)]),(1,[(2,1,2),(1,0,3)]),(1,[(2,1,2),(2,0,3)]),(1,[(3,1,2),(1,0,3)])]
def n61_t : Tabs := (n61_C.map (mkCut true n61_Z),[],[[]],[3,4,5,6,7,9,10,11,13],[0,1,2,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_tp : TabsP true n61_R n61_T n61_t :=
  mkTabsP (cutsGood n61_Z_ok (by decide +kernel)) (by decide +kernel)
def n61_PM : List Nat := [8,16,32,64,0x80,0x200,0x400,0x800,0x2000]
def n61_QM : List Nat := [1,2,4,0x100,0x1000,0x4000,0x8000]
def n61_C16 := toC16 n61_t.cuts
def n61_K16 := toC16 (n61_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_cfg : DagCfg true n61_R n61_T n61_E n61_t 43 43 127 9 7 128 0x102040810204081 0x7fffffffffffffff n61_PM n61_QM n61_C16 n61_K16 := mkDagCfg n61_B n61_tp (by decide +kernel)
def n61_d3_0 : List (List Nat) := [[w113,w132,w181,w222],[w21,w35,w89,w113],[w91,w113,w181,w222],[w35,w93,w113,w205],[w35,w113,w142,w222],[w56,w113,w181,w222],[w113,w132,w182,w206],[w113,w132,w182,w184],[w80,w113,w123,w205],[w68,w151,w171,w205],[w38,w113,w132,w205],[w38,w113,w132,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l3_0 : LevelN true n61_T 3 n61_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [28]) n61_cfg (LevelN_nil true n61_T 2) rfl rfl (by decide +kernel)
def n61_d3_1 : List (List Nat) := [[w38,w113,w132,w222],[w35,w60,w205,w222],[w21,w35,w60,w205],[w35,w73,w113,w205],[w35,w113,w133,w205],[w35,w57,w205,w222],[w72,w151,w171,w205],[w127,w150,w171,w205],[w60,w72,w171,w205],[w109,w127,w154,w171],[w58,w72,w171,w205],[w54,w72,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l3_1 : LevelN true n61_T 3 n61_d3_1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n61_cfg (LevelN_nil true n61_T 2) rfl rfl (by decide +kernel)
def n61_d3_2 : List (List Nat) := [[w107,w132,w182,w205],[w113,w129,w182,w205],[w113,w121,w182,w205],[w113,w132,w182,w188],[w103,w132,w182,w205],[w113,w124,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l3_2 : LevelN true n61_T 3 n61_d3_2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n61_cfg (LevelN_nil true n61_T 2) rfl rfl (by decide +kernel)
def n61_d3 : List (List Nat) := (n61_d3_0 ++ (n61_d3_1 ++ n61_d3_2))
theorem n61_l3 : LevelN true n61_T 3 n61_d3 := (LevelN_append n61_l3_0 (LevelN_append n61_l3_1 n61_l3_2))
def n61_x3 := toC16 n61_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len3 : 30 = n61_d3.length := by decide +kernel
def n61_d4_0 : List (List Nat) := [[w113,w132,w171,w181,w205],[w35,w113,w132,w205,w222],[w113,w132,w171,w201,w205],[w113,w132,w171,w177,w205],[w113,w127,w171,w192,w205],[w70,w113,w171,w192,w205],[w113,w132,w154,w192,w205],[w41,w113,w132,w192,w205],[w113,w132,w171,w190,w205],[w25,w113,w132,w171,w205],[w113,w127,w171,w211],[w113,w132,w154,w171,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l4_0 : LevelN true n61_T 4 n61_d4_0 :=
  levelStep_fast (nl := 30) (nx := n61_x3) (hintWords 64 10 [0x410000006bac1,4]) n61_cfg n61_l3 n61_len3 rfl (by decide +kernel)
def n61_d4_1 : List (List Nat) := [[w43,w113,w132,w171,w205],[w113,w132,w171,w189,w205],[w89,w113,w171,w203,w205],[w35,w89,w113,w171,w205],[w89,w113,w132,w154,w171],[w21,w89,w113,w132,w171],[w91,w113,w171,w198,w205],[w91,w113,w171,w181,w205],[w35,w91,w113,w205,w222],[w21,w35,w91,w113,w205],[w91,w113,w171,w201,w205],[w91,w113,w171,w182,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l4_1 : LevelN true n61_T 4 n61_d4_1 :=
  levelStep_fast (nl := 30) (nx := n61_x3) (hintWords 64 10 [0xd2b001c0b02000,0xecb81b6d053]) n61_cfg n61_l3 n61_len3 rfl (by decide +kernel)
def n61_d4_2 : List (List Nat) := [[w91,w113,w182,w205],[w113,w132,w171,w191,w205],[w90,w113,w132,w171,w205],[w93,w113,w132,w171,w205],[w95,w113,w132,w171,w205],[w113,w127,w171,w180,w205],[w113,w132,w180,w205,w222],[w21,w113,w132,w180,w205],[w113,w132,w171,w178,w205],[w40,w113,w132,w171,w205],[w41,w113,w132,w171,w208],[w42,w113,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l4_2 : LevelN true n61_T 4 n61_d4_2 :=
  levelStep_fast (nl := 30) (nx := n61_x3) (hintWords 64 10 [0x2e1045d65d6041,0x1047044]) n61_cfg n61_l3 n61_len3 rfl (by decide +kernel)
def n61_d4_3 : List (List Nat) := [[w35,w113,w142,w171,w205],[w113,w132,w171,w204,w205],[w113,w132,w142,w171,w222],[w41,w113,w132,w142,w171],[w35,w63,w113,w171,w205],[w34,w56,w113,w171,w205],[w56,w113,w171,w181,w205],[w35,w56,w113,w205,w222],[w21,w35,w56,w113,w205],[w113,w127,w149,w171,w205],[w56,w113,w171,w201,w205],[w113,w132,w171,w179,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l4_3 : LevelN true n61_T 4 n61_d4_3 :=
  levelStep_fast (nl := 30) (nx := n61_x3) (hintWords 64 10 [0x4c36400400afbc0,0x356f070c01]) n61_cfg n61_l3 n61_len3 rfl (by decide +kernel)
def n61_d4_4 : List (List Nat) := [[w37,w56,w113,w171,w205],[w113,w132,w143,w171,w205],[w56,w113,w131,w171,w205],[w61,w113,w132,w171,w205],[w56,w113,w129,w171,w205],[w64,w113,w132,w171,w205],[w113,w117,w132,w171,w205],[w70,w81,w113,w171,w205],[w113,w127,w132,w171,w212],[w87,w113,w127,w132,w171],[w20,w87,w113,w132,w171],[w113,w132,w147,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l4_4 : LevelN true n61_T 4 n61_d4_4 :=
  levelStep_fast (nl := 30) (nx := n61_x3) (hintWords 8 21 [0x2e89118]) n61_cfg n61_l3 n61_len3 rfl (by decide +kernel)
def n61_d4_5 : List (List Nat) := [[w88,w113,w132,w171,w205],[w100,w113,w132,w171,w205],[w113,w118,w132,w171,w205],[w97,w113,w132,w182,w205],[w74,w113,w132,w171,w205],[w113,w125,w171,w203,w205],[w113,w125,w171,w205,w215],[w70,w113,w132,w171,w206],[w113,w128,w171,w205],[w41,w113,w132,w171,w206],[w113,w132,w171,w184,w215],[w70,w113,w132,w171,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l4_5 : LevelN true n61_T 4 n61_d4_5 :=
  levelStep_fast (nl := 30) (nx := n61_x3) (hintWords 64 10 [0x7317181c2080044,0x321c0004100000]) n61_cfg n61_l3 n61_len3 rfl (by decide +kernel)
def n61_d4_6 : List (List Nat) := [[w113,w132,w171,w184,w222],[w41,w113,w132,w171,w184],[w113,w132,w135,w171,w205],[w113,w132,w171,w185,w205],[w33,w113,w132,w171,w205],[w75,w113,w132,w171,w205],[w28,w113,w132,w182,w205],[w113,w132,w171,w183,w205],[w65,w80,w113,w171,w205],[w70,w80,w113,w171,w205],[w113,w120,w132,w193,w205],[w35,w113,w132,w193,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l4_6 : LevelN true n61_T 4 n61_d4_6 :=
  levelStep_fast (nl := 30) (nx := n61_x3) (hintWords 64 10 [0xc41084084000540,0x11f34407b2]) n61_cfg n61_l3 n61_len3 rfl (by decide +kernel)
def n61_d4_7 : List (List Nat) := [[w113,w132,w154,w193,w205],[w41,w113,w132,w193,w205],[w113,w132,w145,w171,w205],[w85,w113,w132,w171,w205],[w105,w113,w132,w171,w198],[w22,w105,w113,w132,w171],[w113,w115,w132,w171,w205],[w113,w119,w132,w171,w205],[w105,w113,w132,w182,w205],[w105,w113,w123,w132,w205],[w105,w113,w134,w171,w205],[w105,w113,w129,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l4_7 : LevelN true n61_T 4 n61_d4_7 :=
  levelStep_fast (nl := 30) (nx := n61_x3) (hintWords 64 10 [0x56014112042000,51]) n61_cfg n61_l3 n61_len3 rfl (by decide +kernel)
def n61_d4_8 : List (List Nat) := [[w21,w41,w105,w113,w132],[w113,w132,w171,w202,w205],[w113,w130,w171,w203,w205],[w113,w132,w176,w203,w205],[w65,w113,w132,w176,w205],[w113,w122,w132,w171,w205],[w113,w132,w171,w199,w205],[w18,w113,w132,w171,w198],[w36,w113,w132,w171,w205],[w66,w113,w132,w171,w205],[w18,w113,w132,w182,w205],[w18,w113,w123,w132,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l4_8 : LevelN true n61_T 4 n61_d4_8 :=
  levelStep_fast (nl := 30) (nx := n61_x3) (hintWords 64 10 [0x7df00081f]) n61_cfg n61_l3 n61_len3 rfl (by decide +kernel)
def n61_d4_9 : List (List Nat) := [[w76,w113,w132,w205,w222],[w78,w113,w132,w205,w222],[w127,w151,w171,w203,w205],[w60,w127,w171,w203,w205],[w60,w171,w203,w205],[w68,w113,w127,w171,w205],[w113,w131,w171,w203,w205],[w113,w132,w171,w198,w222],[w113,w121,w171,w203,w205],[w41,w113,w132,w171,w198],[w22,w41,w113,w132,w171],[w34,w113,w132,w205,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l4_9 : LevelN true n61_T 4 n61_d4_9 :=
  levelStep_fast (nl := 30) (nx := n61_x3) (hintWords 64 10 [0x51d000114747c2,0x1ac0]) n61_cfg n61_l3 n61_len3 rfl (by decide +kernel)
def n61_d4_10 : List (List Nat) := [[w21,w34,w113,w132,w205],[w35,w106,w132,w171,w205],[w35,w113,w132,w207,w222],[w113,w127,w171,w207],[w41,w113,w132,w171,w207],[w35,w113,w132,w181,w222],[w113,w132,w181,w182,w205],[w21,w113,w132,w181,w205],[w113,w132,w171,w181,w222],[w113,w132,w181,w205,w222],[w113,w132,w181,w222],[w41,w113,w132,w171,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l4_10 : LevelN true n61_T 4 n61_d4_10 :=
  levelStep_fast (nl := 30) (nx := n61_x3) (hintWords 64 10 [0x6b100104000af5,0x2bdf6c2dd6b]) n61_cfg n61_l3 n61_len3 rfl (by decide +kernel)
def n61_d4_11 : List (List Nat) := [[w35,w60,w171,w205],[w35,w113,w127,w205,w222],[w21,w35,w113,w127,w205],[w35,w77,w113,w171,w205],[w35,w70,w113,w205,w222],[w21,w35,w70,w113,w205],[w113,w132,w182,w205,w222],[w35,w113,w131,w205,w222],[w35,w71,w113,w205,w222],[w35,w39,w113,w132,w205],[w132,w151,w171,w201,w205],[w67,w132,w151,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l4_11 : LevelN true n61_T 4 n61_d4_11 :=
  levelStep_fast (nl := 30) (nx := n61_x3) (hintWords 64 10 [0x94e7beb8e787c0,0x2f2bebb]) n61_cfg n61_l3 n61_len3 rfl (by decide +kernel)
def n61_d4_12 : List (List Nat) := [[w127,w151,w171,w205,w215],[w60,w132,w171,w201,w205],[w60,w67,w132,w171,w205],[w60,w127,w171,w205,w215],[w60,w132,w154,w171,w205],[w60,w132,w171,w205,w222],[w21,w60,w132,w171,w205],[w41,w60,w132,w171,w205],[w113,w127,w171,w177,w205],[w113,w132,w154,w201,w205],[w41,w113,w132,w201,w205],[w109,w127,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l4_12 : LevelN true n61_T 4 n61_d4_12 :=
  levelStep_fast (nl := 30) (nx := n61_x3) (hintWords 128 9 [0x3f2a0001f3e01f3d,0x357200f870ce001f,0x480100a40855f00]) n61_cfg n61_l3 n61_len3 rfl (by decide +kernel)
def n61_d4_13 : List (List Nat) := [[w72,w113,w127,w171,w205],[w72,w113,w171,w205],[w113,w127,w154,w171,w215],[w44,w113,w127,w171,w205],[w73,w113,w132,w171,w205],[w107,w127,w132,w171,w205],[w113,w132,w133,w171,w205],[w109,w132,w154,w171,w205],[w41,w109,w132,w171,w205],[w52,w113,w132,w171,w205],[w113,w132,w158,w171,w205],[w70,w113,w171,w177,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l4_13 : LevelN true n61_T 4 n61_d4_13 :=
  levelStep_fast (nl := 30) (nx := n61_x3) (hintWords 128 9 [0x1000204282fde95,0x4004ec207061cdba]) n61_cfg n61_l3 n61_len3 rfl (by decide +kernel)
def n61_d4_14 : List (List Nat) := [[w113,w132,w154,w182,w205],[w21,w113,w132,w182,w205],[w41,w113,w132,w182,w205],[w101,w113,w132,w182,w205],[w26,w113,w132,w182,w205],[w34,w113,w132,w182,w205],[w37,w70,w113,w171,w205],[w70,w113,w132,w154,w222],[w70,w107,w132,w171,w205],[w70,w113,w129,w171,w205],[w70,w113,w121,w171,w205],[w37,w113,w132,w205,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l4_14 : LevelN true n61_T 4 n61_d4_14 :=
  levelStep_fast (nl := 30) (nx := n61_x3) (hintWords 128 9 [0x4662580458806197,0x44050d5828b1cb9e,0xae282]) n61_cfg n61_l3 n61_len3 rfl (by decide +kernel)
def n61_d4_15 : List (List Nat) := [[w53,w113,w132,w205],[w57,w132,w171,w205,w222],[w113,w121,w132,w205,w222],[w59,w113,w129,w171,w205],[w41,w53,w113,w132,w205],[w21,w113,w121,w132,w205],[w41,w113,w136,w171,w205],[w41,w113,w126,w171,w205],[w41,w103,w132,w171,w205],[w34,w113,w139,w171,w205],[w24,w113,w121,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l4_15 : LevelN true n61_T 4 n61_d4_15 :=
  levelStep_fast (nl := 30) (nx := n61_x3) (hintWords 128 9 [0x116448541d53c]) n61_cfg n61_l3 n61_len3 rfl (by decide +kernel)
def n61_d4 : List (List Nat) := ((((n61_d4_0 ++ n61_d4_1) ++ (n61_d4_2 ++ n61_d4_3)) ++ ((n61_d4_4 ++ n61_d4_5) ++ (n61_d4_6 ++ n61_d4_7))) ++ (((n61_d4_8 ++ n61_d4_9) ++ (n61_d4_10 ++ n61_d4_11)) ++ ((n61_d4_12 ++ n61_d4_13) ++ (n61_d4_14 ++ n61_d4_15))))
theorem n61_l4 : LevelN true n61_T 4 n61_d4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n61_l4_0 n61_l4_1) (LevelN_append n61_l4_2 n61_l4_3)) (LevelN_append (LevelN_append n61_l4_4 n61_l4_5) (LevelN_append n61_l4_6 n61_l4_7))) (LevelN_append (LevelN_append (LevelN_append n61_l4_8 n61_l4_9) (LevelN_append n61_l4_10 n61_l4_11)) (LevelN_append (LevelN_append n61_l4_12 n61_l4_13) (LevelN_append n61_l4_14 n61_l4_15))))
def n61_x4 := toC16 n61_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len4 : 191 = n61_d4.length := by decide +kernel
def n61_d5_0 : List (List Nat) := [[w35,w113,w132,w171,w205],[w113,w127,w132,w171,w205],[w20,w113,w132,w171,w205],[w113,w132,w171,w205,w222],[w41,w113,w132,w171,w205],[w113,w132,w171,w192,w205],[w113,w132,w171,w205,w211],[w89,w113,w132,w171,w205],[w91,w113,w171,w203,w205],[w35,w91,w113,w171,w205],[w91,w113,w127,w171,w205],[w70,w91,w113,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l5_0 : LevelN true n61_T 5 n61_d5_0 :=
  levelStep_fast (nl := 191) (nx := n61_x4) (hintWords 128 9 [0x4000000a00180,0x2000000100ac004,0x6060018004b0080,0x2d00000010000380,0x8000010200100,0x2e0000008000c000,0x908000000800100,0x1001002c040c204,0xa08102020810202,0x408000810028183,0xc162c2020808102,0x30382020808c,0x31000182f0400100,0x41c346b408119b2,0x406102010804204,0x4061000400d4200,0x3708101046c10080,0x108000830804000,0xf1e0000268e0100,0x20205e3b0001d39,0xc220c0b92204802,0x800002f4000,0x3e0004000000c180,0x1474001000000080,0x6000010101f85,0x30001a840001780,0x100020862a00000,0x4384040810604701,0x430c00810000081,0x3cc04]) n61_cfg n61_l4 n61_len4 rfl (by decide +kernel)
def n61_d5_1 : List (List Nat) := [[w91,w113,w132,w154,w171,w205],[w91,w113,w132,w171,w205,w222],[w21,w91,w113,w132,w171,w205],[w41,w91,w113,w132,w171,w205],[w113,w132,w171,w180,w205],[w113,w132,w171,w205,w208],[w113,w132,w142,w171,w205],[w35,w56,w113,w171,w205],[w56,w113,w127,w171,w205],[w56,w113,w132,w154,w171,w205],[w56,w113,w132,w171,w205,w222],[w21,w56,w113,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l5_1 : LevelN true n61_T 5 n61_d5_1 :=
  levelStep_fast (nl := 191) (nx := n61_x4) (hintWords 128 9 [0x176d81310402200,0x7e0c3c50010000,0x21c1800918001,0x10001a470101e04,0x104001050a14132,0x102064010004001,0x80822604092e549,0x40010084080c004,0x405342010804004,0x608000810812704,0x60c18386061c386,0x1033c0810004007,0x53a5440810532802,0x55a804083000c001,0x528167810408000,0x19160080015eb14,0x150c0ca830c0c204,0x1b408081a964a86,0x51080a4db021c182,0x1bb58383b810201,0x4abe043830212f04,0x2b82]) n61_cfg n61_l4 n61_len4 rfl (by decide +kernel)
def n61_d5_2 : List (List Nat) := [[w41,w56,w113,w132,w171,w205],[w81,w113,w132,w171,w205],[w113,w132,w171,w205,w212],[w87,w113,w132,w171,w205],[w97,w113,w127,w132,w171,w205],[w97,w113,w132,w171,w205,w215],[w20,w97,w113,w132,w171,w205],[w70,w97,w113,w132,w171,w205],[w113,w125,w132,w171,w205],[w113,w132,w171,w205,w206],[w113,w132,w171,w184,w205],[w28,w113,w132,w171,w203,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l5_2 : LevelN true n61_T 5 n61_d5_2 :=
  levelStep_fast (nl := 191) (nx := n61_x4) (hintWords 128 9 [0x4d03503830333001,0x200000050004052,0xa030800800100,0x308104841388002,0x208080800800263,0xa06105040808204,0x204082020004080,0x2059720a1408102,0x3c98c001000b300,0x68000c3e70810107,0x6a0407482ca10100,0x200080010188082,0x683803400000,0x6cd6002000400180,0x40e10d873603680,0x4080c2040410104,0x10804004de1006e,0x20810184080b804,0x1000401d3a0c104,0x7e9cc184060b971,0x73c0c08101b008a,3]) n61_cfg n61_l4 n61_len4 rfl (by decide +kernel)
def n61_d5_3 : List (List Nat) := [[w28,w35,w113,w132,w171,w205],[w28,w113,w127,w132,w171,w205],[w28,w113,w132,w171,w205,w215],[w20,w28,w113,w132,w171,w205],[w28,w70,w113,w132,w171,w205],[w28,w113,w132,w171,w205,w222],[w28,w41,w113,w132,w171,w205],[w80,w113,w132,w171,w205],[w113,w132,w171,w193,w205],[w105,w113,w120,w132,w171,w205],[w105,w113,w132,w171,w203,w205],[w35,w105,w113,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l5_3 : LevelN true n61_T 5 n61_d5_3 :=
  levelStep_fast (nl := 191) (nx := n61_x4) (hintWords 256 8 [0x703000100010100,0x301000007750014,0x40771046d011507,0x700770003077604,0x107780100010703,0x2791e1e726e0118,0x70304040a73041e,0x374700304030a03,0x80001000207,0x300040002007a00,0x9097c007b000800,0x1007e7d02040209,0x403807f070a0100,0x1000781000304,0x10701110703027d,0x84830307118201,0x7e01000307070085,0x1402]) n61_cfg n61_l4 n61_len4 rfl (by decide +kernel)
def n61_d5_4 : List (List Nat) := [[w65,w105,w113,w132,w171,w205],[w105,w113,w127,w132,w171,w205],[w105,w113,w132,w171,w205,w215],[w20,w105,w113,w132,w171,w205],[w70,w105,w113,w132,w171,w205],[w105,w113,w132,w154,w171,w205],[w105,w113,w132,w171,w205,w222],[w21,w105,w113,w132,w171,w205],[w41,w105,w113,w132,w171,w205],[w113,w130,w132,w171,w205],[w113,w132,w171,w176,w205],[w18,w113,w120,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l5_4 : LevelN true n61_T 5 n61_d5_4 :=
  levelStep_fast (nl := 191) (nx := n61_x4) (hintWords 256 8 [0x7b01070307028602,0x703000100010100,0x104040e03070815,0x188870703000103,0x27f020a0302187c,0x30904041b1d0703,0x3020a8b048a8907,0x1008b0280070302,0x600000007000600,0x8c000000060700,0x4008d0100040002,0xa020a0a0a070a00,0x1008f8e0a0702,0x404020404040401,0x7030004900002]) n61_cfg n61_l4 n61_len4 rfl (by decide +kernel)
def n61_d5_5 : List (List Nat) := [[w18,w113,w132,w171,w203,w205],[w18,w35,w113,w132,w171,w205],[w18,w65,w113,w132,w171,w205],[w18,w113,w127,w132,w171,w205],[w18,w70,w113,w132,w171,w205],[w18,w113,w132,w154,w171,w205],[w18,w41,w113,w132,w171,w205],[w62,w132,w171,w205],[w113,w132,w171,w205,w213],[w76,w113,w132,w171,w205],[w113,w120,w132,w205,w222],[w113,w127,w171,w203,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l5_5 : LevelN true n61_T 5 n61_d5_5 :=
  levelStep_fast (nl := 191) (nx := n61_x4) (hintWords 256 8 [0x91040104028e8d01,0x10004930004921f,0x204940414070300,0x15070304000f028f,0x1f96951f1f040406,0x2001e1e00041d0a,0x7070707020202,0x1e000202000202,0x40407020202021e,0x201000400000003,0x700000204040204,0x200010400070303,0x20202020497,0x202970200000202,0x980297022c020202,0x9a11991102020101,0x1019c020201159b,0x404000001]) n61_cfg n61_l4 n61_len4 rfl (by decide +kernel)
def n61_d5_6 : List (List Nat) := [[w113,w132,w171,w203,w205,w222],[w41,w113,w132,w171,w203,w205],[w113,w132,w171,w198,w205],[w22,w113,w132,w171,w205],[w35,w102,w113,w132,w171,w205],[w34,w113,w132,w171,w205],[w35,w113,w132,w171,w205,w207],[w113,w132,w171,w205,w207],[w11,w113,w132,w171,w205],[w35,w113,w132,w171,w181,w205],[w113,w132,w171,w181,w205],[w35,w113,w127,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l5_6 : LevelN true n61_T 5 n61_d5_6 :=
  levelStep_fast (nl := 191) (nx := n61_x4) (hintWords 256 8 [0x42d049e022c019d,0x2e0104009f010100,0x3070307013da1a0,0x101020002009283,0x101a09e00042d02,0x202040007040304,0x402002e04000404,0x104040101048404,0x100000003a10404,0x700000303000000,0x2b002d00000007,0x5a42b0000a3a254,0x21040201a5010000,0x304030404070407,0x204000400a60400,0x402a70404010004,0x700030000000104,0x40004002e000000,0x201000100000004,0x1303070307553ea8,0x200000100040013,0xacab01aa0401a901,0x15000000aeaaad,0x400010000000200,0xaf001400000000a6,0xb1b0010002000000]) n61_cfg n61_l4 n61_len4 rfl (by decide +kernel)
def n61_d5_7 : List (List Nat) := [[w35,w70,w113,w171,w205],[w35,w113,w132,w171,w205,w222],[w35,w113,w132,w205,w222],[w21,w35,w113,w132,w205],[w35,w41,w113,w132,w171,w205],[w113,w132,w171,w205,w209],[w113,w132,w138,w171,w205],[w127,w132,w151,w171,w205],[w60,w113,w127,w132,w171,w205],[w60,w127,w132,w171,w205],[w60,w132,w171,w205],[w20,w113,w127,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l5_7 : LevelN true n61_T 5 n61_d5_7 :=
  levelStep_fast (nl := 191) (nx := n61_x4) (hintWords 256 8 [0x4040101181801b2,0x2020101021401,0x400ab04b4b300,0xa202020201000201,0xb50101a2adaca8a5,0x101b6b3b0563f01,0x20202b8020202b7,0x2022c0202020101,0x100b4b15740aaa3,0x42c0001aea70100,0x401020304040722,0x204020100040001,0x703070404020004,0x201000100232303,0x202020400010102,0x706000000020202,0x6000d00ba00b900,0x30000bb000099,0x6150000060001,0xbc000000150003,0xbe00009a1f00bd,0x70707001f1f0000,0x9b1f000707061f07,0xbf1f001f001faf00,0x200001500c2c1c0,0x4000000040000c3]) n61_cfg n61_l4 n61_len4 rfl (by decide +kernel)
def n61_d5_8 : List (List Nat) := [[w113,w127,w132,w171,w201,w205],[w113,w132,w171,w201,w205],[w67,w113,w127,w132,w171,w205],[w113,w127,w171,w205,w215],[w113,w127,w132,w154,w171,w205],[w113,w127,w132,w171,w205,w222],[w21,w113,w127,w132,w171,w205],[w41,w113,w127,w132,w171,w205],[w109,w132,w171,w205],[w113,w132,w154,w171,w205,w215],[w41,w113,w132,w171,w205,w215],[w44,w113,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l5_8 : LevelN true n61_T 5 n61_d5_8 :=
  levelStep_fast (nl := 191) (nx := n61_x4) (hintWords 256 8 [0x100020000bcb9,0x30703075941,0xc5c4000002000200,0xba00012d01040401,0x2404bebb000000bd,0xc704010404c60415,0xca0404c9c804,0x2c402000100bf1d,0xcba202c009c90001,0x1cdcc060004b0,0x20004b1a302c11b,0x2c5c20a00010001,0x707070701010101,0x10101010e040407,0x4ce01010404c601,0xd104d0c91dcecf04,0x100070303070acf,0x200040204040001,0x40401ca0101]) n61_cfg n61_l4 n61_len4 rfl (by decide +kernel)
def n61_d5_9 : List (List Nat) := [[w20,w108,w113,w132,w171,w205],[w20,w113,w132,w171,w177,w205],[w113,w132,w171,w177,w205],[w20,w113,w132,w155,w171,w205],[w20,w70,w113,w171,w205],[w20,w113,w132,w154,w171,w205],[w20,w41,w113,w132,w171,w205],[w113,w132,w171,w182,w205],[w113,w132,w182,w205],[w113,w123,w132,w205],[w70,w113,w132,w154,w171,w205],[w70,w113,w132,w171,w205,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l5_9 : LevelN true n61_T 5 n61_d5_9 :=
  levelStep_fast (nl := 191) (nx := n61_x4) (hintWords 256 8 [0x20000c315000003,0x30703072525,0xd2c302000200,0x2e020404020404,0x4d21804c8010400,0xd0d1000001010404,0x3071779176a0142,0x400010101010307,0xd5d4b5d301010100,0x10143010004042b,0x178717d717d60101,0x101010101011795,0x202d8d4b5a90101,0x101010102020202,0x202020226962688,0x101020202020202,0x2d300012b020101,0x4b3cd02b5dad901,0xda04]) n61_cfg n61_l4 n61_len4 rfl (by decide +kernel)
def n61_d5_10 : List (List Nat) := [[w21,w70,w113,w132,w171,w205],[w41,w70,w113,w132,w171,w205],[w37,w113,w132,w171,w205],[w113,w132,w154,w205,w222],[w110,w113,w132,w171,w205,w222],[w113,w131,w132,w171,w205,w222],[w113,w131,w132,w171,w205],[w71,w113,w132,w171,w205,w222],[w41,w113,w132,w171,w205,w222],[w41,w113,w132,w205,w222],[w107,w132,w171,w205],[w113,w134,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l5_10 : LevelN true n61_T 5 n61_d5_10 :=
  levelStep_fast (nl := 191) (nx := n61_x4) (hintWords 256 8 [0xb402d4dc01db0fcb,0x2d5dd0102000201,0x200000007000300,0x5b002b0004000200,0x270402ded9000200,0x4020402da04de02,0xe0090404030404df,0x3000004b601a202,0x5d00000700070300,0x40002002d000000,0x2b50004009d0100,0x20402020404b700,0x40204020402e1a2,0x202020707070704,0x202021b04040702,0x40402db0404cc02,0x202020101010102,0x202022804048902,0x201040401020102,0x20404]) n61_cfg n61_l4 n61_len4 rfl (by decide +kernel)
def n61_d5_11 : List (List Nat) := [[w113,w129,w132,w171,w205],[w113,w129,w171,w205],[w21,w41,w113,w132,w205],[w27,w41,w113,w132,w171,w205],[w41,w99,w113,w132,w171,w205],[w34,w41,w113,w132,w171,w205],[w41,w113,w132,w139,w171,w205],[w24,w41,w113,w132,w171,w205],[w41,w113,w121,w132,w171,w205],[w113,w121,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l5_11 : LevelN true n61_T 5 n61_d5_11 :=
  levelStep_fast (nl := 191) (nx := n61_x4) (hintWords 256 8 [0x5f290000070300,0x400020002000000,0x400020002000100,0x20200e22900dc00,0x2002904048a0202,0x402dc0004000200,0x40404dfe3040204,0x8b0402e4a3040404,0x70a7480e6e50304,0xaec5e70a010a0703,0xd5000001e8a200e8,0xe1e90001e901a0,0x19000703,0x9f0200040002002e,0xe4e1dd0000]) n61_cfg n61_l4 n61_len4 rfl (by decide +kernel)
def n61_d5 : List (List Nat) := (((n61_d5_0 ++ (n61_d5_1 ++ n61_d5_2)) ++ (n61_d5_3 ++ (n61_d5_4 ++ n61_d5_5))) ++ ((n61_d5_6 ++ (n61_d5_7 ++ n61_d5_8)) ++ (n61_d5_9 ++ (n61_d5_10 ++ n61_d5_11))))
theorem n61_l5 : LevelN true n61_T 5 n61_d5 := (LevelN_append (LevelN_append (LevelN_append n61_l5_0 (LevelN_append n61_l5_1 n61_l5_2)) (LevelN_append n61_l5_3 (LevelN_append n61_l5_4 n61_l5_5))) (LevelN_append (LevelN_append n61_l5_6 (LevelN_append n61_l5_7 n61_l5_8)) (LevelN_append n61_l5_9 (LevelN_append n61_l5_10 n61_l5_11))))
def n61_x5 := toC16 n61_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len5 : 142 = n61_d5.length := by decide +kernel
def n61_d6_0 : List (List Nat) := [[w91,w113,w132,w171,w205],[w56,w113,w132,w171,w205],[w97,w113,w132,w171,w205],[w28,w113,w132,w171,w205],[w105,w113,w132,w171,w205],[w18,w113,w132,w171,w205],[w113,w120,w132,w171,w205],[w113,w132,w171,w203,w205],[w35,w113,w132,w171,w205],[w65,w113,w132,w171,w205],[w113,w127,w132,w171,w205],[w113,w132,w171,w205,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l6_0 : LevelN true n61_T 6 n61_d6_0 :=
  levelStep_fast (nl := 142) (nx := n61_x5) (hintWords 256 8 [0x200030300010101,0x700020707003007,0x301320707003107,0x303030300010101,0x3030303070303,0x135000134003301,0x13a393837360100,0x102010101010301,0x10101020101013b,0x101013d0101013c,0x303030301030101,0x307030303030307,0x3f01013e01010101,0x4342414001010101,0x201020202030202,0x202020202440202,0x303460202024502,0x202020203020303,0x202020303030302,0x202024a49484702,0x107070702020202,0x70303034b070107,0x34d0707074c0707,0x302020307030303,0x303070302030203,0x5150024f4e020303,0x703550254025352,0x701070107070703,0x707075707020756,0x303070303030302,0x307030303030303,0x5803030703030303,0x605f5e5d5c5b5a59,0x704030703636261,0x204640701040107,0x304020707046507,0x303070303030303,0x303040703030303,0x46a696867660303,0x2006d04046c6b04,0x6e02070203020302,0x202000101000200,0x2001a661a580202,0x6f0202000202022b,0x2010270020200,0x201000100020202,0x133010202027102,0x1024e0c02010101,0x5903010101010107,0x1010201020c670c,0x172010202020202,0x7302012b01010101,0x7601010175017402,0x300030507000101,0x101010202000777,0x7d7c7b007a797800,0x502003e01013400,0x2000568055a024f,0x17e000201020101,0x82028180027f0100,0x202020302020283,0x202020201020207,0x185020202840202,0x5b02020202010101,0x202020202106910,0x202010101010201,0x386030607000202,0x3500030089880787,0x6500647003f0101,0x2d8a00066a065c,0x1028d78008c8b02,0x17e007201000101,0x8f01018a008e0101,0x4801010101929190,0x10e04045d0e510e,0x101040104930107,0x101010101030103,0x101010101048e01,0x402019504049401,0x12d049601020401]) n61_cfg n61_l5 n61_len5 rfl (by decide +kernel)
def n61_d6_1 : List (List Nat) := [[w20,w113,w132,w171,w205],[w70,w113,w132,w171,w205],[w113,w132,w154,w171,w205],[w113,w132,w171,w205,w222],[w21,w113,w132,w171,w205],[w41,w113,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l6_1 : LevelN true n61_T 6 n61_d6_1 :=
  levelStep_fast (nl := 142) (nx := n61_x5) (hintWords 256 8 [0x797030003080700,0x999802002c8a00,0x100010104029a7b,0x45e085208490001,0x8a00010001000804,0x4049c9b01010104,0x10101030101019d,0x101020101010107,0xa002010101019f9e,0x1010136012c0101,0x6b0f5f0f530f4a01,0x1017f010101010f,0xa2a19b0101010101,0x2021d401d37a4a3,0x202020207020302,0x2021d6c1d600202,0x2020202a5020102,0x202a19c948f0202,0x2a602022f020202,0x209410938020202,0xa709040461025409,0x203090704030407,0x404900281807371,0xaa7b040104a9a8a2,0xacab0204a6020201,0x204020204ac2fab,0x202020403030202,0xae0102020204ad07,0x202b0af02020204,0x1b421b392e020402,0x1b04046202020202,0x491028202020202,0x20202040202a304,0xb3030a030a07b2b1,0xb701b601b578b407,0x3a0202022eacabb8,0x6302550a020a430a,0x92028374020a6d0a,0x2acab0202a49d95,0xb102]) n61_cfg n61_l5 n61_len5 rfl (by decide +kernel)
def n61_d6 : List (List Nat) := (n61_d6_0 ++ n61_d6_1)
theorem n61_l6 : LevelN true n61_T 6 n61_d6 := (LevelN_append n61_l6_0 n61_l6_1)
def n61_x6 := toC16 n61_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len6 : 18 = n61_d6.length := by decide +kernel
def n61_d7_0 : List (List Nat) := [[w113,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l7_0 : LevelN true n61_T 7 n61_d7_0 :=
  levelStep_fast (nl := 18) (nx := n61_x6) (hintWords 64 10 [0xef0ee0ed0ec0eb,0xe37db5d33cb10f0,0xf3beb9]) n61_cfg n61_l6 n61_len6 rfl (by decide +kernel)
def n61_d7 : List (List Nat) := n61_d7_0
theorem n61_l7 : LevelN true n61_T 7 n61_d7 := n61_l7_0
def n61_x7 := toC16 n61_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len7 : 1 = n61_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_L : LowN true n61_R n61_T 8 :=
  lowSearch n61_B n61_l7 (by decide +kernel)

def n63_T : Nat := 0xefeffe00efeffe0
def n63_R : List Nat := [0,1,2,3,4]
def n63_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_B : baseOK n63_T n63_R n63_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s0 : SliceProp true n63_R n63_T (0x55555555,8,[1,2,3,4],false) :=
  mkSlice (w := 0) n63_B n61_B n61_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s1 : SliceProp true n63_R n63_T (0x22222222,5,[2,3,4],false) :=
  mkSlice (w := 1) n63_B n60_B n60_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s2 : SliceProp true n63_R n63_T (0x44444444,5,[2,3,4],false) :=
  mkSlice (w := 2) n63_B n60_B n60_L (by decide +kernel)
def n63_Z : List SliceD := [(0x55555555,8,[1,2,3,4],false),(0x22222222,5,[2,3,4],false),(0x44444444,5,[2,3,4],false)]
theorem n63_Z_ok : ∀ s ∈ n63_Z, SliceProp true n63_R n63_T s := by
  simp only [n63_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n63_s0
  · exact n63_s1
  · exact n63_s2
def n63_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(2,1,2)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(0,[(1,2,3)]),(0,[(3,2,3)]),(2,[]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(1,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(2,2,3)])]
def n63_t : Tabs := (n63_C.map (mkCut true n63_Z),[],[],[5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,25,26,27],[0,1,2,3,4,16,24,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_tp : TabsP true n63_R n63_T n63_t :=
  mkTabsP (cutsGood n63_Z_ok (by decide +kernel)) (by decide +kernel)
def n63_PM : List Nat := [32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000]
def n63_QM : List Nat := [1,2,4,8,16,0x10000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n63_C16 := toC16 n63_t.cuts
def n63_K16 := toC16 (n63_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_cfg : DagCfg true n63_R n63_T n63_E n63_t 15 15 2047 21 11 2048 0x10020040080100200400801002004008010020040080100200400801 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n63_PM n63_QM n63_C16 n63_K16 := mkDagCfg n63_B n63_tp (by decide +kernel)
def n63_d8_0 : List (List Nat) := [[w113,w132,w171,w205,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l8_0 : LevelN true n63_T 8 n63_d8_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x7070707101011100,0x707070707007070,0x6e5dc4b3a2987]) n63_cfg (LevelN_nil true n63_T 7) rfl rfl (by decide +kernel)
def n63_d8 : List (List Nat) := n63_d8_0
theorem n63_l8 : LevelN true n63_T 8 n63_d8 := n63_l8_0
def n63_x8 := toC16 n63_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len8 : 1 = n63_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_L : LowN true n63_R n63_T 9 :=
  lowSearch n63_B n63_l8 (by decide +kernel)

def n64_T : Nat := 0x1a1a1a1a1a1a1a1a
def n64_R : List Nat := [0,1,2]
def n64_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_B : baseOK n64_T n64_R n64_E = true := by decide +kernel
def n64_Z : List SliceD := []
theorem n64_Z_ok : ∀ s ∈ n64_Z, SliceProp true n64_R n64_T s := by simp [n64_Z]
def n64_C : List (Nat × List (Nat × Nat × Nat)) := []
def n64_t : Tabs := (n64_C.map (mkCut true n64_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_tp : TabsP true n64_R n64_T n64_t :=
  mkTabsP (cutsGood n64_Z_ok (by decide +kernel)) (by decide +kernel)
def n64_PM : List Nat := [2,8,16]
def n64_QM : List Nat := [1,4,32,64,0x80]
def n64_C16 := toC16 n64_t.cuts
def n64_K16 := toC16 (n64_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_cfg : DagCfg true n64_R n64_T n64_E n64_t 0 0 31 3 5 32 0x421 0x7fff n64_PM n64_QM n64_C16 n64_K16 := mkDagCfg n64_B n64_tp (by decide +kernel)
def n64_d1_0 : List (List Nat) := [[w113,w116],[w146,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l1_0 : LevelN true n64_T 1 n64_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n64_cfg (LevelN_nil true n64_T 0) rfl rfl (by decide +kernel)
def n64_d1 : List (List Nat) := n64_d1_0
theorem n64_l1 : LevelN true n64_T 1 n64_d1 := n64_l1_0
def n64_x1 := toC16 n64_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len1 : 2 = n64_d1.length := by decide +kernel
def n64_d2_0 : List (List Nat) := [[w113,w153,w171],[w79,w113,w171],[w113,w120,w171],[w65,w113,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l2_0 : LevelN true n64_T 2 n64_d2_0 :=
  levelStep_fast (nl := 2) (nx := n64_x1) (hintWords 2 64 [2]) n64_cfg n64_l1 n64_len1 rfl (by decide +kernel)
def n64_d2 : List (List Nat) := n64_d2_0
theorem n64_l2 : LevelN true n64_T 2 n64_d2 := n64_l2_0
def n64_x2 := toC16 n64_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len2 : 4 = n64_d2.length := by decide +kernel
def n64_d3_0 : List (List Nat) := [[w113,w132,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l3_0 : LevelN true n64_T 3 n64_d3_0 :=
  levelStep_fast (nl := 4) (nx := n64_x2) (hintWords 4 32 [0xe4]) n64_cfg n64_l2 n64_len2 rfl (by decide +kernel)
def n64_d3 : List (List Nat) := n64_d3_0
theorem n64_l3 : LevelN true n64_T 3 n64_d3 := n64_l3_0
def n64_x3 := toC16 n64_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len3 : 1 = n64_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_L : LowN true n64_R n64_T 4 :=
  lowSearch n64_B n64_l3 (by decide +kernel)

def n70_T : Nat := 0x6a6a6a6a6a6a6a6a
def n70_R : List Nat := [0,1,2]
def n70_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_B : baseOK n70_T n70_R n70_E = true := by decide +kernel
def n70_Z : List SliceD := []
theorem n70_Z_ok : ∀ s ∈ n70_Z, SliceProp true n70_R n70_T s := by simp [n70_Z]
def n70_C : List (Nat × List (Nat × Nat × Nat)) := []
def n70_t : Tabs := (n70_C.map (mkCut true n70_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_tp : TabsP true n70_R n70_T n70_t :=
  mkTabsP (cutsGood n70_Z_ok (by decide +kernel)) (by decide +kernel)
def n70_PM : List Nat := [2,8,32,64]
def n70_QM : List Nat := [1,4,16,0x80]
def n70_C16 := toC16 n70_t.cuts
def n70_K16 := toC16 (n70_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_cfg : DagCfg true n70_R n70_T n70_E n70_t 0 0 15 4 4 16 0x1111 0xffff n70_PM n70_QM n70_C16 n70_K16 := mkDagCfg n70_B n70_tp (by decide +kernel)
def n70_d1_0 : List (List Nat) := [[w113,w120]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_l1_0 : LevelN true n70_T 1 n70_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n70_cfg (LevelN_nil true n70_T 0) rfl rfl (by decide +kernel)
def n70_d1 : List (List Nat) := n70_d1_0
theorem n70_l1 : LevelN true n70_T 1 n70_d1 := n70_l1_0
def n70_x1 := toC16 n70_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_len1 : 1 = n70_d1.length := by decide +kernel
def n70_d2_0 : List (List Nat) := [[w113,w120,w132],[w113,w120],[w35,w113,w132]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_l2_0 : LevelN true n70_T 2 n70_d2_0 :=
  levelStep_fast (nl := 1) (nx := n70_x1) (hintWords 2 64 [0]) n70_cfg n70_l1 n70_len1 rfl (by decide +kernel)
def n70_d2 : List (List Nat) := n70_d2_0
theorem n70_l2 : LevelN true n70_T 2 n70_d2 := n70_l2_0
def n70_x2 := toC16 n70_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_len2 : 3 = n70_d2.length := by decide +kernel
def n70_d3_0 : List (List Nat) := [[w113,w132,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_l3_0 : LevelN true n70_T 3 n70_d3_0 :=
  levelStep_fast (nl := 3) (nx := n70_x2) (hintWords 8 21 [0x5458]) n70_cfg n70_l2 n70_len2 rfl (by decide +kernel)
def n70_d3 : List (List Nat) := n70_d3_0
theorem n70_l3 : LevelN true n70_T 3 n70_d3 := n70_l3_0
def n70_x3 := toC16 n70_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_len3 : 1 = n70_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_L : LowN true n70_R n70_T 4 :=
  lowSearch n70_B n70_l3 (by decide +kernel)

def n75_T : Nat := 0x1ab81ab81ab81ab8
def n75_R : List Nat := [0,1,2,3]
def n75_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_B : baseOK n75_T n75_R n75_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_s0 : SliceProp true n75_R n75_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n75_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_s1 : SliceProp true n75_R n75_T (0x3333,4,[2,0,3],false) :=
  mkSlice (w := 0) n75_B n70_B n70_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_s2 : SliceProp true n75_R n75_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n75_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_s3 : SliceProp true n75_R n75_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n75_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_s4 : SliceProp true n75_R n75_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n75_B n64_B n64_L (by decide +kernel)
def n75_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[2,0,3],false),(0xf0f0,3,[3,1,0],true),(0xff,3,[0,2,1],false),(0xff00,4,[0,1,2],false)]
theorem n75_Z_ok : ∀ s ∈ n75_Z, SliceProp true n75_R n75_T s := by
  simp only [n75_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n75_s0
  · exact n75_s1
  · exact n75_s2
  · exact n75_s3
  · exact n75_s4
def n75_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(2,[]),(1,[]),(4,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(4,[(1,0,1)]),(1,[(0,1,2)]),(4,[(3,0,1)]),(0,[(2,0,2)]),(1,[(2,1,2)]),(4,[(3,1,2)])]
def n75_t : Tabs := (n75_C.map (mkCut true n75_Z),[],[[]],[3,4,5,7,9,11,12],[0,1,2,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_tp : TabsP true n75_R n75_T n75_t :=
  mkTabsP (cutsGood n75_Z_ok (by decide +kernel)) (by decide +kernel)
def n75_PM : List Nat := [8,16,32,0x80,0x200,0x800,0x1000]
def n75_QM : List Nat := [1,2,4,64,0x100,0x400,0x2000,0x4000,0x8000]
def n75_C16 := toC16 n75_t.cuts
def n75_K16 := toC16 (n75_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_cfg : DagCfg true n75_R n75_T n75_E n75_t 14 14 511 7 9 512 0x40201008040201 0x7fffffffffffffff n75_PM n75_QM n75_C16 n75_K16 := mkDagCfg n75_B n75_tp (by decide +kernel)
def n75_d3_0 : List (List Nat) := [[w84,w113,w152,w171],[w105,w109,w152,w171],[w104,w105,w132,w171],[w94,w105,w132,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_l3_0 : LevelN true n75_T 3 n75_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [10]) n75_cfg (LevelN_nil true n75_T 2) rfl rfl (by decide +kernel)
def n75_d3 : List (List Nat) := n75_d3_0
theorem n75_l3 : LevelN true n75_T 3 n75_d3 := n75_l3_0
def n75_x3 := toC16 n75_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_len3 : 4 = n75_d3.length := by decide +kernel
def n75_d4_0 : List (List Nat) := [[w55,w113,w132,w171,w205],[w113,w132,w140,w171,w205],[w56,w65,w113,w171,w205],[w97,w113,w148,w171,w205],[w113,w132,w148,w171,w205],[w113,w148,w171,w205],[w81,w97,w113,w171,w205],[w97,w113,w132,w203,w205],[w65,w97,w113,w132,w205],[w113,w132,w137,w171,w205],[w28,w65,w113,w132,w205],[w113,w132,w152,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_l4_0 : LevelN true n75_T 4 n75_d4_0 :=
  levelStep_fast (nl := 4) (nx := n75_x3) (hintWords 16 16 [0x84713555625]) n75_cfg n75_l3 n75_len3 rfl (by decide +kernel)
def n75_d4_1 : List (List Nat) := [[w113,w152,w171,w205],[w84,w113,w132,w171,w205],[w105,w113,w132,w152,w171],[w105,w113,w152,w171],[w80,w105,w113,w171],[w105,w113,w132,w171,w193],[w84,w105,w113,w132,w171],[w105,w113,w132,w171,w203],[w65,w105,w113,w132,w171],[w18,w113,w132,w171,w203],[w18,w65,w113,w132,w171],[w104,w113,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_l4_1 : LevelN true n75_T 4 n75_d4_1 :=
  levelStep_fast (nl := 4) (nx := n75_x3) (hintWords 32 12 [0x3a52040100380e8,0x24ef7012038024,0x8605701604a56a,0x81531]) n75_cfg n75_l3 n75_len3 rfl (by decide +kernel)
def n75_d4_2 : List (List Nat) := [[w113,w132,w154,w203,w205],[w94,w113,w132,w171,w205],[w65,w113,w132,w154,w205],[w41,w65,w113,w132,w205],[w92,w113,w132,w171,w205],[w113,w123,w132,w171,w205],[w32,w113,w132,w171,w205],[w113,w132,w171,w200,w205],[w99,w113,w132,w171,w205],[w113,w132,w139,w171,w205],[w113,w139,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_l4_2 : LevelN true n75_T 4 n75_d4_2 :=
  levelStep_fast (nl := 4) (nx := n75_x3) (hintWords 32 12 [0x68001004011b491,66]) n75_cfg n75_l3 n75_len3 rfl (by decide +kernel)
def n75_d4 : List (List Nat) := (n75_d4_0 ++ (n75_d4_1 ++ n75_d4_2))
theorem n75_l4 : LevelN true n75_T 4 n75_d4 := (LevelN_append n75_l4_0 (LevelN_append n75_l4_1 n75_l4_2))
def n75_x4 := toC16 n75_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_len4 : 35 = n75_d4.length := by decide +kernel
def n75_d5_0 : List (List Nat) := [[w56,w113,w132,w171,w205],[w97,w113,w132,w171,w205],[w28,w113,w132,w171,w205],[w105,w113,w132,w171,w205],[w105,w113,w132,w171],[w18,w113,w132,w171],[w113,w132,w171,w203,w205],[w65,w113,w132,w171,w205],[w70,w113,w132,w171,w205],[w113,w132,w154,w171,w205],[w41,w113,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_l5_0 : LevelN true n75_T 5 n75_d5_0 :=
  levelStep_fast (nl := 35) (nx := n75_x4) (hintWords 64 10 [0x1003c208e041043,0x403041041043004,0xc350e4d2443082,0x42081004100041,0xc25c2042595041,0x81082002102082,0x699000040602041,0x6c20800c3000,0x100004001001049,0x1101004100004,0x6001f01e24075c,0x241041041041049,0x104104044062261,0x41041041104104,0x9514590c8cc041,0x820838e10420a5,0x840800a6082083,0x1000c30829c104e,0x83922616403004,0xa80040a6834d083,0x100000ac2080100,0x2c040100004000,0x4a26003b40100,0x42080002082100,0xc3082c2f082b82,0x82a42100002082,2]) n75_cfg n75_l4 n75_len4 rfl (by decide +kernel)
def n75_d5 : List (List Nat) := n75_d5_0
theorem n75_l5 : LevelN true n75_T 5 n75_d5 := n75_l5_0
def n75_x5 := toC16 n75_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_len5 : 11 = n75_d5.length := by decide +kernel
def n75_d6_0 : List (List Nat) := [[w113,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_l6_0 : LevelN true n75_T 6 n75_d6_0 :=
  levelStep_fast (nl := 11) (nx := n75_x5) (hintWords 32 12 [0x206510c02f0b823,0x25ec420ea3a0c33,0x304]) n75_cfg n75_l5 n75_len5 rfl (by decide +kernel)
def n75_d6 : List (List Nat) := n75_d6_0
theorem n75_l6 : LevelN true n75_T 6 n75_d6 := n75_l6_0
def n75_x6 := toC16 n75_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_len6 : 1 = n75_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_L : LowN true n75_R n75_T 7 :=
  lowSearch n75_B n75_l6 (by decide +kernel)

def n76_T : Nat := 0x3cec3cec3cec3cec
def n76_R : List Nat := [0,1,2,3]
def n76_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_B : baseOK n76_T n76_R n76_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s0 : SliceProp true n76_R n76_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n76_B n70_B n70_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s1 : SliceProp true n76_R n76_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n76_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_s2 : SliceProp true n76_R n76_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n76_B n25_B n25_L (by decide +kernel)
def n76_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f0,4,[0,1,3],false)]
theorem n76_Z_ok : ∀ s ∈ n76_Z, SliceProp true n76_R n76_T s := by
  simp only [n76_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n76_s0
  · exact n76_s1
  · exact n76_s2
def n76_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(1,[(0,0,2)]),(1,[(2,0,2),(2,1,3)]),(1,[(2,0,2)])]
def n76_t : Tabs := (n76_C.map (mkCut true n76_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_tp : TabsP true n76_R n76_T n76_t :=
  mkTabsP (cutsGood n76_Z_ok (by decide +kernel)) (by decide +kernel)
def n76_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def n76_QM : List Nat := [1,2,16,0x100,0x200,0x4000,0x8000]
def n76_C16 := toC16 n76_t.cuts
def n76_K16 := toC16 (n76_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_cfg : DagCfg true n76_R n76_T n76_E n76_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n76_PM n76_QM n76_C16 n76_K16 := mkDagCfg n76_B n76_tp (by decide +kernel)
def n76_d3_0 : List (List Nat) := [[w113,w132,w155,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l3_0 : LevelN true n76_T 3 n76_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n76_cfg (LevelN_nil true n76_T 2) rfl rfl (by decide +kernel)
def n76_d3 : List (List Nat) := n76_d3_0
theorem n76_l3 : LevelN true n76_T 3 n76_d3 := n76_l3_0
def n76_x3 := toC16 n76_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len3 : 1 = n76_d3.length := by decide +kernel
def n76_d4_0 : List (List Nat) := [[w113,w127,w132,w171,w205],[w113,w132,w171,w205,w215],[w20,w113,w132,w171,w205],[w70,w113,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l4_0 : LevelN true n76_T 4 n76_d4_0 :=
  levelStep_fast (nl := 1) (nx := n76_x3) (hintWords 8 21 [0x22e4410c8]) n76_cfg n76_l3 n76_len3 rfl (by decide +kernel)
def n76_d4 : List (List Nat) := n76_d4_0
theorem n76_l4 : LevelN true n76_T 4 n76_d4 := n76_l4_0
def n76_x4 := toC16 n76_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len4 : 4 = n76_d4.length := by decide +kernel
def n76_d5_0 : List (List Nat) := [[w113,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_0 : LevelN true n76_T 5 n76_d5_0 :=
  levelStep_fast (nl := 4) (nx := n76_x4) (hintWords 16 16 [0x20010000,0x2222229876222201]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5 : List (List Nat) := n76_d5_0
theorem n76_l5 : LevelN true n76_T 5 n76_d5 := n76_l5_0
def n76_x5 := toC16 n76_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_len5 : 1 = n76_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_L : LowN true n76_R n76_T 6 :=
  lowSearch n76_B n76_l5 (by decide +kernel)

def n77_T : Nat := 0xbfa0bfa0bfa0bfa
def n77_R : List Nat := [0,1,2,3]
def n77_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_B : baseOK n77_T n77_R n77_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_s0 : SliceProp true n77_R n77_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n77_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_s1 : SliceProp true n77_R n77_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n77_B n6_B n6_L (by decide +kernel)
def n77_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n77_Z_ok : ∀ s ∈ n77_Z, SliceProp true n77_R n77_T s := by
  simp only [n77_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n77_s0
  · exact n77_s1
def n77_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n77_t : Tabs := (n77_C.map (mkCut true n77_Z),[],[],[1,3,4,5,6,7,8,9,11],[0,2,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_tp : TabsP true n77_R n77_T n77_t :=
  mkTabsP (cutsGood n77_Z_ok (by decide +kernel)) (by decide +kernel)
def n77_PM : List Nat := [2,8,16,32,64,0x80,0x100,0x200,0x800]
def n77_QM : List Nat := [1,4,0x400,0x1000,0x2000,0x4000,0x8000]
def n77_C16 := toC16 n77_t.cuts
def n77_K16 := toC16 (n77_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_cfg : DagCfg true n77_R n77_T n77_E n77_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n77_PM n77_QM n77_C16 n77_K16 := mkDagCfg n77_B n77_tp (by decide +kernel)
def n77_d4_0 : List (List Nat) := [[w113,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_l4_0 : LevelN true n77_T 4 n77_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x14e4]) n77_cfg (LevelN_nil true n77_T 3) rfl rfl (by decide +kernel)
def n77_d4 : List (List Nat) := n77_d4_0
theorem n77_l4 : LevelN true n77_T 4 n77_d4 := n77_l4_0
def n77_x4 := toC16 n77_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_len4 : 1 = n77_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_L : LowN true n77_R n77_T 5 :=
  lowSearch n77_B n77_l4 (by decide +kernel)

def n78_T : Nat := 0xbfafbc80bfafbc8
def n78_R : List Nat := [0,1,2,3,4]
def n78_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_B : baseOK n78_T n78_R n78_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s0 : SliceProp true n78_R n78_T (0x55555555,7,[2,1,3,4],false) :=
  mkSlice (w := 0) n78_B n75_B n75_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s1 : SliceProp true n78_R n78_T (0xaaaaaaaa,5,[1,3,4,2],false) :=
  mkSlice (w := 1) n78_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s2 : SliceProp true n78_R n78_T (0x33333333,6,[0,3,4,2],false) :=
  mkSlice (w := 0) n78_B n76_B n76_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s3 : SliceProp true n78_R n78_T (0x50505050,4,[1,3,4],false) :=
  mkSlice (w := 4) n78_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s4 : SliceProp true n78_R n78_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n78_B n77_B n77_L (by decide +kernel)
def n78_Z : List SliceD := [(0x55555555,7,[2,1,3,4],false),(0xaaaaaaaa,5,[1,3,4,2],false),(0x33333333,6,[0,3,4,2],false),(0x50505050,4,[1,3,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n78_Z_ok : ∀ s ∈ n78_Z, SliceProp true n78_R n78_T s := by
  simp only [n78_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n78_s0
  · exact n78_s1
  · exact n78_s2
  · exact n78_s3
  · exact n78_s4
def n78_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(2,[]),(4,[]),(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,0,3)]),(0,[(0,2,3)]),(0,[(3,2,3)])]
def n78_t : Tabs := (n78_C.map (mkCut true n78_Z),[],[],[3,6,7,8,9,11,12,13,14,15,17,19,20,21,22,23,24,25,27],[0,1,2,4,5,10,16,18,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_tp : TabsP true n78_R n78_T n78_t :=
  mkTabsP (cutsGood n78_Z_ok (by decide +kernel)) (by decide +kernel)
def n78_PM : List Nat := [8,64,0x80,0x100,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x8000000]
def n78_QM : List Nat := [1,2,4,16,32,0x400,0x10000,0x40000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n78_C16 := toC16 n78_t.cuts
def n78_K16 := toC16 (n78_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_cfg : DagCfg true n78_R n78_T n78_E n78_t 10 10 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n78_PM n78_QM n78_C16 n78_K16 := mkDagCfg n78_B n78_tp (by decide +kernel)
def n78_d7_0 : List (List Nat) := [[w113,w132,w171,w205,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l7_0 : LevelN true n78_T 7 n78_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x101010414010101,0x1523322222211203,0x9338133716]) n78_cfg (LevelN_nil true n78_T 6) rfl rfl (by decide +kernel)
def n78_d7 : List (List Nat) := n78_d7_0
theorem n78_l7 : LevelN true n78_T 7 n78_d7 := n78_l7_0
def n78_x7 := toC16 n78_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_len7 : 1 = n78_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_L : LowN true n78_R n78_T 8 :=
  lowSearch n78_B n78_l7 (by decide +kernel)

def n79_T : Nat := 0x8b808b808b808b8
def n79_R : List Nat := [0,1,2,3]
def n79_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_B : baseOK n79_T n79_R n79_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_s0 : SliceProp true n79_R n79_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n79_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_s1 : SliceProp true n79_R n79_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n79_B n27_B n27_L (by decide +kernel)
def n79_Z : List SliceD := [(0xaaaa,3,[1,2,3],false),(0xff,3,[0,2,1],false)]
theorem n79_Z_ok : ∀ s ∈ n79_Z, SliceProp true n79_R n79_T s := by
  simp only [n79_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n79_s0
  · exact n79_s1
def n79_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n79_t : Tabs := (n79_C.map (mkCut true n79_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_tp : TabsP true n79_R n79_T n79_t :=
  mkTabsP (cutsGood n79_Z_ok (by decide +kernel)) (by decide +kernel)
def n79_PM : List Nat := [8,16,32,0x80,0x800]
def n79_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n79_C16 := toC16 n79_t.cuts
def n79_K16 := toC16 (n79_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_cfg : DagCfg true n79_R n79_T n79_E n79_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n79_PM n79_QM n79_C16 n79_K16 := mkDagCfg n79_B n79_tp (by decide +kernel)
def n79_d3_0 : List (List Nat) := [[w91,w132,w171,w205],[w21,w113,w132,w171]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l3_0 : LevelN true n79_T 3 n79_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n79_cfg (LevelN_nil true n79_T 2) rfl rfl (by decide +kernel)
def n79_d3 : List (List Nat) := n79_d3_0
theorem n79_l3 : LevelN true n79_T 3 n79_d3 := n79_l3_0
def n79_x3 := toC16 n79_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_len3 : 2 = n79_d3.length := by decide +kernel
def n79_d4_0 : List (List Nat) := [[w113,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l4_0 : LevelN true n79_T 4 n79_d4_0 :=
  levelStep_fast (nl := 2) (nx := n79_x3) (hintWords 4 32 [0xd2]) n79_cfg n79_l3 n79_len3 rfl (by decide +kernel)
def n79_d4 : List (List Nat) := n79_d4_0
theorem n79_l4 : LevelN true n79_T 4 n79_d4 := n79_l4_0
def n79_x4 := toC16 n79_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_len4 : 1 = n79_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_L : LowN true n79_R n79_T 5 :=
  lowSearch n79_B n79_l4 (by decide +kernel)

def n81_T : Nat := 0xa8fda800a8fda8
def n81_R : List Nat := [0,1,2,3,4]
def n81_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_B : baseOK n81_T n81_R n81_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_s0 : SliceProp true n81_R n81_T (0x33333333,5,[2,0,3,4],false) :=
  mkSlice (w := 0) n81_B n79_B n79_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_s1 : SliceProp true n81_R n81_T (0xc0c0c0c,3,[0,3,4],false) :=
  mkSlice (w := 2) n81_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_s2 : SliceProp true n81_R n81_T (0x30303030,3,[0,3,4],false) :=
  mkSlice (w := 4) n81_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_s3 : SliceProp true n81_R n81_T (0xffff,4,[3,0,1,2],false) :=
  mkSlice (w := 0) n81_B n37_B n37_L (by decide +kernel)
def n81_Z : List SliceD := [(0x33333333,5,[2,0,3,4],false),(0xc0c0c0c,3,[0,3,4],false),(0x30303030,3,[0,3,4],false),(0xffff,4,[3,0,1,2],false)]
theorem n81_Z_ok : ∀ s ∈ n81_Z, SliceProp true n81_R n81_T s := by
  simp only [n81_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n81_s0
  · exact n81_s1
  · exact n81_s2
  · exact n81_s3
def n81_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(3,[]),(0,[(2,2,3)])]
def n81_t : Tabs := (n81_C.map (mkCut true n81_Z),[],[],[3,5,7,8,10,11,12,13,14,15,19,21,23],[0,1,2,4,6,9,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_tp : TabsP true n81_R n81_T n81_t :=
  mkTabsP (cutsGood n81_Z_ok (by decide +kernel)) (by decide +kernel)
def n81_PM : List Nat := [8,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x200000,0x800000]
def n81_QM : List Nat := [1,2,4,16,64,0x200,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n81_C16 := toC16 n81_t.cuts
def n81_K16 := toC16 (n81_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_cfg : DagCfg true n81_R n81_T n81_E n81_t 5 5 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n81_PM n81_QM n81_C16 n81_K16 := mkDagCfg n81_B n81_tp (by decide +kernel)
def n81_d5_0 : List (List Nat) := [[w113,w132,w171,w205,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_l5_0 : LevelN true n81_T 5 n81_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x119289048]) n81_cfg (LevelN_nil true n81_T 4) rfl rfl (by decide +kernel)
def n81_d5 : List (List Nat) := n81_d5_0
theorem n81_l5 : LevelN true n81_T 5 n81_d5 := n81_l5_0
def n81_x5 := toC16 n81_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_len5 : 1 = n81_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_L : LowN true n81_R n81_T 6 :=
  lowSearch n81_B n81_l5 (by decide +kernel)

def n82_T : Nat := 0xab80ab80ab80ab8
def n82_R : List Nat := [0,1,2,3]
def n82_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_B : baseOK n82_T n82_R n82_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_s0 : SliceProp true n82_R n82_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n82_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_s1 : SliceProp true n82_R n82_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n82_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_s2 : SliceProp true n82_R n82_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n82_B n27_B n27_L (by decide +kernel)
def n82_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xff,3,[0,2,1],false)]
theorem n82_Z_ok : ∀ s ∈ n82_Z, SliceProp true n82_R n82_T s := by
  simp only [n82_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n82_s0
  · exact n82_s1
  · exact n82_s2
def n82_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(0,[(1,0,2)])]
def n82_t : Tabs := (n82_C.map (mkCut true n82_Z),[],[[]],[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_tp : TabsP true n82_R n82_T n82_t :=
  mkTabsP (cutsGood n82_Z_ok (by decide +kernel)) (by decide +kernel)
def n82_PM : List Nat := [8,16,32,0x80,0x200,0x800]
def n82_QM : List Nat := [1,2,4,64,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n82_C16 := toC16 n82_t.cuts
def n82_K16 := toC16 (n82_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_cfg : DagCfg true n82_R n82_T n82_E n82_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n82_PM n82_QM n82_C16 n82_K16 := mkDagCfg n82_B n82_tp (by decide +kernel)
def n82_d3_0 : List (List Nat) := [[w109,w171,w205,w215],[w21,w113,w171,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_l3_0 : LevelN true n82_T 3 n82_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n82_cfg (LevelN_nil true n82_T 2) rfl rfl (by decide +kernel)
def n82_d3 : List (List Nat) := n82_d3_0
theorem n82_l3 : LevelN true n82_T 3 n82_d3 := n82_l3_0
def n82_x3 := toC16 n82_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_len3 : 2 = n82_d3.length := by decide +kernel
def n82_d4_0 : List (List Nat) := [[w113,w171,w205,w215],[w113,w132,w171,w205,w222],[w21,w113,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_l4_0 : LevelN true n82_T 4 n82_d4_0 :=
  levelStep_fast (nl := 2) (nx := n82_x3) (hintWords 8 21 [0x5428718]) n82_cfg n82_l3 n82_len3 rfl (by decide +kernel)
def n82_d4 : List (List Nat) := n82_d4_0
theorem n82_l4 : LevelN true n82_T 4 n82_d4 := n82_l4_0
def n82_x4 := toC16 n82_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_len4 : 3 = n82_d4.length := by decide +kernel
def n82_d5_0 : List (List Nat) := [[w113,w132,w171,w205]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_l5_0 : LevelN true n82_T 5 n82_d5_0 :=
  levelStep_fast (nl := 3) (nx := n82_x4) (hintWords 8 21 [0x2510492048249249,0xd40]) n82_cfg n82_l4 n82_len4 rfl (by decide +kernel)
def n82_d5 : List (List Nat) := n82_d5_0
theorem n82_l5 : LevelN true n82_T 5 n82_d5 := n82_l5_0
def n82_x5 := toC16 n82_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_len5 : 1 = n82_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_L : LowN true n82_R n82_T 6 :=
  lowSearch n82_B n82_l5 (by decide +kernel)

def n83_T : Nat := 0xeeefe000eeefe0
def n83_R : List Nat := [0,1,2,3,4]
def n83_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_B : baseOK n83_T n83_R n83_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_s0 : SliceProp true n83_R n83_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n83_B n82_B n82_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_s1 : SliceProp true n83_R n83_T (0x22222222,4,[2,3,4],false) :=
  mkSlice (w := 1) n83_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_s2 : SliceProp true n83_R n83_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n83_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_s3 : SliceProp true n83_R n83_T (0xffff,4,[3,2,0,1],false) :=
  mkSlice (w := 0) n83_B n37_B n37_L (by decide +kernel)
def n83_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0x22222222,4,[2,3,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xffff,4,[3,2,0,1],false)]
theorem n83_Z_ok : ∀ s ∈ n83_Z, SliceProp true n83_R n83_T s := by
  simp only [n83_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n83_s0
  · exact n83_s1
  · exact n83_s2
  · exact n83_s3
def n83_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(0,[]),(2,[]),(0,[(1,1,3)]),(0,[(1,2,3)]),(0,[(2,2,3)])]
def n83_t : Tabs := (n83_C.map (mkCut true n83_Z),[],[],[5,6,7,8,9,10,11,13,14,15,17,18,19,21,22,23],[0,1,2,3,4,12,16,20,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_tp : TabsP true n83_R n83_T n83_t :=
  mkTabsP (cutsGood n83_Z_ok (by decide +kernel)) (by decide +kernel)
def n83_PM : List Nat := [32,64,0x80,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000]
def n83_QM : List Nat := [1,2,4,8,16,0x1000,0x10000,0x100000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n83_C16 := toC16 n83_t.cuts
def n83_K16 := toC16 (n83_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_cfg : DagCfg true n83_R n83_T n83_E n83_t 7 7 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n83_PM n83_QM n83_C16 n83_K16 := mkDagCfg n83_B n83_tp (by decide +kernel)
def n83_d6_0 : List (List Nat) := [[w113,w132,w171,w205,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_l6_0 : LevelN true n83_T 6 n83_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1008000000002000,0x37196db201000000,0x1d49]) n83_cfg (LevelN_nil true n83_T 5) rfl rfl (by decide +kernel)
def n83_d6 : List (List Nat) := n83_d6_0
theorem n83_l6 : LevelN true n83_T 6 n83_d6 := n83_l6_0
def n83_x6 := toC16 n83_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_len6 : 1 = n83_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_L : LowN true n83_R n83_T 7 :=
  lowSearch n83_B n83_l6 (by decide +kernel)

def n84_T : Nat := 0xf0dfae8ffddfac8
def n84_R : List Nat := [0,1,2,3,4,5]
def n84_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,0,16),(5,5,37)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_B : baseOK n84_T n84_R n84_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s0 : SliceProp true n84_R n84_T (0x5555555555555555,6,[1,3,4,2,5],false) :=
  mkSlice (w := 0) n84_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s1 : SliceProp true n84_R n84_T (0xaaaaaaaaaaaaaaaa,5,[1,3,2,5,4],false) :=
  mkSlice (w := 1) n84_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s2 : SliceProp true n84_R n84_T (0xcc00cc00cc00cc,5,[0,2,4,5],false) :=
  mkSlice (w := 2) n84_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s3 : SliceProp true n84_R n84_T (0xf0f0f0f,4,[4,0,1,3],false) :=
  mkSlice (w := 0) n84_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s4 : SliceProp true n84_R n84_T (0x3300330033003300,5,[0,2,4,5],false) :=
  mkSlice (w := 8) n84_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s5 : SliceProp true n84_R n84_T (0xffff0000ffff,6,[0,2,1,3,5],false) :=
  mkSlice (w := 0) n84_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s6 : SliceProp true n84_R n84_T (0x1111111111111111,5,[3,4,2,5],false) :=
  mkSlice (w := 0) n84_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s7 : SliceProp true n84_R n84_T (0x2222222222222222,4,[3,2,5,4],false) :=
  mkSlice (w := 1) n84_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s8 : SliceProp true n84_R n84_T (0x44004400440044,4,[2,4,5],false) :=
  mkSlice (w := 2) n84_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s9 : SliceProp true n84_R n84_T (0xa5a5a5a5a5a5a5a5,7,[1,3,5,4,0],false) :=
  mkEqSlice (src := 0) (dst := 2) n84_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s10 : SliceProp true n84_R n84_T (0x5050505050505050,4,[1,3,4,5],false) :=
  mkSlice (w := 4) n84_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s11 : SliceProp true n84_R n84_T (0xa0a0a0a0a0a0a0a0,4,[1,3,5,4],false) :=
  mkSlice (w := 5) n84_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s12 : SliceProp true n84_R n84_T (0x55005500550055,5,[1,4,2,5],false) :=
  mkSlice (w := 0) n84_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s13 : SliceProp true n84_R n84_T (0xaa00aa00aa00aa,4,[1,2,5,4],false) :=
  mkSlice (w := 1) n84_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s14 : SliceProp true n84_R n84_T (0x1100110011001100,4,[2,4,5],false) :=
  mkSlice (w := 8) n84_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s15 : SliceProp true n84_R n84_T (0xaaaaaaaa55555555,9,[1,3,2,4,0],false) :=
  mkEqSlice (src := 0) (dst := 5) n84_B n63_B n63_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s16 : SliceProp true n84_R n84_T (0x5555555500000000,5,[1,3,4,2],false) :=
  mkSlice (w := 32) n84_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s17 : SliceProp true n84_R n84_T (0xaaaaaaaa00000000,4,[1,3,2,4],false) :=
  mkSlice (w := 33) n84_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s18 : SliceProp true n84_R n84_T (0x3030303,3,[3,4,0],false) :=
  mkSlice (w := 0) n84_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s19 : SliceProp true n84_R n84_T (0x3030303030303030,6,[3,0,5,4],false) :=
  mkSlice (w := 4) n84_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s20 : SliceProp true n84_R n84_T (0x33003300330033,6,[2,5,0,4],false) :=
  mkSlice (w := 0) n84_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s21 : SliceProp true n84_R n84_T (0x333300003333,5,[3,0,2,5],false) :=
  mkSlice (w := 0) n84_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s22 : SliceProp true n84_R n84_T (0xcccccccc33333333,8,[3,0,1,4,2],false) :=
  mkEqSlice (src := 1) (dst := 5) n84_B n78_B n78_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s23 : SliceProp true n84_R n84_T (0xcc00cc00000000,4,[0,2,4],false) :=
  mkSlice (w := 34) n84_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s24 : SliceProp true n84_R n84_T (0xf000f,3,[1,4,0],false) :=
  mkSlice (w := 0) n84_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s25 : SliceProp true n84_R n84_T (0xf000f000f000f0,6,[1,0,5,4],false) :=
  mkSlice (w := 4) n84_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s26 : SliceProp true n84_R n84_T (0xf0f00f0ff0f00f0f,6,[0,1,3,2,5],false) :=
  mkEqSlice (src := 2) (dst := 4) n84_B n81_B n81_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s27 : SliceProp true n84_R n84_T (0xf0f0f0f00000000,4,[4,0,1,3],false) :=
  mkSlice (w := 32) n84_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s28 : SliceProp true n84_R n84_T (0xff000000ff,5,[1,0,2,5],false) :=
  mkSlice (w := 0) n84_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s29 : SliceProp true n84_R n84_T (0xff00ff0000ff00ff,8,[1,0,3,4,2],false) :=
  mkEqSlice (src := 3) (dst := 5) n84_B n78_B n78_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s30 : SliceProp true n84_R n84_T (0x3300330000000000,4,[0,2,4],false) :=
  mkSlice (w := 40) n84_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s31 : SliceProp true n84_R n84_T (0xffff00000000ffff,7,[1,3,0,4,2],false) :=
  mkEqSlice (src := 4) (dst := 5) n84_B n83_B n83_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s32 : SliceProp true n84_R n84_T (0xffff00000000,5,[0,2,1,3],false) :=
  mkSlice (w := 32) n84_B n43_B n43_L (by decide +kernel)
def n84_Z : List SliceD := [(0x5555555555555555,6,[1,3,4,2,5],false),(0xaaaaaaaaaaaaaaaa,5,[1,3,2,5,4],false),(0xcc00cc00cc00cc,5,[0,2,4,5],false),(0xf0f0f0f,4,[4,0,1,3],false),(0x3300330033003300,5,[0,2,4,5],false),(0xffff0000ffff,6,[0,2,1,3,5],false),(0x1111111111111111,5,[3,4,2,5],false),(0x2222222222222222,4,[3,2,5,4],false),(0x44004400440044,4,[2,4,5],false),(0xa5a5a5a5a5a5a5a5,7,[1,3,5,4,0],false),(0x5050505050505050,4,[1,3,4,5],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,5,4],false),(0x55005500550055,5,[1,4,2,5],false),(0xaa00aa00aa00aa,4,[1,2,5,4],false),(0x1100110011001100,4,[2,4,5],false),(0xaaaaaaaa55555555,9,[1,3,2,4,0],false),(0x5555555500000000,5,[1,3,4,2],false),(0xaaaaaaaa00000000,4,[1,3,2,4],false),(0x3030303,3,[3,4,0],false),(0x3030303030303030,6,[3,0,5,4],false),(0x33003300330033,6,[2,5,0,4],false),(0x333300003333,5,[3,0,2,5],false),(0xcccccccc33333333,8,[3,0,1,4,2],false),(0xcc00cc00000000,4,[0,2,4],false),(0xf000f,3,[1,4,0],false),(0xf000f000f000f0,6,[1,0,5,4],false),(0xf0f00f0ff0f00f0f,6,[0,1,3,2,5],false),(0xf0f0f0f00000000,4,[4,0,1,3],false),(0xff000000ff,5,[1,0,2,5],false),(0xff00ff0000ff00ff,8,[1,0,3,4,2],false),(0x3300330000000000,4,[0,2,4],false),(0xffff00000000ffff,7,[1,3,0,4,2],false),(0xffff00000000,5,[0,2,1,3],false)]
theorem n84_Z_ok : ∀ s ∈ n84_Z, SliceProp true n84_R n84_T s := by
  simp only [n84_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n84_s0
  · exact n84_s1
  · exact n84_s2
  · exact n84_s3
  · exact n84_s4
  · exact n84_s5
  · exact n84_s6
  · exact n84_s7
  · exact n84_s8
  · exact n84_s9
  · exact n84_s10
  · exact n84_s11
  · exact n84_s12
  · exact n84_s13
  · exact n84_s14
  · exact n84_s15
  · exact n84_s16
  · exact n84_s17
  · exact n84_s18
  · exact n84_s19
  · exact n84_s20
  · exact n84_s21
  · exact n84_s22
  · exact n84_s23
  · exact n84_s24
  · exact n84_s25
  · exact n84_s26
  · exact n84_s27
  · exact n84_s28
  · exact n84_s29
  · exact n84_s30
  · exact n84_s31
  · exact n84_s32
def n84_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[(1,0,1)]),(7,[]),(13,[]),(0,[(1,0,1)]),(3,[]),(1,[]),(10,[]),(2,[]),(19,[]),(5,[]),(17,[]),(32,[]),(0,[]),(4,[]),(15,[(1,3,4)]),(16,[]),(25,[]),(15,[(1,0,1)]),(11,[]),(6,[]),(5,[(1,2,3)]),(11,[(1,0,1)]),(2,[(1,0,2)]),(17,[(1,0,1)]),(21,[]),(23,[]),(10,[(1,0,1)]),(28,[]),(25,[(1,1,3)]),(3,[(1,2,3)]),(30,[]),(29,[(1,0,2),(0,2,3)]),(32,[(1,2,3)]),(15,[(2,1,3),(2,4,5)]),(19,[(3,0,1)]),(4,[(1,0,2)]),(30,[(1,0,2)]),(12,[]),(8,[]),(31,[(1,0,1)]),(15,[(1,2,3),(0,4,5)]),(18,[]),(16,[(1,0,1)]),(27,[(1,2,3)]),(24,[]),(27,[]),(19,[(2,1,3)]),(25,[(2,1,3)]),(9,[(1,0,1),(0,2,4)]),(1,[(0,2,3),(1,0,1)]),(20,[(0,0,1)]),(20,[]),(9,[(0,2,4)]),(1,[(0,2,3)]),(9,[]),(15,[]),(9,[(1,0,1)]),(1,[(1,0,1),(0,2,3)]),(15,[(1,0,1),(0,2,4)]),(9,[(0,2,4),(1,0,1)]),(8,[(0,0,2)]),(20,[(2,0,2),(0,0,1)]),(21,[(2,1,3),(2,2,4)]),(20,[(2,0,2)]),(7,[(0,1,2)]),(13,[(0,1,2)]),(15,[(0,2,4)]),(5,[(2,0,4),(2,1,5)]),(2,[(0,1,3)]),(5,[(0,1,4),(1,2,3)]),(4,[(0,1,3)]),(5,[(0,1,4)]),(6,[(0,2,3)]),(12,[(0,2,3)]),(19,[(1,1,3)]),(23,[(1,0,2)]),(20,[(1,2,3)]),(20,[(0,0,1),(1,2,3)]),(31,[(1,0,1),(1,2,3)]),(0,[(1,0,1),(0,2,4)]),(6,[(2,1,3),(2,2,4)]),(21,[(2,2,3),(2,1,4)]),(5,[(2,1,4),(1,2,3)]),(20,[(2,0,1)]),(2,[(2,1,3)]),(8,[(0,1,2)]),(15,[(1,0,1),(1,3,4)]),(8,[(2,1,2),(2,0,3)]),(5,[(2,0,4),(1,2,3)]),(20,[(1,2,3),(3,1,4)]),(8,[(2,1,2)]),(0,[(2,2,4),(1,0,1)]),(15,[(1,0,1),(2,3,4)]),(15,[(1,3,4),(1,0,1)]),(5,[(2,2,3)]),(0,[(2,0,1)]),(15,[(2,0,1)]),(32,[(2,2,3)]),(31,[(1,2,3)]),(19,[(1,1,3),(3,2,4)]),(25,[(1,1,3),(3,2,4)]),(0,[(0,2,4)]),(0,[(2,2,4),(2,3,5)]),(15,[(3,2,3),(1,4,5)]),(5,[(2,1,4)]),(4,[(2,1,3)]),(14,[]),(5,[(2,0,4)]),(0,[(2,2,4)]),(15,[(2,3,4)]),(2,[(2,0,2)]),(4,[(2,0,2)]),(15,[(3,3,4),(0,2,4)]),(0,[(1,1,2)]),(0,[(1,1,2),(1,0,5)]),(20,[(3,2,3)]),(5,[(1,2,3),(0,1,4)]),(20,[(3,2,3),(0,0,1)]),(21,[(0,2,3)]),(28,[(0,2,3)]),(19,[(3,0,3)]),(22,[(1,0,2)]),(19,[(1,0,1)]),(0,[(1,0,1),(3,2,5)]),(22,[(1,0,2),(0,2,3)]),(20,[(0,0,1),(1,2,4)]),(19,[(2,0,3)]),(20,[(0,0,3)]),(20,[(2,0,3)]),(20,[(2,0,3),(0,0,1)]),(19,[(0,0,3)]),(26,[(1,1,2)]),(2,[(2,2,3),(2,1,4)]),(20,[(0,0,1),(2,0,3)]),(20,[(0,0,1),(0,3,4)]),(15,[(0,2,4),(1,0,1)]),(19,[(1,2,3)]),(20,[(2,0,1),(0,0,1)]),(5,[(1,2,3),(1,4,5)]),(22,[(0,2,4),(1,0,2)]),(19,[(0,2,3)]),(2,[(0,2,3)]),(2,[(2,2,3)]),(19,[(3,2,3)]),(19,[(2,2,3)]),(19,[(1,0,2)]),(19,[(2,0,2)]),(19,[(2,0,3),(1,2,4)]),(20,[(0,0,1),(2,3,4)]),(21,[(1,0,3),(0,2,4)]),(20,[(0,0,1),(1,3,4)]),(5,[(1,2,3),(2,1,4)]),(19,[(1,0,3)]),(20,[(0,1,3)]),(15,[(1,0,1),(0,3,4)]),(22,[(0,2,3),(1,0,2)]),(20,[(1,1,3)]),(20,[(3,1,3),(2,0,4)]),(20,[(3,1,3)]),(20,[(2,1,3)]),(22,[]),(31,[]),(26,[]),(15,[(2,2,3),(0,2,4)]),(25,[(1,2,3)]),(4,[(2,2,3)]),(22,[(0,2,4)]),(29,[(0,2,4)]),(15,[(0,2,4),(2,3,5)]),(29,[]),(15,[(0,3,4)])]
def n84_t : Tabs := (n84_C.map (mkCut true n84_Z),[],[[],[2,1,2]],[3,6,7,9,11,12,13,14,15,16,18,19,20,22,23,24,25,26,27,28,29,30,31,35,37,38,39,41,43,44,45,46,47,48,50,51,56,57,58,59],[0,1,2,4,5,8,10,17,21,32,33,34,36,40,42,49,52,53,54,55,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_tp : TabsP true n84_R n84_T n84_t :=
  mkTabsP (cutsGood n84_Z_ok (by decide +kernel)) (by decide +kernel)
def n84_PM : List Nat := [8,64,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x40000,0x80000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x800000000,0x2000000000,0x4000000000,0x8000000000,0x20000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x4000000000000,0x8000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000]
def n84_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x20000,0x200000,0x100000000,0x200000000,0x400000000,0x1000000000,0x10000000000,0x40000000000,0x2000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n84_C16 := toC16 n84_t.cuts
def n84_K16 := toC16 (n84_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_cfg : DagCfg true n84_R n84_T n84_E n84_t 171 171 16777215 40 24 16777216 0x1000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001000001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n84_PM n84_QM n84_C16 n84_K16 := mkDagCfg n84_B n84_tp (by decide +kernel)
def n84_d3_0 : List (List Nat) := [[w6,w12,w49,w215],[w12,w49,w156,w225],[w31,w166,w215,w237],[w49,w51,w113,w215],[w5,w49,w113,w215],[w7,w49,w113,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l3_0 : LevelN true n84_T 3 n84_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n84_cfg (LevelN_nil true n84_T 2) rfl rfl (by decide +kernel)
def n84_d3 : List (List Nat) := n84_d3_0
theorem n84_l3 : LevelN true n84_T 3 n84_d3 := n84_l3_0
def n84_x3 := toC16 n84_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_len3 : 6 = n84_d3.length := by decide +kernel
def n84_d4_0 : List (List Nat) := [[w171,w215,w217,w225,w235],[w6,w12,w166,w215,w237],[w12,w49,w171,w215,w225],[w6,w49,w113,w215,w225],[w6,w112,w166,w215,w237],[w6,w49,w113,w215,w241],[w6,w29,w166,w215,w237],[w6,w49,w113,w166,w215],[w6,w49,w113,w215],[w49,w113,w171,w215,w224],[w7,w113,w166,w215,w237],[w29,w161,w171,w215,w237]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l4_0 : LevelN true n84_T 4 n84_d4_0 :=
  levelStep_fast (nl := 6) (nx := n84_x3) (hintWords 256 8 [0xab15afaeadabacab,0xb0b0]) n84_cfg n84_l3 n84_len3 rfl (by decide +kernel)
def n84_d4_1 : List (List Nat) := [[w49,w113,w161,w171,w215],[w49,w113,w167,w215,w225],[w49,w113,w171,w215,w231],[w49,w113,w156,w215,w225],[w5,w113,w167,w215,w237],[w113,w167,w214,w215,w225],[w31,w132,w166,w205,w237],[w49,w51,w113,w132,w205],[w5,w49,w113,w132,w205],[w7,w49,w113,w132,w205],[w3,w114,w166,w215,w225],[w6,w113,w166,w187,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l4_1 : LevelN true n84_T 4 n84_d4_1 :=
  levelStep_fast (nl := 6) (nx := n84_x3) (hintWords 256 8 [0x50ac31af50af50b0,0xb0afaead3131af]) n84_cfg n84_l3 n84_len3 rfl (by decide +kernel)
def n84_d4_2 : List (List Nat) := [[w113,w166,w215,w220,w225],[w6,w113,w166,w215,w227],[w48,w113,w171,w215,w225],[w14,w113,w166,w215,w225],[w12,w114,w166,w215,w225],[w6,w13,w113,w166,w225],[w31,w113,w166,w215,w225],[w6,w113,w166,w215,w231],[w6,w29,w47,w113,w215],[w113,w161,w171,w215,w231],[w5,w113,w166,w215,w231],[w9,w47,w113,w171,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l4_2 : LevelN true n84_T 4 n84_d4_2 :=
  levelStep_fast (nl := 6) (nx := n84_x3) (hintWords 256 8 [0x501515ad3215321d,0xaf]) n84_cfg n84_l3 n84_len3 rfl (by decide +kernel)
def n84_d4_3 : List (List Nat) := [[w47,w113,w171,w219,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l4_3 : LevelN true n84_T 4 n84_d4_3 :=
  levelStep_fast (nl := 6) (nx := n84_x3) (hintWords 32 12 [29]) n84_cfg n84_l3 n84_len3 rfl (by decide +kernel)
def n84_d4 : List (List Nat) := ((n84_d4_0 ++ n84_d4_1) ++ (n84_d4_2 ++ n84_d4_3))
theorem n84_l4 : LevelN true n84_T 4 n84_d4 := (LevelN_append (LevelN_append n84_l4_0 n84_l4_1) (LevelN_append n84_l4_2 n84_l4_3))
def n84_x4 := toC16 n84_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_len4 : 37 = n84_d4.length := by decide +kernel
def n84_d5_0 : List (List Nat) := [[w113,w166,w215,w225,w233,w241],[w113,w166,w215,w225,w233],[w29,w82,w166,w215,w225],[w82,w113,w166,w215,w225,w239],[w47,w82,w113,w166,w215,w225],[w83,w113,w166,w215,w225],[w113,w166,w171,w195,w215,w225],[w171,w215,w217,w225,w237,w241],[w12,w162,w171,w215,w237,w241],[w6,w12,w171,w215,w237,w241],[w12,w166,w171,w215,w225,w237],[w12,w171,w215,w225,w235,w237]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l5_0 : LevelN true n84_T 5 n84_d5_0 :=
  levelStep_fast (nl := 37) (nx := n84_x4) (hintWords 256 8 [0x1a313131311a3017,0x391d1a31311a3220,0x1a311a1d1a1a1a39,0x1a1d1d1d31313e31,0x1a001d1a1a1a1d1a,0xab1aac4dadac1aab]) n84_cfg n84_l4 n84_len4 rfl (by decide +kernel)
def n84_d5_1 : List (List Nat) := [[w6,w113,w166,w215,w225,w237],[w6,w112,w171,w215,w237,w241],[w113,w171,w215,w232,w237,w241],[w6,w113,w166,w215,w237,w241],[w6,w113,w166,w215,w237],[w49,w113,w171,w215,w225,w241],[w113,w166,w171,w215,w224,w237],[w10,w113,w166,w171,w215,w237],[w29,w166,w171,w215,w225,w237],[w113,w161,w166,w171,w215,w237],[w4,w113,w166,w171,w215,w237],[w49,w113,w166,w171,w215,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l5_1 : LevelN true n84_T 5 n84_d5_1 :=
  levelStep_fast (nl := 37) (nx := n84_x4) (hintWords 256 8 [0xb0afae1d15313131,0xac15b115081aaf15,0x1db315b215151515,0xb5b44fb4b01d001a,0x1a1db11db6451a20,0x1a1d311a20b7b5b6,0xb2b7]) n84_cfg n84_l4 n84_len4 rfl (by decide +kernel)
def n84_d5_2 : List (List Nat) := [[w49,w113,w171,w215,w225],[w113,w171,w215,w225,w236],[w7,w113,w171,w215,w237,w241],[w113,w167,w215,w225,w237],[w6,w49,w113,w132,w205,w225],[w6,w112,w132,w166,w205,w237],[w6,w49,w113,w132,w205,w241],[w6,w29,w132,w166,w205,w237],[w6,w49,w113,w132,w166,w205],[w6,w49,w113,w132,w205],[w49,w113,w132,w171,w205,w224],[w7,w113,w132,w166,w205,w237]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l5_2 : LevelN true n84_T 5 n84_d5_2 :=
  levelStep_fast (nl := 37) (nx := n84_x4) (hintWords 256 8 [0x31b7b9201db8391d,0x15151515baad1531,0x151515514b15b3ae,0x314b312a39b51d1d,0x1dbb20313131313e,0x50573131bcb83939,0xbeb2b1bdb0afae31,0xb3646364126312bf,0xc0b5c0b46363]) n84_cfg n84_l4 n84_len4 rfl (by decide +kernel)
def n84_d5_3 : List (List Nat) := [[w29,w132,w161,w171,w205,w237],[w49,w113,w132,w161,w171,w205],[w49,w113,w132,w167,w205,w225],[w49,w113,w132,w171,w205,w231],[w5,w113,w132,w167,w205,w237],[w113,w163,w166,w215,w225],[w3,w114,w171,w215,w225,w241],[w3,w6,w113,w166,w215,w225],[w113,w166,w171,w172,w215,w225],[w3,w166,w171,w196,w215,w225],[w3,w114,w132,w166,w205,w225],[w113,w166,w171,w218,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l5_3 : LevelN true n84_T 5 n84_d5_3 :=
  levelStep_fast (nl := 37) (nx := n84_x4) (hintWords 256 8 [0xb966bfb866c0b7b6,0x1d1d3131bfbb66bf,0x311a1a1d1d1d1a1a,0x1d1ac1153108c16e,0x151745153131c11d,0x45151544]) n84_cfg n84_l4 n84_len4 rfl (by decide +kernel)
def n84_d5_4 : List (List Nat) := [[w98,w113,w166,w215,w225],[w6,w86,w113,w166,w215],[w113,w166,w171,w187,w215,w225],[w4,w86,w113,w166,w171,w215],[w6,w113,w132,w166,w187,w205],[w113,w160,w166,w215,w225],[w46,w113,w171,w215,w225,w241],[w113,w171,w215,w220,w225,w241],[w6,w113,w166,w215,w221,w225],[w45,w113,w166,w171,w215,w225],[w8,w113,w166,w171,w215,w225],[w113,w159,w166,w215,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l5_4 : LevelN true n84_T 5 n84_d5_4 :=
  levelStep_fast (nl := 37) (nx := n84_x4) (hintWords 256 8 [0x1d1a151d1d1d3131,0x151515c215151a1a,0x1d31c2201ac21d1a,0x1d1a1a1d1d311d7a,0xc31d1d1d151a1d1d,0x1a1d1a1d15c31d31,0x1d1d1d1d311d1d31,0x1d1a1a1d]) n84_cfg n84_l4 n84_len4 rfl (by decide +kernel)
def n84_d5_5 : List (List Nat) := [[w113,w162,w171,w215,w227,w241],[w6,w113,w171,w215,w227,w241],[w113,w166,w171,w215,w225,w227],[w113,w171,w215,w225,w226,w227],[w113,w171,w173,w215,w225,w241],[w12,w171,w194,w215,w225,w241],[w14,w113,w171,w215,w225,w241],[w12,w114,w171,w215,w225,w241],[w6,w12,w113,w166,w215,w225],[w113,w166,w171,w174,w215,w225],[w12,w166,w171,w196,w215,w225],[w113,w171,w215,w225,w228,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l5_5 : LevelN true n84_T 5 n84_d5_5 :=
  levelStep_fast (nl := 37) (nx := n84_x4) (hintWords 256 8 [0x171d1ac4c51dc41a,0x1dc6c733c600171d,0x7d1d1aac45c432c7,0x177d1a1d]) n84_cfg n84_l4 n84_len4 rfl (by decide +kernel)
def n84_d5_6 : List (List Nat) := [[w6,w13,w113,w171,w225,w241],[w6,w113,w114,w166,w215,w225],[w113,w114,w166,w215,w225],[w6,w112,w113,w166,w215,w225],[w6,w113,w166,w215,w216,w225],[w113,w166,w168,w215,w225],[w6,w113,w166,w196,w215,w225],[w6,w29,w113,w166,w215,w225],[w6,w113,w166,w215,w223,w225],[w6,w113,w166,w215,w225,w239],[w6,w113,w166,w215,w239],[w6,w47,w113,w166,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l5_6 : LevelN true n84_T 5 n84_d5_6 :=
  levelStep_fast (nl := 37) (nx := n84_x4) (hintWords 256 8 [0x1ac88115311dc815,0x31c731391d313115,0x31313232312a39c1,0x1d82af1508310831,0x741d841d1d313150,0x3131311d1a321d1d,0xca501d1dc9151515,0x74861d1d84cbb145,0x1d1d1d1d741d1d1a,0x1515451d741d1515,0xcb1d1d74]) n84_cfg n84_l4 n84_len4 rfl (by decide +kernel)
def n84_d5_7 : List (List Nat) := [[w6,w113,w166,w215,w225,w240],[w7,w113,w166,w215,w225],[w113,w166,w171,w215,w225,w231],[w113,w166,w171,w215,w231],[w113,w166,w171,w186,w215],[w29,w113,w161,w171,w215,w225],[w29,w47,w113,w171,w215,w225],[w113,w161,w171,w215,w223,w225],[w47,w113,w171,w215,w223,w225],[w9,w113,w166,w171,w215,w225],[w30,w166,w171,w215,w225],[w47,w96,w113,w171,w215,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l5_7 : LevelN true n84_T 5 n84_d5_7 :=
  levelStep_fast (nl := 37) (nx := n84_x4) (hintWords 256 8 [0x1d1d1d3131081d32,0xcc1d1d45b51d1a32,0x3c1a1a1d31ca1a15,0x1a1a3cb9cc1a2a1a,0x1a1a201a451a1acd,0x15cc1d45451a3c45,0x1d1d32cb503e15b6,0x1a1d93ce95949384,0x1d1d1d1a1a1d1ace,0x1dcf1d1d1a1a]) n84_cfg n84_l4 n84_len4 rfl (by decide +kernel)
def n84_d5_8 : List (List Nat) := [[w15,w47,w113,w171,w215,w225],[w50,w113,w166,w171,w215,w225],[w113,w165,w166,w215,w225],[w113,w166,w171,w175,w215,w225],[w113,w157,w166,w215,w225],[w6,w19,w113,w132,w166,w225],[w31,w113,w132,w166,w205,w225],[w6,w113,w132,w166,w205,w231],[w6,w29,w47,w113,w132,w205],[w113,w132,w161,w171,w205,w231],[w5,w113,w132,w166,w205,w231]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l5_8 : LevelN true n84_T 5 n84_d5_8 :=
  levelStep_fast (nl := 37) (nx := n84_x4) (hintWords 256 8 [0x1d443c31311a1d1d,0x1a1d1d1d981a1d1d,0x1a1a1d1d1d31311d,0x1212cac9bd12c81d,0xbfcd66cccb]) n84_cfg n84_l4 n84_len4 rfl (by decide +kernel)
def n84_d5 : List (List Nat) := (((n84_d5_0 ++ n84_d5_1) ++ (n84_d5_2 ++ n84_d5_3)) ++ ((n84_d5_4 ++ n84_d5_5) ++ (n84_d5_6 ++ (n84_d5_7 ++ n84_d5_8))))
theorem n84_l5 : LevelN true n84_T 5 n84_d5 := (LevelN_append (LevelN_append (LevelN_append n84_l5_0 n84_l5_1) (LevelN_append n84_l5_2 n84_l5_3)) (LevelN_append (LevelN_append n84_l5_4 n84_l5_5) (LevelN_append n84_l5_6 (LevelN_append n84_l5_7 n84_l5_8))))
def n84_x5 := toC16 n84_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_len5 : 107 = n84_d5.length := by decide +kernel
def n84_d6_0 : List (List Nat) := [[w153,w171,w215,w225,w237,w241],[w113,w171,w215,w225,w230,w241],[w18,w171,w215,w225,w237,w241],[w113,w171,w215,w225,w234,w241],[w113,w171,w215,w225,w233,w241],[w113,w132,w166,w205,w225,w233,w241],[w113,w132,w166,w205,w225,w233],[w82,w113,w166,w215,w225,w241],[w82,w113,w166,w215,w225],[w29,w82,w132,w166,w205,w225],[w82,w113,w132,w166,w205,w225,w239],[w47,w82,w113,w132,w166,w205,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l6_0 : LevelN true n84_T 6 n84_d6_0 :=
  levelStep_fast (nl := 107) (nx := n84_x5) (hintWords 256 8 [0x14000300,0x1515001515000014,0x17170003001615,0x1b001a001a1a1a00,0xd1c1c1a1d1a1d1c,0x21e1b1a1a070200,0x1d201702021f1d,0x1a1c1b0202020303,0x1b1a1a02231c1c1a,0x1a001a1a1a020224,0x151a001a1d1d1d00,0x1d1d1d0715152615,0x20171515271d151d,0x1d001a001a00001d,0xacab1a1a1d1a1d1d,0x71a1a331a1a,0x6340aab1d171a1d,0x2eac2f2e35353535,0x1d171d35350b062e,0x1dab321d1d1d031d,0x1d1d201d311d1d31,0x1d311a311d1d1a1d,0x17171d1d17171d1d,0x393a1d390808311d,0x321a311a32311d20,0x391d1a3b31ac1a31,0x311a311a39ad1a30,0x3d1d3c1d311a311a,0x3c3d3c3daf1dae1d,0x406060635350406,0xae35062929ad2c29,0xaf433506]) n84_cfg n84_l5 n84_len5 rfl (by decide +kernel)
def n84_d6_1 : List (List Nat) := [[w83,w113,w171,w215,w225,w241],[w83,w113,w132,w166,w205,w225],[w111,w113,w166,w171,w215,w225],[w113,w132,w166,w171,w195,w205,w225],[w10,w113,w132,w171,w215,w237,w241],[w171,w215,w221,w225,w237,w241],[w12,w171,w215,w225,w237,w241],[w113,w162,w171,w215,w237,w241],[w6,w113,w171,w215,w225,w237,w241],[w6,w113,w171,w215,w237,w241],[w113,w164,w171,w215,w225,w241],[w113,w166,w171,w215,w225,w237,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l6_1 : LevelN true n84_T 6 n84_d6_1 :=
  levelStep_fast (nl := 107) (nx := n84_x5) (hintWords 256 8 [0x1a1d1d1d1a00001d,0x1d1d1a1d1a001a1d,0x1a1d1a1a1a1d1d1d,0x351d1db01d1d1a1d,0x2906060406040435,0xb11d1a1a2929b02c,0x1a1a081a1a1d1d1a,0x151a3c1a441ab01d,0x1a201a1a451a1a1a,0x30406b1451a1a3c,0x1515150015154b17,0x1400000000160003,0x300001400000000,0x300000000171700,0x1ab4b3164cb20314,0x1600164c164bb51a,0x1a4bb64b4b1a1a00,0x1a15141515b3151a,0x1515151a1a20141a,0x150300001d030015,0x151a2b1db7081d14,0x15081a1a15141ab8,0x151515b415b94e03,0x1515bbba15151a1a,0x1a001d1515,0x151d151d151d0000,0x1d1d1d3a1d1d1a1d,0x1d1d1d15151d1d20,0xbc00001d4e140300,0x151dbebd171d17ba,0x1d2b]) n84_cfg n84_l5 n84_len5 rfl (by decide +kernel)
def n84_d6_2 : List (List Nat) := [[w113,w166,w171,w215,w225,w237],[w0,w113,w171,w215,w225,w237],[w113,w171,w215,w224,w237,w241],[w10,w113,w171,w215,w237,w241],[w2,w113,w171,w215,w225,w237],[w10,w20,w113,w171,w205,w237,w241],[w6,w113,w132,w166,w205,w225,w237],[w6,w112,w132,w171,w205,w237,w241],[w113,w132,w171,w205,w232,w237,w241],[w6,w113,w132,w166,w205,w237,w241],[w6,w113,w132,w166,w205,w237],[w49,w113,w132,w171,w205,w225,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l6_2 : LevelN true n84_T 6 n84_d6_2 :=
  levelStep_fast (nl := 107) (nx := n84_x5) (hintWords 256 8 [0x451ab5153131bf15,0xc1c015171515151a,0xc315c21d153a151d,0x1dbbb7151515154d,0x321a3b311d08311a,0x1715171a1a441515,0x15171d1520151d17,0x15151a521a4b15c4,0x531a1d1a1d151515,0x1a4b171a1a541515,0xbdc514171717171a,0x1717141714551717,0x1a20171a20171717,0x14031720171a204e,0x1717be17174b1717,0xc615171515171717,0x4b001100171717,0x1515150000000058,0x5b5a000059150000,0xb712353535175f00,0x12c9bab9c8b8c704,0x12ca124a120806c8,0x4a4abb1c4a12121c,0x50604cc12cb1212,0xcdc9bc04]) n84_cfg n84_l5 n84_len5 rfl (by decide +kernel)
def n84_d6_3 : List (List Nat) := [[w113,w132,w166,w171,w205,w224,w237],[w10,w113,w132,w166,w171,w205,w237],[w29,w132,w166,w171,w205,w225,w237],[w113,w132,w161,w166,w171,w205,w237],[w4,w113,w132,w166,w171,w205,w237],[w49,w113,w132,w166,w171,w205,w225],[w49,w113,w132,w171,w205,w225],[w7,w113,w132,w171,w205,w237,w241],[w113,w132,w167,w205,w225,w237],[w113,w163,w171,w215,w225,w241],[w113,w132,w163,w166,w205,w225],[w3,w6,w113,w171,w215,w225,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l6_3 : LevelN true n84_T 6 n84_d6_3 :=
  levelStep_fast (nl := 107) (nx := n84_x5) (hintWords 256 8 [0x47be060bcecdbd65,0xc0cf0604ca04cfbf,0x60435c1060bd0ce,0xb04d13504cbd0c2,0x641235356312d0d2,0x1212126363c36463,0xf354035cec5ccc7,0x3535353543354135,0x3535404040c64140,0x41d1353504d30b40,0x1a001d3566413535,0x1d1d1d1a1a1a1d00,0x1d1a001a1d1a1d1a,0x1d1d1a1d1a1d1d1d,0x40435351d1dd41d,0x42929d42c290606,0x8001a081d350604,0xd61ad5151d]) n84_cfg n84_l5 n84_len5 rfl (by decide +kernel)
def n84_d6_4 : List (List Nat) := [[w3,w113,w166,w171,w215,w225],[w3,w114,w132,w171,w205,w225,w241],[w3,w6,w113,w132,w166,w205,w225],[w113,w132,w166,w171,w172,w205,w225],[w113,w171,w218,w225,w241],[w113,w132,w166,w171,w210,w225],[w98,w113,w171,w215,w225,w241],[w98,w113,w132,w166,w205,w225],[w6,w86,w113,w171,w215,w241],[w86,w113,w166,w171,w215,w225],[w6,w86,w113,w132,w166,w205],[w113,w132,w166,w171,w187,w205,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l6_4 : LevelN true n84_T 6 n84_d6_4 :=
  levelStep_fast (nl := 107) (nx := n84_x5) (hintWords 256 8 [0x1a1d1d1ad71d1a1a,0x441ad41d1a1a081a,0x1a1a1ad8151a3c1a,0x1a20451a1a1a1a3c,0xd9d56f6ed61a1a3c,0x406d7d6d9123508,0x72007200150015,0x17001472140072,0x1514150715070017,0x15201715da201514,0x717170772141414,0x4712353514171714,0x12120a4446da4644,0x1d00001a00001d47,0x1d151d1a1d151d15,0x1d151d00001d1d1d,0x40435351d1ddb1d,0x1a2929db2c290406,0x15202015141a1a1a,0xdc201515151a1a15,0x1d15dd1d15151515,0xdb1d151a081a151d,0x32321515da441515,0x451a151a31311a1a,0x15151575de741517,0x1212120606dc4515,0xdc7776121212df12,0x6df0406dd7676]) n84_cfg n84_l5 n84_len5 rfl (by decide +kernel)
def n84_d6_5 : List (List Nat) := [[w4,w86,w113,w132,w166,w171,w205],[w113,w160,w171,w215,w225,w241],[w113,w162,w171,w215,w221,w225,w241],[w6,w113,w171,w215,w221,w225,w241],[w113,w166,w171,w215,w221,w225],[w8,w113,w171,w215,w225,w241],[w113,w159,w171,w215,w225,w241],[w113,w171,w215,w225,w227,w241],[w12,w113,w162,w171,w215,w225,w241],[w6,w12,w113,w171,w215,w225,w241],[w12,w113,w166,w171,w215,w225],[w113,w171,w215,w225,w229,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l6_5 : LevelN true n84_T 6 n84_d6_5 :=
  levelStep_fast (nl := 107) (nx := n84_x5) (hintWords 256 8 [0x1d1a7a1d001dde0b,0x1a1a001d1d0000,0x1d151d1a1d151d00,0x1d1d151d1d1d1d15,0x3001d1de01d1d15,0x81de100001d15,0x15e315e200001d03,0x441a31157a15313c,0x15173c151515151a,0x1544e41d151d3244,0x8151a1d1ae0151d,0x15e515451a1ae315,0x1d1a1a1d1a00001a,0x171d0000141a0314,0x19e500007b7b1d17,0x31d1a1d001d0707,0x1d1d1d1d1a1d1d00,0x1d1a1d1a1d1a001a,0x1d1d1a1d1a1d1d1d,0x1a1a1a1d1de61d,0x1a1d1a1de8e7001a,0x7140014070719e9,0x177c1dea19191a1a,0x1d1aeb1d1d201719,0x1d3307b31aec14e7,0x807331aee1a1ded,0x1d1a1aefb414e81d,0x1a081a1a1d1d1af0,0x1ae91a151ae61d1a,0x1a1a221a1a1af145,0x1a191ab5441a1a1a,0x44ef1a1a1a32441a,0x1d001a001a072632,0x77e7e1a1d1a1d1d,0xf21d1d07141a1407,0x1d201719177c1d]) n84_cfg n84_l5 n84_len5 rfl (by decide +kernel)
def n84_d6_6 : List (List Nat) := [[w113,w171,w194,w215,w225,w241],[w6,w113,w114,w171,w215,w225,w241],[w113,w114,w171,w215,w225,w241],[w6,w112,w113,w171,w215,w225,w241],[w6,w113,w171,w215,w216,w225,w241],[w113,w171,w215,w225,w232,w241],[w6,w113,w166,w215,w225,w241],[w6,w113,w166,w215,w225],[w6,w113,w171,w215,w225,w240,w241],[w113,w166,w171,w215,w225,w239,w241],[w113,w171,w215,w225,w239,w241],[w0,w113,w166,w215,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l6_6 : LevelN true n84_T 6 n84_d6_6 :=
  levelStep_fast (nl := 107) (nx := n84_x5) (hintWords 256 8 [0x14ec000000001d,0x15151a00001d1700,0x1a001400070033,0x20170000111d00,0x151af380151a001d,0xee00001d0000f4,0x1a001d001dd5,0x1a00070700003333,0x150017001d000800,0x81d1d001515f517,0xb9f7821d1df6b815,0x1d2b1d001a001d20,0x2b2b1d1d1d1d1d1d,0x2b1d172b1d1d2b1d,0x141d1d1d171d1d1d,0x1d1d201d321d1d1d,0x1d20ba1d201d1d1d,0x1d141d1d1d1d2b2b,0x2b2b1d1d2b2b1d1d,0x1df63b1df5f41d1d,0xf7321d1d201df81d,0xf91d08080832851d,0xb74581efe3811dfa,0x811dfb1ddc45d6bb,0xff45fe741dfdfc1d,0x81d1a1d33074581,0x201d141d1dff081d,0x1d2b2b1d1d1d201d,0x1a1d1d1d001a001a,0x733073320881a1d,0x1d881d741d741d1d,0x2a171d1d17741708,0x201d08201d17201d,0x1d20201d32201d20,0x17891d2a171d2020,0x191d172017201719,0x2020201d201d891d,0x2020]) n84_cfg n84_l5 n84_len5 rfl (by decide +kernel)
def n84_d6_7 : List (List Nat) := [[w113,w166,w171,w215,w225,w243],[w113,w166,w171,w215,w224,w225],[w113,w166,w171,w215,w225,w244],[w1,w113,w166,w171,w215,w225],[w10,w113,w166,w171,w215,w225],[w29,w113,w166,w171,w215,w225],[w113,w166,w171,w215,w223,w225],[w113,w161,w166,w171,w215,w225],[w113,w166,w171,w215,w225,w239],[w4,w113,w166,w171,w215,w225],[w47,w113,w166,w171,w215,w225],[w113,w166,w171,w215,w225,w240]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l6_7 : LevelN true n84_T 6 n84_d6_7 :=
  levelStep_fast (nl := 107) (nx := n84_x5) (hintWords 512 7 [0x5c2a1a0a8682e17,0xac568a159105617,0xc8561d15880882b,0x743a08158683a1a,0x2309e1d100ac5645,0x1157a1d0d0543a1d,0x743a1d0ea343a1d,0x74e81d0e8743a08,0x203a1d0ea303a1d,0x743a450ec003a1d,0x5c2e2b0e8746444,0xac2e170a8682a1a,0xac4088158ac5614,0x6840170e85c341d,0x683a1d220ac5632,0xac3a2b158682a15,0xadf01d15868101a,0x16c561d0e8c85644,0x1d0568e0b85c2e17,0x543a2b22a3c562b,0x74281d0e874341d,0x743a1d0e8743a1d,0x74401d22074401d,0x743a205f075202b,0x81201d0a0743a1d,0x683a150d0743a1d,0x690e1d0d068101a,0x40a021a0d0f03444,0x68341d81914341a,0xf15a1d0d0683a1d,0x416081a150697e1a,0x11078917d068343c,0x15032150d054343c,0x418889222074881d,0x74881d191103b07,0x20881a0e8686444,0x11464440e875f691,0x21c3a150e9161044,0x232081d0ec243a1a,0x743a1d0e915801d,0x743a8b220743b00,0x4183a1d228746432,0x2303a1d0e9d03a1d,0x682a1a572203a45,0x1d03a740e8804015,0x75101d44258e874,0x7410880d075fafc,0x1106444190684020,0x74341d0a8743a1d,0x74881d100743a1d,0x379821d482203a32,0x748a1d0e8743a1d,0x682a150d0752090,0x68101a228751074,0xc88a4422be03a45,0x815e8f82c283a1d,0x1d03a740ec2e0e97,0x3f88a1d228751e94,0x682a1a220f07898,0x1103a32221504015,0x75fe9822112181d,0x20881a0e86a1a44,0x1f88a45229108a44,68]) n84_cfg n84_l5 n84_len5 rfl (by decide +kernel)
def n84_d6_8 : List (List Nat) := [[w17,w113,w166,w171,w215,w225],[w113,w165,w171,w215,w225,w241],[w113,w157,w171,w215,w225,w241],[w113,w169,w171,w215,w225,w241],[w113,w169,w215,w225,w241],[w7,w113,w171,w215,w225,w241],[w113,w170,w171,w215,w225,w241],[w113,w168,w171,w215,w225,w241],[w113,w168,w215,w225,w241],[w6,w19,w113,w132,w171,w225,w241],[w6,w113,w114,w132,w166,w205,w225],[w113,w114,w132,w166,w205,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l6_8 : LevelN true n84_T 6 n84_d6_8 :=
  levelStep_fast (nl := 107) (nx := n84_x5) (hintWords 512 7 [0x1d21c1d0d0542a1a,0x11434080d1143a1d,0x1e08a45221161e1d,0x1148a442225c403c,0x68001d229108a45,0x743a07132603a00,0x75301d0d074281d,0x740e1d0e8743a1a,0x743b0d0e8743a98,0x743a7800068001d,0x683a1a0e81c3a1d,0x1c3a1d0e874281d,0x761e1d0e8503a1d,0x5c3a000d0003a1d,0x740e1d0e8743a91,0x743a140e8803a1a,0x1c3a1d0e8743a08,0x74401d100740e1d,0x74401d0e874641d,0x982e1d15874561d,0x5c40170385c0e1d,0x743a170b8742e20,0x803a200e81c3a07,0x1c3a200e874641d,0x5c2e070e81c0e07,0x802e17100743a07,0x743a1a000003a1d,0x74341d198740e1d,0x803a1d0e8743a14,0x503a2b0e8518a1d,0x74561d0ec003a1d,0x5c001a000743a2b,0xcc3a070e8743a1d,0x203a1d0d074401d,0x81101d0e8743a1d,0x74401d0e8743a1d,0x5c3a000d0003a2b,0x743a1d158743a8f,0x503a1a0e8cc3a07,0x743a1d0e8203a1d,0x74281d478751e1d,0x743a1d7c0743a14,0x743a2b0e8ac3a20,0x5c32174e8745417,0x5c541d0b8502e14,0x2743a190e8744017,0x75f01d0a074281d,0x5028140a074401d,0x74321d0b8802e1d,0x49e6140e85c2817,0xb2f629090d40910,0xd46a357a0480d10,0x3646a411a8d40840,0xd46a35078d46a35,0x80407a9048008]) n84_cfg n84_l5 n84_len5 rfl (by decide +kernel)
def n84_d6_9 : List (List Nat) := [[w6,w112,w113,w132,w166,w205,w225],[w113,w132,w166,w168,w205,w225],[w6,w29,w113,w132,w166,w205,w225],[w6,w113,w132,w166,w205,w225,w239],[w6,w113,w132,w166,w205,w239],[w6,w47,w113,w132,w166,w205],[w7,w113,w132,w166,w205,w225],[w113,w132,w166,w171,w205,w225,w231],[w113,w132,w166,w171,w205,w231],[w113,w132,w166,w171,w186,w205],[w29,w113,w132,w161,w171,w205,w225],[w29,w47,w113,w132,w171,w205,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l6_9 : LevelN true n84_T 6 n84_d6_9 :=
  levelStep_fast (nl := 107) (nx := n84_x5) (hintWords 512 7 [0x19808f6640481035,0x3e05829020a46a35,0x11c082c020105229,0x1980804888100c04,0x188f137d3288f12,0x10080423811f804,0xa5fa2c148482404,0x4824470211c0829,0x3f85829898100847,0x1808041a8d45229,0xa6002c1491d9c04,0x182514808100829,0x180c06240106b12,0x1209102249200c49,0x1a2a06694500c0f,0x1249047238188e06,0x11c0c06059209103,0x4119e128a0108e47,0x113829988612]) n84_cfg n84_l5 n84_len5 rfl (by decide +kernel)
def n84_d6_10 : List (List Nat) := [[w30,w132,w166,w171,w205,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l6_10 : LevelN true n84_T 6 n84_d6_10 :=
  levelStep_fast (nl := 107) (nx := n84_x5) (hintWords 512 7 [0x4245829030180806,0x806020105229]) n84_cfg n84_l5 n84_len5 rfl (by decide +kernel)
def n84_d6 : List (List Nat) := (((n84_d6_0 ++ n84_d6_1) ++ (n84_d6_2 ++ (n84_d6_3 ++ n84_d6_4))) ++ ((n84_d6_5 ++ (n84_d6_6 ++ n84_d6_7)) ++ (n84_d6_8 ++ (n84_d6_9 ++ n84_d6_10))))
theorem n84_l6 : LevelN true n84_T 6 n84_d6 := (LevelN_append (LevelN_append (LevelN_append n84_l6_0 n84_l6_1) (LevelN_append n84_l6_2 (LevelN_append n84_l6_3 n84_l6_4))) (LevelN_append (LevelN_append n84_l6_5 (LevelN_append n84_l6_6 n84_l6_7)) (LevelN_append n84_l6_8 (LevelN_append n84_l6_9 n84_l6_10))))
def n84_x6 := toC16 n84_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_len6 : 121 = n84_d6.length := by decide +kernel
def n84_d7_0 : List (List Nat) := [[w132,w153,w171,w205,w225,w237,w241],[w113,w153,w171,w215,w225,w241],[w113,w132,w171,w205,w225,w230,w241],[w18,w132,w171,w205,w225,w237,w241],[w18,w113,w171,w215,w225,w241],[w113,w132,w171,w205,w225,w234,w241],[w97,w113,w171,w215,w225,w241],[w113,w132,w171,w205,w225,w233,w241],[w82,w113,w171,w215,w225,w241],[w82,w113,w132,w166,w205,w225,w241],[w82,w113,w132,w166,w205,w225],[w83,w113,w132,w171,w205,w225,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l7_0 : LevelN true n84_T 7 n84_d7_0 :=
  levelStep_fast (nl := 121) (nx := n84_x6) (hintWords 256 8 [0x10101ab02010501,0x509050205050505,0x1212050509050505,0xa0a050c12121205,0x80015070d000505,0x3000703001315,0x17001303ab000307,0x1507001315001700,0x307000707070013,0x707001407070003,0x1707001317140013,0x1815071507070013,0x817150808150815,0x1717070707070715,0x606061917171807,0x202ac020d050605,0x6041c1b07010201,0x50202021c1c0604,0x4021e1b06060202,0xc02040b0a020221,0x2230202020c0505,0x61c1b23020202ad,0x2050202231c1c06,0x1a0202241b060605,0x31a081a031a0303,0x31a0702031a101a,0x31aac02031a0d02,0x31a2002031a1402,0x1a031a221a1a1e02,0x21a0d021a02031a,0x21a021a02031aad,0x1a101a1b1a071a0d,0x70d1a10101a1010,0x191b070d070d070d,0x506050606061e1b,0x112011313ae2513,0x1206050604040407,0x404040d12120212,0xb0a121228041204,0x1d08031d03031a04,0x1d2615031d071503,0x1d1415031dae1503,0x1a2a1d031d201d03,0x151a031d031a0803,0x151d151a151a151a,0x1a1d1a1d1a1d1d1a,0x1d081d1d081d1a1d,0x1d2b2b1d26262626,0x50605051d2b2b1d,0x12e2eaf2f2e0506,0x406040404070106,0x6020606b1b00606,0x40a060405050d06,0x330003031d080800,0x1400331a0700071a,0x3800141a3800af1a,0x31d111d2000201d,0x1a001a08031a0800,0x1a001d001a001a00,0x1d1a1d1a1d1a1d00,0x81d1db3b2081d1a,0x171d263f263f081d,0xa041d17171d1d17,0x3504b004040c0404,0x404040b04350404,0x2c29350635040406,0x404400a042929b2,0xa0a0404410a0404,0x4035403508083504,0x635040b35420435,0x63435b106350635,0x634350435403540,0x35063506350635b4,0x840044029043506,0x4008410840b31008,0x441042c04084008,0x410411041b604b5,0x401040604060505,0x406050604060404,0x606040404040406,0x6042929b72c2906,0x404b80404]) n84_cfg n84_l6 n84_len6 rfl (by decide +kernel)
def n84_d7_1 : List (List Nat) := [[w111,w113,w171,w215,w225,w241],[w111,w113,w132,w166,w171,w205,w225],[w113,w132,w171,w215,w225,w237,w241],[w113,w171,w215,w225,w237,w241],[w20,w113,w171,w205,w225,w237,w241],[w113,w132,w162,w171,w205,w237,w241],[w6,w113,w132,w171,w205,w225,w237,w241],[w6,w113,w132,w171,w205,w237,w241],[w113,w132,w164,w171,w205,w225,w241],[w113,w132,w166,w171,w205,w225,w237,w241],[w113,w132,w166,w171,w205,w225,w237],[w0,w113,w132,w171,w205,w225,w237]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l7_1 : LevelN true n84_T 7 n84_d7_1 :=
  levelStep_fast (nl := 121) (nx := n84_x6) (hintWords 512 7 [0x2034030d00c061a,0xc061a5b868061a,0xc06260180c3407,0xc34200180c3414,0x68341a0d0684003,0x6828030180c3403,0xc34030d00c0603,0x5034140d0983426,0x6840200d2e4401a,0x8040200a0502814,0x180c140a0502820,0x197404148188806,0x180c08030180804,0x185806230197004,0x180c47030180c12,0x181648242e49248,0x55601000048e06,0x500216008024c01,0x42a01008040201,0x50021800808024a,0x40e00008340201,0x5c0207008041a00,0x40229250604c01,0x1c0201131289408,0x4452015d8600203,0x2a010c8800201,0x2f406bc0000c0015,0x6030a00c0600,0x5c00170a0500014,0x2f82815130549800,0x182150ab017e15,0x30d84080a8e00008,0x1304c140ab102e15,0xcc0007000cc9814,0xc4c170b9300e26,0x802e17628500603,0x800011089582ec6,0x422002e0818e17,0x402012e8080201,0x4025e008080201,0x40229250600201,0x80201011289408,0x180520164060025f,0x6024010c9840201,0x6024120d8480c06,0x1824090c0617c1b,0x4824060302c1206,0x140a04060142412,0x324100404afc240c,0x240cca090185a04,0x1881812040180c12,0x48241c0912824cb,0x18244a25300384a,0x4824cd660482406,0x140a06028102412,0xb05204008480805,0x480805028a452c1,0x100c04090102404,0x101604020108404,0x3081805020100812,0x3319c0502810c409,0x4808d067828080a,0xd5a21225048082d,0x480c47030702435,0x12894c30e1282412,0x348240a220482429,0x35008122104808d3,0x335921209049aa12,0xd06a04040d40c04,0x180c46090485806,0x2c240405028240a,0x1282467090280812,0x482406340183812,0xa4944a620709412,0x180812091502412,0x18d212090b00c04,6]) n84_cfg n84_l6 n84_len6 rfl (by decide +kernel)
def n84_d7_2 : List (List Nat) := [[w113,w132,w171,w205,w224,w237,w241],[w10,w113,w132,w171,w205,w237,w241],[w2,w113,w132,w171,w205,w225,w237],[w113,w132,w163,w171,w205,w225,w241],[w3,w113,w171,w215,w225,w241],[w3,w6,w113,w132,w171,w205,w225,w241],[w3,w113,w132,w166,w171,w205,w225],[w113,w132,w171,w210,w225,w241],[w98,w113,w132,w171,w205,w225,w241],[w86,w113,w171,w215,w225,w241],[w6,w86,w113,w132,w171,w205,w241],[w86,w113,w132,w166,w171,w205,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l7_2 : LevelN true n84_T 7 n84_d7_2 :=
  levelStep_fast (nl := 121) (nx := n84_x6) (hintWords 512 7 [0x280c060d828300a,0x618a1b0c028140a,0x299ed6048601418,0x28140905024360a,0x2c140605828140a,0x28160a0302cc406,0x90144b05028120c,0x50590c69a2ec140a,0x48140a0502814d0,0x28140a6b8481412,0x140405008146e05,0x80205028140a6b,0x40a050080402c7,0x82405028482412,0x140805360080a05,0x100c06030100a06,0xb05204030100206,0x180804020a452d8,0x100c05030100c04,0x100c04030100804,0xc3404023640804,0xc34080d00c3403,0x680e0301869b01a,0x68ac03018980603,0xa806030d0800603,0x98061a0d068341a,0xc06030d00c061a,0xc34030d0500603,0x36834140d0983426,0x6854200d36c541a,0x8040260a0984c14,0x2008200a0802826,0x19b812020200a06,0x18880603019bada,0x180804033780829,0x19b204030181006,0x189012030b00c46,0x180c49030180c70,0x121b6492411c0c06,0x1402dd030181648,0x80a12028480a01,0x1c41205388140405,0x40a0a028280a09,0x340e0d008340212,0x2402070103402df,0x81a01050041201,0x481212048481a12,0x8240b05049c00b,0x34040a011c40409,0x140a04048281409,0x140a01020480806,0x100c04090102404,0x140a04020100812,0x48082914b845829,0x500004023880804,0x5000080a8500056,0x1c28140a001c215,0xcc66140a05000df,0x802e140000c0603,0x5400151005c2800,0xc0600018000600,0x2e140180c2800,0x502a260a9cc0017,0x3904015718502a14,0x5028140a8802e15,0x5028200b85c4014,0x180c06100502e17,0x48240b058481206,0x602412030182412,0x39416120c061c61b,0x1102412090482412,0x3980808148482559,0x181006090100812,0x3808c12093880812,0xd40c06080b02412,0x1dcec47030480c35,0x39c8e12051d8ece4,0xe5238482412]) n84_cfg n84_l6 n84_len6 rfl (by decide +kernel)
def n84_d7_3 : List (List Nat) := [[w113,w171,w215,w225,w238,w241],[w23,w113,w171,w215,w225,w241],[w113,w171,w215,w225,w241,w242],[w10,w113,w132,w171,w215,w225,w241],[w113,w171,w215,w221,w225,w241],[w12,w113,w171,w215,w225,w241],[w16,w113,w171,w215,w225,w241],[w113,w162,w171,w215,w225,w241],[w6,w113,w171,w215,w225,w241],[w113,w166,w171,w215,w225,w241],[w113,w166,w171,w215,w225],[w0,w113,w171,w215,w225,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l7_3 : LevelN true n84_T 7 n84_d7_3 :=
  levelStep_fast (nl := 121) (nx := n84_x6) (hintWords 512 7 [0x1c0e070404c1013,0xc0e14098602807,0x4c30070181c0e07,0x1c0e07038982620,0x1c30070a0603014,0x2010180381c0e07,0x1c0e14040204020,0x1c0e07038500e07,0x1c0e070a0500e07,0x503014038340e07,0x600e07038600e18,0x50d414018500e07,0x2028140a00c2814,0x502814080502814,0x50280d0a0502807,0x5028200a0502814,0x3420253c0944014,0x5028140a0340e07,0x1c0e0d100944025,0x4040140a050280d,0x502814100804020,0x1c1a07068501a14,0x4c2e2b0a0502814,0x5c26170385c0e17,0x5c2e170b85c2e13,0x982e030b81c2e03,0xac402b038ac0e2b,0xac40170b8205618,0xac0e170385c102b,0x1c52070381c0e08,0x5c0e291481c2e17,0x6052071481c2e07,0x5c2829148602e17,0x342e20148502e07,0x43a03008045207,0x1c521d038a4520d,0xa45229148340229,0xa43029100a40e29,0x6176290c8645229,0xa458290e8a4521d,0x7452290e8505218,0x545214148a45229,0xc06003d054f400,0x9800070000c0607,0x4c035e0000607,0x1c2a070005c0017,0x1c0007003a02a15,0x642aea0aba41015,0xc06150c85c2aeb,0x5c0e070381c0e03,0x1c0e000a01c0e17,0x1c00190b85000ec,0x5c2e19038004017,0x68061a0180c3419,0xc06ed0d00c3408,0xc34ee0180c3407,0x684003018682803,0x68441a0d0640603,0xc0603018683403,0xc34bd018680e03,0xcc0e030d00c3403,0x3c034ef0d01c0e1a,0x6832190d3c4321a,0x1c0e330381c0e07,0x6432190c81c0e07,0x1c0e1d1301c061d,0x1c0e070401c3a03,0x1c0e1d7901c281d,0x1c3a200e81c3a14,0x1c3a0804074321d,0x984c070381c0e26,0x743a2b158744c26,0x740e080381c0e07,0x743a080e8203a08,0x740e070381c3a08,0x74562b0e874562b,0x74061479850061d,0x3a4fe1d040203a14,0x5028be0a050feef,0x503a1d158ac3a14,0x503a070a0503a08,0x503a140a0506614,0x74401d0a074401d,0x7428080a0203a08,0x743a080e8502814,0x7428140a0503a20,0x74562b0e874562b,0x3d8701d7abd0061d,0x3dc661d0a0503a03,0x2010334001c3a07,0x803a200e89c3a08,0x2003a0804075f01d,0x36980bf0a201e0ea,0x743a2b15875c614,0x2010140e8203a08,0x3e9f2080e8510614,0x3ec28080e8203a1d,0x743a2b158742880,0x4474030e874562b,0x20101d1c074062a,0xc83219192c83a08,0xad0e1d100a98420,0x803a870ea1c5687,0x1c3a070c8cc3a20,0x75fafc0a0746632,0x7410080e8504027,0x203a08040741032,0x80101d103e43a08,0x80101d7f080101d,0x3fc56320e8806419,0xae001d45874642b,0xe875030ec085701,0x201008040207504,0x30d723278bac64b3,0x41464087f021c8db,0x22130883c18648b,0x201008040201032,0xca1432043e81008,0x803a2a0b80c3b0b,0x803a08100740617,0x746620038740e20,0x5040200e8804014,0x7410170e880401d,0x802e200b8642e53,0x802e200b8a83a17,0x74101d04074541d,0x3f840080e8803a20,0x80402004074401d,0x5c4017298744020,0x802e200e8643a20,0x100744017]) n84_cfg n84_l6 n84_len6 rfl (by decide +kernel)
def n84_d7_4 : List (List Nat) := [[w0,w113,w171,w215,w225],[w113,w171,w215,w225,w240,w241],[w17,w113,w171,w215,w225,w241],[w113,w171,w215,w225,w241,w243],[w113,w171,w215,w224,w225,w241],[w113,w171,w215,w225,w241,w244],[w1,w113,w171,w215,w225,w241],[w10,w113,w171,w215,w225,w241],[w10,w20,w113,w171,w205,w225,w241],[w113,w132,w171,w194,w205,w225,w241],[w6,w113,w114,w132,w171,w205,w225,w241],[w113,w114,w132,w171,w205,w225,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l7_4 : LevelN true n84_T 7 n84_d7_4 :=
  levelStep_fast (nl := 121) (nx := n84_x6) (hintWords 512 7 [0x21fc08150805420,0x804020298803220,0x64a608040201020,0x20402a62080a619,0x801008100201008,0x26130261014c3220,0x1c0e07038980e26,0x1c06070a0984c14,0x804c260380c0e07,0x500e070381c4c20,0x1c0f0c03851f698,0x8214190401c0e07,0x1c28070a2603220,0x1c28140a0502807,0x500e330381c0e07,0x1c0e19038802820,0x5006140381c4007,0x5028030a0502826,0x521a140a0501014,0x5028140a0500e14,0x9840140a0504014,0x1c0e0703898f078,0x8040200a0502814,0x5028070381c0e20,0x804020858802814,0x1c28140a0502820,0x5028070381c0e14,0x1c2e910b8ac2814,0x5c40171005c0e17,0x5c06170b85c2e17,0x1c56260b80c2e07,0xac402b100ac0e2b,0x438562b1005c2eff,0xac0e170385e1e07,0x1c0e07038200e08,0x1c0e070b8800e07,0x5c2e201001c0e07,0x5c0e170a01c4020,0x740e200b8800e14,0x26432194c875188c,0x74061408850061d,0x502814628502814,0x743a2010081341d,0x203a140ea303a8c,0x74281d0a076201d,0x74401d0ec003a14,0x74661403850281d,0x803a140a0502814,0x5028144d8744020,0x5040140a080281d,0x5d1017158503a14,0x802e140b8642e9c,0xc2e170b85c2e17,0xac54170185c4017,0x50562015a205688,0xac56200b85e022b,0x2056200b8802f11,0x5c2e200a0804014,0x802e070b8cc4020,0x502e200a0500e20,0x502e20100804020,0x502e2a0b80c2e14,0x20282b0a05c0617,0x44e2414158502e08,0x502817038502817,0x8028170a0502833,0x642e9e0ba3c2e2b,0xa82e170a05c2817,0xad1e2b0b8802e17,0x408561415850568f,0x502814158802e17,0x6440171005c4014,0x8028140a05c2814,0x80221d10080061d,0x203a200e89c3a03,0x740e2019874401d,0x744020100804007,0x27c3a90480742814,0x818c200a27c3219,0x743a20100744014,0x503a200ea403a90,0x503a200e876061d,0x7440200e8504020,0x80281410080281d,0x40229008a45201,0xb00429148a4525f,0xa452290c0a40429,0xa452290c320402c,0x140801028a4bc29,0x140a09010140a05,0x8020102814020a,0x180a050200402f3,0x240a02028082412,0x146e04028140c05,0x180a040282c1405,0x480d14166345212,0x100205028162af4,0x1408dc028080a05,0x1c0205028340205,0x80a05030140805,0x180a0d010140a07,0x141405020141005,0x28240100bd40401,0x482516]) n84_cfg n84_l6 n84_len6 rfl (by decide +kernel)
def n84_d7_5 : List (List Nat) := [[w6,w112,w113,w132,w171,w205,w225,w241],[w113,w132,w171,w205,w225,w232,w241],[w6,w113,w132,w166,w205,w225,w241],[w6,w113,w132,w166,w205,w225],[w113,w132,w166,w171,w205,w225,w239,w241],[w113,w132,w171,w205,w225,w239,w241],[w0,w113,w132,w166,w205,w225],[w113,w132,w166,w171,w205,w224,w225],[w113,w132,w166,w171,w205,w225,w244],[w1,w113,w132,w166,w171,w205,w225],[w10,w113,w132,w166,w171,w205,w225],[w29,w113,w132,w166,w171,w205,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l7_5 : LevelN true n84_T 7 n84_d7_5 :=
  levelStep_fast (nl := 121) (nx := n84_x6) (hintWords 512 7 [0x3d99412040100805,0x140c050202d9717,0xa452f8160a45a04,0x10082d020045a04,0xb40804020100804,0x285a04020b40802,0x101404020105a04,0x2c0804020240804,0x101604020100804,0xa4082d1681016cc,0xb45a04148a5f22c,0x100809020100804,0xb45a04020b45a04,0x45c68048b4540804,0x4600804148105204,0xb0082c020101604,0xa41008148201008,0x40202c024654604,0x3948edd66b248e2c,0x201029020a45204,0xa4102c040a5f410,0xb0082c0211c5276,0xb238470246e3404,0x2408047e11c5877,0x100804058101604,0x140c05030105a2d,0x1c0288443f54888,0x100c04020100e01,0x34040d0102d1006,0x22008470211c0804,0x10080a238281004,0xa4080a058101e0a,0xb00808058105204,0x2c080b058105804,0x28080a04028520b,0x2c1410050b0080f,0x10522902028160a,0x2052fe080201029,0x101629058a4102c,0x2c080b020b0082c,0x230ca04058b0162c,0x11d9e04030480804,0xa45300160a40829,0xb00804020a45204,0x100808020100804,0x1008040211c0804,0x11c091d020101004,0xb40804160b00804,0x220240609018140a,0xb45a294422202a4,0xb45a09168281444,0x28080a030105a0b,0x108c2d168b00c0b,0x1105a06090480c04,0x185a04168b4522d,0x1185b18020b40c08,0x28d82d02010582d,0x1da04773b0b51c0a,0xb48e2d528281476,0x100c04090105a47,0x240804020a40829,0x100804020100804,0xb0082c0202c0804,0xa416d0022405a04,0x100804148a6062c,0x100804058240804,0x102406148188806,0x1080806030200c06,0x4780c06160188c06,0x189120238180d1f,0x180c04020180c04,0x1200cd1031256804,0x4840c0f241220849,0x4640d22]) n84_cfg n84_l6 n84_len6 rfl (by decide +kernel)
def n84_d7_6 : List (List Nat) := [[w113,w132,w161,w166,w171,w205,w225],[w113,w132,w166,w171,w205,w225,w239],[w4,w113,w132,w166,w171,w205,w225],[w47,w113,w132,w166,w171,w205,w225],[w7,w113,w132,w171,w205,w225,w241],[w113,w132,w170,w171,w205,w225,w241],[w113,w132,w168,w171,w205,w225,w241],[w113,w132,w168,w205,w225,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l7_6 : LevelN true n84_T 7 n84_d7_6 :=
  levelStep_fast (nl := 121) (nx := n84_x6) (hintWords 512 7 [0x48c0806210102404,0x11da404464840804,0x200829530105204,0xa60c2c148105204,0x123a04020100829,0x4058040229c5804,0x10082c020108e04,0x2d51004238100847,0x41d4888090182406,0x2c8829220a51088,0x11c8e470211c080b,0x18091b8d0111004,0xb00c0b058101088,0x480804021185846,0x105204148100c04,0x105804058100804,0x39da60448220082c,0x10082914c205829,0x180890238100804,0xa48e44148182412,0x181006238111047,0xb08e46164600847,0x1d96c8f912a00804,0x2cec76849dcec76,0x11c0847021dcee68,0x14091c238108e04,0x100204148100c05,0x180802020b00804,0x100804020101204,0xa45a0404b58080b,0x10082d148a6202c,0xb408048e8100809,0x140c05020105a04,0xa4080114810080a,0x100804148a6222c,0x18080b02008082c,0x100804020200804,0x2c080402010080b,0x100a06028105a04,0xa4082d020111e0a,0xa40829148100801,0x10082d148a6242c,0x180802020b00804,0x100808020101204,0x105804160100804,0x123004020240809,0xb4082d0202c0804,0x28080a0c0285204,0x24141b050b0080f,0x28140f02028120a,0xa4082914810080b,0xb030298986c3018,0x280809148245218,0x1058040c0101418,0x460080902024082c,0xb0122c0202c0804,0x6c080a0d8280809,0x1204050241404]) n84_cfg n84_l6 n84_len6 rfl (by decide +kernel)
def n84_d7 : List (List Nat) := ((n84_d7_0 ++ (n84_d7_1 ++ n84_d7_2)) ++ ((n84_d7_3 ++ n84_d7_4) ++ (n84_d7_5 ++ n84_d7_6)))
theorem n84_l7 : LevelN true n84_T 7 n84_d7 := (LevelN_append (LevelN_append n84_l7_0 (LevelN_append n84_l7_1 n84_l7_2)) (LevelN_append (LevelN_append n84_l7_3 n84_l7_4) (LevelN_append n84_l7_5 n84_l7_6)))
def n84_x7 := toC16 n84_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_len7 : 80 = n84_d7.length := by decide +kernel
def n84_d8_0 : List (List Nat) := [[w113,w132,w153,w171,w205,w225,w241],[w18,w113,w132,w171,w205,w225,w241],[w97,w113,w132,w171,w205,w225,w241],[w82,w113,w132,w171,w205,w225,w241],[w111,w113,w132,w171,w205,w225,w241],[w113,w132,w171,w205,w225,w237,w241],[w3,w113,w132,w171,w205,w225,w241],[w86,w113,w132,w171,w205,w225,w241],[w113,w132,w171,w215,w225,w241],[w113,w171,w215,w225,w241],[w20,w113,w171,w205,w225,w241],[w113,w132,w171,w205,w225,w238,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l8_0 : LevelN true n84_T 8 n84_d8_0 :=
  levelStep_fast (nl := 80) (nx := n84_x7) (hintWords 512 7 [0x1c0a0c0081c1801,0x4810050901c1a05,0x300a02028080a13,0x141405098315605,0x48020c060040a0a,0x2b00e07038040e01,0x40e01038080e01,0x4c2407008280207,0x80e05098480e05,0x1c0a070101c0a07,0x142607038141207,0x4c14070284c1409,0x602407090080e05,0x282408040481012,0x80e02038082408,0x64140a0c01c040a,0x1c040c030301806,0x181806068081806,0x300410030300c08,0x300cad010300c0d,0x181602060181202,0x80c0203078040c,0x180c0c030880c06,0x180e0c01030040c,0x80c02060195c02,0x80e06030340406,0x81a07578341a07,0x1c1a070681c1a0d,0x341a06128080e0d,0x402006080183606,0x341a02030402006,0x34040d010344a02,0x3018060f06c321b,0x481804038481804,0x48180404030080d,0x30080709030080d,0x101212060116012,0x3c080c0202c080c,0x201806090182406,0x182406060101806,0x480812030480c12,0xa40806030100806,0xb02629588942613,0xb408131484c5213,0x100c0403010082d,0x100808020180806,0x104a2c128b00808,0x105a2d020105a2d,0x1c020d028201005,0x301804068040e05,0x181a05068180e05,0xd80ab2030240a07,0x1416041b0141206,0x140205008dc080b,0x201806040141804,0x180a06028180a06,0x180805030140805,0x2cc2008040040801,0x41001040081001,0x180804008280808,0x100c04030100c04,0x101004022d56808,0x280810010400408,0x18080a050100802,0x180e0c06018180c,0x200c0c03034180c,0x3018065b0181806,0x301807060300c0d,0x300c0b060300c09,0x18180606018160c,0x300c0c030180c06,0x30180c03024180c,0x180c13060181806,0x4d6e250984c2613,0x2412090484c2613,0x940c250984c2613,0x2e01606048181206,0x2412090302c1606,0x241225128944a09,0x3f802ab028041209,0x140405090142405,0x24180c02ab804fb,0x24120504814180c,0x42401028280a0a,0x575095c898024a,0x24021800c2c04bb,0x41a05038141a01,0x480426008280207,0x2f97a125e024241c,0xd80a0802afc2412,0x308141260b001012,0x1c04090106c0412,0x81a02038141a05,0x24180c061a8040a,0x3814c40582814c3,0x2d8a0a058146e37,0x18180c030dc0a6d,0x34180c0301c180c,0x181806040181806,0x300c0d060300cc6,0x300c0e060300e0c,0x181e0c06018160c,0x180c0c06018260c,0x300c25060180c06,0x30180c060300c0c,0x18260c030300c09,0x31c4a130984c2606,0x4c26090984c2613,0x184a130984c2609,0x3c0cc8030240c25,0x9412060782c0cc9,0x244a25128941225,0x141c090282c120b,0x240b1a038240209,0x481205040341201,0x240acb090240a08,0x81205650341202,0x14180c060400e09,0x2c14090282c1409,0x480a12028040a01,0x301805010140405,0x141409060301205,0x43001090040a0a,0x830016606c3018,0x280209008240218,0x24241b090083001,0x3381612668242409,0x812020902c1412,0x24121b010280409,0x1c100d05824140a,0x20260806bfc0eac,0x4c4c070384c1013,0x4426190986026b9,0x1c100d0401c100d,0x1c100d080200e08,0x201b20038201acf,0x20f20704035a207,0x6010080c0200e07,0x601008040201008,0x1c66071981c6607,0x2010b1690603218,0x2e96e336a34c66b3,0xcc22110884598c7,0x21ae086b021aa08,0xcc10db6d021b2d8,0x1e466de19b7466dc,0x340e0d71385c0df,0x200e070681c1a07,0x340e0d038342210,0x2026080981c1a07,0x4d7613038341a07,0x340e60098642618,0x203008040600e0d,0x340e08040201008,0x601a070681c1a07,0x1c0e1803b8c3019,0x1c10130404c0e07,0x2426180481c0e07,0x1c18070381c1807,0x1c0e260982c2618,0x33c0e070381c0e07,0x240e090381c0e07,0x241209048240e07,0x1c0e070381c0e07,0x600e090c0601207,0x2030070381c0e07,0x1c12080402c1608,0x1c0e070381c1207,0x1c0e070381c0e07,0x6012180481c1a07,0x1c30070381c3007,7]) n84_cfg n84_l7 n84_len7 rfl (by decide +kernel)
def n84_d8_1 : List (List Nat) := [[w23,w113,w132,w171,w205,w225,w241],[w113,w132,w171,w205,w225,w241,w242],[w113,w132,w162,w171,w205,w225,w241],[w6,w113,w132,w171,w205,w225,w241],[w113,w132,w166,w171,w205,w225,w241],[w113,w132,w166,w171,w205,w225],[w0,w113,w132,w171,w205,w225,w241],[w0,w113,w132,w171,w205,w225],[w113,w132,w171,w205,w224,w225,w241],[w113,w132,w171,w205,w225,w241,w244],[w1,w113,w132,w171,w205,w225,w241],[w10,w113,w132,w171,w205,w225,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l8_1 : LevelN true n84_T 8 n84_d8_1 :=
  levelStep_fast (nl := 80) (nx := n84_x7) (hintWords 512 7 [0x241209350241809,0x24120704824120c,0x241009048241a09,0x241a09048401209,0x241609048241209,0x340e070682c1209,0x341a0708094f025,0x2c4a09048241207,0x1c0e0d038341625,0x1c1a07680341a07,0x1c1a0904824120d,0x240e0d0681c0e0d,0x2c1610058241209,0x24120904824160b,0x241a070681c1207,0x280e0a148241209,0x1c14070504c142d,0x28140a09828260a,0x280e0a06028140a,0xb4522916898140c,0x1c52d10381c0e29,0xa40e29038a40e07,0xa40e29038281607,0xb40e2d038b40e07,0x281408168605a0b,0x280e0a040b45a0b,0x1c0e07038205a07,0x280e29148281429,0x6052071481c1407,0x28122914860140a,0x34140b148241407,0x3008290c0605207,0x10120406025c809,0xb0361b160101008,0x10120904af01209,0x1c5209020105a2d,0xa45204048101a29,0xa5ac1b0c0605204,0x245209148605818,0x201204020b45a04,0xb01204068b01204,0x101204048241207,0xb0080b02024080b,0x240809040245804,0x2c0804040101209,0xb40809160245804,0x10082d16810082d,0x31ce3602399ca0c,0xa40e04038a41a04,0xb00e0404824080d,0x20100716034080d,0x2c080b022840808,0x105208040a5d004,0xb02010160101008,0x119a09642f97a09,0x105229020105a2d,0x2052d7080201029,0x1012290c0a4102c,0xb0082c020105a2d,0x254409040201204,0x200804753a41004,0x10122c0d8b01004,0x105a2d020105a2d,0x1081804148201029,0x200836020301e37,0x40202c5a0101008,0x108080b07b00162c,0x108404210b4842d,0x1c080d1481c520d,0x201029020a45204,0xa4102c040a5b010,0x205a080202c5208,0x2c160404010102d,0xb01a04068b00e04,0x28408ec758240807,0xb0080804010120b,0x3a40808040105804,0x2c100405820080b,0x2c58101602008ed,0x10202d080b42004,0x3c05aef16bb80810,0x108100804021e204,0x20100804109e442,0x2e02010080416a08,0x2010080433992c1,0x201008040201008,0x20100804021b210,0x4010ed040201008,0x3d9eaf4798402010,0x201008040201008,0x40201008021d408,0x281604078281804,0x1c080714834080c,0x1c0808058101a29,0x100e2c068101a2c,0x24160b0202c1609,0x28100a1482c1604,0x40142c020201404,0x3c080a05828160a,0x101e0405828160a,0x401008148105229,0x2c52081602052da,0x28160a040101629,0xb0082c02020080b,0x2c1004058101604,0xb016080202c08ed,0x2c14100202c580b,0x28160408010160a,0x3c160b0202c140b,0x20100b0402c1e0b,0x2c200b0802c10ed,0x2010080402c160b,0x402010040201008,0x20100b07b081610,0x36c2008040201008,0x20100b040201008,0x20160804020100b,0xa416100802c1608,0x11188c020a43018,0x2418041606c362c,0x241209020301237,0x2d54040482412c3,0x10522902010160b,0x6052df0d8603029,0xa40e2904810302c,0x24520914824080d,0x103004148605204,0x200809020b0082c,0x10120404811ee04,0x101604023b80809,0x100e2c068b01204,0xb00809160245809,0x2412090d810581b,0x2416090482c1204,0x28320a0c0240809,0x64141b05220142d,0x28140a05828120a,0x28160a06028140a,0xb430881683c140c,0x6430e00c8653818,0x6012180c024321b,0x1c140d0c02c140a,0xb5102d0382c1a0a,0x3bc5a091682c5a1b,0x29f02d1682c140a,0x6c12081682c140b,0x6c160a0506c121b,0x341607050341407,0x2c16090502c1209,0x2812090502c160b,0x3014090503c140c,0x24120a03824120a,0x20100916824140d,0x29f4f9048b4120a,0x1c1209050341209,0x601609050241209,0x291e0a16828300a,0x2414090506c141b,0x28160a0503c140a,0x60301816860302d,0x2430180c061c21b,0x28300a0c0241209,0xb4362d0d8b43018,0x2814f0168245a09,0x6c1209048245a0b,0x24121b0d828360a,0x30080b04824120a,0x10180b1b810160b,0x3452070201c520d,0x101004058114204,0x34080d1601c080b,0x24080b0582c0e2c,0x24008290c8645209,0x24581e0f0b00890,0x2c080b0482d880b,0xa4082914810080b,0xb1c62971489a49f,0xa40809148605333,0x105804160100829,0x1008f102024080b,0x10122c0d8b0080b,0x2c160902010582c,0x2c1209]) n84_cfg n84_l7 n84_len7 rfl (by decide +kernel)
def n84_d8 : List (List Nat) := (n84_d8_0 ++ n84_d8_1)
theorem n84_l8 : LevelN true n84_T 8 n84_d8 := (LevelN_append n84_l8_0 n84_l8_1)
def n84_x8 := toC16 n84_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_len8 : 24 = n84_d8.length := by decide +kernel
def n84_d9_0 : List (List Nat) := [[w113,w132,w171,w205,w225,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l9_0 : LevelN true n84_T 9 n84_d9_0 :=
  levelStep_fast (nl := 24) (nx := n84_x8) (hintWords 256 8 [0xae0808ad08c4ab08,0xb2b1b0af10acc310,0x808080837373737,0x10b508b4cbb33308,0x8b808cf08b608cd,0xba08b908100810a0,0x1008bebd08bcbb08,0xbfa910d010b710ce,0xc2c1c0]) n84_cfg n84_l8 n84_len8 rfl (by decide +kernel)
def n84_d9 : List (List Nat) := n84_d9_0
theorem n84_l9 : LevelN true n84_T 9 n84_d9 := n84_l9_0
def n84_x9 := toC16 n84_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_len9 : 1 = n84_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_L : LowN true n84_R n84_T 10 :=
  lowSearch n84_B n84_l9 (by decide +kernel)


def raw : Nat := 1084798963898251976
def wit : Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.not, [0]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [3, 1]⟩, ⟨.not, [10]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [13, 8]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [16, 12]⟩], 17⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 12 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n84_T) (V := 12) (p0 := 16) (p1 := 17) (p2 := 19) (p3 := 55)
    (by decide +kernel) (by decide +kernel) n84_B n84_L h hlt

end PEqualNP.Outside.V_meta_128046__k12

theorem PEqualNP.Outside.V_meta_128046__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084798963898251976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084798963898251976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128046__k12.upper, PEqualNP.Outside.V_meta_128046__k12.lower⟩
