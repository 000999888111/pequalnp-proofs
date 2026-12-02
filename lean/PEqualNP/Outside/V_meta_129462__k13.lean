import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129462__k13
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
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
abbrev BitStream := Nat × Nat × List Nat
def bsRefill (s : BitStream) : BitStream :=
  if 28 ≤ s.2.1 then s else
    match s.2.2 with
    | [] => s
    | w :: ws => (s.1 + (w <<< s.2.1), s.2.1 + 63, ws)
def bsAdv (s : BitStream) (n : Nat) : BitStream := (s.1 >>> n, s.2.1 - n, s.2.2)
def rdSt1 (words : List (List Nat)) (width : Nat) : Nat → BitStream → List Nat → List Nat × BitStream
  | 0, st, acc => (acc.reverse, st)
  | n + 1, st, acc =>
    let s := bsRefill st
    let word := get16D words (s.1 &&& ((1 <<< width) - 1))
    rdSt1 words width n (bsAdv s width) (word :: acc)
def maskWords : List Nat → Nat → List Nat
  | [], _ => []
  | a :: as, mask => if mask % 2 = 1 then a :: maskWords as (mask >>> 1) else maskWords as (mask >>> 1)
def insertWord (v : Nat) : List Nat → List Nat
  | [] => [v]
  | w :: ws => if Nat.ble v w then v :: w :: ws else w :: insertWord v ws
def mergeWords : List Nat → List Nat → List Nat
  | [], tail => tail
  | v :: vs, tail => insertWord v (mergeWords vs tail)
def rdSts (roots : List Nat) (words : List (List Nat)) (width nw : Nat) : Nat → BitStream → List (List Nat)
  | 0, _ => []
  | n + 1, st =>
    let s := bsRefill st
    let used := maskWords roots s.1
    let p := rdSt1 words width ((s.1 >>> nw) &&& 15) (bsAdv s (nw + 4)) []
    mergeWords used p.1 :: rdSts roots words width nw n p.2
def decStates (roots : List Nat) (words : List (List Nat)) (width n : Nat) (data : List Nat) : List (List Nat) :=
  rdSts roots words width roots.length n (0, 0, data)


def wBank : List (List Nat) := [[0xffff000000000000,0xff000000ff000000,0xffaaaaaaffaaaaaa,0xffffffffcccccccc,0xffffaaaaaaaaaaaa,0xffffcccccccccccc,0xffccffccffccffcc,0xf0f00000f0f00000,0x3300330033003300,0xf0f0f0f0c0c0c0c0,0xf000f000f000f000,0xff00cc00ff00cc00,0xcc00cc00cc00cc00,0xffccccccffcccccc,0xfffff0f0f0f0f0f0,0xf0f0f0f0f0f0],[0xff00ff00cc00cc00,0xff00cc00cc00cc00,0xc0c0c0c0c0c0c0c,0xff00ff00,0xf0f0f0f0,0x3333000033330000,0xf0f0f0f0c0c0c0c,0xf000f000f000f00,0xffff0000,0xff00ff00ff00,0xaa88aa88aa88aa88,0xffaaeeaaffaaeeaa,0xffff0000ff000000,0xff00ff0000000000,0xfcfcfcfcfcfcfcfc,0xcccccccccccc],[0xff000000ff0000,0xfffff0f000000000,0xffffaaaaffaaaaaa,0x3333333300000000,0xffffff00000000,0xffff00000000,0xffff0000cccc0000,0xc0c0c0c0c0c0c0c0,0xffffccccffffcccc,0xcccccccc,0x3030303030303030,0xffcc0000ffcc0000,0xffff000000ff0000,0xf3f3f0f0f3f3f0f0,0xffffffffffaaaaaa,0xc0c0f0f0c0c0f0f0],[0x5544554455445544,0xcc00cc00cc00cc,0xf000f000f000f0,0xff00ff00cc00cc,0xffffeeeeeeeeeeee,0xfff0f0f0fff0f0f0,0xfffffcfccccccccc,0xfffffffff0f0f0f0,0xffffffffff00ff00,0xfff0ff00fff0ff00,0xffffff00cccccc,0xf0f0f000f0f0f0,0xff000f000f000f00,0xfffff0f0fffff0f0,0xcccccc00cccccc,0x3300000033000000],[0xffaaeeaaeeaaeeaa,0xeaeaeaeaeaeaeaea,0xffffffff0f000f00,0xffffffffff000000,0xfaaafaaafaaafaaa,0xfffffafaaaaaaaaa,0x330033003300,0xffffff00ff00ff00,0xffff000033330000,0xf0f00000f0f0000,0xffffffff0c0c0c0c,0xff000000ff00,0xfff0fff0fff0fff0,0xf0f00000f0f0,0xf0c0f0c0f0c0f0c0,0xf00ff000f00ff00],[0xfcccfcccfcccfccc,0xff33ff00cc00cc,0xccffffffcccccccc,0xbbaaaaaabbaaaaaa,0xffcccccccccccccc,0xeeaaeeaaeeaaeeaa,0xf0f0f0f000000000,0xaaa0aaa0aaa0aaa,0xff0f0000ff0f0000,0x3322222233222222,0xffff0000cccc,0xffffffffc0c0c0c0,0xfcfcfcfccccccccc,0xfafafafaaaaaaaaa,0xffccffcccccccccc,0xf0cffcc0f0cffcc],[0x5050505050505050,0xffffcc00cc00cc00,0xff00ff000f000f00,0xffffffffcc00cc00,0xffaaaaaaaaaaaaaa,0xff0000ffff0000,0xccffccffcccccccc,0xf0f0f0f00000000,0xcccc0000cccc0000,0xf0000000f00000,0xfffff0f0c0c0c0c0,0x3f003f003f003f00,0xf300f300f300f300,0xffeeeeeeffeeeeee,0x3330333033303330,0xff00000000000000],[0x30003000300030,0xccffccccccffcccc,0xccddddddcccccccc,0xff000033ff0000,0xccc0ccc0ccc0ccc0,0xff000f00ff000f00,0xffffffffff00cc00,0xff00330033003300,0xffff0c0c0c0c0c0c,0xcc00cc00ff00ff00,0xff00ff00000000,0x5500550055005500,0xffaaffaaffaaffaa,0x30f0f00030f0f0,0xfcfcccccfcfccccc,0xf0000000f0000000],[0xff0c0c0cff0c0c0c,0xffff333300000000,0xf0f0f000f0f0f000,0xf0c00000f0c00000,0x33000000330000,0xa0a0a0a0a0a0a0a0,0xff00fc00cc00cc00,0xfff0f0f0,0xff00aa00aa00aa,0xffeaeaeaffeaeaea,0xffffffffffcccccc,0xffff330033003300,0xff00bb00bb00bb00,0xffffffff00cccccc,0xffffeeaaeeaaeeaa,0xffff000033000000],[0xfffafafafffafafa,0xf0f0c0c0c0c0c0c,0xfffffafafafafafa,0xffffccccffcccccc,0xf3f0f0f0f3f0f0f0,0x33330000,0xff000000,0xfa88fa88fa88fa88,0x3030000030300000,0xcfccffcccfccffcc,0xfcccccccfccccccc,0xf00ff00ff00,0xff000000ff330000,0xff000000ffcccccc,0xff000000fff0f0f0,0xff00ffffcc00cccc],[0x444444444444,0xfcfffcffcccccccc,0xffff0f000f000f00,0xffc0c0c0ffc0c0c0,0xaaaaaaaaffaaaaaa,0xcccc0000cccc,0xcccccccc00000000,0xffcf0000ffcf0000,0xaa00aa00aa00aa00,0x5555000055550000,0xaa00aa00aa00aa,0xffffffaaaaaa,0xf3f2f2f2f3f2f2f2,0x505050505050,0xff00ccccffcccccc,0xfffffefeeeeeeeee],[0xf0a0a0a0f0a0a0a,0xffaaaaaaeeaaaaaa,0xffffeaeaeaeaeaea,0xcc888888cc888888,0xff00aa00aa00aa00,0xffffaaaabbaaaaaa,0xffffffffffaaeeaa,0xffff0000ffaa0000,0xfffafafaffaaaaaa,0xffffccccccffcccc,0xffffccffcccccccc,0xffaaaaaa,0xffcccccc,0xf0f000f0f0f0,0xfffffcfcfcfcfcfc,0xc0c0c0ccccccccc],[0xff000000cc000000,0x3300330000000000,0xff00ff0033003300,0xc0f0f0f0c0f0f0f0,0xbbbbaaaaaaaaaaaa,0xf0fff0ff00000000,0xffff00ff00000000,0xf0000000f000000,0xccccccccffccffcc,0x3333000000000000,0xffffffffffff0000,0xf544f544f544f544,0xccc0ccc0ccc0ccc,0x5577000055770000,0xaa00ff00aa00ff00,0xaaaaaa00aaaaaa],[0x8a8a8a8a8a8a8a8a,0xff00ff00aa00aa,0xfafaeaeaeaeaeaea,0xaaaaffaaaaaa,0x3332323233323232,0xccc8c8c8ccc8c8c8,0xff00aa00bb00aa00,0xff00ff00ff00aa00,0xffff0000cccccccc,0xfff0ccc0ccc0ccc0,0xfff0fff0,0xf0f0c0c0c0c0c0c0,0x5555444444444444,0x44444400444444,0x50505000505050,0xffffff00f0f0f0],[0xf3f3f3f3c0c0c0c0,0xffffc0c0c0c0c0c0,0x3333333333003300,0xff003300ff003300,0xccccccccffcccccc,0xf3f30000f3f30000,0xff00aa00ff00aa00,0xff330000ff330000,0xffff00000f0f0000,0xffff0000f0f00000,0xfff00000fff00000,0xffffffff00cc00cc,0xffffffff00ff0000,0xfff0f0f0f0f0f0f0,0xf000f00ff00ff00,0xff00ff000000ff00],[0xccccffccccccffcc,0x33ff000033ff0000,0x3f3f00003f3f0000,0xcc000000cc000000,0xff00ff00ff000000,0xf3f3f3f3f0f0f0f0,0xfc00cc00fc00cc,0xf3f03300f3f03300,0xff30ff00ff30ff00,0x22002200220022,0xf000f0f0f000f0f0,0xff550000ff550000,0xff55ff00ff55ff00,0xbabababababababa,0xfff00000fff0000,0x2222222222222222],[0xaaaa0000aaaa0000,0xccff0000ccff0000,0xeeeeeeeeeeeeeeee,0xf3f2f2f2f3e2e2e2,0x33aa22aa33aa22aa,0xc0d0d0d0c0c0c0c,0x3322222233323232,0xc0d0d0d0c0c0c0c0,0xfffafafa,0x55555500444444,0xc4c4c4c0c4c4c4c,0xfffff0f000f0f0f0,0x3333333333222222,0x33ff22aa22aa22aa,0x3f2a2a2a3f2a2a2a,0xff00cc00ff33cc00],[0xc0c0d0d0c0d0d0d0,0xc0d0d0d0c0d0d0d0,0xcc00cc44cc44cc44,0xff00af00af00af00,0xff00ee00ee00ee00,0xff00fa00fa00fa00,0xff00ee00ff00ee00,0xffaaaaaafffafafa,0xffbbbbbbffaaaaaa,0xffffffff00444444,0xffffffff0f0a0a0a,0xffffffff33222222,0xffffffffcc888888,0xfffffffff0a0a0a0,0xffffffffffeeeeee,0xf0fff0faf0faf0fa],[0xffff0f0f0c0c0c0c,0xfcecececfcececec,0xfcfcececfcececec,0xffaafeaaeeaaeeaa,0xfffaeeeaeeeaeeea,0xffffccc0ccc0ccc0,0x303030303030,0x505000505050,0x55555500000000,0xcccccccccccccc,0xf0f0f0f0f0f0f0,0xff000000ff003300,0xfff0f000fff0f0,0xfffff0f0ccccc0c0,0xccccccc0ccccccc,0x3333222233222222],[0x3333330033003300,0x33cccccc33cccccc,0xff00cccccc00cccc,0xfff0f0f0ff000000,0xf0f0f0f0f3f3f0f0,0xbbbbaaaabbaaaaaa,0xccffcceecceeccee,0xf0a0a0a0f0a0a0a0,0xf0f0a0a0f0a0a0a0,0xffaaaaaabbaaaaaa,0xffffffff00f0f0f0,0xffffeeeeffeeeeee,0xffffffaaffaaffaa,0x55550000,0xf0fff0f0f0fff0f0,0x33ff33ff00000000],[0x3f3f3f3f00000000,0xffccffcc,0xcc00ff00ff00,0xff00cc00cc00cc,0xff00cc00ff00cc,0x300030003000300,0x303030300000000,0xf0f0000ffff0000,0xf0f0c0c0f0f0c0c,0x3300000033330000,0xccccffffcccccccc,0x33003300ff00ff00,0x3300ff003300ff00,0x3333000033000000,0xcccc0000ffff0000,0x3333330033333300],[0x3333333333330000,0xcc00ff00cc00ff00,0xf0f0ffff00000000,0xf0ff0000f0ff0000,0xf0fff0ffc0ccc0cc,0xff00000033000000,0xff000000ff00ff00,0xff0cff0c0c0c0c0c,0xffccffccffcccccc,0xffccffcc00000000,0xfff0fff0ccc0ccc0,0xffffffffcccc0000,0xffffcccc00000000,0xffffff0000000000,0xfffff0f0f3f3f0f0,0xcfcfcccccfcfcccc],[0xf3f0f3f0f3f0f3f0,0xafaaaaaaafaaaaaa,0x33003300,0xf0f0f0f0fff0fff0,0xfffff0f0,0xfff0fff0f0f0f0f0,0xffffff00ffffff00,0xffffffff0000cccc,0xff00f000ff00f00,0x55aa55aa55aa55aa,0xaa888888aa888888,0xaa88aaaaaa88aaaa,0xaa88ffccaa88ffcc,0xaa8aaa8aaa8aaa8a,0xeeccffcceeccffcc,0xfccc0000fccc0000],[0xffdd0000ffdd0000,0xaabaaabaaabaaaba,0xaabbaaaaaabbaaaa,0x3000300030003000,0x55ff000055ff0000,0xc0f0c0f0c0f0c0f0,0xccfcccfcccfcccfc,0xddccddccddccddcc,0xeecceecceecceecc,0xffeeffeeffeeffee,0xff000000bb000000,0xff004444ff444444,0xff00af00ff00af00,0xffff505000505050,0xf3e2e2e2f3e2e2e2,0xff00eeaaeeaaeeaa],[0xffbbeeaaeeaaeeaa,0xffffeeeaeeeaeeea,0xffeeeeee,0x110011001100,0x333033303330,0xaaaaaaaaaaaa,0xf0f0c0f0f0f0,0xffffffffaaaaaaaa,0xf0f0f3f3f0f0,0xffff0000aaaa,0x44444444444444,0x55505000555050,0x55555500505050,0xaa22aa22aa22aa,0xffcccc00cccccc,0xffffff000c0c0c],[0xffffffff000000,0xc0c4c4c4c4c4c4c,0xc0f0c0f0c0c0c0c,0xcffffff0c0c0c0c,0xf003f003f003f00,0xf0a0a0affaaaaaa,0xf0c0c0c0c0c0c0c,0xff0f0f00ff0f0f0,0xfff0ccc0ccc0ccc,0x3333332233223322,0x3f3f0c0c0c0c0c0c,0x3f3f2a2a2a2a2a2a,0x5500440044004400,0x5500550044004400,0xaaffaaaabbffaaaa,0xc0c0f0f0c0f0f0f0],[0xc0c0f0f0f3f3f0f0,0xc0f0f0f0c0c0f0f0,0xc0f3f0f0c0f3f0f0,0xffaaffaaeeaaeeaa,0xfffff0f000fff0f0,0xff0c0c0c0c0c0c0c,0xffff0c0c0cff0c0c,0xffffc0c0c0ffc0c0,0xf3f3f0f0c0c0c0c0,0xf3f3f0f0c0c0f0f0,0xfffffcfc0c0c0c0c,0xfffff0f0c0c0f0f0,0xf000f300f300f300,0xf0f0f0f0c0c0f0f0,0xf0ffc0ccc0ccc0cc,0xf3c0c0c0f3c0c0c0],[0xfafafafafafafafa,0xfcfcccccfccccccc,0xff00cf00cf00cf00,0xff00fc00fc00fc00,0xffcfcccccccccccc,0xff0fcc0ccc0ccc0c,0xff33cc00cc00cc00,0xffccccccfccccccc,0xffff0000ffcc0000,0xffffcccccccfcccc,0xffffccccfccccccc,0xfafafafafffafafa,0xaaaaaaaaffaaeeaa,0xafaaaaaaffaaaaaa,0xbbaaaaaaffaaaaaa,0xbfaaaaaabfaaaaaa],[0xc0c0d0d0d0d0d0d0,0xcc888888cccccccc,0xccccccccffeeeeee,0xeeaaaaaaffaaaaaa,0xeeaaeeaaffaaeeaa,0xf000f050f050f050,0xfaaaaaaaffaaaaaa,0xfafaaaaafaaaaaaa,0xfbaaaaaafbaaaaaa,0xffaaffffffaaaaaa,0xff000000ff550000,0xffafaaaaaaaaaaaa,0xffeeeeeeeeeeeeee,0xfffafafafafafafa,0xffaaaaaaafaaaaaa,0xffaaaaaafaaaaaaa],[0xffaaaaaaffeeeeee,0xffaeaeaeffaeaeae,0xffafafafffaaaaaa,0xffeeeeeecccccccc,0xffeeeeeeffaaaaaa,0xffff000000550000,0xffffffff00505050,0xffcceecceecceecc,0xffffaaaabbbbaaaa,0xffff0000bbbb0000,0xffffaaaaeeeeaaaa,0xffffaaaaeeeeeeee,0xffffaeaeaeaeaeae,0xffffafaaafaaafaa,0xffffbbaabbaabbaa,0xfffffaaafaaafaaa],[0xffffaaaaafaaaaaa,0xffffaaaaeaeaaaaa,0xffffaaaaeeaaaaaa,0xffffaaaafaaaaaaa,0xff00ff44ff44ff44,0xfbfbfafaaaaaaaaa,0xf3f3f2f2f2f2f2f2,0xfcfcecececececec,0x33303330,0xf3f3f0f0,0xff000f00,0xff00cc00,0xff0f0000,0xc0ccccccccc,0x3300ff00ff00,0x550055005500],[0xcccccc00cccc,0xccccff00ffcc,0xf000ff00ff00,0xf0f0f000f0f0,0xf0f0ff00fff0,0xff003300ff00,0xffccffccffcc,0xfff0fff0fff0,0xffffff00ff00,0xffffffff0000,0x33000033330000,0xff0000f0ff0000,0xff0000f0fff0f0,0xff00fff0f0f0f0,0xff00ffff00ff00,0x500050055005500],[0xc000c00ff00ff00,0xc0c0c0cff0cff0c,0xc0c0f0f0c0c0c0c,0xf000000ff000000,0xf000000ff00ff00,0xf0f0a0a0a0a0a0a,0xf0f0f0ff0f0f0f0,0xf0f0f0fff00ff00,0x3300000033003300,0x33000000ff000000,0x33000000ff00ff00,0x3300330033000000,0x3330333000000000,0x3333000000330000,0x3333222222222222,0x3333333300330000],[0x3333333303000300,0x3333333333000000,0x33333333cccccccc,0x33ff000000ff0000,0x33ff333300ff0000,0x33ff33ff00cc00cc,0x3f0000003f000000,0x3f333f330f000f00,0xc000c000ff00ff00,0xc0c0c0c0ffc0ffc0,0xcc000000ff000000,0xcc000000ff00ff00,0xcc00cc00ff00cc00,0xcc00ff00ff00ff00,0xccc0ccc0fff0fff0,0xcccc0000ffcc0000],[0xcccc0000ffccff00,0xccccccccff00ff00,0xccccccccfffcfffc,0xccccffccffccffcc,0xf0000000ff000000,0xf0000000ff00ff00,0xf0f00000f0000000,0xf0ff000000ff0000,0xf0fff0f000ff0000,0xf3000000f3000000,0xff0000000f000000,0xff000000f0000000,0xff00ffffff000000,0xffcc00ccffcc00cc,0xffffffffff000f00,0xff00ff000c000c00],[0xff00ff000f000000,0xff00ff0033000000,0xff00ff00c000c000,0xff00ff00cc000000,0xffffff00ffffcc00,0xff00ff00cc00ff00,0xff00ff00cccccccc,0xff00ff00f0000000,0xff0f000000000000,0xff0f0f0fff000000,0xff333333ff000000,0xffc0ffc0c0c0c0c0,0xffcc0000cccc0000,0xffcc0000ffccffcc,0xffccccccff000000,0xffccccccffccffcc],[0xffccff00cccc0000,0xffccffccccccffcc,0xffccffccffcc0000,0xffccffffcccccccc,0xfffcfffccccccccc,0xffff0000000f0000,0xffff000000330000,0xffff000000cc0000,0xffff000000f00000,0xfffff0f0f0fff0f0,0xffff00000c0c0000,0xffff00000f000000,0xffff0000c0c00000,0xffff0000cc000000,0xffff0000ccff0000,0xffff0000f0000000],[0xffff0000ff00ff00,0xffff00cc00cc00cc,0xffff00f000f000f0,0xffff00ffcccc00cc,0xffff0f0fff000f00,0xffffcccc00ff00cc,0xffffccccff00cc00,0xfffff0f000ff00f0,0xffffff00cccccc00,0xffffffcccccccccc,0xf0f0f0f0f3f0f3f0,0xf3f3f0f000000000,0xf3f3f0f0f0f0f0f0,0xcfcfcccccccccccc,0xffff3333cccc0000,0xffffffccffccffcc],[0xafafaaaaaaaaaaaa,0xcccc888888888888,0xeeaaaaaaeeaaaaaa,0xf0f0a0a0a0a0a0a0,0xfaaaaaaafaaaaaaa,0xfffafffaffaaffaa,0xffaaaaaa00000000,0xf000f00,0xf0f0000,0xcccccccc00cc00cc,0xf0f0f0f000f000f0,0xffff0000ffffff00,0xffffcccc,0xffffff00,0x330000003300,0xffff0000ff00],[0xcc00cccccccccc,0xf000f0f0f0f0f0,0x303000003030000,0xf000f0000000000,0xf0c0f0c0f0c0f0c,0xf0f000000000000,0xf0f0f000f0f0f00,0xf0f0f0f0f000f00,0xf0f0f0f0f0f0000,0xf0fffff00000000,0xfff0fff00000000,0x33330000ffff0000,0x3333303033333030,0xff33ff33ff00ff00,0x3333333330303030,0x3333ffff00000000],[0xcc00cc00cccccccc,0xccccccccffffcccc,0xccccffff00000000,0xccffccff00000000,0xcf00cf00cf00cf00,0xcfcccfcccfcccfcc,0xcfcf0000cfcf0000,0xcfcfcfcf00000000,0xcfcfcfcfcccccccc,0xf000f000ff00ff00,0xf000ff00f000ff00,0xf0f00000ffff0000,0xf0f0f0f0fffff0f0,0xf0f0fff0f0f0fff0,0xf0f0fffff0f0f0f0,0xf0fff0fff0f0f0f0],[0xf3f3f3f300000000,0xff000000ffff0000,0xff00f000ff00f000,0xff00ff00f000f000,0xff00ffff00000000,0xff0fff0f00000000,0xff33ff3300000000,0xfff0fff000000000,0xffff0f0f00000000,0xffffffff0000f0f0,0xffffffff0000ff00,0xffffffff00f000f0,0xffffffff0f0f0000,0xffffffff30303030,0xffffffff33003300,0xffffffff33330000],[0xfffffffff000f000,0xfffffffff0f00000,0xfffffffffcfcfcfc,0xffff0000ffffcccc,0xffff00f0ffff00f0,0xff00fff0ff00fff0]]
def xRoots6 : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def n0_T : Nat := 0x6666666666666666
def n0_R : List Nat := [0,1]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[],[0]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t := mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,4]
def n0_QM : List Nat := [1,8]
def n0_C16 := toC16 n0_t.cuts
def n0_K16 := toC16 (n0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 3 2 2 4 5 0xf n0_PM n0_QM n0_C16 n0_K16 := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_P : List (List Nat) := [[0]]
def n0_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def n0_d2_0 := decStates n0_I wBank 10 1 [3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2_0 : LevelN true n0_T 2 n0_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n0_P 0 []) n0_cfg (LevelN_nil true n0_T 1) rfl rfl (by decide +kernel)
def n0_d2 : List (List Nat) := n0_d2_0
theorem n0_l2 : LevelN true n0_T 2 n0_d2 := n0_l2_0
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 3 := lowSearch n0_B n0_l2 (by decide +kernel)

def n1_T : Nat := 0x1a1a1a1a1a1a1a1a
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := [(0x3333333333333333,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by
  simp only [n1_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n1_B n0_B n0_L (by decide +kernel)
def n1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t := mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [2,8,0x10]
def n1_QM : List Nat := [1,4,0x20,0x40,0x80]
def n1_C16 := toC16 n1_t.cuts
def n1_K16 := toC16 (n1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 1 1 31 3 5 32 0x421 0x7fff n1_PM n1_QM n1_C16 n1_K16 := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_P : List (List Nat) := [[0]]
def n1_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n1_d3_0 := decStates n1_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3_0 : LevelN true n1_T 3 n1_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n1_P 2 [0x1e0]) n1_cfg (LevelN_nil true n1_T 2) rfl rfl (by decide +kernel)
def n1_d3 : List (List Nat) := n1_d3_0
theorem n1_l3 : LevelN true n1_T 3 n1_d3 := n1_l3_0
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 4 := lowSearch n1_B n1_l3 (by decide +kernel)

def n2_T : Nat := 0x2828282828282828
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by
  simp only [n2_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n2_B n0_B n0_L (by decide +kernel)
def n2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t := mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [8,0x20]
def n2_QM : List Nat := [1,2,4,0x10,0x40,0x80]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 1 1 63 2 6 64 0x41 0xfff n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_P : List (List Nat) := [[0]]
def n2_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n2_d3_0 := decStates n2_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_0 : LevelN true n2_T 3 n2_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n2_P 2 [0x1e0]) n2_cfg (LevelN_nil true n2_T 2) rfl rfl (by decide +kernel)
def n2_d3 : List (List Nat) := n2_d3_0
theorem n2_l3 : LevelN true n2_T 3 n2_d3 := n2_l3_0
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 := lowSearch n2_B n2_l3 (by decide +kernel)

def n3_T : Nat := 0x2c2c2c2c2c2c2c2c
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n3_B n0_B n0_L (by decide +kernel)
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t := mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [4,8,0x20]
def n3_QM : List Nat := [1,2,0x10,0x40,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 1 1 31 3 5 32 0x421 0x7fff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_P : List (List Nat) := [[0]]
def n3_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n3_d3_0 := decStates n3_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n3_P 2 [0x1e0]) n3_cfg (LevelN_nil true n3_T 2) rfl rfl (by decide +kernel)
def n3_d3 : List (List Nat) := n3_d3_0
theorem n3_l3 : LevelN true n3_T 3 n3_d3 := n3_l3_0
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 4 := lowSearch n3_B n3_l3 (by decide +kernel)

def n4_T : Nat := 0x2e2e2e2e2e2e2e2e
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t := mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,4,8,0x20]
def n4_QM : List Nat := [1,0x10,0x40,0x80]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 15 4 4 16 0x1111 0xffff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_P : List (List Nat) := [[0]]
def n4_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n4_d2_0 := decStates n4_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2_0 : LevelN true n4_T 2 n4_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n4_P 0 []) n4_cfg (LevelN_nil true n4_T 1) rfl rfl (by decide +kernel)
def n4_d2 : List (List Nat) := n4_d2_0
theorem n4_l2 : LevelN true n4_T 2 n4_d2 := n4_l2_0
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 3 := lowSearch n4_B n4_l2 (by decide +kernel)

def n5_T : Nat := 0x3e3e3e3e3e3e3e3e
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := [(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by
  simp only [n5_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n5_B n0_B n0_L (by decide +kernel)
def n5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t := mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,4,8,0x10,0x20]
def n5_QM : List Nat := [1,0x40,0x80]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 1 1 7 5 3 8 0x1249 0x7fff n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_P : List (List Nat) := [[0]]
def n5_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n5_d3_0 := decStates n5_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3_0 : LevelN true n5_T 3 n5_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n5_P 2 [0x1e0]) n5_cfg (LevelN_nil true n5_T 2) rfl rfl (by decide +kernel)
def n5_d3 : List (List Nat) := n5_d3_0
theorem n5_l3 : LevelN true n5_T 3 n5_d3 := n5_l3_0
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 4 := lowSearch n5_B n5_l3 (by decide +kernel)

def n6_T : Nat := 0x6a6a6a6a6a6a6a6a
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by
  simp only [n6_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n6_B n0_B n0_L (by decide +kernel)
def n6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t := mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,8,0x20,0x40]
def n6_QM : List Nat := [1,4,0x10,0x80]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 1 1 15 4 4 16 0x1111 0xffff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_P : List (List Nat) := [[0]]
def n6_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n6_d3_0 := decStates n6_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n6_P 2 [0x2e0]) n6_cfg (LevelN_nil true n6_T 2) rfl rfl (by decide +kernel)
def n6_d3 : List (List Nat) := n6_d3_0
theorem n6_l3 : LevelN true n6_T 3 n6_d3 := n6_l3_0
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 := lowSearch n6_B n6_l3 (by decide +kernel)

def n7_T : Nat := 0xacacacacacacacac
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t := mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [4,8,0x20,0x80]
def n7_QM : List Nat := [1,2,0x10,0x40]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 0 15 4 4 16 0x1111 0xffff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_P : List (List Nat) := [[0]]
def n7_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n7_d2_0 := decStates n7_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l2_0 : LevelN true n7_T 2 n7_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n7_P 0 []) n7_cfg (LevelN_nil true n7_T 1) rfl rfl (by decide +kernel)
def n7_d2 : List (List Nat) := n7_d2_0
theorem n7_l2 : LevelN true n7_T 2 n7_d2 := n7_l2_0
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 3 := lowSearch n7_B n7_l2 (by decide +kernel)

def n10_T : Nat := 0x2ee02ee02ee02ee
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t := mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200]
def n10_QM : List Nat := [1,0x10,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_P : List (List Nat) := [[0]]
def n10_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n10_d3_0 := decStates n10_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3_0 : LevelN true n10_T 3 n10_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n10_P 0 []) n10_cfg (LevelN_nil true n10_T 2) rfl rfl (by decide +kernel)
def n10_d3 : List (List Nat) := n10_d3_0
theorem n10_l3 : LevelN true n10_T 3 n10_d3 := n10_l3_0
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 4 := lowSearch n10_B n10_l3 (by decide +kernel)

def n11_T : Nat := 0x3ee03ee03ee03ee
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by
  simp only [n11_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n11_B n5_B n5_L (by decide +kernel)
def n11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t := mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x100,0x200]
def n11_QM : List Nat := [1,0x10,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_P : List (List Nat) := [[0]]
def n11_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n11_d4_0 := decStates n11_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l4_0 : LevelN true n11_T 4 n11_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n11_P 2 [0x5e0]) n11_cfg (LevelN_nil true n11_T 3) rfl rfl (by decide +kernel)
def n11_d4 : List (List Nat) := n11_d4_0
theorem n11_l4 : LevelN true n11_T 4 n11_d4 := n11_l4_0
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 5 := lowSearch n11_B n11_l4 (by decide +kernel)

def n12_T : Nat := 0xab80ab80ab80ab8
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xff00ff00ff00ff,3,[0,2,1],false),(0x2222222222222222,3,[2,3],false)]
set_option maxHeartbeats 0 in
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n12_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 1) n12_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n12_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 1) n12_B n0_B n0_L (by decide +kernel)
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[]],[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t := mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [8,0x10,0x20,0x80,0x200,0x800]
def n12_QM : List Nat := [1,2,4,0x40,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_P : List (List Nat) := [[0,1,2,4,3,5,6]]
def n12_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n12_d3_0 := decStates n12_I wBank 10 2 [0x181a2c0183225]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_0 : LevelN true n12_T 3 n12_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n12_P 0 []) n12_cfg (LevelN_nil true n12_T 2) rfl rfl (by decide +kernel)
def n12_d3 : List (List Nat) := n12_d3_0
theorem n12_l3 : LevelN true n12_T 3 n12_d3 := n12_l3_0
def n12_x3 := toC16 n12_d3
set_option maxHeartbeats 0 in
theorem n12_len3 : 2 = n12_d3.length := by decide +kernel
def n12_d4_0 := decStates n12_I wBank 10 3 [0x61d1307c321f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l4_0 : LevelN true n12_T 4 n12_d4_0 := levelStep_fast (nl := 2) (nx := n12_x3) (decHints n12_P 9 [0x3245423]) n12_cfg n12_l3 n12_len3 rfl (by decide +kernel)
def n12_d4 : List (List Nat) := n12_d4_0
theorem n12_l4 : LevelN true n12_T 4 n12_d4 := n12_l4_0
def n12_x4 := toC16 n12_d4
set_option maxHeartbeats 0 in
theorem n12_len4 : 3 = n12_d4.length := by decide +kernel
def n12_d5_0 := decStates n12_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l5_0 : LevelN true n12_T 5 n12_d5_0 := levelStep_fast (nl := 3) (nx := n12_x4) (decHints n12_P 14 [0x35200063e05e11e0,2]) n12_cfg n12_l4 n12_len4 rfl (by decide +kernel)
def n12_d5 : List (List Nat) := n12_d5_0
theorem n12_l5 : LevelN true n12_T 5 n12_d5 := n12_l5_0
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 6 := lowSearch n12_B n12_l5 (by decide +kernel)

def n13_T : Nat := 0xaea0aea0aea0aea
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t := mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x800]
def n13_QM : List Nat := [1,4,0x10,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_P : List (List Nat) := [[0]]
def n13_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n13_d3_0 := decStates n13_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3_0 : LevelN true n13_T 3 n13_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n13_P 0 []) n13_cfg (LevelN_nil true n13_T 2) rfl rfl (by decide +kernel)
def n13_d3 : List (List Nat) := n13_d3_0
theorem n13_l3 : LevelN true n13_T 3 n13_d3 := n13_l3_0
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 4 := lowSearch n13_B n13_l3 (by decide +kernel)

def n14_T : Nat := 0xafe0afe0afe0afe
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t := mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x800]
def n14_QM : List Nat := [1,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_P : List (List Nat) := [[0]]
def n14_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n14_d3_0 := decStates n14_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3_0 : LevelN true n14_T 3 n14_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n14_P 0 []) n14_cfg (LevelN_nil true n14_T 2) rfl rfl (by decide +kernel)
def n14_d3 : List (List Nat) := n14_d3_0
theorem n14_l3 : LevelN true n14_T 3 n14_d3 := n14_l3_0
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 4 := lowSearch n14_B n14_l3 (by decide +kernel)

def n15_T : Nat := 0xbf80bf80bf80bf8
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := [(0x5555555555555555,4,[2,1,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,3,[0,3,1],false),(0xcccccccccccccccc,3,[0,2,3],false),(0x1111111111111111,3,[2,3],false)]
set_option maxHeartbeats 0 in
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n15_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 1) n15_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n15_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 2) n15_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n15_B n0_B n0_L (by decide +kernel)
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[]],[3,4,5,6,7,8,9,11],[0,1,2,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t := mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [8,0x10,0x20,0x40,0x80,0x100,0x200,0x800]
def n15_QM : List Nat := [1,2,4,0x400,0x1000,0x2000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_P : List (List Nat) := [[0,2,3,4,1,7,6,5]]
def n15_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n15_d4_0 := decStates n15_I wBank 10 3 [0x1e1d1307c171f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4_0 : LevelN true n15_T 4 n15_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n15_P 6 [0x212211]) n15_cfg (LevelN_nil true n15_T 3) rfl rfl (by decide +kernel)
def n15_d4 : List (List Nat) := n15_d4_0
theorem n15_l4 : LevelN true n15_T 4 n15_d4 := n15_l4_0
def n15_x4 := toC16 n15_d4
set_option maxHeartbeats 0 in
theorem n15_len4 : 3 = n15_d4.length := by decide +kernel
def n15_d5_0 := decStates n15_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l5_0 : LevelN true n15_T 5 n15_d5_0 := levelStep_fast (nl := 3) (nx := n15_x4) (decHints n15_P 22 [0x1335214e040042e0,0x71612323]) n15_cfg n15_l4 n15_len4 rfl (by decide +kernel)
def n15_d5 : List (List Nat) := n15_d5_0
theorem n15_l5 : LevelN true n15_T 5 n15_d5 := n15_l5_0
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 6 := lowSearch n15_B n15_l5 (by decide +kernel)

def n16_T : Nat := 0xefa0efa0efa0efa
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 2) n16_B n5_B n5_L (by decide +kernel)
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t := mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800]
def n16_QM : List Nat := [1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_P : List (List Nat) := [[0]]
def n16_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n16_d4_0 := decStates n16_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4_0 : LevelN true n16_T 4 n16_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n16_P 2 [0x5e0]) n16_cfg (LevelN_nil true n16_T 3) rfl rfl (by decide +kernel)
def n16_d4 : List (List Nat) := n16_d4_0
theorem n16_l4 : LevelN true n16_T 4 n16_d4 := n16_l4_0
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 5 := lowSearch n16_B n16_l4 (by decide +kernel)

def n17_T : Nat := 0xefe0efe0efe0efe
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := [(0x3333333333333333,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n17_B n4_B n4_L (by decide +kernel)
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[],[0]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t := mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800]
def n17_QM : List Nat := [1,0x100,0x1000,0x2000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_P : List (List Nat) := [[0]]
def n17_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n17_d3_0 := decStates n17_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n17_P 1 [0]) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_d3 : List (List Nat) := n17_d3_0
theorem n17_l3 : LevelN true n17_T 3 n17_d3 := n17_l3_0
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 4 := lowSearch n17_B n17_l3 (by decide +kernel)

def n20_T : Nat := 0x2ce02ce02ce02ce0
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[2,1,3],false),(0x4444444444444444,3,[2,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n20_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 1) n20_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 2) n20_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 8) n20_B n3_B n3_L (by decide +kernel)
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t := mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [0x20,0x40,0x80,0x400,0x800,0x2000]
def n20_QM : List Nat := [1,2,4,8,0x10,0x100,0x200,0x1000,0x4000,0x8000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_P : List (List Nat) := [[0,2,3,1]]
def n20_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n20_d5_0 := decStates n20_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l5_0 : LevelN true n20_T 5 n20_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n20_P 12 [0x1e27e11e035e0300]) n20_cfg (LevelN_nil true n20_T 4) rfl rfl (by decide +kernel)
def n20_d5 : List (List Nat) := n20_d5_0
theorem n20_l5 : LevelN true n20_T 5 n20_d5 := n20_l5_0
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 6 := lowSearch n20_B n20_l5 (by decide +kernel)

def n21_T : Nat := 0x2eea2eea2eea2eea
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 2) n21_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n21_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 8) n21_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 4) n21_B n4_B n4_L (by decide +kernel)
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[],[2]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t := mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x400,0x800,0x2000]
def n21_QM : List Nat := [1,4,0x10,0x100,0x1000,0x4000,0x8000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_P : List (List Nat) := [[0,1,2,4,3]]
def n21_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n21_d4_0 := decStates n21_I wBank 10 1 [0xa1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4_0 : LevelN true n21_T 4 n21_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n21_P 1 [2]) n21_cfg (LevelN_nil true n21_T 3) rfl rfl (by decide +kernel)
def n21_d4 : List (List Nat) := n21_d4_0
theorem n21_l4 : LevelN true n21_T 4 n21_d4 := n21_l4_0
def n21_x4 := toC16 n21_d4
set_option maxHeartbeats 0 in
theorem n21_len4 : 1 = n21_d4.length := by decide +kernel
def n21_d5_0 := decStates n21_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l5_0 : LevelN true n21_T 5 n21_d5_0 := levelStep_fast (nl := 1) (nx := n21_x4) (decHints n21_P 10 [0x42239e05e11e0]) n21_cfg n21_l4 n21_len4 rfl (by decide +kernel)
def n21_d5 : List (List Nat) := n21_d5_0
theorem n21_l5 : LevelN true n21_T 5 n21_d5 := n21_l5_0
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 6 := lowSearch n21_B n21_l5 (by decide +kernel)

def n22_T : Nat := 0x3eee3eee3eee3eee
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n22_B n5_B n5_L (by decide +kernel)
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[],[2]],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t := mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n22_QM : List Nat := [1,0x10,0x100,0x4000,0x8000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_P : List (List Nat) := [[0]]
def n22_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n22_d4_0 := decStates n22_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4_0 : LevelN true n22_T 4 n22_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n22_P 2 [0x4e0]) n22_cfg (LevelN_nil true n22_T 3) rfl rfl (by decide +kernel)
def n22_d4 : List (List Nat) := n22_d4_0
theorem n22_l4 : LevelN true n22_T 4 n22_d4 := n22_l4_0
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 5 := lowSearch n22_B n22_l4 (by decide +kernel)

def n23_T : Nat := 0xaac0aac0aac0aac0
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n23_B n7_B n7_L (by decide +kernel)
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[],[1]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t := mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [0x40,0x80,0x200,0x800,0x2000,0x8000]
def n23_QM : List Nat := [1,2,4,8,0x10,0x20,0x100,0x400,0x1000,0x4000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_P : List (List Nat) := [[0]]
def n23_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n23_d3_0 := decStates n23_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_0 : LevelN true n23_T 3 n23_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n23_P 1 [0]) n23_cfg (LevelN_nil true n23_T 2) rfl rfl (by decide +kernel)
def n23_d3 : List (List Nat) := n23_d3_0
theorem n23_l3 : LevelN true n23_T 3 n23_d3 := n23_l3_0
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 4 := lowSearch n23_B n23_l3 (by decide +kernel)

def n27_T : Nat := 0xaefcaefcaefcaefc
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := [(0x5555555555555555,3,[1,2,3],false),(0x3333333333333333,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 0) n27_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n27_B n7_B n7_L (by decide +kernel)
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t := mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x8000]
def n27_QM : List Nat := [1,2,0x100,0x1000,0x4000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 2 2 31 11 5 32 0x4210842108421 0x7fffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_P : List (List Nat) := [[0,2,3,1]]
def n27_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n27_d3_0 := decStates n27_I wBank 10 2 [0x78747b1e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_0 : LevelN true n27_T 3 n27_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n27_P 0 []) n27_cfg (LevelN_nil true n27_T 2) rfl rfl (by decide +kernel)
def n27_d3 : List (List Nat) := n27_d3_0
theorem n27_l3 : LevelN true n27_T 3 n27_d3 := n27_l3_0
def n27_x3 := toC16 n27_d3
set_option maxHeartbeats 0 in
theorem n27_len3 : 2 = n27_d3.length := by decide +kernel
def n27_d4_0 := decStates n27_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_0 : LevelN true n27_T 4 n27_d4_0 := levelStep_fast (nl := 2) (nx := n27_x3) (decHints n27_P 4 [0x3210]) n27_cfg n27_l3 n27_len3 rfl (by decide +kernel)
def n27_d4 : List (List Nat) := n27_d4_0
theorem n27_l4 : LevelN true n27_T 4 n27_d4 := n27_l4_0
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 5 := lowSearch n27_B n27_l4 (by decide +kernel)

def n28_T : Nat := 0xeac8eac8eac8eac8
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := []
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by simp [n28_Z]
def n28_C : List (Nat × List (Nat × Nat × Nat)) := []
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[],[0,2]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t := mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [8,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n28_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x400,0x1000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_P : List (List Nat) := [[0]]
def n28_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n28_d3_0 := decStates n28_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3_0 : LevelN true n28_T 3 n28_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n28_P 0 []) n28_cfg (LevelN_nil true n28_T 2) rfl rfl (by decide +kernel)
def n28_d3 : List (List Nat) := n28_d3_0
theorem n28_l3 : LevelN true n28_T 3 n28_d3 := n28_l3_0
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 4 := lowSearch n28_B n28_l3 (by decide +kernel)

def n29_T : Nat := 0x2eeaea002eeaea
def n29_R : List Nat := [0,1,2,3,4]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,17,25),(4,2,18)]
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := [(0xff00ff00ff00ff,6,[0,1,2,4],false)]
set_option maxHeartbeats 0 in
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n29_B n21_B n21_L (by decide +kernel)
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[]],[1,3,5,6,7,9,11,13,14,15,17,18,19,21],[0,2,4,8,10,12,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t := mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000]
def n29_QM : List Nat := [1,4,0x10,0x100,0x400,0x1000,0x10000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 1 1 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_P : List (List Nat) := [[0]]
def n29_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n29_d6_0 := decStates n29_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l6_0 : LevelN true n29_T 6 n29_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n29_P 2 [0x1afe0]) n29_cfg (LevelN_nil true n29_T 5) rfl rfl (by decide +kernel)
def n29_d6 : List (List Nat) := n29_d6_0
theorem n29_l6 : LevelN true n29_T 6 n29_d6 := n29_l6_0
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 7 := lowSearch n29_B n29_l6 (by decide +kernel)

def n30_T : Nat := 0xaeafac00aeafac
def n30_R : List Nat := [0,1,2,3,4]
def n30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,1,17)]
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := [(0x3333333333333333,6,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n30_B n12_B n12_L (by decide +kernel)
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[]],[2,3,5,7,8,9,10,11,13,15,17,18,19,21,23],[0,1,4,6,12,14,16,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t := mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [4,8,0x20,0x80,0x100,0x200,0x400,0x800,0x2000,0x8000,0x20000,0x40000,0x80000,0x200000,0x800000]
def n30_QM : List Nat := [1,2,0x10,0x40,0x1000,0x4000,0x10000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 1 1 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_P : List (List Nat) := [[0]]
def n30_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n30_d6_0 := decStates n30_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6_0 : LevelN true n30_T 6 n30_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n30_P 2 [0x1afe0]) n30_cfg (LevelN_nil true n30_T 5) rfl rfl (by decide +kernel)
def n30_d6 : List (List Nat) := n30_d6_0
theorem n30_l6 : LevelN true n30_T 6 n30_d6 := n30_l6_0
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 7 := lowSearch n30_B n30_l6 (by decide +kernel)

def n31_T : Nat := 0xaeffee00aeffee
def n31_R : List Nat := [0,1,2,3,4]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,18,22),(3,0,8),(4,6,22)]
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := [(0x5555555555555555,4,[1,3,2,4],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0x303030303030303,3,[0,3,4],false)]
set_option maxHeartbeats 0 in
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n31_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 0) n31_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 4) n31_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 0) n31_B n4_B n4_L (by decide +kernel)
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[]],[1,2,3,5,6,7,8,9,10,11,12,13,14,15,17,18,19,21,23],[0,4,16,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t := mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x800000]
def n31_QM : List Nat := [1,0x10,0x10000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 4 4 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_P : List (List Nat) := [[0,1,2,5,4,3]]
def n31_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n31_d4_0 := decStates n31_I wBank 10 2 [0x7c1f00c3d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4_0 : LevelN true n31_T 4 n31_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n31_P 0 []) n31_cfg (LevelN_nil true n31_T 3) rfl rfl (by decide +kernel)
def n31_d4 : List (List Nat) := n31_d4_0
theorem n31_l4 : LevelN true n31_T 4 n31_d4 := n31_l4_0
def n31_x4 := toC16 n31_d4
set_option maxHeartbeats 0 in
theorem n31_len4 : 2 = n31_d4.length := by decide +kernel
def n31_d5_0 := decStates n31_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5_0 : LevelN true n31_T 5 n31_d5_0 := levelStep_fast (nl := 2) (nx := n31_x4) (decHints n31_P 12 [0x21125421031e0]) n31_cfg n31_l4 n31_len4 rfl (by decide +kernel)
def n31_d5 : List (List Nat) := n31_d5_0
theorem n31_l5 : LevelN true n31_T 5 n31_d5 := n31_l5_0
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 6 := lowSearch n31_B n31_l5 (by decide +kernel)

def n32_T : Nat := 0xafffec00afffec
def n32_R : List Nat := [0,1,2,3,4]
def n32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,0,16)]
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := [(0x3333333333333333,6,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n32_B n15_B n15_L (by decide +kernel)
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[]],[2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,23],[0,1,4,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t := mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [4,8,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x200000,0x800000]
def n32_QM : List Nat := [1,2,0x10,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 1 1 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_P : List (List Nat) := [[0]]
def n32_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n32_d6_0 := decStates n32_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_0 : LevelN true n32_T 6 n32_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n32_P 2 [0x20fe0]) n32_cfg (LevelN_nil true n32_T 5) rfl rfl (by decide +kernel)
def n32_d6 : List (List Nat) := n32_d6_0
theorem n32_l6 : LevelN true n32_T 6 n32_d6 := n32_l6_0
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 7 := lowSearch n32_B n32_l6 (by decide +kernel)

def n34_T : Nat := 0xab8fa880ab8fa88
def n34_R : List Nat := [0,1,2,3,4]
def n34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,1,9),(4,4,20)]
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := [(0x3333333333333333,6,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0x3300330033003300,3,[0,2,4],false),(0x1111111111111111,4,[2,3,4],false),(0x2222000022220000,3,[2,3],false),(0x2222222222222222,4,[3,2,4],false),(0xff000000ff0000,3,[0,2,1],false),(0xcc00cc00cc00cc00,3,[0,2,4],false),(0xff00ff00ff00ff,4,[0,2,4,1],false),(0xf000f000f000f0,3,[0,4,1],false),(0x1010101010101010,3,[3,4],false),(0xc0c0c0c0c0c0c0c0,3,[0,3,4],false),(0xffff0000ffff,4,[3,0,1,2],false),(0x2020202020202020,3,[3,4],false)]
set_option maxHeartbeats 0 in
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n34_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 4) n34_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 16) n34_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 8) n34_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n34_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 17) n34_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 1) n34_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 16) n34_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 10) n34_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n34_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 4) n34_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 4) n34_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 6) n34_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n34_B n28_B n28_L (by decide +kernel)
  · exact mkSlice (w := 5) n34_B n0_B n0_L (by decide +kernel)
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(1,[(3,2,3)]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(1,[(1,1,2)]),(2,[(1,1,3)]),(14,[]),(2,[(2,2,3)]),(2,[(1,1,3),(0,0,4)]),(1,[(1,2,3)]),(2,[(1,2,3)]),(2,[(2,2,3),(1,1,3)])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[[]],[3,7,9,11,12,13,14,15,19,20,21,23,25,27],[0,1,2,4,5,6,8,10,16,17,18,22,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t := mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [8,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x800000,0x2000000,0x8000000]
def n34_QM : List Nat := [1,2,4,0x10,0x20,0x40,0x100,0x400,0x10000,0x20000,0x40000,0x400000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 23 23 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_P : List (List Nat) := [[12,13,4,15,0,1,5,3,2,6,16,7,17,10,11,14],[9,19,8,20,30,24,25,26,32,28,34,33,31,23,27,29],[42,53,73,37,38,39,40,44,65,49,75,71,74,72,36,35],[47,66,41,45,51,82,54,59,68,69,46,79,80,76,70,103],[63,77,43,50,52,78,56,55,57,62,67,81,64,48,61,60],[58,113,114,133,117,88,145,90,89,97,107,111,128,129,115,130],[131,134,137,104,86,142,87,148,121,105,83,85,92,94,93,95],[96,99,98,100,101,102,136,141,109,127,110,108,112,116,119,118],[138,139,135,140,91,144,146,106,143,147,123,124,125,122,126,84],[149,150,21,120,152,153,151,132,22,18]]
def n34_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n34_d3_0 := decStates n34_I wBank 10 12 [0x687d3812e050e070,0x200070687d340140,0x38ae800184401c69,0x50602fa00062080,0x3906050348001c,0x1a38056038140d20,0xcb01c0a4014e050,0x200625c070290003,0x625c073]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3_0 : LevelN true n34_T 3 n34_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n34_P 2 [0x1e0]) n34_cfg (LevelN_nil true n34_T 2) rfl rfl (by decide +kernel)
def n34_d3 : List (List Nat) := n34_d3_0
theorem n34_l3 : LevelN true n34_T 3 n34_d3 := n34_l3_0
def n34_x3 := toC16 n34_d3
set_option maxHeartbeats 0 in
theorem n34_len3 : 12 = n34_d3.length := by decide +kernel
def n34_d4_0 := decStates n34_I wBank 10 60 [0x40e0030142b8e090,0x1100a1c120050343,0x50fa710687d2e00c,0x4080c038fa690180,0x21a5021c80e05062,0x4401c693500c0381,0x4191d04e06832380,0x574109e7b11c2b06,0x715cd41c80e050,0x40601c0a15d0041,0x9e630e407028cc4,0x60fc0509e6302898,0xc05f2e00e180be6,0x50be8101c0a17cc6,0x389c2f9a40601c0,0x1180d21c80eb418c,0x826807180d20393,0x4182000601c0a0c1,0xe05060900180702,0xe815834669b0060,0x1c0a069100303467,0x18070281a4000c0,0x51d00601c0a06920,0x39060d1b02b0281,0x71381a341060d170,0xd1b0071381a3c00,0x23194e0d1702b01c,0x7801c0a319ee0381,0x6052040702899309,0x403814810180720,0x722800e05204062,0x2902030560381481,0x180a388720300e0,0x520850208073494e,0x2200e6a0e44401c0,0x308803814800e4,0x17028e803196051d,0x6681404401cd0031,0x38031965c0184401,0xc4b9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4_0 : LevelN true n34_T 4 n34_d4_0 := levelStep_fast (nl := 12) (nx := n34_x3) (decHints n34_P 103 [0xb2c002c1c1010102,0x1b03ccbcbbbabbba,0xeb1eb000b3cdb0,0xfb71eb110100db,0xab19b114c101000c,0x1cbb9b11014cbb9b,0xc39b3c4c030b0b11,0xc0db000c1e0cb0b1,0xfb06cb0b0601b0c2,0xfb000]) n34_cfg n34_l3 n34_len3 rfl (by decide +kernel)
def n34_d4 : List (List Nat) := n34_d4_0
theorem n34_l4 : LevelN true n34_T 4 n34_d4 := n34_l4_0
def n34_x4 := toC16 n34_d4
set_option maxHeartbeats 0 in
theorem n34_len4 : 60 = n34_d4.length := by decide +kernel
def n34_d5_0 := decStates n34_I wBank 10 131 [0x684d3600c1809a6c,0xe05c0acf92e80c0,0x747e03014381c41a,0x3442174061f4ba3,0x340d33cba0d1085c,0x40189b4071a4313,0x44da03814189a407,0x1c601a4d61c80e1,0x38d26d01c0a1a4d6,0x3a00c18064740180,0x6028323880c0d064,0x191d406138323880,0x32d82a1d93c060ac,0x7b13c070ec964287,0x73500c038406d01c,0x6028573a00e050a,0x2030ae5c140572e0,0x1813c9e03814661a,0x63009e6b0544f279,0x4f2780e0509e6301,0x22f8fc0717c9e3f0,0x617cba0300e2f9b,0x4151c40702898358,0x38038140418c0602,0x40702815358340a9,0xe301ac071fc6035,0x4f80300e301a4390,0x18a80c0f8030343d,0x605c0181a0c0f80,0x40e803014181f01a,0x18070c0d8030141,0x8607c018070c0f8,0x2e00c158607c0180,0x40181a2a4f803060,0x319a5d0181a334f,0x17001340bcb48f8,0x338aa0690a5d018d,0x58345d0356a2e80c,0xac1a2f0020d1782,0x5034740180a068f8,0x68d8270345c0180,0x401807068f80300e,0x158347c01801068f,0x6068b8158345c018,0x32d85d0196b2e00,0x31f87f2780cb6970,0x38146b20807028d,0x2358fc038146b140,0x3901c0a3580c0381,0x6051cc0601c0a318,0x661c80e0518c0601,0x4073e8961c80e051,0x560389c5b01c4e25,0x4f701c9e1c904039,0x3a039324d3e00727,0x2b70f4991e80e4c9,0x7028d22800e051a,0x47101807028c2030,0xc15814750180702,0x832e80c039066d0,0x1c7901807138d203,0x4da4d00e4d018071,0x340d01c9a0305603,0xa0b797439018073,0xc5d018fb2e9343d,0xfc2aae003174a70,0xcb9170065c4b803,0x7028d4031fa5c0,0x8051d04401c9422,0x442e0a022170061,3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l5_0 : LevelN true n34_T 5 n34_d5_0 := levelStep_fast (nl := 60) (nx := n34_x4) (decHints n34_P 976 [0x6b116b1011106116,0xf10111016b102e10,0x2d133404e1ab7150,0x34b51011ab102cbb,0x6b17111619eb3ccb,0x2b0b003b0b771e1,0x661e061b03300033,0x660064c3b0b4c00,0x2179b0b0b9b1c8b8,0xb11102120172e101,0xb2b0b71e310c1e1d,0x3311db101e300772,0x4b3b3b885566900c,0xb0b33fb10b5003b,0x8c0b000b0061b0,0xf01b00b4d000b3d,0xb02c02b0b0002b6,0x221e001f2e21e08c,0x1b00033000302b0b,0x4ac00b9c00661e06,0x50b16d10b0005d08,0xb0bacbc1e0b8b0b5,0x3a5170f581fbbc00,0xdc6601b5c38dcc7d,0x3354340411ac160b,0x101101101001b015,0x1220101b111f5533,0x1666b5b1e122171,0x606aa3306021f066,0x21229220060060,0x710001f1e0276922,0xe1017101b1060fec,0xd11610161180f9d1,0xd5c1101e180fec17,0x96c7221e1226b669,0x1002797290f196c7,0x96c991b1b222e122,0x2ad1125b219a61b,0x1710010a0f0bd771,0xf11c0fb0f1ab2e10,0x1cd21211101011d0,0x11141f31f1db71e,0x1c0fbd1151f16b10,0xfb0f1cd101141f1e,0x6b96b1761e0f6b31,0xbe0fcbcd0cd0f90f,0x16b224e121177226,0x222e129492222e12,0x8b0b80bdd67c3d60,0x611bc16531301b5,0xb7b4c0dfc01001b,0x10301101001b0110,0x11070f110111010,0xb119ced004d1d101,0x1e50b0b660b0bfd7,0x8803013301100b4b,0x4b0111f58b0b8855,0xb03115d11156dc0,0x44110b0b116d0b11,0xb00f0b1b1e1443e1,0xbed33000b7c001b0,0x60b10f0b6303330,0x33aaecbd1b01b,0x20f1b0000b9b0d0b,0x1c0f01b01b01b8c0,0x9b0bdd0b80f1b1,0xdb0f0b0bcc11f0f0,0x1e0b0070b1b01b09,0xc3d0f10b130f3311,0x61cdf0feb51f30f3,0x3331333aa1141f10,0xb21f1a3a31f108d1,0xeb30f3e0f0310b10,0x4113a0d0310baa61,0x61b71b772d50f774,0x173e129103e12044,0xb000f0b1b0224e10,0xb1b1b20f0b1b1b61,0x1b0b1d1e01c660,0x3e6010f606060606,0x2b0006660b1cfc0b,0xb1bbb1b0b2b1e01b,0xb1b0a0f1b1b20f0,0xf60e1b0900e1b00f,0x66000ad096610]) n34_cfg n34_l4 n34_len4 rfl (by decide +kernel)
def n34_d5 : List (List Nat) := n34_d5_0
theorem n34_l5 : LevelN true n34_T 5 n34_d5 := n34_l5_0
def n34_x5 := toC16 n34_d5
set_option maxHeartbeats 0 in
theorem n34_len5 : 131 = n34_d5.length := by decide +kernel
def n34_d6_0 := decStates n34_I wBank 10 126 [0x3c081349e1889a4d,0x4ba0309a4d0184d2,0xc38174701f80c7c,0x45e018842e9083f0,0x2a2e8025517c7b2a,0x4189740133cbe031,0xa0c4ba100625d0c,0x2038625d01c31268,0x4f0043e2e8021897,0xc8ae348fc071a4,0x306457028322d81,0x7018322a80c19174,0x809e428405f0ec7,0x30405d004202780e,0x174571f0142b9780,0x3cbe0389e4f028cc,0x4ba7f0fc4f1f80e2,0xe4c13d731f80c7f,0x45f0282a2d9303f0,0x3f1f80c15174010a,0x6038104f028082b8,0x5f018082e80e0417,0x52780e0a93c0a054,0x3012c06054ba0082,0x61ecba030c05d01c,0x30605e018302e80,0x4974060c0b8180f8,0x17cd01f2e83f018a,0x20ba0310a5d00485,0x19c3f1f0a82f00c5,0x7806068bc030345d,0x1002e80c0d1701a1,0x11faec3f5d47e03,0x71f80e3f93c711fa,0x38145b01c0a258f,0x70180a2f8a00517c,0x1387e7d0fc06028a,0x78fc0397c7e01c9e,0x17c0601c9e0080e4,0x1cbe1c80e4f01807,0x4be3f0fc501f8720,0x303f018012f81a00,0x41597cfc1f9f63f1,0x1c8fc0d1f8563f01,0x32045d5e07abb8f4,0x180a2e8a0051740,0x680c2717406028aa,0xf40601cba0300e4,0x18012e81a0097450,0xc15974061f0ba0,0xc3d5e4062e81a3d,0x3e1100a2f1fa3e0,0x11]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l6_0 : LevelN true n34_T 6 n34_d6_0 := levelStep_fast (nl := 131) (nx := n34_x5) (decHints n34_P 3564 [0x89e039e01e6068e0,0x1551331010116186,0xa8a832ea11011101,0x11e3610110100110,0xa105353331110010,0x60601e35ea3a31e,0xf220007e32c611ab,0x4faa212972133240,0x90121bb224e1222a,0x4b8810131112211,0x1b4f912333703331,0xfaa13300131c4f21,0x31333c7311cb10d4,0x511122119912102e,0xa7a1aa7a17a17115,0x133182f211e4f912,0xa2e11c19ba1aa671,0x22292f92aaa1a717,0xe25b600272200297,0xa2faa24214720331,0x2967221e07271e20,0x200331e04042db6,0xe07003b767000720,0x7279277a1e74742,0x3067776fb67770b0,0x20291b0200330003,0x7000b662b0007000,0x6ce0302fe04d0b00,0x41e04d03b0c3d3b0,0x64e02021e031e040,0x661e00b002b772b0,0x66a6aa666fb663b0,0x76663b03b02b9292,0x9292666aaa676677,0x667776663b03b02b,0xb4b3b3b011006607,0xcac8c7b8b4b91f7,0x7b9c3b4b4b3b7b4b,0x3b7770b741142792,0x1174410777b7b1e7,0x7554557711553310,0x75c7772b002b2b0b,0x4554374031440557,0x111e31101001104,0x3372792333551101,0x71b0703baa743343,0x3b0033373335c737,0x34035c3071b073b7,0x17d01e33b73b7433,0x370f31b01b0bc1b1,0x11429921d5f1cc7e,0x53b573b85582b2b4,0x2b8de5f0e3bfd3b5,0x71b21e3b5d4b3b2b,0x5550b7b011006602,0xf7b0b5550b7b3b2b,0x4b2b88fbec668891,0x4880b7770b0b2b4b,0x792883b2b7772b88,0x67a74aa4aa0b3372,0xa7aaa777aec70b77,0x20290f2b020091b0,0x2b0002b009d2b1e0,0xf0b002b000b2b0b,0x7e04e26c04fe2008,0x330003300b2b0b2b,0x700020291b021e0,0xd0b007000b662b00,0xb1f4f13b0066000b,0x550b5880b8b3b003,0xb3bc0fcdd0f0e3b8,0xb3b3b4b3b3b0b0b3,0x5587005f0b3b51f0,0x24b3b0b0b4b2b588,0x8442b115f12b4299,0x552b882b52b2b855,0xb3b3b2bb0f0b2b2b,0x7411429920b0e2b0,0xb0b2b2b58850b55,0x221332442b2b0b7b,0x9aa2912212292297,0x11901216444e1222,0x10b881011133122,0x11011100111b01e1,0x11101103b125f16,0x12111fc0f4b1601,0x10012b172e122119,0x550064b1115b1101,0x1b0005b070047404,0x510dc5b1045b4000,0x124184b0101b2f65,0x1144a1f211c2f0,0x120aa15353351013,0x33355133dc5b3120,0x1611551aa1219244,0x1454543310111617,0xb11711041401b155,0xd2f13310101116d0,0x60111010115514b1,0x88171713116d0b11,0x2e41331217260b4b,0x55b6161443e17aa1,0x880101dd84b14129,0x6161155110454541,0x4b88010414011061,0x4746464b881ddb0f,0x4b65b644b4666776,0x671113312192888d,0xf12448a8aa8161a,0x58a81a5b44a1e12f,0x67e06008083e055,0xf8c30fed0000dae,0xaa9011907093233d,0x2330d63339033320,0x26aa92e21b339772,0x1662260e1b92d727,0x6aa92224491b3391,0x1fc1d29777c9111b,0x1172260e1b969612,0x7111972721e12227,0x219121616226e171,0x12121e9227991199,0x1711b1212192ad12,0x1b119767616611b6,0x696940ffc1d7c779,0xf2e1bc7160f20f,0x6710f99712c61a0f,0x991b339aa16101f7,0x2f119c1f2b97b1f7,0xa0e1baaa29f2fa2e,0x8905504224288222,0xfe262b0020b1e298,0x10010104e2a1f04,0xf1b21b25b66b2f10,0x21b2723233fd52d1,0x1b223331baa21b21,0xa2992920332e21e3,0x6221e07c222720ba,0x222792f727220226,0x135f12b428822200,0x92882991b551b449,0x6660e1b99c1f2b99,0xfaa2929442033222,0xd22122d272021203,0xf223e0f2f26b2fc1,0x2e21212912e29b13,0xb123f226e1212121,0x5e240f22005fe216,0xf100100100100f0f,0xd2d272021276b733,0xf43f45f26b2adfc1,0x1cb11e1f117d7153,0xf2221ab6b173f63f,0x16b1a3f93f76b783,0x621262720332aa1c,0x1222a0002aaa62a2,0x1887455411431402,0x1e130212111701e,0x1117188745541441,0xb5571177a4147292,0x72127764b1148840,0x474884155117711a,0x3b01b3b60771114,0x3b0b3f3b10ed3b6,0x3b3b7b0e3b4bf1f1,0xe3b4b0b0b3b3b5d,0x14922b292b920b0b,0xb2b2b142b4c3f2b,0xb3b0b0e2b3b2b4b,0x65f55f61b2e02b2b,0xb001b01b061b80f0,0xbbd0e3fd3f01b001,0x61f02f011f0f3f00,0xf0b6d0b4d022f12f,0x14f0b5559c80b804,0xb60b651f0b9c32f,0xb5b0b0b1b01b0006,0xb00b0b42f0b71f5,0x80b0b5578880bdd0,0xb550b7724f0b880b,0x54135b310001b1e0,0x314341b02953d3f7,0x11002f757301005b,0x14043041101001b0,0x37101011dc312e3,0x923361f71f351351,0x770b0b5b7b141492,0x70b550b52b0b5885,0x12101e0b91f0b7b7,0x1031333134333402,0x34f3731884b54453,0x101011001013344f,0x5858cdf1f101604e,0x41010121f13b1f3f,0x4b5b60606658856,0x83b3b103b054f3b1,0xb774b577b53b53b8,0x80b0b55d0e3b53b3,0x1b10110100301108,0xa111001011e31010,0x361f02f341f114b3,0x460105353544f133,0xf31f114b1aa00141,0xf8b1884ba534f71,0x5f10103d64f60603,0xf8b0e3b4b3b4b8b7,0x85885f88b8b32f14,0x24f2b74b4b7b58b5,0x11058854b4b75f58,0x101030111e302120,0x884b544533434310,0x8110102e10212011,0x5511712b1115b484,0x7844ba16665b5414,0x27865ba614a4633f,0xb4b5b14143b3b929,0x8583b3b53b52b0b0,0x242a2f2282821e75,0x7778780050502224,0x477b1f7782829722,0x7761b5751b71b141,0xa14a46623f288276,0xaaa46a9292661a81,0xa4b5eb54b1aaa1a4,0x92126116a17a4848,0x51511ea1116a61e1,0x779272a44a4848a1,0x75858787778b1414,0x78557774b7778b8b,0x9292021299219258,0x9192424191e19292,0xe616611b611b11b1,0x1002e242406fe21,0x440b662b10010010,0x2122212213321222,0xb0442e1aa2122122,0x1b90f2b095f2b1,0xb2b0b2b3340032b,0xe3e3f0b332b335b3,0x96c2b2a5f2b92302,0x333720f43f1b01b0,0x35c71e30baa2b000,0xb2b003312f0b373,0x31b9d0b5f1b00b2b,0x1b060f1b1153f01e,0x2b0b2b00035c31b0,0x22f42f3333c1e30b,0x10921210b152f2e3,0x33344141e3111e1f,0x13370f73331aa81f,0x1b0103362f74f33,0x3f01b01b00d2e31b,0x64f3b3a3a0f1b117,0x2f33e0f11c5f3bac,0x1e362f3e322f1,0xbaa000f63f639292,0xf1181f2b772b3a1,0xe374f3342f0b3335,0xa72fecaa3b003aa1,0x1b01b01b1101e31a,0x84f3404de31b01b0,0xb62b0b2b0b2b10b1,0x466aaa3b13b12b6d,0x2924ba2baaa6aa2b,0xb33b32b10f83f669,0xa66a7666aaa3b3b2,0x777972721b97a7aa,0x761e261b3731b71b,0xf13f92927aa64214,0xfcc52f01fbba3f93,0x664a4aa72f34c381,0xb611d1f11ea1aa7a,0x2b1ea61194f65b62,0x6a43ea54fa2e13b1,0x3111ad1912125ea4,0x721e31aa64e21131,0xe31eaad92140f292,0x2102011025ea444d,0x102c2f1212125e02,0xe610010010101212,0xe1b91b095f2b1b01,0x1b2b1b1bb5f2b1,0xb02b1b00b662b002,0x9093e00e1b55f0b1,0x9099090990a5f90,0x66065f61b601b01b,0x1e61e900099960]) n34_cfg n34_l5 n34_len5 rfl (by decide +kernel)
def n34_d6 : List (List Nat) := n34_d6_0
theorem n34_l6 : LevelN true n34_T 6 n34_d6 := n34_l6_0
def n34_x6 := toC16 n34_d6
set_option maxHeartbeats 0 in
theorem n34_len6 : 126 = n34_d6.length := by decide +kernel
def n34_d7_0 := decStates n34_I wBank 10 23 [0x7e188f4aa1f89a2f,0x21f9fe3f0807e190,0x1807e0a8fc081f85,0x7c851f9523f1ec7e,0x43f4087e800fca81,0x8fc071f80e2f02,0xc3d0187e3e0fc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7_0 : LevelN true n34_T 7 n34_d7_0 := levelStep_fast (nl := 126) (nx := n34_x6) (decHints n34_P 1318 [0x1e51e01e85855e8,0xab2c0cbbb01e5606,0x2522242e241e21e5,0xf4f2828222922025,0xe2fb7e2db6e203e2,0x4b1f9e47670c9e04,0x9c9292929202023e,0x67d02c60acbc03d0,0xf740209791b208c6,0xcc71e5fd540eb763,0x1e51e025f3b8783b,0x1e51b01b01b00700,0x8d73d0ec21f5d70,0x3b73b8e5fd55b05b,0x93f74720b9796277,0xf0b5750bcc7479b7,0xb69d766786c1e8d3,0x5b77b71e86770b67,0xb770b1e878c7bd77,0x1e42e86c2e890f80,0x2292220252522242,0x4424449282822292,0x5e4e0f4402e49e24,0x221e610010010106,0x54b2f20201b4f000,0xc100eb10050f11e4,0x21e5401e4008180d,0xdd2e454440202020,0x5b66f0f7e56d54e4,0x1b1f47c422919722,0xd144473f1515150f,0x2121e483f78187e,0x4e47c4e492929272,0x610d2d18d7130f2b,0x229199227672b1ab,0x6ed1615151dc1484,0x20212464e4669b16,0x83e460f3e41e8929,0xf2e8fc815b11d444,0x5421e0425551e820,0x8080900090009052,0x202022e5251e200,0x20200200f021e502,0x991e62e5a0f63e50,0x944929922f999429,0x989992221b950509,0x9220202922292698,0xf9202029292db229,0x601b01b929299210,0xe9428881e606601b,0xf9991b9505099421,0x202e282813f99905,0x9202022e82892920,0x801b01b1e899203f,0x2542e2425555e81b,0x282221b2221b2225,0x1e56e23e51e21b28,0x66a1f7e54e2d1f22,0x41e242f22241e29d,0x8222922025252224,0xfbe294f9e292f282,0x880b662b9e04e2c1,0x20252522242e2428,0x3e89e28286222622,0x81e01e8222e1f4e2,0x449e22e421e45e80,0x5252224e452f3e42,0x8282229222922202,0x1e6100100101092,0xf20c2fe4f91b22e,0x1b001e591bb0fc,0x44fc4f401b01b01b,0xf2b4d0f4054fc5f,0x81f04ff1f06d2e55,0xd00b030f2b9c062f,0xb80b40f2b1e5fd51,0xf1e5fd1e531f0b82,0xb2b0b2b2e582fe2,0xb0a0f2e51b01b2e0,0x1e511f002f01b01,0x3f5850dac0b3f71f,0xe582f551f70f24fa,0x62e596209622e01,0xf14f401b2e808606,0xf32f01e5dc4b4034,0x85fc2e8082dbc072,0xcc4b12f91f40f4b5,0x886e5e2f1e541fcd,0xf1e690f2e861f855,0x9624d9622b63b6a1,0xf0f63b61e860c62b,0x46d4f64fe3f85f46,0xd684fd2f6ed2b45c,0x3b40f2b20f2e82b7,0xb3b3b2b52b80f3b5,0x26c4e86c5e861f82,0x92294f2201b2902e,0x2c3f72020292922e,0x1b92929742974279,0x1b65097501b9070,0x8987697676222066,0x3244e0f452f44497,0x9143f23f22927203,0x4449aa2f2fad9922,0x47c447c5e4dd4443,0x304ff1f60f444a44,0xf53eb153f3f135d7,0xd2f4443bba371f32,0x9b18a8a35f15f7aa,0xfbc3fc1f00f33d1f,0x1f3ca4f53f33f10f,0xf81f03faae1f45f0,0x34c374f3ec21f362,0x4f4443cba3b3f72f,0x1caaa2fbdaa8]) n34_cfg n34_l6 n34_len6 rfl (by decide +kernel)
def n34_d7 : List (List Nat) := n34_d7_0
theorem n34_l7 : LevelN true n34_T 7 n34_d7 := n34_l7_0
def n34_x7 := toC16 n34_d7
set_option maxHeartbeats 0 in
theorem n34_len7 : 23 = n34_d7.length := by decide +kernel
def n34_d8_0 := decStates n34_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l8_0 : LevelN true n34_T 8 n34_d8_0 := levelStep_fast (nl := 23) (nx := n34_x7) (decHints n34_P 44 [0xf3ddb554d4eb9c4,0x4c454fb888c0cab7,0xc1c4849bbb48dcc4,0x5c52c85bc7d5cb5a,0x3c88]) n34_cfg n34_l7 n34_len7 rfl (by decide +kernel)
def n34_d8 : List (List Nat) := n34_d8_0
theorem n34_l8 : LevelN true n34_T 8 n34_d8 := n34_l8_0
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 9 := lowSearch n34_B n34_l8 (by decide +kernel)

def n37_T : Nat := 0xaaeceeecaaeceeec
def n37_R : List Nat := [0,1,2,3,4]
def n37_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,10,26)]
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
def n37_Z : List SliceD := []
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by simp [n37_Z]
def n37_C : List (Nat × List (Nat × Nat × Nat)) := []
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[]],[2,3,5,6,7,9,10,11,13,14,15,18,19,21,22,23,25,27,29,31],[0,1,4,8,12,16,17,20,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t := mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [4,8,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def n37_QM : List Nat := [1,2,0x10,0x100,0x1000,0x10000,0x20000,0x100000,0x1000000,0x4000000,0x10000000,0x40000000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 0 0 4095 20 12 4096 0x1001001001001001001001001001001001001001001001001001001001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_P : List (List Nat) := [[0]]
def n37_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n37_d4_0 := decStates n37_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4_0 : LevelN true n37_T 4 n37_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n37_P 0 []) n37_cfg (LevelN_nil true n37_T 3) rfl rfl (by decide +kernel)
def n37_d4 : List (List Nat) := n37_d4_0
theorem n37_l4 : LevelN true n37_T 4 n37_d4 := n37_l4_0
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 5 := lowSearch n37_B n37_l4 (by decide +kernel)

def n38_T : Nat := 0xaaeefcccaaeefccc
def n38_R : List Nat := [0,1,2,3,4]
def n38_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,8,12),(3,4,12),(4,1,17)]
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
def n38_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false)]
set_option maxHeartbeats 0 in
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n38_B n27_B n27_L (by decide +kernel)
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[]],[2,3,6,7,10,11,12,13,14,15,17,18,19,21,22,23,25,27,29,31],[0,1,4,5,8,9,16,20,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t := mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [4,8,0x40,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def n38_QM : List Nat := [1,2,0x10,0x20,0x100,0x200,0x10000,0x100000,0x1000000,0x4000000,0x10000000,0x40000000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 1 1 4095 20 12 4096 0x1001001001001001001001001001001001001001001001001001001001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_P : List (List Nat) := [[0]]
def n38_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n38_d5_0 := decStates n38_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_0 : LevelN true n38_T 5 n38_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n38_P 2 [0x5e0]) n38_cfg (LevelN_nil true n38_T 4) rfl rfl (by decide +kernel)
def n38_d5 : List (List Nat) := n38_d5_0
theorem n38_l5 : LevelN true n38_T 5 n38_d5 := n38_l5_0
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 6 := lowSearch n38_B n38_l5 (by decide +kernel)

def n39_T : Nat := 0xfeeefaeafeeefaea
def n39_R : List Nat := [0,1,2,3,4]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,2,18)]
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
def n39_Z : List SliceD := []
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by simp [n39_Z]
def n39_C : List (Nat × List (Nat × Nat × Nat)) := []
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[[],[1,3]],[1,3,5,6,7,9,11,12,13,14,15,17,18,19,21,22,23,25,26,27,28,29,30,31],[0,2,4,8,10,16,20,24])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t := mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n39_QM : List Nat := [1,4,0x10,0x100,0x400,0x10000,0x100000,0x1000000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 0 0 255 24 8 256 0x10101010101010101010101010101010101010101010101 0xffffffffffffffffffffffffffffffffffffffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_P : List (List Nat) := [[0]]
def n39_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n39_d4_0 := decStates n39_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l4_0 : LevelN true n39_T 4 n39_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n39_P 0 []) n39_cfg (LevelN_nil true n39_T 3) rfl rfl (by decide +kernel)
def n39_d4 : List (List Nat) := n39_d4_0
theorem n39_l4 : LevelN true n39_T 4 n39_d4 := n39_l4_0
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 5 := lowSearch n39_B n39_l4 (by decide +kernel)

def n40_T : Nat := 0xfff2faf3eae2ea
def n40_R : List Nat := [0,1,2,3,4,5]
def n40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,3,11),(4,8,24),(5,4,36)]
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
def n40_Z : List SliceD := [(0x5555555555555555,9,[2,1,4,5,3],false),(0xffff0000ffff0000,7,[2,0,1,5,3],false),(0x5555000055550000,6,[2,1,5,3],false),(0x1111111111111111,6,[2,4,5,3],false),(0xf0f0f0f0f0f0f0f,7,[0,4,5,1,3],false),(0xff00ff00ff00ff00,7,[2,0,1,4,5],false),(0x303000003030000,4,[0,3,5],false),(0x1010000010100000,3,[3,5],false),(0x505000005050000,4,[5,1,3],false),(0xf0f00000f0f0000,5,[0,5,1,3],false),(0xffffffff,6,[2,0,4,3,1],false),(0xffffffff00000000,6,[2,0,1,4,3],false),(0xf0f0000,3,[0,3,1],false),(0xffff0000,5,[2,0,3,1],false),(0xf0f0f0f00000000,4,[0,4,1,3],false),(0xff00,3,[2,0,1],false),(0xf0f0f0f,4,[0,4,3,1],false),(0xcccccccc00000000,4,[2,0,4,3],false),(0x1100110011001100,4,[2,4,5],false),(0x55005500,3,[2,4,1],false),(0x3300330033003300,5,[0,2,4,5],false),(0x3000300030003000,4,[0,4,5],false),(0xff00ff00ff00ff,5,[0,2,5,4,1],false),(0x3030303030303030,5,[0,5,3,4],false),(0xcccc0000cccc0000,4,[2,0,5,3],false),(0xffff0000ffff,5,[2,0,5,1,3],false),(0x1000100010001000,3,[4,5],false),(0x303030303030303,6,[0,4,3,5],false),(0x4444444400000000,3,[2,4,3],false),(0x3333333300000000,4,[2,0,4,3],false),(0x5500550055005500,6,[2,1,4,5],false),(0x55005500550055,4,[5,2,1,4],false),(0x303030300000000,3,[0,4,3],false),(0x101000001010000,3,[3,5],false),(0x300030003000300,3,[0,4,5],false),(0x4444000044440000,3,[2,5,3],false),(0x55550000,3,[2,3,1],false)]
set_option maxHeartbeats 0 in
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n40_B n34_B n34_L (by decide +kernel)
  · exact mkSlice (w := 16) n40_B n32_B n32_L (by decide +kernel)
  · exact mkSlice (w := 16) n40_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 0) n40_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 0) n40_B n29_B n29_L (by decide +kernel)
  · exact mkSlice (w := 8) n40_B n30_B n30_L (by decide +kernel)
  · exact mkSlice (w := 16) n40_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 20) n40_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 16) n40_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 16) n40_B n11_B n11_L (by decide +kernel)
  · exact mkSlice (w := 0) n40_B n38_B n38_L (by decide +kernel)
  · exact mkSlice (w := 32) n40_B n31_B n31_L (by decide +kernel)
  · exact mkSlice (w := 16) n40_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 16) n40_B n27_B n27_L (by decide +kernel)
  · exact mkSlice (w := 32) n40_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 8) n40_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 0) n40_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 34) n40_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 8) n40_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 8) n40_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 8) n40_B n16_B n16_L (by decide +kernel)
  · exact mkSlice (w := 12) n40_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n40_B n39_B n39_L (by decide +kernel)
  · exact mkSlice (w := 4) n40_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 18) n40_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 0) n40_B n37_B n37_L (by decide +kernel)
  · exact mkSlice (w := 12) n40_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n40_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 34) n40_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 32) n40_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 8) n40_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 0) n40_B n28_B n28_L (by decide +kernel)
  · exact mkSlice (w := 32) n40_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 16) n40_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 8) n40_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 18) n40_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 16) n40_B n7_B n7_L (by decide +kernel)
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(0,2,3)]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(2,[(1,2,3)]),(11,[(1,1,3)]),(0,[(0,2,3),(0,2,4)]),(0,[(0,2,3),(1,1,3),(0,2,4)]),(0,[(0,2,3),(0,2,4),(1,3,6)]),(26,[]),(27,[]),(0,[(0,2,3),(1,1,3)]),(0,[(0,2,3),(3,1,2)]),(0,[(0,2,3),(3,1,4)]),(0,[(2,2,3)]),(28,[]),(0,[(2,2,3),(0,2,3)]),(29,[]),(13,[(1,1,2)]),(30,[]),(31,[]),(0,[(2,2,3),(3,1,3)]),(2,[(1,1,2)]),(0,[(2,2,3),(1,1,3)]),(0,[(2,2,3),(2,4,5)]),(0,[(3,3,4),(0,2,5)]),(0,[(3,3,4),(2,2,5)]),(0,[(1,1,3),(2,2,5)]),(0,[(1,1,3),(0,2,5)]),(0,[(2,2,3),(1,1,5)]),(32,[]),(33,[]),(0,[(0,2,3),(1,0,5),(0,2,4)]),(34,[]),(35,[]),(0,[(0,2,4),(0,2,3),(3,1,5)]),(36,[]),(0,[(0,2,3),(2,4,5)]),(0,[(0,2,3),(0,4,5)]),(0,[(0,2,3),(1,0,5)]),(0,[(0,2,3),(2,0,5)]),(13,[(3,0,3)]),(11,[(1,0,3)]),(0,[(0,2,3),(3,1,3)]),(27,[(0,2,3)]),(10,[(3,0,4)]),(0,[(0,2,3),(3,1,5)]),(0,[(0,2,3),(1,1,5)]),(0,[(0,2,3),(2,1,5)]),(0,[(0,3,4)]),(0,[(3,3,4)]),(0,[(3,3,4),(0,3,4)]),(2,[(3,2,3)]),(0,[(3,3,4),(0,0,2)]),(0,[(3,1,3),(2,4,5)]),(0,[(3,3,4),(1,1,5)]),(0,[(1,1,3),(2,4,5)]),(0,[(1,1,3),(0,4,5)]),(0,[(0,3,4),(2,2,5)]),(0,[(0,3,4),(2,0,3)]),(0,[(0,3,4),(0,0,2)]),(0,[(0,3,4),(2,0,5)]),(0,[(1,1,3),(0,3,4)]),(0,[(1,1,3),(0,0,5),(0,3,4)]),(0,[(0,3,4),(3,1,2)]),(0,[(3,1,2),(2,0,5),(0,3,4)]),(30,[(1,1,3)]),(0,[(0,3,4),(3,1,5)]),(0,[(0,3,4),(1,1,5)]),(0,[(0,2,4)]),(0,[(1,1,3),(0,2,4)]),(0,[(0,2,4),(3,1,5)]),(0,[(0,2,4),(2,3,5)]),(0,[(1,1,3),(0,2,4),(2,5,6)]),(0,[(0,2,4),(1,3,5)]),(0,[(3,0,2),(0,2,4)]),(0,[(0,2,4),(3,1,3)]),(0,[(1,1,3),(0,2,5),(0,2,4)]),(0,[(0,2,4),(1,1,5)]),(0,[(3,0,3)]),(0,[(1,0,3)]),(0,[(1,1,3),(3,0,5)]),(0,[(2,0,3)]),(0,[(2,0,3),(2,4,5)]),(0,[(0,0,3)]),(0,[(0,0,3),(2,4,5)]),(0,[(0,0,3),(1,1,5)]),(0,[(3,0,2)]),(0,[(3,1,2),(1,0,5)]),(0,[(0,0,2)]),(0,[(3,0,4)]),(0,[(3,0,4),(2,3,5)]),(0,[(3,0,4),(1,3,5)]),(0,[(0,0,4)]),(0,[(3,1,3)]),(0,[(1,1,3)]),(0,[(3,1,3),(1,1,3)]),(0,[(1,1,3),(3,1,4)]),(0,[(3,1,3),(2,2,5)]),(0,[(1,0,1),(1,1,3)]),(30,[(1,1,3),(0,0,4)]),(0,[(1,1,3),(0,0,5)]),(0,[(3,1,2)]),(0,[(3,1,2),(2,0,5)]),(0,[(3,1,4)]),(0,[(2,0,1)]),(0,[(1,0,1)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[[]],[1,3,5,6,7,9,13,14,15,17,19,21,22,23,24,25,28,29,30,31,33,35,36,37,38,39,41,44,45,46,47,48,49,50,51,52,53,54,55],[0,2,4,8,10,11,12,16,18,20,26,27,32,34,40,42,43,56,57,58,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t := mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x10000000,0x20000000,0x40000000,0x80000000,0x200000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x20000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000]
def n40_QM : List Nat := [1,4,0x10,0x100,0x400,0x800,0x1000,0x10000,0x40000,0x100000,0x4000000,0x8000000,0x100000000,0x400000000,0x10000000000,0x40000000000,0x80000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 130 130 33554431 39 25 33554432 0x4000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_P : List (List Nat) := [[7,8,3,10,21,9,33,5,4,1,16,17,24,15,26,19],[11,12,22,13,18,23,14,0,20,2,32,43,54,25,42,38],[40,45,41,28,67,70,56,68,94,101,30,29,34,130,92,132],[80,6,131,152,133,149,36,153,140,143,145,147,155,27,60,138],[151,156,49,134,135,141,161,144,154,157,158,159,31,93,97,73],[137,139,142,146,148,150,57,59,181,205,206,300,396,96,72,136],[162,160,179,204,253,275,35,37,356,166,180,184,182,235,185,193],[265,203,209,216,220,269,268,323,340,274,91,118,296,369,163,168],[167,165,172,383,188,191,278,197,208,217,264,335,229,359,271,266],[281,287,249,321,297,322,301,353,355,244,380,381,270,104,407,51],[62,127,117,342,303,236,169,171,357,202,177,178,190,196,299,332],[333,210,207,211,212,215,221,224,223,230,232,272,267,283,233,284],[280,239,234,251,336,344,312,313,348,349,246,248,259,372,252,254],[388,338,276,341,495,95,64,320,174,370,310,257,305,164,289,170],[298,331,351,183,256,189,195,194,258,326,361,393,201,394,334,214],[218,219,397,227,228,358,282,279,238,285,311,293,337,345,316,318],[243,360,241,240,247,366,367,371,368,384,375]]
def n40_d3_0 := decStates xRoots6 wBank 10 4 [0x14000006c1614500,0x2204a00000040881,0x240cc80001b0,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3_0 : LevelN true n40_T 3 n40_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n40_P 0 []) n40_cfg (LevelN_nil true n40_T 2) rfl rfl (by decide +kernel)
def n40_d3 : List (List Nat) := n40_d3_0
theorem n40_l3 : LevelN true n40_T 3 n40_d3 := n40_l3_0
def n40_x3 := toC16 n40_d3
set_option maxHeartbeats 0 in
theorem n40_len3 : 4 = n40_d3.length := by decide +kernel
def n40_d4_0 := decStates xRoots6 wBank 10 33 [0x130c030100d03d08,0x204832810d40083,0x40802344ab318040,0x428a020000404866,0x6c16144f00000b05,0x28a08000362898c0,0x104090c600c0006c,0x4000010181d20800,0x1650000008724150,0x108400600036058,0x2024594200000809,0x200004831980000,0x250100011004094,0x6088128084243002,0x1002c094040002,0x2000010e483a100,0x94080000852031,0x70041e1c40000408,0x93c06a000023280,0x3605812a0036088,0x5000020250800c00,0x801800010228200,0x2d0400c0006c114,0x12065c00600080,0xc00008ac42]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4_0 : LevelN true n40_T 4 n40_d4_0 := levelStep_fast (nl := 4) (nx := n40_x3) (decHints n40_P 12 [0xd0e4d7d9d1e2d08b,0x9d4d7d7]) n40_cfg n40_l3 n40_len3 rfl (by decide +kernel)
def n40_d4 : List (List Nat) := n40_d4_0
theorem n40_l4 : LevelN true n40_T 4 n40_d4 := n40_l4_0
def n40_x4 := toC16 n40_d4
set_option maxHeartbeats 0 in
theorem n40_len4 : 33 = n40_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n40_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 33) (nx := n40_x4) hs n40_cfg n40_l4 n40_len4 rfl
def n40_d5_0 := decStates xRoots6 wBank 10 48 [0x44180e0041905103,0x20a212020020c82,0x10010510a038050,0x7000010288501c,0x510c014040041443,0x90e6700a000040,0xce0000221cce010,0x28024d98c0000484,0x52118bc104462f04,0x1d4020020b95a911,0x40041f4300e008d3,0x180215c0f9d80180,0x7d0c00c000081f4,0x20103e7605c00004,0x341f3b04007cbc01,0x20020b81e910080,0x50900c040200f460,0x281e6c8060001a07,0x40f00103d221080,0x244018080081e850,0x203d0a000020f00f,0x101e850060000,0x2e80e0080f3a82e0,0x201a079d42001e,0x241940c051000f3e,0x70020ca06000020,0x4193686a0649b00c,0x1808008328300804,0x5a39802040253980,0x4080b473004198,0x22acae000022acce,0x126705c011566700,0x4170ed22000024,8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l5_0 : LevelN true n40_T 5 n40_d5_0 := n40_g5 (decHints n40_P 37 [0xa1c117c1aafbfb55,0x5cd5cd1c2d02d8b1,0x4d7d07d07d4d052d,0xa9d8c4d1]) (by decide +kernel)
def n40_d5_1 := decStates xRoots6 wBank 10 48 [0x220f4000091cccb,0xc1a002441cc1a01,0xcd030b800008d14,0x58668280000812,0x1802024333c80300,0x289e201800010668,0x40002c5131c0b058,0x96c01800058a282,0x600c1b144f406c5,0x485b0000102e122,0x5000020302441904,0x747a000008181d20,0x20e8ce0080c0,0x48c0060000409218,0x14123e0af1142104,0x760043920a7c15e2,0x40105ce300002428,0x700a020020ba4885,0xb059090b8002c0c,0x582c80806000,0x63c804004163a803,0x545882c5d0040802,0x81642800008163,0x130040b1d401800,0x58f800c1b02c164c,0x81204212068040,0xf81a800020d9000,0x12042300101204,0xc01009020f80100,0x105e00600004042,0x143002024593e0b2,0x122c97801800010b,0x2418bc2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l5_1 : LevelN true n40_T 5 n40_d5_1 := n40_g5 (decHints n40_P 53 [0x90f42f0e80f09d11,0x2f51f90f40f51f8b,0xedd61f50f61f40f4,0x71f000b9fa0f1150,0xf50090f9b111b9f1,0xfeded7bed071f42,0xfd1c0fa52fc0fb]) (by decide +kernel)
def n40_d5_2 := decStates xRoots6 wBank 10 48 [0x2430ce00002350ec,0x56730028694c0000,0x41400438ae010011,0x20620a0000229018,0x4001025032280000,0x2380000812818000,0x138c002700932c,0x581c088027181c1e,0x1025091a800004c,0x42008128480a000,0x13640b044093c436,0x62088125c8000881,0x2c094241002c093,0x60001604a0201800,0x24b908486024d900,0x14000080128490c0,0x4014148b00009364,0x90c00a0a0180008,0x318400005050d82,0x20a0180005822828,0x43ccd00c000400b,0x1a018005719a0180,0x440148403000803,0x60700006a120700a,0x40ba0881c440ea00,0x750043920e7c0448,0x52030f400002444,0x1800010020628801,0x440100d0040c4900,0x2480180800002062,0x103124014040040c,0x800818920680200,0xc000080c430030,0x2002891c8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l5_2 : LevelN true n40_T 5 n40_d5_2 := n40_g5 (decHints n40_P 86 [0xfdb1db4b4bdb11db,0xd0f5cd008d008b50,0x10f00f81fe0f7d00,0xf009badad81f91f,0x9b91f1000e8b4c6,0x81f1f0f7bad00f0,0x1f01f162f00100f1,0x6c50fa1f11000ad9,0x1c1cdb18bdd1cb1f,0x4b4b111c4c1c0edb]) (by decide +kernel)
def n40_d5_3 := decStates xRoots6 wBank 10 48 [0x439003000022cd0c,0x11aa76008008e,0x148ce000021c8ce0,0x100204a1400004,0x2804000010250a00,0x801279008008127,0x9328b1024ba008,0x5000010127500001,0x93a803000020250,0x8462f47304c010,0x4004e60103c004e6,0x4c02226009cc1116,0x440139804230013,0x2730088a00273008,0x1062004e60111500,0x99c02020009cc0,0x4a010013388d010,0x711c0095c5900257,0x89e33804274a,0xea7300001078730,0x6398045ecae0881c,0x6a479ac73008001a,0x717c398b5358b62,0x6830000102273044,0x6c0b418030001b02,0x3605a0c3b0000,0x4e60981b02ce62d8,0x3836059cc0e03605,0x16398220700b398b,0x10c4730440e2,0x2040e6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l5_3 : LevelN true n40_T 5 n40_d5_3 := n40_g5 (decHints n40_P 42 [0xc1c550f54b4b111c,0xced1c558d1c4d8c1,0x55d0f551ce0fc0f1,0xd114b580f8d4c8c5,0x4bc1f51f5f0fc]) (by decide +kernel)
def n40_d5_4 := decStates xRoots6 wBank 10 48 [0x398030000204106,0x11ae8304c0102,0x2b8b7008d73982e0,0x40022e0119c02100,0x6002338004600233,0x6723200004670005,0x8ce23400008,0x119c210000119c25,0x1b000023391a0000,0x4670b600004672,0x647000008ce18c00,0x119c8e8000119,0x2b91e000023388a0,0x6672fa0115c6c004,0x580006cce00c0006,0xd95c5b0000d99c3,0xb823800224ae098,0x79c4170004819c00,0x8ac3a8040051,0x2140181c00004850,0x6100ba0b80e00002,0x6466006022406d01,0x2f011104bc000021,0x60d81604a605c882,0x44d22f0025f8bc00,0x111d800004909d80,0xcc089222f022071,0x40f218000042e,0x5010110052400c0,0x6020ee6e0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l5_4 : LevelN true n40_T 5 n40_d5_4 := n40_g5 (decHints n40_P 46 [0x555aaa1c4e5fd58d,0xfd0f52f4b4b115aa,0xaa7caa1aa0fa1fb9,0x551a5a1c560f10fa,0xdb5aa]) (by decide +kernel)
def n40_d5_5 := decStates xRoots6 wBank 10 29 [0x20452401404230f4,0xa010227a00a0000,0x44f400c1b044f40,0x60003605a181a0f8,0x2d0400c4002cf400,0xd81692006000360,0x10c0157f2f003098,0x4860060001a01,0x500002430030140,0x805e00a20178170,0x32f03608523370ba,0x1a8600ac01781b24,0x490d92f003010000,0x6020f06e00a92178,0x10dc00c0422cdc00,0x2100a021b82500a0,0x8e014bc605252f0,0x28807c006011587c,0x380]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l5_5 : LevelN true n40_T 5 n40_d5_5 := n40_g5 (decHints n40_P 25 [0x7c7c62f01f10ff0f,0x7c40f01f1171f60f,0xd1f0fe0f6c6c117c,0x52f0b8b2]) (by decide +kernel)
def n40_d5 : List (List Nat) := ((n40_d5_0 ++ (n40_d5_1 ++ n40_d5_2)) ++ (n40_d5_3 ++ (n40_d5_4 ++ n40_d5_5)))
theorem n40_l5 : LevelN true n40_T 5 n40_d5 := (LevelN_append (LevelN_append n40_l5_0 (LevelN_append n40_l5_1 n40_l5_2)) (LevelN_append n40_l5_3 (LevelN_append n40_l5_4 n40_l5_5)))
def n40_x5 := toC16 n40_d5
set_option maxHeartbeats 0 in
theorem n40_len5 : 269 = n40_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n40_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 269) (nx := n40_x5) hs n40_cfg n40_l5 n40_len5 rfl
def n40_d6_0 := decStates xRoots6 wBank 10 48 [0x10a4fc010080a4fc,0x52770221497a010b,0x20a4ee010010,0x6149e80d816149f8,0x1c0d008293f01b02,0xa1b6000020c8288,0x404064143780e064,0x2216238000082883,0x10510b000350041,0x42008286581c000,0x437405000010510d,0x1c028286c88e0282,0x43800008010510e0,0x20a1dc0200000828,0x3800008143380400,0x82895000010287,0x35008143e83d008,0x20286e01c020286d,0x3b3b84504c9e0140,0x117677004129,0x5090bc27c902ecbe,0x45e17c008185e1e,0x908727c02608be0,0x44397c000024399e,0x9082f8043689e00,0x40306c8740c13e0,0x9f10408060fc024,0x7006360306e93e0c,0x2060de00c02060d,0x108024d98e170]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_0 : LevelN true n40_T 6 n40_d6_0 := n40_g6 (decHints n40_P 164 [0xc86f13be21df20b1,0x3b17c4b4b6c1112f,0xd80f7b7d2d32d7d1,0x333032d7b7b04d59,0xfaa330a005a555a1,0x4d0b09b9b4d90f42,0xd8c9d90ffb5596f0,0x5741df2e51c14fa7,0xc8c55580f1c42f15,0xd0b53baba51c9fa4,0xb8b90f0b8b0b0b59,0xadbaafbfb55aa0b0,0xf3b53b511f4bd9f,0x1a40f3b552b151f4,0xc55fc5e09b61f3b5,0x1ea99110055511f0,0x3ea7b7baaddafb]) (by decide +kernel)
def n40_d6_1 := decStates xRoots6 wBank 10 48 [0x5011832f84526c9e,0x760f88c5e8229317,0x140f118f903c462,0x20708c5d84e2317a,0x3805118f936c462f,0x208c7e0082317c0,0x8280fc6107d014,0x1f802002501dc02,0x22071273b805010a,0x2e569f41124e5f0,0x53f004004ad3b804,0x11a67700a08b0,0x641f3d40034cae0,0x67e0060c83e6e8ee,0x107d0d0100807,0x5e80a0083e768060,0x4002b81f3b41107c,0x83e770000683e76,0x6c0000207cee0100,0xee0f9f8020020f9,0x72f0000081f3b004,0x78020900f9d80103,0x101f370340101f3,0x2770440e09a77006,0x2c222f4be0881c2f,0x1e032079e647b0c5,0x4f90000105c0f48c,0x202e079f40282e07,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_1 : LevelN true n40_T 6 n40_d6_1 := n40_g6 (decHints n40_P 177 [0xddaafbfb55aa0b0b,0xfb1fa71fa0fadbaa,0x1afc421dfa3b231d,0x9f4b0b6c3b8be9fa,0xfaed4bfb20f4bfbf,0xa11f1b71dfed321d,0x4c3b4ca4c4c7cc0f,0xb4ca3b3ba4c3b3ba,0x401fd00f00af12a3,0xaf222a1f0b44ada,0x3b40150f9b40181f,0xfadafcfd1150fa1,0xb1e1afd113b81fa0,0x3bad13b24fadb4b4,0x3b17c1ca3b3ba00f,0xb4b11e4b11a91f3b,0xdb11124f113b4e13,0xb1af4b1fd11c0b0b,0xb0e2b4b20f4b1af4,0xd0b10f8d18a2b2e3,8]) (by decide +kernel)
def n40_d6_2 := decStates xRoots6 wBank 10 48 [0x3d190149103cf9,0xa0401e7c8060001,0x3cea0100803cfa0,0x202952079d20202a,0x40f48c053700f3e,0x207a16000780,0x4bb0380103ceb00c,0x58000681e7582207,0x1c03cab1080003cd,0x1e7c80a1e01e7c8,0x10147803cf901411,0xa079f21a00a079f,0x3b9870140f364be0,0x101e770080081e,0x3cfa0100103cea00,0x4079d4020780,0x403cfa0080f2e8,0x79b449008079f41a,0x4b3b9881ec030100,0x680209677008040,0x241936c16064bb,0x20ca0e048325d80,0x3801064e700c000,0x400832718b60c93e,0x64f500c0e064db03,0x730820c97c028220,0x404064de01001064,0x29dc01010129dc01,0x100042539c021642,0x2984a570]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_2 : LevelN true n40_T 6 n40_d6_2 := n40_g6 (decHints n40_P 204 [0x511cd53b0bcd0bc0,0xfa6fadb00a1ca3b5,0xfe0f01f32b60ff0,0x52f3b0f3a6fa2b0d,0xf1b3d0f34f630b5,0xb10fa2b3b3b2b2b1,0x1c000b03b0db2af0,0xb0bdb8bbb8bbbdb,0xf55031dfa8d3afa,0xfa1c3b34f60fa55b,0xa60fadb3b3b55ae0,0x1f3b3b553bb0ff0f,0x5e5a62f3b3b57ca0,0xd1cd2f11c1c5553b,0xbdbdb1c8bbb8bbbc,0x2b2c012bbbe0f0b0,0xf039b664f54f44f3,0x552a2d1164fe2fb6,0xe2fadb3b3b113100,0x4fe2fbb02da3b3ba,0x6fa553b1e1a0f205,0xfbb1adb1e3b7daab,0x3b194af51b6f44]) (by decide +kernel)
def n40_d6_3 := decStates xRoots6 wBank 10 48 [0x2094ee03402094ee,0x5c01804129dc3680,0x88252b82e008253,0x62d15e17004c49dc,0x68e700433168e71c,0x771382d15e080022,0x2374ee00c02168,0x11bc770c8c517c00,0x4e0080162cee0000,0x48497c00004941,0x50458d3f002630be,0x2189cc2a19e5e00,0xf90d1483e2f4040,0x42a07c5e80600002,0x103e2f8040043e3b,0x1f1f8000041f1dc3,0x523009292f003008,0x876770000082e1d,0x7a000020ecee0100,0x4951741b8041d9,0x1080b704009080f3,0x665d80a088407a82,0x1cccf024732ec161,0x24f8843293e01800,0x20f6154652f86319,0x2002441cc020104,0x2344f60d0882f8,0x812199e617]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_3 : LevelN true n40_T 6 n40_d6_3 := n40_g6 (decHints n40_P 157 [0x1fa4af1586ffc155,0xf3b3b4b4b1ea54b1,0xfdb54b11f8c1ea20,0xf74f153bfc974fc6,0xb1abaaa41dfebac6,0x11dfa5553b751dfe,0x5a11faaa55aad6f5,0xb0df54b1ea7c1ea,0x2e1a0c3b0c84f54b,0x509b1b4b4b11db1a,0x13bab1a6af1a5af1,0x6fbb1f6fe6f13b4b,0xb3e53b5fb553bebf,0x7f8b07f61509b53,0xf1a111df1aa172f1,0xbdbf2faadb1ea17a,0xbd1f5f2f72f114b4,0x13f03f0db4]) (by decide +kernel)
def n40_d6_4 := decStates xRoots6 wBank 10 48 [0x10cd07000090ccdb,0x6a958665b8060000,0x334340302c333,0x601804199ec01850,0xc0b144f502c512d,0xa587700ac717a0,0x41709107008,0x6048838040b8487b,0x342433c000040,0x941213e468484f8,0x5090be0080c090f6,0x1e3f80001048670a,0x583a2ec120e8bd6,0x2060747a8101d17a,0x243a2ec0c0e8bd00,0x1d13e000021d19e0,0x3a2f81e0e8bd000,0x6b202f8046f97c01,0x41243452048b,0x24768a80917a018,0x10d821048d90000d,0x5c1b0245ca5a0917,0x190122f804004123,0x2091b400004091dc,0x48fc114122e84508,0x36804091f8068040,0x1247003008123f0,0x180800]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_4 : LevelN true n40_T 6 n40_d6_4 := n40_g6 (decHints n40_P 150 [0x9b33f013f23f300b,0xb8af9af08af7b13f,0xf8bc6fa33ffb03fa,0xfab0df17fbb0dfaa,0xfdb7e0dfa4fa4f94,0xc0df53f8b9b8b43,0x53ba11f55ab4f43f,0x3b3ba4fa3b3ba43f,0xfcafbaf681e3ba7c,0x8527fbaf54bcaf27,0xcc0009b3c4f0daf,0xb116e07b111cc0b0,0x3beaf1e0110b3e07,0x51cc4fa47fa37f11,0x6c0df1cc11cc1115,0x1e11e511fbfb1fb1,0xfbfb1fb1cc17c0df,0x81dfc4f51faf5111,0x51c8b7]) (by decide +kernel)
def n40_d6_5 := decStates xRoots6 wBank 10 48 [0x4048fc01404048fc,0x7801808091f81a00,0x2e404644bc008bf2,0x45e0048517850b24,0x41741d931fc024b,0x20ba4a218000,0x5260100105cee014,0x82e93000010020b,0x400417398040000,0x2e7e0000102e770,0x3b805650bd01404,0x7c171605f0000116,0x244d9151962f5951,0x27e06c489721b042,0x4cc0058bb0140424,0x82c758200082c7,0x403000010590b000,0x2c5c84c0082c75,0x163e40d004163e4e,0x60582c78806058,0x164240d058b9,0x72019020b1b20185,0x801058fa014162,0x60102c7d0040b174,0x6803010000591a00,0x4c17acb8f60202c5,0xfc010080a8fc015,0x221517a010b215]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_5 : LevelN true n40_T 6 n40_d6_5 := n40_g6 (decHints n40_P 187 [0x550b8b10b0bf3b8b,0xb1b5db510b1155a5,0x53b5551bf5552e10,0x1fba4f1eb1163f1b,0xdb15bb1e18d1163f,0xfa57f4bfbed1f6f1,0x2f82fa3bf63f0b2b,0x11cc000cc1b1b5a8,0xb01b1e11e01117b1,0x9b173fcc0b0bf3b8,0x9b77f67f009bd4f6,0x97f2b19b87f32b2b,0x7b1614bf2b0b2b9b,0xf9b1115d0df00e1f,0x19b11f1f9b1ab0d,0x1b9f000b9f19b010,0x15c11f1f1e1f11,0x167f1e14bf661166,0xd2f197f87ffbd4f5,0x1e177f11b9f15]) (by decide +kernel)
def n40_d6_6 := decStates xRoots6 wBank 10 48 [0x20a8ee010010a8ee,0x7208012609f20000,0x24083e401024083,0x78820048107c83a,0x9020d90400902,0x421a00012041f20,0x400020dd00c00004,0x108c9c20417a2d,0xe014083e4030380,0x1077008138107e0,0x6010b4020f601001,0x8041f400004041d,0x3f000104083f00e0,0x108e00601010,0x7005010083f00301,0x20107e068020107,0x4ee00827164fc00c,0x18042c9f8000042c,0x1350fc0106e2f00,0x2a870046a178010,0x20712f3b80301000,0x89817c1125e5f04,0x82333804664be0,0x48617c021c45f000,0x79311f40d4c4bd00,0x5e800008d673a1a3,0x7e0106b2f8051ac,0x3363f00acd17a87]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_6 : LevelN true n40_T 6 n40_d6_6 := n40_g6 (decHints n40_P 152 [0x7ffbe4f05c655111,0x4c9c7b7b669b9c6a,0x9b2caf0df1e09b2c,0x83f1c01c5bf000,0xb6bf9b7b09b0a7f0,0x4a7f93f4009b67bf,0xb7f0b83f17bb7f06,0x61b2b7fa0f493f11,0xd8b881df93fe4f4b,0xf6bf0b72fa0b5bfc,0x5ff4f061dfc7f1fa,0x7fed0dfa7bfd7fa0,0x1c18b12e0df3e1ad,0x1dffb4b501dffb1c,0xaa841df55fca4b60,0x1db08bfaa17c1ea5,0x119bf1db1db11db1,0x5105e7f5115f115f,0x5db]) (by decide +kernel)
def n40_d6_7 := decStates xRoots6 wBank 10 48 [0x30259d2ec05670bd,0x223d9ea080123d9e,0x370f9044dc2f4050,0x21397acf0fe0700a,0x427364b909cbd04,0x179720e05e5586c1,0x42f2e4660bcb91c4,0x4b403d838cf95602,0xc41da21ec66684b,0xa4061ea21800008,0x10310d1480c2f401,0x1a00818928060000,0x14000040c494000,0x82806000020624a,0x40c494030000103,0x45002061ea0184c0,0x474394000340c3b4,0x5800008a46780000,0x10004093ccc0024b,0x127580000812658,0x3000010250b00001,0x125d84c008127580,0x3cc000400936c9c0,0x64f8125d8f808012,0x1c00024db68c092e,0x9ce0013c0099e2,0x4000440139c000f0,0x2738003100273,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_7 : LevelN true n40_T 6 n40_d6_7 := n40_g6 (decHints n40_P 205 [0x25faabf71150b84f,0xb7b07b2c000e0b00,0xf003b3b003b3b007,0x8b53fb1ff7f9b20,0xbb08fdb6db7e0df,0x18ba3fdbf7f118f,0xf6c011e018b35fdb,0xbbbb000111b3f145,0xf7f12e01a0092f00,0xbf7f0009b6c00caf,0xa01e1a2fa11a009,0xb4f00aa771e0112e,0xbf0b528f37e0df9b,0x548fcbf53338f30b,0x8fa7f3e033558f1e,0xf2b6b333dbf1e306,0x2b7b055febf64f78,0xf38f2b09be11df2b,0xf2c023f32b065f13,0xb70df69b38f07f75,0x1df96f36b78f2c06,0xcf5fbf2ba6f3af03,0xfc9f9b9de0df88f0,0x497b95f85f2b7b14]) (by decide +kernel)
def n40_d6_8 := decStates xRoots6 wBank 10 48 [0x139c030001000507,0x1a000026784c0800,0x4cf12800004cf2,0x62d8000099e21000,0x133c630000133,0x95e6c002579140,0x4012bc61004af384,0x273b480095e85,0x718400004e72880,0x138678062380000a,0x42dc00274af00c00,0x225b8383a94e1607,0x2ccf11c112dc2c0,0x63b0000599e01800,0xc0002cc70980b2b,0x594e3b0000598e0,0xb29c2602ca70b0,0x78005715e990fe0e,0x2bda51fc0027c9,0x266478005195e001,0x61fc430003533c00,0x523db503db4e3fb4,0x3ac03038000050b6,0x6070785d81c02802,0x3800034eb038112e,0x1a40001b60]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_8 : LevelN true n40_T 6 n40_d6_8 := n40_g6 (decHints n40_P 204 [0xf40c3f038f09ba5f,0x9b37f47f4105af6a,0x9b1cf3098f157f41,0x2f409b86f3f7fd3f,0x519931e6fb5f100,0x1df23f8b78f0192f,0xf9b2b2bfb1af41e2,0xdf2cf39b09b09ba8,0x111bb1b8f0110b51,0xb08b09b09b09b2e0,0xbb0df9b13303018,0x9b4c9bbbbb4cc8f0,0x8b8b33bbbb9b9bbb,0x9b9bbb9babab9bbb,0xb09b1b31df99abab,0x9b4b4cf4b3cf9909,0xfeaf80b90af0b994,0x5a55e8fa5d8f91da,0xe0b732ba3a0a0003,0x401dfc5f1e07b000,0xade0df11dbfe2f11,0xdf0b5d5fa6f1b0b,0xb9f6d2f1401df1de,0x30]) (by decide +kernel)
def n40_d6_9 := decStates xRoots6 wBank 10 48 [0x31a80036c6a0009b,0x5410936350424d80,0x1ec6a1ec4a0849b6,0x233172048e25cb56,0x44db2f4056b0bd02,0x58127c942049720,0x4f900c0b024f100c,0x2800049b21402004,0x3900c28000094240,0x6c108126c80a049,0x5015ad2e436024b9,0x6080d87a80ad717,0x1b0bd00c001b0dd0,0x7017a06b5e5e80a,0x71b12b4546c0bd04,0x2e15a000022e19a0,0x403000010790d070,0x9ea028000880292,0x3401434050440,0x60280000a1a018,0x1004cd03805004ed,0x6e6e80a1e17a1b04,0x3d4051dcbd00c001,0x6058227a806081c6,0x44bd00c00044dd00,0x897a5d0225e80a0,0x3044bd0d0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_9 : LevelN true n40_T 6 n40_d6_9 := n40_g6 (decHints n40_P 303 [0xb083f050b5350b,0x3dbf54f0b00b0300,0x140df08b00b1e30b,0xb1e00b07b050b50b,0xc011e37b0b37b000,0x7b03cc3000cc01c,0xb0007b330cc1cc00,0xb0b37b0000b7b050,0x6062e03333b1e37,0x1df8b0b661b0e0b0,0xb0b661b1b0b0b1a6,0x5f0df9be5f5cf4c8,0xb09b7cf104c6cf00,0xf5cf1e09b000f8f8,0xb1c00b0b0075fe5,0xb2c2f0df068f2e0,0xf11e00e8b009b1e0,0xb9b75f00f8f05f0d,0xe0b3e09b5cf6e08,0x4e02c9cf08cf1b00,0x1009c1e09b09f1b,0x35a1e5acfa53b3b,0xea2ba330a1e03a33,0x30bcf2ba2ba7b2b1,0xf9b8b19fdcfdbccf,0x6fbb4cf5f0129f88,0xaa4d11088f9b68f0,0x7b8cfaa11aa11a,0x1b24f1000a39faa,0x571df1871df9c404,0x88f02f0df149f7cf,0xf2671df11ecf184f,0x5c]) (by decide +kernel)
def n40_d6_10 := decStates xRoots6 wBank 10 48 [0x5044f50147c044f5,0x1a01820059ea2380,0x980b3b4030000b3,0x6728060001662806,0x740343cbd00c2602,0x6e80ad917a02a645,0x436218bd0d821218,0x680a3117a02b665e,0x280001043405308b,0x17a01902081ba018,0x2b403200bd01410,0x6a5e80a2c15ada0b,0x100bd015b62f4056,0x2db8fa1a8a85e80a,0x200d2b4030000d33,0x6e9b23e80a6c97a2,0x48b000dd00c78000,0x1ba018c2001ba01,0x42014003744a0140,0x11e568c6028006e8,0x5070ad014482b493,0xa3c17a02b705680,0x14a22f4031e0bd0,0x2028c25e80a4597a,0x149d4947d00c612f,0x840]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_10 : LevelN true n40_T 6 n40_d6_10 := n40_g6 (decHints n40_P 204 [0xff0dfe5f9b671df1,0xbbbb6c16c16cfcf,0xe1f5f0dfbbbb101,0xdf8bbbbb8bbbbb0,0x110bb008af9b9bff,0xb16c6c1971df6c10,0x106c19b18bbb1bbb,0x1f8f01bb0bb1010,0xb49f8bbbbb8bf1f1,0x6ca71df00094f9b9,0x9af4e0bb8bbb9b9b,0x81df39f9cf1181df,0x9cff0df75f109f12,0x59f1381df1e0daf0,0xbb9b9bd0f401df4c,0x42e05c0e9b00bb9b,0x111581df1681df22,0x4b881df0001781df,0x92f0010af0dfbc7b,0x10f112bf210bf00,0x114449b3b3b4b3b2,0xb9ba3b3b1e0221e0,0x12f423b1000a9ba9,0xa001b81df021]) (by decide +kernel)
def n40_d6_11 := decStates xRoots6 wBank 10 48 [0x54d0b96e87d6e47d,0x1a16972069285c80,0xd82d2e4050b4b90,0x2089f20700a009d2,0x780e0d0053e40e01,0x1e802521dcdd9485,0xb6f0b60d4a42f8,0x1974178a65d37a3f,0x532b80b14cb630c5,0xa65d12829974000,0x20bcc42e9be1f82d,0x7c0e26a5705a6217,0x4273b9bf1f9351,0x66d0000104e77008,0x684509cba1142109,0x5d00417974023805,0x4ba009112e8040bc,0x3008008187700461,0xc49800008010312,0x2061cc02000008,0x44d0000080c3b804,0x4061f8018040081,0xc040000c470030,0x61f802808061f8,0x70030100c3f03401,0x22245]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_11 : LevelN true n40_T 6 n40_d6_11 := n40_g6 (decHints n40_P 196 [0xb03b03b0013b01,0xa11a19f1e13b3b2e,0xa9b5c19f1e81df4d,0x5a3b13b53b1e9b55,0x3ba9b3b3b19b19b5,0x3b119ba3b3ba9b3b,0x3ba3b4b4b13b13b1,0x8f1db02f15fa53ba,0x5550b155a98fe7fd,0xe5fb0b5fb0b0bfb1,0xe5fb0b5fbfb15512,0x4f2e53b53b555db3,0xfeb1dbb5f53b555f,0x18b4b43f145fa30d,0xb1e11c1b3f1a3fdb,0x118f119bfdb1115b,0x4ceb4b4b135f116f,0xaf1cb1f6c08fa1cf,0x8b108f4b1c4c45fb,0x3fdb12fb3f1c1cdb,0x1e135f1cdb16fdba,0x11111df1a]) (by decide +kernel)
def n40_d6_12 := decStates xRoots6 wBank 10 48 [0x22ccfc000022ccee,0x687a004e09780180,0x3f0041d0bc008011,0x4011aa5e004009aa,0x7802708be008e42f,0x5f0083897c010e45,0x4ee008522f8044d8,0x70582097c0000220,0x3e00001154ee70c7,0x14773883f0582a9,0x200002028ee01001,0x8e297449008051f,0x4e0ee000024dcee0,0x4670449c17c11038,0x801024fa0000215,0x10127d004049740,0x51a01000024da00c,0x20125d0060200004,0x4394ae0106c2f80,0x19c0e38e5738c3f0,0x60705d2b8000045d,0x7c020020f1dce40f,0x2078ee1901e2,0x4009dc02168009cc,0xc0000801439c900,0x6705c0000400a1c0,0x8402004]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_12 : LevelN true n40_T 6 n40_d6_12 := n40_g6 (decHints n40_P 232 [0xa4b1e3f1ce3fa69f,0x111a4b1aa1e4b4e1,0xf4b14b4b211a2f1a,0x1553f5511df15179,0xf4102fd8f0b4f54b,0x41b5feba3b81b225,0xf1bfb61df5a15c5c,0x61df4bc61dfa351d,0xaa1c555acf51c4bd,0xa5a55e8f941df555,0xf1c55cbf51caa555,0xfebf2e5ed0df1ce4,0xe11df03fbbf15548,0x50b0b5bf1c55565f,0x558f44f0b2e50b1c,0x558c18b1c8c1e50b,0x58c0b555f556bf1c,0x4b2b2b13b1153b1e,0x8fa53a330a2e034b,0xb2baa2ba335a1e5e,0xfa1c13b2ba2baaaf,0x221df5bb1e11cabc,0x3fcbf45ff5f5aadb,0x55aa11fbfbdb27fd,0x1ea5ebaa1e5aa11]) (by decide +kernel)
def n40_d6_13 := decStates xRoots6 wBank 10 48 [0x1004be0100d004ee,0x2870081a8027711,0x10013b803010000,0x27700a0200277044,0x3804004ee0d00400,0x9dc49008009dc0,0x37010013b803010,0x28025708a1080267,0x4a2b804130013984,0x13c5f0044e97c023,0x41dcbe0103c2f802,0x4c730440e1cc7b00,0x2f822398b60881c3,0x7b0084617c02226,0x7804230b60100023,0x36059dc020225,0x40b3d80d0080b3d8,0x300c0d8167b01a0d,0x1b02ce61b41b02cf,0x1ec01836059ec000,0x6c0b3d87606c0b,0x285f16c0d8167b07,0x2f86d009163d8044,0x45b0083117c0222a,0x40be010c22f80218,0x81ec010205b0080,0x2e008d73d803008,0x11005f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_13 : LevelN true n40_T 6 n40_d6_13 := n40_g6 (decHints n40_P 196 [0xf51fa511211bb18f,0xf8c58fe0ffdb3f59,0xabb4b221df4b3bb6,0x1dff2f16fa0cfa3f,0xa721df1a19d11a62,0xba95f77f55f35f5a,0x5ea55aa11aa11fbf,0x551e1fbfb55adbdd,0xe1a2f1151eadb1ea,0xb53b111db4b4b551,0xb3af596f55514b4,0xf7c2e4b3c53b24f,0x20f7c4b3c0e4b3c2,0x9f1421df53b321df,0xb10b1021df21c11e,0x7c4b7c2cffcf0cf4,0x1e7c971df7cb8f7c,0xca31df0e7cc8f1e5,0xdfb8faafab151557,0xf53cf53cfc8f5b31,0xdf15d31dfa31dfc1,0xf5514f721df4b621,0x85f0cab95f53b5c9,0x3fa5f4bd4fbbf4af,0x541df441df4b74fc,0x55]) (by decide +kernel)
def n40_d6_14 := decStates xRoots6 wBank 10 48 [0x6010582b9cb160ae,0x7c068c85f0087395,0x2f835190be730642,0x9c95ce70fce68c8,0x44be2c47e4e47e12,0x680045f39e3f0065,0x1d1008be45c022f9,0x72300117ce90045f,0x6e150022f8a3008b,0xbc0117c0001a011,0x674c022f889008be,0x36804773a80117,0x8be00035008ee0,0x46f0004800477170,0x3800008de00c0000,0x11dc11000011dc1,0xe000023b805000,0x4770060000477,0x4e0b800008ee0dc0,0x119c01800011,0x22b82e0000233843,0x4570580115cea80,0x8ae120022b8e80,0x457006130047704c,0x2e2dc023b8e900]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_14 : LevelN true n40_T 6 n40_d6_14 := n40_g6 (decHints n40_P 233 [0x18b53b53b5553b55,0xb4b113b4b1110e4b,0xb4b54b4b73f28f13,0x4b5741df551e0df4,0xb5841df4b554b4b5,0xbabad3febf5fabac,0x4b54bab5554bc7f4,0xdf55540faa89f1eb,0xdf5eb2e0df79f941,0xc0c556c4b61fae51,0x1fa8c4c3baeb7c58,0xf5fcafbfa06fad51,0xf67febfa5a80fab0,0xbcfd9faaeb551a85,0xfd7fe3f93f08fc4f,0xdf501fc5faa00f06,0xa5f1fc87f548fe11,0x10b0df89f4c8c33f,0xf553b3bad3f3b3b1,0xdfa3ba11f3b3ba11,0x51df8bf89f91fe71,0x1f5562f261df82fe,0x4c8cd1f441df20f1,0xba0cfa0dfda0dfaa,0xba0caab53ba0c3b3,0xb1110e4b153b2e53,0x3b1460df3b3b53b4,0x115fcac3f97f65f5,0x1f4b541df53b5155,0x51]) (by decide +kernel)
def n40_d6_15 := decStates xRoots6 wBank 10 48 [0x6464022f805008be,0x7c468045f3ac0117,0x2f84a008be4e8022,0x45f2340117c21004,0x8be16c022f91b00,0x117c8e0045f0c60,0x22f88a008be474,0x28805f0002017c8f,0x3e0341b2f8401f80,0x17c00036570da0d9,0x32f87606cbe00c1b,0x56571125197c5b03,0x2f8040000d3b8040,0x23f008eb97c0201a,0x78b81f8043a8ae22,0x25008001bc171205,0x3784201000378,0x1dc470005f0c602,0x2e088002b9d80100,0x15c020905716a479,0x43b804070ae011d9,0x5011038771261103,0x2dcae4ec22070ee0,0x20f05f008]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_15 : LevelN true n40_T 6 n40_d6_15 := n40_g6 (decHints n40_P 217 [0x53ba41df3b4bab6c,0xb153b53b6af4b53b,0x53b57f553b47f4ba,0x554b05f53b3bf4b5,0xab53b1cfab53b98f,0x53b351df53b69f4b,0x4b51554bd3f4b515,0xfd5fa1f84f54b89f,0xca8f7c7c4b552152,0x51df7c7c5eb550e7,0xdfa8f4bab15557ca,0xdf4b554b2cf55b51,0xadb53b11cb54ba51,0x553b58b34f59f50f,0x53b5d8f55c7f0e4b,0x1df555e8fa5551c5,0x1c112bf1c110bfe5,0x4c2331df21c1112f,0xb8ca3b3ba8c3b3b1,0xba8ca3b4c3ba7ca3,0x1df4b4b3b3b0e4b3,0xb13b3e1a3b0e4b43,0xb4cf4b4badb53b13,0xb4bf31df4b4b4cf4,0x1df0b4b4badb53b4,0x151c578]) (by decide +kernel)
def n40_d6_16 := decStates xRoots6 wBank 10 48 [0x60108b2f804288be,0x7ced8085f3b40217,0x2f9dc010be088042,0x5f3bc0217cee808,0x10be2c8042f86101,0x213cef8085f11c0,0x4278ec0109e3ac,0x8fc5a8fcf00fc25,0x222f9e31f9e21f9e,0xc25f2761117c498,0x42f88e1f8b21f88e,0x7c5788a109bc9e06,0x2e804790b62bc452,0x5d0044a1740223e,0x34ba7942d2e8022b,0x731740205a5d0041,0x4ea03802004ea011,0x51da011740700800,0xe008ba03800008e,0xe45e01c1a0087d0,0x5104bc011362f002,0x2a5e00a000aa7e00,0x14d22f0051]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_16 : LevelN true n40_T 6 n40_d6_16 := n40_g6 (decHints n40_P 190 [0x3b54b53b881df0b5,0xaa1cb10b53b13b4b,0x13b137f11c11adb1,0xa3b0e4b531df4b4b,0xe4b20f53b13b53b,0xf155cb12f0e4b20f,0x6c0df11b5f502fb7,0x11a115157c0df115,0x113b1e17af1a111a,0x1061df1117bf10c1,0xdb13b2e13b51e10b,0xbfb3b4e1db111db1,0x1e1fba111730dfa3,0x3b119da11adb3b3b,0xba3b17cac5f3b3b1,0x3ba261df3bc0f3b3,0x3b13b5180fa11b0f,0xdf701df5113b111,0xf001ead6faaa7c8c,0xdf00201112fa0fab,0x71fa61]) (by decide +kernel)
def n40_d6_17 := decStates xRoots6 wBank 10 24 [0x4009212f002268bc,0x78010b85e008f397,0x81e3f00d0081e3,0x48e0060103c7e0da,0x101e3f0030100007,0x7e0680203c7e00a0,0x404004ec00c04078,0x9f802880089f802,0x306c0b3f0050101,0x45e0060d8167a0,0x23b003034023f054,0x78028045e00a0000,0x14402f005000403,0x2021f84900a021f8,0xbe01]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_17 : LevelN true n40_T 6 n40_d6_17 := n40_g6 (decHints n40_P 108 [0xb555b61df2e53b55,0xf2e5acfa5551c55d,0xfa551c0b551c1cbc,0xdb3b3b8b8b90fa63,0xf2dcfdb12f1adcfa,0x71df115d0df6cffc,0xc6c971df7c6c17f5,0xaabaab116ca71df6,0xbf5f3bab6c4bfa3b,0x3baccfa7c42fa3b3,0xfa3bad3bae71df3b,0x3b6c3ba29f16ca06,0xa1f112f2afe81dfa,0x1c0b1c0b]) (by decide +kernel)
def n40_d6 : List (List Nat) := ((((n40_d6_0 ++ n40_d6_1) ++ (n40_d6_2 ++ n40_d6_3)) ++ ((n40_d6_4 ++ n40_d6_5) ++ (n40_d6_6 ++ (n40_d6_7 ++ n40_d6_8)))) ++ (((n40_d6_9 ++ n40_d6_10) ++ (n40_d6_11 ++ n40_d6_12)) ++ ((n40_d6_13 ++ n40_d6_14) ++ (n40_d6_15 ++ (n40_d6_16 ++ n40_d6_17)))))
theorem n40_l6 : LevelN true n40_T 6 n40_d6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n40_l6_0 n40_l6_1) (LevelN_append n40_l6_2 n40_l6_3)) (LevelN_append (LevelN_append n40_l6_4 n40_l6_5) (LevelN_append n40_l6_6 (LevelN_append n40_l6_7 n40_l6_8)))) (LevelN_append (LevelN_append (LevelN_append n40_l6_9 n40_l6_10) (LevelN_append n40_l6_11 n40_l6_12)) (LevelN_append (LevelN_append n40_l6_13 n40_l6_14) (LevelN_append n40_l6_15 (LevelN_append n40_l6_16 n40_l6_17)))))
def n40_x6 := toC16 n40_d6
set_option maxHeartbeats 0 in
theorem n40_len6 : 840 = n40_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n40_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 840) (nx := n40_x6) hs n40_cfg n40_l6 n40_len6 rfl
def n40_d7_0 := decStates xRoots6 wBank 10 48 [0x30bc952ec6e7a0bd,0xa0012a7685a4a97,0x13d3b805254bd0,0x21497e0227a5f008,0x24bd000080a4fd06,0x7e80000852778f21,0x40b0a4bd034010a4,0x681a1497a058525a,0x2004293f8050a4b,0x81497c010525f0,0x1050bf00019050df,0x2877800008286783,0x11c00050df000010,0x2008287da7c0a176,0x50bb0f401050eb0d,0x4d81c000286d86a0,0xbb0381426c21050,0x21ba330285e81c0a,0x7e014142f4050001,0x40a17c010020a1,0x4050be01000050de,0x484b13e16bd25d80,0x258bf0f401258ef0,0x2f516e0112c5f06a,0x7c132f40b7acb71d,0x1e099760]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_0 : LevelN true n40_T 7 n40_d7_0 := n40_g7 (decHints n40_P 1064 [0x4669b1e1b61e4b4a,0x41b444b441001477,0x2b52b1511444a144,0xba2ba2b02b1e1df0,0x3b03b511502b2e02,0xe03ba3ba3bb22df0,0xf3b3ba1e3b4c03b2,0xb3b3ba3b8b8b782d,0xa3b9b3b9ba3b3ba9,0x2df13b013b6c1a9b,0x3ba3b642df03b149,0x3b9b003b2e03b3ba,0xbeb3b3ba3b3bc1fa,0xb3ba8c3b3ba3b8b8,0xdba3beb3ba3b8ca3,0xba3b511513bc1f1a,0x553ba3b2e53b3ba3,0xabbabaab2a2a3bbb,0x1b22d09b42c2c9b2,0x40b1b1b225b4e46,0xf3b312df40b4a220,0x4109b9d80ffca02d,0xb6e4024b51f3b3b4,0x4b444b24b290f2b,0x400b0b224004400,0x404040bb49b48b4,0xbb1e04004040404,0xb1e0114b42f14b1e,0x9b9b8b44be014b14,0x444a1e42e0bb08b,0x400400229b4d72df,0xe0101009b0b0b224,0xbb000072df0a2,0x11225b00b0782df,0x3df4b3e0229b4d1e,0x14b51f3beb3b4b10,0xdf2e4b54b154b4b2,0xb5eb54b4b0c4bf23,0xe4b121f4bd43df14,0x180f4b1a1e4b17d1,0xc13df1a151150b0b,0xdf5a73df115bb511,0x112d1115b1eb1583,0xd32b19d0b110bdb1,0x53aba181840f61fd,0xf511e3df1df33303,0xfd1e05ad1e550f91,0x6b1e37bed1e371f0,0xd1002dfa40fa0f2b,0x7b81f2b2b37ba1f8,0x3771b3433536ba0f,0xb1e37b1b0b881b33,0x371f385d0f3bab3,0x3bc3300555cd12e3,0x1b3ab30333c0fa1e,0x35331b0b881b333,0x10f0b550b3330b33,0x31e000f0b00531e5,0x30b3ed0b61f7b0b0,0xe31e51e01b7e30be,0x1e31e05555b551,0x5b0b1e3c0f30005b,0xe51e01b04fe30b5b,0xe01e31e01e1b1e31,0x352e31e1b1e37b31,0x31b2e37b3a303035,0xb7b0b37b1e01e51b,0x4b0bfb0b7e3880b7,0xb7b770e0b40b7b4,0x3e0b8b0b0b8b0b8b,0xb1c01000b1e01c8b,0xf0b01c00b0b60f0,0xe00b0fd0b81f1e00,0x2df0a000104c09b1,0xb9b0b09b012e0f6,0x3df51e00b9b0b2e0,0x5d0f3bebaba3b520,0xb1e54b51c591f5cd,0x3df5b13dfab553c4,0x3df555eb5550c503,0x50f8d555a2e515c4,0xb1c51550b1e51c55,0xf0b51c50b0b60f0,0x1e50b5addd0b1e51,0x13df5a555151c58c,0x50b1c0b5eb512e5a,0x12e58c0b5a1f0b2e,0x307baa7b0a600351,0xb7b000a1e0110003,0xb8b3b3bc5fa3b007,0x8b5d92dfa0c3b3b8,0xb1b35e92dfae02df,0x51154b3b9c2df4b0,0xb3bd30df0c3bab3b,0xba0caaba3bb43df3,0xb862b2c652b0c5a3,0x2bbb992b0b0b82b2,0xbab2b0b2b2bbb0e,0x55ababf92df0cab5,0xab8b8b31134ab9b4,0xabd12dfbbab999ab,0x8b9b9bbb9babab9b,0xb224429b9b8babab,0x3b40b61b1b624b4,0x84440b4b4b3e43b0,0xb62ba652ba582b2b,0xb5b2e2b3b332b0b0,0xb5b2b0]) (by decide +kernel)
def n40_d7_1 := decStates xRoots6 wBank 10 48 [0x72fc132f42404c9f,0x76a00264fa7e0993,0x2dcc504c9f0bc132,0x64f8160996e3a826,0x4c9f2041327cc604,0x9976168265d8420,0x4132f45c04cbd038,0x28265f0820997c02,0x204cbe174132f85,0xb0f615e020265f0,0x7004bc2fc022ecbe,0x3e0090e5f846a093,0xc20060df000da2,0x60c1de018240c1ba,0x7427020183f40005,0x370305e806040306,0x42f060bb1ac182fc,0x20305e806060306e,0x6c060bf0241826c7,0x3057806008306f8,0x40609d0b4182ec58,0x305f0060f0306e8b,0x609e154182f8410,0x2f693a010305f0ba,8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_1 : LevelN true n40_T 7 n40_d7_1 := n40_g7 (decHints n40_P 1140 [0x5b0c3b3b0b0b5bab,0x822b4b22442abb77,0xb44a332b40b81b1b,0xb40b66222e40b4b2,0x822447745b4b4baa,0xba5774b2ba2b40b8,0xb0b62ba682b2b852,0x2b0ba0e2b3b332b0,0xb5bab1b1baba0ba,0xc5770e5bfbaab0b,0xb82b2b862b2c652b,0xbb992b0b0b8882b2,0xab2b0b2b2bbb0e2b,0x134ab9b45ab0c50b,0xbab8b0b9995bab31,0xb44d12dfbbab999a,0xbab0b9b9bbb9baba,0xb33abaaba9b9b0ba,0x5b0cabb5bab990b0,0xb3244224b4b2770e,0xb4b44a99a40b31b1,0xba05fba57745b444,0xa99a0b0b31b1b307,0x7b5b5be0f5bfb5ba,0x659ba577aa1e5b7b,0xb333baaa007b67ba,0xba05fba52ea9baa3,0xb1b33b333b0b0b07,0xaa5b7b5bfb5ba0b1,0x52ba57b5b0b5ba0b,0xb0b0b62ba681b1b8,0x2b9b2b5b0e2ba332,0xa12b5b0b5b2b0b2b,0xb003b0b0b011019b,0xa9b5b9b5baa9ba03,0x2b4b224420b5ba0b,0xdf332b40b81b1b82,0xb4b2b4442b440d2,0x1b624b4b22442444,0x43d2df00ab4ab61b,0x862ba6444ab4b4b4,0x2b0b0b52ba582b2b,0xe2b530df0e2ba33,0x4b2b5b0b5b2b0b5b,0xa5a0eab51154baba,0x43df3bab5eb5ab3b,0xca4b4babaab4b4bb,0xb0b511518ca1aaa0,0xc5baadba53b553b0,0xba0badbaa8c5b5b8,0x41e55bdb5ba0b5,0x3330b8b772b83384,0xdf4b3330b1e30055,0x54bab51154b0cac2,0x3b0c5eb50c3baaab,0xe0c62f31f0ca43df,0xf01fa0c0ca0c8c0,0xf4c34f3b90b242bf,0x4ba6b2244b0f2b52,0x8b70b832b7742b4b,0x1e2f64f2b154f3b9,0x4fa192b92b11331e,0x1ba1b11b111a1e14,0xdf2b09b92b2b1a77,0x2202b02b02b30da0,0xb012b000d9f00010,0x2b802b2b33030012,0xb448b09b74f61b0b,0xb8b1e01e1222c9b8,0x2e9b0c6f9b04c9b9,0x61b1b64b114b1441,0xa001e1001aa77a,0x3381e58b48b442b1,0x30b8b2b8b2b60068,0x8b3330b00335533,0x116c01002205c,0x205c0011e0a0009b,0xaa77a60062002211,0x1e5000a3e0112e0,0x6b38b2b8b2b1e31e,0x2e07e31e53e31e03,0xcd9f8b442bde3c6f,0xf2b3009b1fa0df9f,0x72b833840041e54a,0x553330b888338b7,0x651153330b1e30,0x3303ba3ba3b06606,0x1e31e50333b1e011,0xe35b38b2b8b2b1e0,0xe05e306e31e51e02,0x102202b602b65e31,0x300102b3030012b,0x82552200202b2b33,0xf02e30b8b442b833,0x23330b33550074,0xcab44ab600621122,0x1e34e05c00112e05,0xe35b38b2b8b2b1e5,0xb5e31e5de35e0302,0xb4b3b51154b3b7c4,0xd3b3b0c4b3c3bab4,0xdf5eb55afa0df550,0x5b04fe0a553ba0b0,0x115b10b1e01e11e0,0xb1e07b1e01b7e00b,0x1e00b5b5b0]) (by decide +kernel)
def n40_d7_2 := decStates xRoots6 wBank 10 48 [0x62f49b1fc2126c9f,0xc3f8002317e02a4,0x118bd01400118fd1,0x1407f3dc3f80a,0x10ad2f804280be01,0x40a844f808f797c0,0x403058a53e5421fc,0x63e05f8060814a7e,0x1907cbd0641f2fc2,0x3e768000403e7e8,0x50000107cef00015,0x20f97a000020f9d,0x7ced0007707cfd0,0x2018000f9ba24000,0x780e07cb90141f2f,0x3f8080f9780203e5,0x41c134af7c87f7c4,0x78385e95e0e17a5f,0x3b0640f2fc2c7ccb,0x1f61001e5d832079,0x200f3ec0005c0f,0x1e778000a81e7580,0x103ceb000010,0x1e01e7d80207976,0xc0003cdb00]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_2 : LevelN true n40_T 7 n40_d7_2 := n40_g7 (decHints n40_P 1354 [0x31b1b307ba05fba5,0xf5bfb5baa99a0b0b,0xaa1e5b7b7b5b5b07,0xbacb0b5ba0baaf6f,0xb81b1b82aba2cba,0x95b77ab96b992b0b,0xb5bab0baab5bfb9,0xb62df0a000104c0,0x2f9b0000b00b012e,0x1f9b0c94f92b49bf,0xbab0ccb13f33f2cd,0x2babab81b1b8aabc,0xb03f0c9b94496b99,0x3bd82df9b9babab9,0xf8afbb0df4caaf8b,0x9b011019b4c12cd1,0x9b0aa3b003be52df,0xb9bab0df4c9b0b9b,0xa2cbabacb0e9baa9,0x92b0b0b81b1b82ab,0xb0b0e5b9b97796b9,0xb1d3b8baca03dfa0,0x151151121c1143f0,0xdf903df11e93dfa1,0xb73df115bb511b03,0x15b0b111d8c15ac1,0x10c0dfdb111a4f11,0x5803df5a555151c5,0x27f51c50b50b512e,0x172fdb15c4fdb555,0xaa3b553bdbdb5115,0x2dbaa0edb0bdbdb5,0xb31b1b3244224b4b,0x5b444b4b44a99a40,0xcb4b4bcb4440b4a4,0x92b40b81b1b82442,0x5b4b4b22477426b9,0xb6161b64440b4ab4,0x2c6691dfcc666167,0xfa2661e17b7b1166,0xb9b9b9c272dfb52d,0xbaab2a23b3b2a6b6,0x2e6fbb2d1fa25baa,0xbe6fabb1bfad1f2a,0xb0b61b1b62dba25,0xbdbabb04403b443b,0x40b2c9b0b0b3b3b5,0x61b263f03b4d1f,0xb20203b0010003b0,0xf2e01e13b03b0023,0x3f67f9fc003b122d,0x1a82fe1f003bd4f7,0x82f3be1f003b77f4,0x113b3b5d0df3bdba,0x11adb3b3b87f3bdb,0xb43b41e013b7b3b1,0x43b3b43b3ba3b43,0x24bf3b4b24e42420,0x406064b044b4b24b,0x440b3ba0b4441e0,0x7f952dfa52df03b4,0x403b4d1f40b61b29,0x121e0782df3b01bf,0x10611101212a7f3b,0x3b4a43b2e06061b,0x2df0001003b2e03b,0x120b000bb005b095,0x10611101212e4f5b,0x4e6f45b12e06061b,0x101005c2e05b082f,0x2df3e0a52df0a2e0,0x5b0b005b000b078,0xe1f0006061112121,0x9b020204d1f4f1f0,0x1b0002220005b002,0xb001b001b01b01b0,0xb1b01b1b01b01b01,0xb110b1e1b1002e11,0x5b0b1e1b11007b10,0xb0100b01b01b0b5b,0xa151150b0b0000e1,0x73df115511403df1,0xb0b115b15eb1ac5a,0x11163f1a10b110b5,0x5b10bdb183f1e1bb,0xb110b173f0b11e4f,0xa7f11bb1197f1a10,0xb1e4f5b0bdb183f1,0xb10b10b10b10b5b0,0x1187f3b1e0b10b10,0x5b5b0badbadb3bbb,0xb0b8b10b13b13b0b,0x42cb4b4bcb0b15b0,0x992b422481b1b824,0xa444b4b22477426b,0x822ba2cb2bacb444,0x86b992b0b0b81b1b,0xbfb2b0b0b5b2b877,0x7771e2b42b7b44b2,0xe2b7b2b512df7b2b,0x2b1b1b7b2bfb5bf1,0x93f72b7b71bbb72b,0x4b2bfb2b3b2b3b85,0xb2b7771e2b42b7b4,0xbf1e2b7b2b512df7,0xb0e2b7b2b7b2bfb6,0x3b81b412dfa2b2b3,0x18a88118aba1b818,0x13fa65dba5ed0dfa,0x2b2b33b332b0b0b6,0xb0b3b3b5bdbabb3,0xb3360061e5333838,0x300550b2b2b0b33,0xbf0b1bc0b1b3333b,0xd7f6c7f51e0df0bd,0x5f33b0b13fbc0b1b,0x3310008bf69bf1c1,0x62b60603b333b0,0x1c3b3be7f3b1c02b,0xdfa333ba00063b6a,0xd7faf8f9cf391ef1,0x3b23f38fa2b3323f,0xb3baf0df3bdb337b,0xdb3b3b09f3bdb553,0x8f3b3b003bde0dfa,0xb3b2b68f3b3b33a7,0x38330e3ba3b2b2b3,0x533e588f3b552e38,0xb2b0b33b33000606,0xe22df33b3b3330b2,0xf0b1bc0b68cf575f,0x38fed0dfbc0bdb,0x1cdb0132df330310,0xf00e1c05b5b49f5b,0xb000bb006065b68b,0x30002b078f5bbc0,0x32b]) (by decide +kernel)
def n40_d7_3 := decStates xRoots6 wBank 10 48 [0x30380f2ec0503cbb,0x7a1c01e5d88e0797,0x2f80503cb90140f2,0x3f808079740201e,0x2ccf0000812cef7d,0x578582595e018002,0x4ae0384b2ac2612c,0x325bbea3f80825,0x2a064bf048192fc2,0x3c0c97e138325f8,0x1064b700001064e7,0x325f806000326f80,0x64bf038192fc050,0x40c9761b8325f806,0x10192f805064bd03,0x1295efb8fefb0fe0,0x4ef00408094ef0fc,0x1802129de0680212,0x2b094af040252fc0,0x381295e0684a578,0x2094ae00801094ee,0x22d1de198b45f80,0x7e07f0405a2fc030,0xfc8de]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_3 : LevelN true n40_T 7 n40_d7_3 := n40_g7 (decHints n40_P 1305 [0x1c00db1c008081e0,0x9bf0a05b1c1c51c5,0xfaa6f0b05b00b2e0,0x3535336633030a13,0xb2e3e22df3a3030,0x6034e530b3331b33,0x30b110b323f00060,0xca38381e30b33838,0xa6abbdb5a5bc818b,0xe0b3ba3ba5bbcbc6,0xb2b3a32b368fa3b1,0x52b52b82b82b2b32,0xb530df62b65b2bdb,0x68f2b3b0e0b2b0b5,0x101c02b2b32b32b3,0xf012e0852df0a000,0xdb1c00b00b0a82d,0x2e0c7f0a00b1c1c0,0xb00b02e0df0e5f,0x5f2e08cf0a0db01c,0xadb0b00b02f0df0e,0x7e0df3b0bb03bdba,0xdf5b0bf7fdb5cfdb,0xf3b003b5b0b5b5f0,0xb0b5b5b0ba8afa7c,0x5b0b08b00b03b03,0x303df5a555151c50,0x1c50b50b5eb512e5,0xdf5a50b1c1c551c,0xb50b5db592f2e51e,0x5f5a51c51c55f8f0,0xb50b5db592f2e57,0xf3b5bb53b15faa1c,0xf5b0bdb1c39fdbe7,0xb5509f3b5b0b5b49,0xb5b5b0badbadb3bb,0xb0b58b50b53b53b0,0x822ba2cb2bacb555,0xb0b8882b2b81b1b,0xf2ba2b87786b992b,0xa3b90b0b2b2b530d,0xc0bb2e0112c9af44,0x111bb1002bbb0f,0x13303018b00bb2c0,0xbaab3b3babaaba00,0x1997711a0ca0c2b2,0xa1102ba03b1e0,0x7b11030353539977,0x1515051013131313,0x1010101015151515,0x31118baa8b2e1010,0xa50dbba1e5151533,0xf1a151158b58b5a5,0x58b1bb1db10af19a,0xdbadb15151515151,0xacb55bb8b8baa8ba,0xb81b1b82aba2cbab,0xa2c94496b772b3b3,0x771144558b8b3b3b,0x2aba2adb0b0b3b3b,0xf28aba89b281b1b8,0xb701dfabb0c18f03,0xa9911005561b1b65,0xb3b3bb3f3bdb0e3b,0x1dfa501df3b3bad,0x3b40fa3b3bf4f3b6,0xb7cb75b114455a2e,0xa0c3bbb0e3b77ab0,0x3b0b3b3b0b0e3bbb,0xfbbe6fa3f02b2c0a,0x209ba0501df19f53,0x78331b1b3aab0ab7,0xb0b0b601df61f31b,0xaf401df047009b25,0xba50b0b31b73aabd,0x33ba0b0b033fa05d,0xb5b30b1b1b33b13a,0x53fabb5bdbabb0b5,0xb1e0b3baf4f3ba5b,0xb01101dba161f0e5,0xb0a9ba03b003b0b0,0x3b3b5bdbabb0b5b5,0x15194fa10b0ba45f,0x3bbb5a53ba0b0b51,0xfabb0b5b5b5adba5,0xbab3f3badd5b5ba3,0xe5baabb0b0badb3,0xaa22acbdbacb5bdb,0xb0b225b81b1b82ab,0xaadbadb97796b772,0x221cb11cba2ca9ba,0x81b11b88a217f1a1,0x197791772b0b885b,0x1df1a3b0a0111a1e,0x2b2b00010a1111,0xa1e3f9b16f09094,0x309b79fa02dffc09,0xb4ab749a08f2b2b1,0xb0a0772e0108fa9a,0xb2e02b2b991e0113,0x90909ba09b2e0119,0x9b44badb4b2b2b09,0xb2ba77a2ba7b2b4a,0xa9baab4fadb6b3b2,0xafb2b6b2b3b6ba99,0x3b3baee2df4b4baa,0xe511151511a1e3f1,0x5a2e515155eb1ea1,0x51150debaeb5eb5a,0xf135f1a2f116f1a1,0x151515151515a179,0x511df2ea555aebeb,0x441df77922f7af0f,0x8f3bfc55f28f98b4,0x55fbbf2b2b1309b4,0xbbf58f94ab43b749,0xb1b829ba2cbdbacb,0x76b72b2b0b775b81,0x9b5b6babb97796b7,0x5a8b52b2b0b0baaa,0x98ba8ba31130a8b0,0x5eb5a5355305101e,0xb09b0a030030b52b,0xb0b30b313130b02,0xb2b2b]) (by decide +kernel)
def n40_d7_4 := decStates xRoots6 wBank 10 48 [0x53f9fa1fc2f210bb,0x7c011ba5f004009b,0x8de2f802004de3,0x862738049417c,0x4313d8050c4bd00,0x1f17e020625f0040,0x43e2fc3f0f8bd090,0x71fa000021f1de37,0x20043e3f8030043,0x29497a0107c5f0,0x3010322f8050c8bd,0x20b8767998e1d97,0xecef004490eceb0,0x41b8021d9f600002,0x83b2f8020043b3f,0x770405b802951760,0x40c080f50bc202ec,0x48405d8f21016e01,0x202dc03024203ec0,0x407b8201016e310,0x700c00080df00c10,0x7a2e0405e80a1017,0x2f85d080be014202,0x63f8203997e02040,0x1fb1fc031ccbf1c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_4 : LevelN true n40_T 7 n40_d7_4 := n40_g7 (decHints n40_P 995 [0xf03b3e1df03b5115,0xb2b2b0b03b00dd1d,0x88b8bcb3b4ccb000,0x6b772b883b0e1b3b,0xca3b8b8b70073b3b,0x554b154b4b21abae,0xec4beb0e4b3c4b4b,0x1a4b353df4b1554b,0xb111ebf4b10c3e4b,0xe54b51c550c3bfba,0xb55515ebab5514b1,0xc5a5453df53c555f,0xb565f550c5550c51,0x4baaca3dfbc2dfa4,0xb3c4ba551154c2df,0x3b554b31faebaba4,0xa3afaaa0c2ea7caa,0xfa11a000aa2e050a,0x111e0a001e1621d,0xa2e0101000aa771e,0xb000b0a0872df2e0,0xb1e155eb5a2e1aba,0x5115111a4b1aa1e4,0x1423df115bb511a1,0x11e83dfa10bdb1db,0x1621df1aa1115b0b,0x1df0b98f0b222f21,0x14b3bac1df3b4272,0x7f9b3ba4440001b0,0x2df099b61b295f23,0xb4114f05af02fa40,0x14fab3b3b12b5f09,0x4b4b213b4b15ec3b,0xb4bec50e4b554b15,0xa4b553df4b1554be,0x14bb5f14b0c1e4b1,0xb4b2444242102f4b,0x44b4b24b2e21df3,0xa0b4441e0406064b,0x10db003b40440b3b,0x72df000bb0001000,0xb00b0772df09b06,0x5551555151c5a000,0xdb5db5323df555bb,0xdf135aa5550b50b5,0x2b313366511e3d91,0x138800331335132b,0x311e396f3ab535ab,0x9133005553b33883,0x31df1af333bd02df,0x31df11b2b37b96f0,0x3bfbab113b2b0b52,0xe54b51c553bab3b5,0xe5eb515ebab554b1,0x551c5a5653df53c3,0x55231df1e50c5ab5,0xf3b552e383851af5,0x3000606533e5331d,0xb3330b2b2b0b33b3,0x50b0b3ab883333b3,0xb683381e59977445,0x33b336600dd1df03,0x3b0033550b2b2b0b,0x4b6c44b440444333,0x440011e0a440404b,0x177550b4ab4448b4,0x32df07b61e54a991,0xb37b33833866009,0xb1e03355330b2b2b,0xb2b7b69b2e37b337,0x57b431df10af1df2,0x552b2b3ab3388005,0xab42c1e44b997744,0x42b9b9911775542b,0x6bfc02c77b431df4,0x3b9b03bb40222df,0x531df00022df79b7,0x3a33600683381e57,0x3303550b2b2b0b,0x11013bdb12e3a,0xa0ba62df3b9b0e3b,0xaf9f0a03b1e10b3b,0xb3a331e583386006,0xa553300030b2b2b0,0x511513bcc2df12e3,0xdb3bdb3b0d3b3b55,0xb3b3bf83dfa3b0b,0x2b9adb5a53b1e15b,0x3b8d1dfcbabab3b4,0x2b81b1b823b8b2cb,0xab3b70073b3b6b77,0xfbfb8f409728ba3b,0x2cb55cb58f3bc8f,0x2b733b8778877820,0x33b72b]) (by decide +kernel)
def n40_d7_5 := decStates xRoots6 wBank 10 48 [0x52fc12194bf7f07f,0x4a5f8103297e0b8c,0x194af078652fc0c1,0x2a197e021105f002,0xd442dc0550cbd01,0x48f45d85e3d1760,0x4332ec03020333d4,0x19be01802199ee04,0x30a0333f4030003,0x25857bfc3bbfa3f8,0x7090f7048242fc01,0x485f82e1217e0082,0x2fc01030243dc080,0x6783c1217e06048,0x7c0d090bf0000109,0x5f8041217c1a8485,0x43a2fc3a1fc010e8,0x69be3f8026f97e01,0x3059463e403514b,0x1f3000fe2ebfe5f0,0x3058123e40319c12,0x2091de378245f80,0x48bf3bc122fc000,0x108244d858]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_5 : LevelN true n40_T 7 n40_d7_5 := n40_g7 (decHints n40_P 922 [0x7887782002cb55cb,0x337b71b1b7388387,0x1b3b8b81b23b8b23,0x2bab8ba31df71b33,0x1f3cf723b8b28b44,0x61b1b6ab8bb31dfc,0x8b0b7cb78b113bbb,0xa0caab3b3b778b77,0x3b3b0b8b8babaaab,0xaada3dfdc2dfa10b,0xa1f93df1a51c2df1,0xa5bb5a3baa8d2df5,0xebaa0bdba003df3b,0x31dfd31dfa5b0ba5,0xbaadb2ea4cfaadbf,0xb79baab00b5b04b4,0x3baa01101adb19,0xba0b0a0be52dfa3b,0xb4474744aa9b2ead,0x48b1e40404b54b54,0x909000110303038b,0xb680b0b850bfb544,0xb660b0bed1df7b0,0x50ba3e0b8b330b2b,0xba32df7b0b650bfb,0xb2b0b81b0b8660b0,0xe0b7b7b3e0b8b330,0x449b4448b0b0b6b1,0xbfb5449b2c7b9b77,0x7b0ba32df7b7b657,0x337b2b2b81bbc866,0xbfbbc0b660b7f1df,0x7b85fbc3e7bbcfb7,0x41dfab06ba5f2b2b,0xac3f2b2b7b85f9b7,0xf42c212df005b55f,0x7b962df0c3fa5fea,0xb0bfbcbaeaf541df,0xb8778877820b7b2c,0xb8b0b6b78878b990,0xb49ba44bdba4b2e0,0x41e7a8b8ba0b7ba0,0xb4b0b4b7b0b44b4b,0x47b40b2b2b0ba4b8,0xb0b0b42b4a48b40b,0xb0b2b2b2e0b8b0b8,0x6afaa97799977fbf,0xc7b1e1001e7b55fb,0x61df20ba71df299b,0x7f0b370b1cf1b822,0xb0449330b2b947f5,0x69fc1f0745e1df29,0x6e1df20b9b23bf8b,0x629ba8bdb351df02,0x33a0f1dfadb61b1b,0x3b3bd3f3bdb993ba,0xa3bf3b05f3b3badb,0x8b8b3b3b47fa3b3b,0x8b040b2b249b1e3b,0x1b1b831b05fb0f0b,0x4baec2df4b64f0b3,0xa31f5ab4b4b55115,0x9f0e3beb5a54baeb,0xabaaa7ca7c57faa6,0x3bd3fa3b0caa7cab,0x2cf22f7af97792ba,0x5b2cb22f22fcbd8f,0x997977981b1b820b,0x1df22f22f0b220b7,0xe8fa8fa51df86fe5,0x1dfb51df3b0b24af,0xb1cb1061df971b75,0x7981b1b820b12cb0,0xb110b880b799797,0xb0e1b006644221e,0x11b666115b5b0e1b,0x61b17b1b11b66441,0x61cdb6662b112b4e,0xb2b0b5331e5a8558,0xb4bcb1e5a51c50b2,0x40b81b1b82442cb4,0xb4b22477423b993b,0xb2e64440b4ab45b4,0xb7b12b2e6001b2b0,0x617b6161b6662b12,0x1b2b091df2b62b6,0xdf2662b112b81e60,0x2d2f2a61df0b2322,0x2df003b422df81b,0xd5fd6ffafb61dfa5,0xb2822df28b2a2401,0xe03331e081b3bbb3,0x12e0532df1e03032,0x1df1503301515000,0xabf000332e0115c6,0x301e7b00337b1e0,3]) (by decide +kernel)
def n40_d7_6 := decStates xRoots6 wBank 10 48 [0x5004123f421048bb,0x247e806008247e81,0xc1d048fd1781d0,0x20917a01820091fa,0x123f45e048bd03,0x6e806000247e80a0,0x426048fd00c00048,0x68247c80a0917a01,0x3e00801048fe00c3,0x8000247f004091,0x7004bf2f404048be,0x29717b010f7008f,0x1fe031fc0231cbe0,0x6778061182e7ec08,0x105ce70000105,0xb97e218020b9ee0,0x4172f44305cbf0b0,0x397a028000b9fa50,0x3e0080105cf60141,0x80002e7f0040b9,0x6004ee2dc0405cbe,0x5c028925e8045817,0x8492f802004493,0x400a8e578082497c,0x1400244fd012052f,0xa4897a0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_6 : LevelN true n40_T 7 n40_d7_6 := n40_g7 (decHints n40_P 1058 [0x32dfcc1e0cc00033,0x11d61dfcc1010006,0xcc1e06cfcc01515,0x33030881e7b07b1e,0xf27b014bacf03b43,0x37b61b2dcf02472d,0xb0b220b4d5f86f2b,0x42df842df0b240b7,0xb04b42df444049cc,0x11e08184b4b04b49,0x7b44b40d6f2b2b40,0x81e4b0b448b0b444,0x82df0227b9c2c7b8,0xf0b382df3b8b0b0a,0x8b2b82df020011e9,0x2b003161b229f0b,0x82df942df0001,0x10124f010b000bb0,0x2b0d5f133030001e,0x20061bbb2bb2b1e0,0xa42df0a00010102b,0x11010b09b00b2e0,0x108b2e6221008180,0xc000cc0006607b11,0xb123df4b660025f2,0x2fb1c14bacf113b4,0x4b133df2e4b14b55,0x4b753df4b1554b0c,0xbdcf4bbcf54b4b5a,0xb61df5111c111c14,0xf3b8b0b1183df0b1,0x1c124f1e9f0b373d,0x13e2df1a1115521c,0x3df14e2df115bb51,0x1093df8c10bdb178,0x29f1ccf51155b0b1,0x42421faf11c1c1e1,0x455252571dfa5244,0x2b2b0b344e383853,0xcb4b4bcb3a43330b,0x3b422481b1b88448,0x442b4b4b27723b99,0x156e0332e0333e04,0x332e01515033015,0x24230301e7b0333e,0x5252971df3b52444,0x44e38381b1385345,0x33b43330b2b2b0b3,0x1a1112e5114b114b,0xa2df53bcb13b51a,0x3383382002cbcb55,0xcb33b1b2b2b1b33b,0x933383382002cb55,0x1b1b0b0b1b771b39,0xfa602df3bbc80b2b,0x557771106f181d,0x1df3e1f02df19911,0xf5f1e1ecf84f11e7,0x7331d7f11196f1e1,0xfab2b3347fb71df7,0x7a6b31b31b37b71d,0xb11b73ab0b92b3ab,0xb1bbc1b9b0e1b11,0x1b0b1b9b1b11b11b,0x2df0b1e1a1e1bbc1,0x81df0b482df0b1c8,0x1003e14f5fc7f112,0xb10b742df19b1100,0x10115b0b11192df9,0x5515155ebab4e1a0,0x1ab55110c1ab5151,0x4b1e71dffb157fab,0x55155eb1550e4b11,0x14b54b5a1853df11,0x1181dffbab11510c,0xb473df0b1283df0b,0x84f1e0df11281df0,0x883df11551553e15,0xf1a5150b18c0bdb1,0x7445511ecf106f27,0x535abab993898987,0x14b3a0b0b3ab3388,0x115511e54b1114b1,0x510c51511a1953df,0x101159f0c581df,0x100b01010001010,0x4b3c3b5fb3b03b2e,0x11a3b4b3c54b4b55,0xdfa3b1e5113b53b5,0x54b51555154b5260,0x53b4e51515554b51,0x515155515153b53b,0x53b2e5150b515155,0xb313773878789953,0x10b0b1e388005553,0xeb0b551551db1a4e,0xb511dbdb5151155,0x382df3b8b00a82df,0xe10cc2e0df112bf0,0xb001001b32df1a5,0xb1cc9b0103e1009b,1]) (by decide +kernel)
def n40_d7_7 := decStates xRoots6 wBank 10 48 [0x1008672f803520bd,0x460b176018100b1f,0x58bb00c0c058f90,0x45d8060082c7d802,0x58bb040162ec1d05,0x5d8060002c6d8000,0x403078163e426058,0x7c0c3d8061402c7c,0x6f000080a8fd81c7,0x581517e00002151,0x20042a3f8050a8bd,0x81517c010545f00,0x30c3f2ec2f0fcbb0,0x60007e578161f96e,0x742d0fcbb2503f2e,0x5f0a61f97c0687e5,0x5491fe081fc020fc,0x50ff048fe332925e,0xb1fc03040c13f60,0x105b800138107ec,0x2dc00004083bc79,0x105f8200416e0581,0x20fb318082fc2c0,0x1900417a07000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_7 : LevelN true n40_T 7 n40_d7_7 := n40_g7 (decHints n40_P 1156 [0xb01b01b2201b6022,0x4b66001b61b66061,0xdf1ab4b4b1114b11,0x15115515510c1233,0x6116661b1b1a51a5,0xb1e7b9b0e7b9b116,0x3e69b2c0e7b9bfb9,0x11e7b62b1e161b,0x61b611662b661661,0xc6617b61126f612e,0x1b66117b7b115c6c,0xdf891df3e12b1b2b,0x1df191df165e1991,0x2bcc17b1e0161649,0xdf317bf7b001cc2b,0xb2bb81df169b1a91,0xe81df7b12f751df2,0x1fb161b61b1f81df,0x2b2b7b67b6fb6bfb,0xb2b6b6b7bb9f00cc,0xfb12b2b61b61b7b2,0xb0e7b67b6fb7bfb1,0x66bfbf00b81df2b2,0xc61b2b2b7b12f6b6,0xcc11012b2b60006c,0x636fcc165e1c91df,0xbf7bdaf7bcc2e161,0x1102b2b0002b2b17,0xf113002b2b0132df,0x16162c62c3e1b91d,0xe81df6b111591df1,0x61b02b2b0002b2b1,0x36f2c163e12b2b60,0xf7b2c7bb81df3e16,0xb2b06612b2b1f81d,0xb612b1b66621b262,0x2b11b1e61b1e61b1,0x291df1e1661b1b66,0xb1667b7b11391df1,0x9b1119b111591df9,0xb2b5661136f9b111,0x30b2b0b2b0b1e650,0x35fb5a51e61e82b3,0x2e6332e60b52b553,0xb30b0b2b2b0ba33a,0x27b2b2cbfb2bcb32,0x782b993b87788778,0xb2b2b5b2b7b2b87,0x2f91df9b4061b10b,0x1df3a1df331e161b,0x1029b1b81b84102a,0xb10013e010100010,0x1a1df10000b00b01,0x15213bfb1115159b,0x512e51515154b555,0x50a1df1fb154b551,0x51515551553a1df5,0x151550b50b51512e,0xf13b552a1dff91df,0x3b7b03b55111a2d,0x1e00b2b2b0b03b00,0xb3b2a2df0c3b503b,0xb03b0003b1b01553,0x1ab503b000b2b2b0,0x10130ab55113a2df,0x18bab9b8b2e43300,0x9b09b04ab4001ab0,0x9b0e3b4a2df4c3b0,0xb3b42b46b4003b3b,0x3b3b00a9b0e3b2b2,0xdf13b11e03b3ba9b,0x592df13b1e15a2,0x3b00a3ba3b13b008,0x3b15116a2df13b51,0x3e1df03b692df0,0xb03b1e0a3ba3b03b,0x44003b1592df10e3,0xb4ba3b0ab3ba44cb,0xa2df13b3b9b3bcb4,0xb4b112a2df1c3b15,0xec3ba3b11a3ba3b4,0x2df53b10a3df13b5,0xa3b4b4b24b4b115b,0xb11cba3b1ab11a3b,0x40088001b0180abc,0xb4bcb000b440b499,0x83b0e1b3b848bcb4,0x48b0b000b4447748,0xb7ba0b48b1e4ba3b,0x4447742e1df0baa7,0xbcbaa448b40baa0b,0xcbcb4b4b7a2df4b3,0x2b0b444080082442,0x2cb11cb03b440b2b,0x70b4994008008200,0x1df45c20b0b000b7,0x80080abcb11cb4a,0xa0a0042b2b449940,0x20b1df5b1df03f40,0x2061bca1df2da1df,0x4440b4ab4420bcb4,0x3b49b7b424ab244b,0x9b1b1df3b1df4409,0x34444b4577bba1df,0x49940429cb920304,0x44bab44b4ab48b44,0x44b409b49b42ab20,0x42b444ab22bcb424,0xb49b42ab27b444b,0xb4ab40bab3b4ab4,0xb33f7b0b2c29bab,0x1bfa1df14b1df13b,0x1e4cb4222b6ea1df,0x77242ab664b4b42b]) (by decide +kernel)
def n40_d7_8 := decStates xRoots6 wBank 10 48 [0x1528082f4f0020bd,0x6048107c8120417,0x20fd00c01020fd0,0x201820041fa0183a,0x34082f403040083d,0x107e8bc0417a0,0xdd00c00020fd014,0x680a0417a0180004,0x3e14c082f85b020b,0x8000107f004041,0x5104082f004020be,0x7c00a985b806a597,0x2f46e830bd008592,0x45e8003717a118dc,0x24bb0bcc92ec031b,0xe29a57c1a3f85a6,0x40008c1533d4d1fc,0x702a578001782a75,0x2b054af040152fd4,0x2a578060002a678,0x4054af098152bc2c,0x2a758001682a7583,0x2f471054bd038000,0x27681a0a97a3302a,0x5054bd0140005]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_8 : LevelN true n40_T 7 n40_d7_8 := n40_g7 (decHints n40_P 1269 [0x604b499444cb9229,0x79779550a0a24206,0x60660010b0b991e0,0x7b9b7b9b00227070,0xb9b7b9b7b009b6e6,0xfbfb7b7bfb3e67,0x1df9e64c9b9bfb1c,0xb9b7b6a1df7b005a,0x6f9b09a1dfaa1df7,0xb7b0b001e64c9b0c,0xf9b7b9b7b0b9b0b7,0xb64c9b9bfb66a32d,0xb7b8a1df9b7a1df7,0x609b02c9b2c9b7b9,0xa1df26b1df740026,0x7420bba1dfa8f9b5,0x77a1df420b46a1df,0xf9b9c4c9b1e42244,0x449b2c449b9b8a1d,0x1e43bcb4223b4414,0xe9b422ab664b4bab,0xcb4220b44ab444b1,0xab664b4b4440b8b4,0xb9bd82df0b22422,0x1df4c8b1df0b8b3b,0xb0b8b9b42c29bffa,0xaa1df67b2ab1df0,0x4182df4001e19b9b,0xf5b0bbb09b09b42c,0x1f2cb1f2cb1f7b1d,0xa1df2c08bfea1dfb,0xb9b0e2cba1df2c09,0x11019b4c19b9b009,0x79ba70b3b003b000,0x64c9b0b9b9b0b75b,0x1e42264229b779b6,0x447b1e67b1e67b22,0x14bab229bca1df77,0xb3b0e4b14bab0e4b,0x4b9b4bab4bab4b14,0x9b9b4b9b1e4b9b4b,0xbab4b4b514b54b4b,0xab4bab4b553b4b54,0xdf4b0c1e4bfb4b4b,0x6f3b1df4bab4b6b1,0xb3b0b94f383df0b1,0xdf7b1df63f8b1df8,0xb115115aa215f4b1,0xb72f983dfdb3b553,0xdf0b1df0b8c8c0bd,0xfa4f9b1dfa1a1f91,0xdf9af1b1df2dab1d,0x461e41e2d31df2b1,0x45e61e4de25e4222,0x6422074f05b1df5e,0x40b7b649b40b0422,0x7cb720499452249b,0x23b24b04b3b47742,0x10c5ec0c03b44004,0xab4b2df50c11a3df,0xfa4b553b4b4b154b,0xa1dfbb1dfa0ca53d,0x7ddb1df0c4b0c4b0,0x5fcb1df14b4b0c11,0x77461b1b61e4b4a3,0x7474114a1e410014,0x1e61e4b42b4472b4,0x4141114410014774,0x1dfa14b1e1417fa1,0x1b11b62e14b14beb,0x1a1a7a7a001b6a6,0x40b042264220a100,0x3e61e4b747470b1e,0xb54401011174741b,0xb550b0b8a2df10,0xa0bfd1df00bb22df,0xa2df13b50000ba0b,0x3b792df03b15119,0x3ba3ba3b1e1df,0xb3b89b3bcb3bdbcb,0xb3b5b770b883b0e1,0xaa2df4b3b4b07703,0xb7b7b3b2b43b1e4b,0x4447740e1df2b3b3,0x443b44b3ba2b2b3b,0x4bba2df4b3bcba3b,0xe1b3b843bcbcb4b,0x2b2b0444774883b,0xa1e01096b09a3b44,0x292330a1126b2020,0x3300100102a21a29,0x3b02b0062b60603b,0x300063b63303b111,0xb1e020bcb023,0x3b00b9c7b22208b2,0x4007b00404b04ab0,0xb24403b27cb72077,0x9b00bb0010a3b423,0xdf1092b0922b2020,0x29b29b0001111c1,0xb3b4c001300301a0,0x22b26b2ab0e3b9b3,0x993b23b2a9b2b2b,0x22bcb0203b1e01,0x3b1e4b99023b202b,0xf2b3b3b7b7b3b2b4,0xb42727244774cd1d,0x9423b24b3ba2b2b3,0x63b60603b1e0109,0x1e063b61113b03b0,0xb1b1013b1e11e03b,0x3b01113b03b11e03,0x74b0011e0a3b1110,0x774dd1df1e0cb722,0xb03b2424443b0440,0xb7ba0b77944971e4,0x444774ed1df0baa7,0xdf00aa94940baa0b,0xb4223b0003b00692,0x3b2423b003b044c,0xb782df3b0a1e3b4c,0xb3b03ba093b8b903,0x109b3e03b3ba9b3,0xd1df000792df1e01,0x23b020b0003b03bf,0x223b003b0000bcb0,0x3b0]) (by decide +kernel)
def n40_d7_9 := decStates xRoots6 wBank 10 48 [0x6310152f853054be,0x80002a770040a97,0x120e2f804054be0,0x601a9e5e8009817e,0x40232fc000042333,0x210464f8381195e0,0x40208cbe0b4232ec,0x7c223fc203fc1e3f,0x7d001502bc00388b,0x27895f098ff090,0x52f6141fc003c4af,0x23596f0b0fe01c2,0x6b2fc1d1acb70,0x4578027915f0b8fe,0x4273be181fc003c,0x139361604e5f8000,0x4272f42109cbb084,0x5802179770c8fe02,0x3b0002f2ec1d0bcb,0x17a009865d870179,0x786c7f8687f034f3,0x2061d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_9 : LevelN true n40_T 7 n40_d7_9 := n40_g7 (decHints n40_P 1290 [0x16a2df2e14b4b13b,0x4b14b4b3b1a2df11,0x3b14b14b13b13b4b,0x2df110b1113b13b1,0x3b13b8a2df0b119a,0x13b1e10b3b10b111,0x2df5113a3df11555,0x1e4b13b14b4b3b2b,0x3b5154b54b13b13b,0x3df3b1a0e3b8b8b1,0x3ba13b773df13ba7,0xb3ba1c1df3b13b11,0xe1a3b1cae7f3b1c3,0x14a3df115551b2f1,0xb1113b13b3b2df51,0x51510b3b10b13b13,0x5acdb13b13b13b11,0xb2df5db15a3df1db,0xb113b553bdbaadb1,0x110edb1db10b5eb0,0xc1df93b2ab401edb,0x422bc7b2c49b4b4,0xb74770b4440b0422,0x44990077133034b4,0xadb993ea33fcaadb,0xa9baa11aa6c1df,0x724aa6ba00aa11aa,0xb2b42b1e4b0bab42,0x443baa3b47742ba7,0x6ba446ba442b44ba,0x1b1b11abab0e1b2b,0xea03006a51151122,0x1fa0066a66603301,0xdfaab4b4bab51152,0xe4b3b553b0ca333,0xaa6c1dfaa17ca4ba,0x1b1b842bcb4b4bcb,0xb27723b993b47748,0x81b2bcb11cb6ba42,0x1b1b219916776844,0x4ccb111b2b0e1b12,0x77081b1b82b2bcba,0xa2b2b22b2b249940,0x1df093b29b400e6b,0x530df7b6b49b4b7c,0x11a2b000a00a9910,0xe29901006b2b00a1,0xe2a00a5c449b1e61,0x40b404a6e644602f,0xb3bdbcb02b00b42b,0x70b81b1b823b9b2c,0xab3b07703b3b5b7,0x3b077427cb72004b,0x644423b244b4b3b0,0x203b9910a3b40046,0x21113b02b0022b20,0xb3b006061600023b,0x82442cb4b4bcb00a,0x23b993b477481b1b,0x5b0b6622aa4a277,0x3bcb223ea5c61e20,0x2442cbcb55ca2df5,0xb2b0b34338833318,0x9877444533b440b2,0x22535ab354993898,0xc1df0b0b34333818,0xb4b40b4480b8483c,0xb448b0b88220b4b0,0xdf2ec1df93b4ab40,0xbcc1df40b81b2dc1,0x8877821b1b2cb11c,0x11b21b1b21991877,0x773878783993532e,0x81844224553b33b3,0x33b3399530b0b2e3,0x5550b30b3380b838,0xb33380b800020b2,0x824422bcb4bcb33a,0x783b992b40b81b1b,0xa2dfebfc2df40b87,0xdfa3b522dfda2dfe,0xa702df3bb02dfcc1,0x22df8db0d2df4310,0xad1dfa6b3bbb3b89,0x1e31e51e03e381b2,0x7e3033555fa2df55,0x1e37b2e0333432df,0x1e37b3000bd1df00,0xdf0b53e30b7b7b0b,0x732df0b3033e50b2,0xe00b07b01e30b1e3,0xe3880b7b7b0b37b3,0x106c01ea3df0103,0xd1df2e0dc1df0a1e,0xb00010000b00b00,0x2bcb4bcb03f9d1df,0x2b488481b1b82442,0xb5540b4487783b99,0xe3838533e52b2df3,0x2b0b33b330006062,0xdf533b3b3330b2b,0x80b80b850df0b585,0xb2b0b0b69b60e0b,0xb550e0ba0b0b8b33,0xb3855531e53b2df0,0xb062e3838832df0,0xa0b00030606fd1df,0xb530b2e30b33b0ba,0x7b62b62b82b8fb52,0x1df2b3b0e0b2b0ba,0xb552b2b32b32b3cd,0xe3838533e55b2df3,0x2b0b33b330006062,0x404433b3b3330b2b,0x4a04ac1df9c1df1e,0xbcb1d2df3b0ccb40,0x1b1b822b6b23bcb3,0xb22b2b23b3b8b8b8,0xb824424bcb4bcba3,0x7723b993b40b81b1,0xab2dfeb2d2df40b2,0xf3bc02df3b96b2df,0x7e1df0ee1dfa802d,0x771]) (by decide +kernel)
def n40_d7_10 := decStates xRoots6 wBank 10 48 [0x1030f700001030e7,0x185e8580617e2180,0x3d4030040c3f4c80,0x6008187a81a00818,0x30fd00c1d030fd00,0x5e81a0617a018200,0x4050000c3f45e030,0x186e806000187e,0x3d00c26030fd00c0,0xf25bc383f80a061,0x31e4bd018792dc01,0x6b0e8fe002a25780,0x1fc001d0bd004742,0x23417a068d05ec3c,0x47f8807f87c7f01,0x3f9c83f8027217f1,0x6231fc003c0af888,0x78022917e000e25f,0x241fc351fcbb1487,0x81477c4a3fc,0x7072262bc2c028bf,0x8ac678380395,0x4092ec1c158af0,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_10 : LevelN true n40_T 7 n40_d7_10 := n40_g7 (decHints n40_P 1131 [0xf117b2df01eb0500,0x92e01e19b2df8b2d,0xe1df4e0012df0099,0xfae1df009e1df008,0xdf771e011000be1d,0x1df9b20f003bf4e1,0xd2df074e1dfab4de,0xa6b3bbb3b22c2db3,0x42b44a44b4b44ab7,0xbb2cb2df6c772266,0x1df74a51df5c0bb2,0xa2e010111ab007e,0x1df52fde1df1e43e,0x1bb2df6c010008e,0xe0a4e0bbbb000111,0x1df02cfde1df4413,0x40ce1df00be1dfae,0xb5d449c0b0b2db4,0x1e404b4b4479ca9b,0x5c4042206649b04a,0xdf44b440ee1df5c,0x448ba1e47b4b4b95,0xfa3df224ab22660b,0xb0e82df01eb2dfdb,0xdf010b582df3b8b0,0x2df20c2dfdb029e1,0xae1df061b0b8b2f8,0x1db2df6c01005c00,0x282df2c0001110,0xe1df12e01a000bb0,0x5c1e05c00be1df07,0xc20ce1df0bb2bb6c,0x1106c010b3df0105,0x60b09b0a2e09b2e0,0x2dfab0ccb2277006,0x22b6b2abcbabcb4d,0x3b223b8b8b81b1b8,0xabbbbbab9b22b2b2,0xabab55bbbb8b8bbb,0xab0b9995b1177abb,0xb44a7baaab9bab99,0x40b4a444a22aa0b0,0xc1e2000b0b1b1b22,0x4a5ba5c0b0baa5c5,0x2b0a3b099111a014,0xcbacb2e01000a000,0xb0b81b1b82aba2ab,0x3baba07703b773b0,0x4b1e041e040b0b3b,0x4b12e0114b5c2df1,0x40040404040414b1,0xf01ea777ce040400,0x2126c2dfa123e099,0x202092dfa0211101,0x7a0006061b1062e0,0xb0a2e0a0099f0a7a,0xb824a42244bcb4bc,0x27721991488481b1,0x4a042c1e4011414a,0xa0a3e01102240,0xbcb2ccb220b0a08b,0x23b81b1b822b6b23,0xb9b22b2b23b3b8b2,0x24424bcb4bcba3b3,0x3b993b422481b1b8,0x424bcb4bcb442772,0xb422481b1b842b42,0xc2df40b27723b993,0xb0b243bab3b3b4c9,0x9b2b2b4ccb9bcb7a,0xb82b2b3b3babab5c,0x3b223b8b22ab81b1,0xcb4bcb6b6b22b2b2,0x7481b1b842b2b44b,0x1a01112772199147,0x2b0a3b1e0aa09911,0xabdbcbacb9933010,0x3b0b225b81b1b81e,0xb4bcc2df07703b77,0x3b90b49b492c3b49,0xf9b4cec2df010b6b,0x2f2b2135e1df721d,0xb9bdb0f1df947042,0x1df9b0b0b4ccb9bc,0xb0b8b8b9b6e1df26,0x7081b1b9b1b889b0,0x9b5b0b220b499407,0xd91df13131b301e3,0xcb5e2df2b1cb3a33,0x1b1b82b2122bcb2b,0xe2b82b2b812b12b8,0x1b82b2122bcb1cb3,0x87781992b0b0b81b,0x2df6d2df0b0b2b2b,0x2b181877b3b7b15d,0xb4b2b4b6e2df2bfb,0x4e42df2b7b43b3b2,0x2b3b2ba771e2b42b,0x3b2b4bfb0e2b3b2e,0xb2ba771e2b47b43b,0x3b1b1e2b3b1b7771,0xfa5337e2df351b2b,0xf42df305a1e5cd2d,0x22dfa3330a2e0333,0xba1e3a1e39992e36,0x4b8e2df2bfb2baa2,0x2df2b7b4aa2b4b2b,0xba2b7b2b2b42b405,0xe2b3b2ba2ba770e2,0xdd2df55332ba2ba3,0x60633533e5ed2df,0x37b4e38385a1df2e,0xdf37b3330b2b2b0b,0x333f1df4f1]) (by decide +kernel)
def n40_d7_11 := decStates xRoots6 wBank 10 48 [0x5024bb00c01024fb,0x4936080125d83,0x936c00024bb0,0x2a915e130125d806,0x7c0154caf89c7f00,0x2a0fe0198a4fc503,0xbf8a47f00d542fd,0x717e001ca5780036,0x3f00001078ef1bc1,0xfe1603c5f9de0f1,0x51bcbf0346f2fca1,0x5f150fe218de4f86,0x3007f5547f121552,0x25fc563f8066017e,0x4f7278012fc9d00,0x5b8c40096e068160,0x403040013dc10004,0x79000097f1600257,0x6f150012fca3004b,0xbc0097e0001a009,0x4df00035004ef,0x5e02800009de0180,0x13bc0e000013,6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_11 : LevelN true n40_T 7 n40_d7_11 := n40_g7 (decHints n40_P 1108 [0xf1df1069b4cfd2df,0xf2f1dfb51df2b2b1,0xb0b36f1df5f1df85,0xe0b6b0b5650df50,0xb86a1df9c0b69b6,0xb8b330b2b2e0b1b8,0xdf9c8b1e0b6b0b0,0x1df5bf1df59c9cb7,0x9c9c4d1df9f1df3d,0x9c4a1df0b69b69c6,0xdf8a1df7a1df9b9b,0xc1b89c86b6b9c042,0x8f331f1df2b2b9c9,0x31df2f1df0b660bb,0x31e06b8f1df2b2b4,0x2e35550e2df3e53e,0xdf009a1df2e03e35,0x2df3e302e3000142,0xb19fcf1df0b6e323,0x53336b2e33f1df30,0x32e531e52e2df0b5,0x342df0b06aa1df03,0x32df0b382e030606,0x401df7b0b4e38387,0xb6b6b0b34f1df0b,0xf002c036b0b3e30b,0x1c56b51c01c1e2d,0x42df006062c62c00,0xf11e0332df0b0002,0x5f6b6b8f1df05f1d,0xc036b2b0031e02ba,0xc0001c01c52c5002,0x85e03342df2c032,0xf7b2c7b1f1df0008,0x360633002b06f1d,0x9900555a356b2b00,0xcb5cb3313773a1e3,0xb877878780302025,0x13b1133b0b770b33,0x11b3b11b77001155,0x313b17731b7cb731,0x8780202035cb5cb3,0xb771b388387783a7,0x25b21b1b11b333a1,0xbc0b1b1b17b1b21b,0x11abab1b1b111e1b,0x1b21b1b1cb1cb11b,0x78bc87b0e1b25bbc,0x199187787b1b1b78,0xbbc625b1e11b221b,0xe2df3b4bcb1b21b1,0x3b484b04bcb4bcb9,0x40081b108444848,0xb440b2b2b0b4441e,0xdf2a42df23e2df03,0x93b4ab40b61b942,0xb2991e14e2df3b11,0x20203b330013e023,0xe2df334402b0022b,0xdf1b61b681b29b2b,0x1152df9bae2dfce2,0x1b61b61b61b641e0,0x2e1b1cb1cb1b111b,0xb11b11b7b1ba1b0b,0x1b48489b80b1b5b1,0x111b221b19916776,0x8b5c0149b4b523df,0xb31b0a72df5723df,0x3b3ba0c3bbb3b3b2,0x3b3bbbaba3b3baab,0x5cba3bc5fa0e3bab,0x2535cb5cb923df3b,0x33b3338383b38020,0x3df3b4b20b1b1b0b,0x424b044b4b24b2a2,0x440444242d72df3b,0x7b000406061b1064,0x44a2b2b3b444000,0xbb23df3b4bcb03b4,0xb424b044b4bcb4bc,0x8081b1084442423,0x40b2b2b0b4441e04,0xbc23df3b0ccb03b4,0x3b5b23b0c3bcb3bc,0xb3b1b81b80b3b25b,0xd23df0b220b3b3ba,0x2fb81df1f1df25b2,0xb0bcbe23df0b1cb2,0xb2b72df0b12110bc,0x1b0b81b0b1b80b20,0xdf0b880b10b12e0b,0x5203df794204b103,0x1e03dfdf1df79978,0x5b13dfab5740ab01,0x37738ab84400531e,0x9932b2b3ab988893,0x13dfab0c3002dfab,0xeab9b0c0c55ababe,0x92b96b97b7b11770,0x2dfab99ab2b2b44,0xf1df09bf13df08f1,0xf202df72b2b012f2,0xaeb55aabbf302d,0x123df1e7aa1e91e1,0xf2df5433df79424b,0xb4c533df79978053,0x2b43baab3b95f9b3,0x2f2df4c633df7ab2,0xb47b452df8e1df3b,0x33dfa902df0905f9,0xab02b03bab49b4b7,0x71f114f2dfc33df7,0xfe2fa7191722df7b,0xb3bbbb4002c1f33d,0x7f2df243df90e8f6,0x2dfe1fa9e1df3b9b,0xdf2b9b9bd22dfa55,0xf2df343df9fcaff1,0x123f3b111652df19,0x3911601df7b7beda,0xe1df9bbf2df443df,0xe2b47bf4f1df7baa,0xa102df1]) (by decide +kernel)
def n40_d7_12 := decStates xRoots6 wBank 10 48 [0x4cf0dc00004ef,0x5e218000099e0180,0x2bce8004af0b0012,0x27784c0095e24002,0x7ce9004af00c2600,0x5f91a0097e028025,0x4bf128012fd3a004,0x97e2d8025f88400,0x123c8a004bf18c0,0x2778420095e108,0x139e2d004b710c3d,0xe00002738002600,0xd562fc034acbf1,0x43f93a3f8064e17e,0x38752dc000f0bf27,0xee5f8703a96f1,0x405044bf000112fc,0x595e068165f8223f,0xb2fc0302cbf0000,0x165b81a0596e3b0,0x302cb70000b29c06,0x700596e3b0165b80,0x341d2fd57074bf0,0x900e95e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_12 : LevelN true n40_T 7 n40_d7_12 := n40_g7 (decHints n40_P 1277 [0x32b2b1cf2df543df,0x43dffe2dffcdbdb3,0xefc5f2df11fcfc7,0xf452df9bd5f152df,0xf7e1df09b14fc72d,0xf552dfba1df0be1d,0xf378fc22df11aa82,0xe81df33f1df5f1d,0x8f2b2b902df2b6b0,0x202df501df112dfd,0xb843df3b11f00c3f,0xba11f3b3ba20f3b3,0x2df3b3ba4e1df3b9,0xb71dfa3b722dfa90,0xa3b2b6ba3b333b3b,0x3bb43df3b0ca0e3b,0x3b9ba0c3b0caab3b,0xb6b7ab3b11abaaab,0xb3b73b2b2b3b72bc,0x31e5c43df3b59973,0x3933933383b81e05,0x9973372b2b788873,0x4b24b2d43df3b4b2,0x2d72df3b424b044b,0xb0004060644401e4,0x2b3b472227440007,0x3b460df997047a2b,0x460df113b3be43df,0xe13b3b000e3b9b3b,0xb72b2b72b76b7001,0x1df9bf43df9973b3,0xb2b4f81df6f1dfce,0x3df3b19fca302df2,0x3b11b001e1551105,0x71b71e3117b1e11b,0x3df9971172b2b71b,0x43bbb003b09b0125,0xb02553df3b7ab42b,0x78b22f2b2b0b98f2,0x2b5653df93b402df,0x3df93b0b2b1b0b0b,0xcf2b17b61b29b275,0x2df7ab89f2b2b3b1,0xb2b1b1853df93b50,0xb602df38b82b32ba,0xb37b81b02b53df93,0x702df0b2b2b0b2b0,0x2bab29b2c53df93b,0xb802dfab8b2b2b3b,0x13de1df4cf53df93,0x51097902df7922f,0xafb51f2dffb53553,0x5df2dffb57b55a55,0xa07b037b007b3afb,0x752df7b07b00a00,0xb131131131313a7b,0xfa7b3ea9991c0f37,0xaef2dfafb55aaaf6,0xb0aa007b7ba5fb5a,0xa3a131a7ba111a07,0x1ea7aa73ea991c0f,0x94410551a9aabb99,0xfa1551a0a3e71e09,0x1a1099f101e1ff2d,0x17a17aa771e31a5e,0x3b3badb551e3b331,0x3b7b3b7ba112df00,0x3b8b8b77a0fa113b,0xf473b1302aa3ba0e,0xab1302a441dfab22,0x7b7f1df28baaba47,0x8f3b212df22f093b,0x4b044b4bcb4bcb2,0x9000408082e42424,0x2b2b0b7422247922,0x5cb5cb0312df440b,0x8798893838020253,0x3df330b1b1b0b78,0xb8e22df36852df53,0xf1dfabbc0b171b10,0x2b2c62b620f52b5e,0xb2b0bab2b82b82b,0x9512df2bbb2bbb0e,0xfb52b52b2b92b92b,0x2b82b82b2b7b62b6,0x2b9512df2bbb1e0b,0xf02403df2b2b92b9,0x40b61b952df2a52d,0xf5163dfab493b7ab,0xf1fe52df0b0cc03d,0xba6ff22dfd52df,0xfab712df0b03b972,0xb05b01263dfff1d,0xccb0c0cab9b79b9b,0xabcbabcb363dfab0,0xb21a1df9d1dfab0c,0xeab9b0bab25bab5,0xbab1b81b84d162df,0xfab0b220b3b223ba,0x44b463dfab9b531d,0xd03dfeb4942ab03b,0xbeb5eb5ebeb663df,0xb09b03b9bbbebbbb,0x62dfbb812dfbbbb9,0x933bbbb1313bbbb5,0xbb2b2b912dfbbbb9,0x8b9b9b8b8bbbbb8b,0xb09b09b22763df99,0xab4aba2b2bab1349,0x63df9a12df812df4,0x949abab0b2bab4c8,0x151f03df94912df4,0x9b00ab0ab4040015,0xb9b8b49904403030,0x4454b013df09b8b9,0x40034349b44224b,0x51009b49b48b499,0xbeb5213dfeb53553,0xeb9b58bbb5bbbb5e,0x9b09b03003bb8b5,0x12df9b08bbb0bb9b,0x3bb8bbb0762dfbbb,0x331331bb3bb13131,0x2df9b8b8bbbbb8b1,0xf0110999bb8b9bc1,0xb09b2e015151313d,0x38b08b004041e09,0x41dfab9bab110303,0xdf9b000b12df9b08,0xc413df4490909e12,0xb49b49b9b4c59b54,0xb0e8bab8bab13139,0x9bbb9b9bc12df9bb,0xfabab99b949f12df,0x2e49b4b4454b513d,0xb9b9b48b0b0b1343,0x24ab94949f12df4b,0x24b28b5c900b49b4,0x1b64448b42420e4b,0xe43b003b42baa1b6,0x42b1]) (by decide +kernel)
def n40_d7_13 := decStates xRoots6 wBank 10 48 [0x716c1d27c420749f,0x7e2183a4f8c60e93,0x622fe301fe2f1,0x43f8006117f188fe,0x7c5e040bf8cc7f8c,0x1800081be000205,0x428040bf098102fc,0x780c0816f1a0205f,0x3f8dc7f8d87f8d47,0xfe001e857ab07a1,0x72007f00c9f2fc9f,0x30578b11c15eab8f,0xe72be391fc001,0x71d8fe518ff1d0fe,0x2caf0002b2be3c1f,0x3f8a83fc7a3f8501,0xd2bc00034bf8f8,0x493f200ff1f8fe00,0x7f9087f9047f00d5,0xac0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_13 : LevelN true n40_T 7 n40_d7_13 := n40_g7 (decHints n40_P 1195 [0x2b2b1b1bab7bfb6b,0xb4b776baba31dfab,0x1e0b8b88442240b0,0x4b4b70b47448b0b4,0x44b31dfab42b6622,0xb2b2babaaaba6b77,0xbcb6b6b776bab3b3,0x4442420e4b44bcb4,0x73b993b42b1b81b8,0xcb42b444ab742224,0x991e383802025cb5,0xa13df2b2b71b1b73,0x17110b87b6f62df5,0x11cb1cb002dfab7b,0x9942e08080002021,0xdf06b2b2b72b2b74,0x40b61b2072df2c13,0xbcb4bcbab493b7ab,0xb40b1b81b842420,0xb4bcb0b478878b99,0x42b1b81b842424bc,0xb42b472273b993b,0x2df4bd13df2b42ab,0x3b97040b9c7b437,0xdf42c0b0102dfab4,0x2dfc8f08f1df172,0xb43b07943b372df2,0x4aba99ab8b302dfa,0x4224b446bab3b9ab,0xbcbacb2b442c45c4,0x81b8aba8b2a2abaa,0x70073b773b2b2b1b,0xb4b46b6b2b2b3b3b,0x42424247b4bcb4bc,0x1b81b80b448b440b,0xb472273b993b4224,0x1b80b2120bcb1cb2,0x871990b2b0e0b1b8,0xaeb0920ab00b0b78,0x6baa00a9ba6baa55,0xbaa2b2baa99aa11a,0x2424bcb4bcb992b2,0x93b4474741b81b84,0xa0df222df72273b9,0x4bcb77baf1df0b2d,0x2df4848444b04bcb,0x9290900080804447,0xb2b2b0b72274442,0xe4bcb4bcb0422df,0x9c9c7b1b81b84848,0x273b993b4424247b,0x531e5223df0b5572,0x30404572df0b0455,0x338387b0b3833000,0xb2e30b33b7a70b3,0x33e5323df0b55533,0x404672df0b040,0xb991e387b0b3833,0x30b3380b383837a7,0x22b212b1cb2bcb33,0x91e2b1b81b82b2b1,0xb2b8792b9772b797,0x423df3b1102b2b82,0x1b11e023b2991e1,0x2b0022b20277991e,0x6b22b2acb5ccb000,0x799779791b81b8aa,0x63df5cb1ea22b2b2,0xe4335cb5cbf63dfa,0x8878989383842421,0xb3522df0b2b2b0b7,0x42424440b0bcb4bc,0x84840e0b8b1b81b8,0xcb2ccb78878b990b,0x8b25b3b5b23bbb3b,0x1b81b83b8b8b9b0b,0xb220b3b3b2ab23b,0xb3bb63df3bdb3bdb,0xe3b9b3b9b00adb3,0x7990013b7b3b1a2c,0x3b2b2b3b72b76b77,0x4771e0422444b000,0x1cb1cb0a8b8b447,0x90808000202a0001,0xb0c0b770b7997292,0xb0b4ccb9bcb4c9b9,0xb0babaaab0bd2f9,0xb5b5b0b3b8b8b3b,0x223b2ab2ab1b81b8,0x4bcb4bcb0b220b3b,0x292908084a424244,0xdf0a0b2b2b0b7227,0xb9012c3b49b4bd63,0xc9b00b6b93b75c40,0x6f9b4c9b4cc63df4,0x9b3b3b9b0ee1df0d,0x9b9bc72df9b9bd4f,0x99b900de0df032df,0x9b2b2b9b5c9b09,0xaab0ab0001cb1cb,0xb799702929090808,0x2424bcb4bcb0b770,0x3b24241b81b848b4,0x247b4b4b72273b99,0x449b5b777b9b0b42,0x81e8babab4ccbacb,0xb773b22b26b1b81b,0x2001cb1cbaa70073,0x7799729290808020,0x2e01cb1cb0a72b2b,0x2929090808ab0ab,0x9b72b2b77997]) (by decide +kernel)
def n40_d7_14 := decStates xRoots6 wBank 10 48 [0x31fc003a8af90c7f,0x7ead0fe2186a5fa6,0xaf9107f00d5a2,0x17e0e00057890,0x2c002fca2000bf1e,0x238006f8c20017e4,0x27ceb0009f00c,0x10004f8940013e76,0x630009f16c0027c4,0x860013ead8004f8,0x79147f00c28000cf,0x7f240ff238ff230f,0x2be490b0bf2e42c2,0x7258ff250fe14058,0x7e4c1fc8f1bc8f1f,0x6c0fe1404c57c9a3,0x41c2fe4f1fe4e1fc,0x4038579260e15e49,0x521fe511fe501fc2,0x1298fe0198c4fc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_14 : LevelN true n40_T 7 n40_d7_14 := n40_g7 (decHints n40_P 1466 [0x1e47b4bcb4bcb4b4,0xb81b89b80b448b0b,0x73b993b74741b7b1,0x73df3b1119b5b722,0x3b1b11b1113b3e10,0xb172b7177799331b,0xb173dfa5cb3312b2,0xa38380202035cb5c,0xb2b2b1b788789893,0x2ba1b333622dfa31,0x4b47b722df1b81b3,0x2424441b4bcb4bcb,0x1b89c844a441a424,0x719914184841b1b8,0x471b9c6a0b211722,0xb1e41b4bcb4bcb4b,0xb1b81b89b80b4410,0x2117227199174741,0x11101212a73df3b1,0x90202782df3b02,0x3b2e06061b106009,0x4b02b2e02b03b4a4,0xb4b3b4bc73df3bdb,0x6b3b3b873df3bdb3,0xb43b4882df3b9b4a,0x7b3b7b2ba6b3b9b3,0xa73b6ba3b68f3b2b,0xb2b6b6b3b2b2b997,0xb0a82df1183df3b2,0x902b920301082df0,0x3bc11c82df1283df,0x4b383df911bf02df,0xbc7b182df04d82df,0x673df1a83df96bab,0x1282df0b0e82df5,0xc0bb4902b92012df,0x6b112dfcf1dfbc2,0x2a0111011e83dfa1,0x7733001b12e0202a,0x3bdb92b090002b0a,0xa6b3bbb3b3bf83df,0x33b3ba6b3b9b3b3b,0xdf1996b3b2b2b773,0xf2111011093df373,0x1e01b12e0202382d,0x2b0502df441303,0xdf3e1473df92b090,0x1b11b3e1192df482,0x602dfabab331bdbf,0x555350b99112b2b1,0x32020b2ca1df033,0xf0b0b3e38380b800,0x93330b3702df701d,0xf211101573df90b3,0x3606161e0202582d,0x2b0802dfabab3,0x23b2111013b92b09,0x2b03b33013e020,0x6b3bbb3b3b92b090,0x3b3ba6b3b9b3b3ba,0xb2ba3bab3b333bbb,0xb01106b996b6b3b2,0x29b09b2e011101b,0x3018b0008b2029b,0xb12df0812df133,0x1cb1cb92b09000bb,0x11212292df3b122e,0x5b70b1b83b811b81,0x2b2b97792b2b13b7,0x2a6b3bdb3bcbdbcb,0x6b3b9b3b23b23b9b,0xb1b83b81b3b1b8a,0xb97792b2ba3b75b7,0xb0211101cb1cb2b2,0x5b70b08081e025b3,0xcb2b0922902b03b7,0x3020255535cb5,0x75b70b1e381b0b38,0xe3b0b3988930b33b,0x1b3b2b9b2a612df0,0x3b22bb9b4c9b6ba8,0xbd12df9bab9b9b3b,0x1cb2b2b999b5c9ba,0xe025b3b0211101cb,0x7ab73b0008081081,0x1cb2b0922902b03b,0x2111cb1cb193df3b,0xb1b83b811b82e121,0xb92b2b13b73732b2,0xdf3b4bcb2b2b91b1,0xb422e4bcb4bcb293,0xb81b3b1b84e42423,0x74743b2b7b2b1b83,0xb2b2b6b92b2b93e4,0xb1e42b4b4b2b1e46,0x2b2b1e4b973df4b4,0xb2bae4682df7e44b,0xe41e2b3bb7f2b7b7,0xdf0b5cb6b2b2b6b5,0xb0b02535cb5cb393,0x3e381b0b38030025,0x988930b33b7ab70b,0x1cb493df3b1cb0b3,0x81e025b3b02101cb,0x2b03b7ab73b00080,0x29b2102b092290,0xe12df0a12df09b0,0xcb1cb102b09902c0,0x25b5b022c000101,0x7ab08080b000bb1e,0x2b222000a02df7ab,0x3bcb2ccb2b092290,0xb83b9b3b29b23b2c,0x2bab3b7ab73b1b81,0xf0b5cb2b2b94492b,0xb02535cb5cb593d,0xb0b38030202392df,0x30b33b7170b3e381,0xb44b693df0b39889,0x73df474727bb3b43,0xb3b43b3e47b2e4bd,0x2df9b47b2b7b2b49,0x2ba9b9b4474747f1,0xb4222e4be73dfa2b,0xf9b47b2b7b2b49b3,0x2ba994474747f12d,0x2a2abbdbcbacba2b,0xa79791b81b8a9b9b,0x79792b9776b0b0ba,0x111cb1cb102b2b97,0x8080025ba02a0,0x539229202075b70b,0x20203555cb5cb,0xb3a1e381b0b38a3,0x90b380b3838375b7,0x2c000111010988,0xab133030b02025b2,0x1cb1cb10009900ab,0x8080025ba0200a0,0x922970707ab73b00]) (by decide +kernel)
def n40_d7_15 := decStates xRoots6 wBank 10 48 [0x79507f2887f1e07f,0x6ae13e308fe708f,0x1fc47014bf9547f0,0x43f9263fcac3f972,0xc2127c360849f2e,0x1b0fe968ff2b8fe0,0x47f9607f00d5d27c,0x21769a0f72d0f72c,0x2d96cbb2507b0049,0x1760085a5dcb83d8,0x52ec000b4bb0742d,0x2759da009760185,0x2ac0e004bb038000,0x4001b6768f607002,0x14bb578482ac0303,0x7176070424d81c0,0x44a0f4bb5787b00c,0x68063897a2d87a5d,0x7d00c662f407198b,0x6af97b2e8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_15 : LevelN true n40_T 7 n40_d7_15 := n40_g7 (decHints n40_P 1754 [0xe0111cb1cb100101,0x2df0085ba82df081,0xab100808108000b8,0xcb11922920207ab7,0x178a1e1212111cb1,0x917878111bc78bc8,0xbcb2bcb91b1b992b,0x82b2b7b22b27b2bf,0xb78782b82b2b787,0x2b2b82b97972b70e,0x5cb993df0b5cb358,0xb02da1df033305cb,0x381b0b38330025b0,0x7ab70b3b02df0b2e,0x3df1cb0198898383,0xa001cb1cba93df89,0x2df0025be82df020,0xc02df0008080f8,0x922920207ab7ab0,0x25b2009b000111,0xbcb009900133030b,0x8aa3b29b2a9bacb9,0xb7a75b78b0b1b81b,0xa0977922b26b8b8,0xbab2709b7712df9b,0xad1df4ccb9bcb4c9,0x81b89b9b1e3baa9b,0x26b79b7ab79bab1b,0x44bcb4bcb944922b,0xb91b81b849b42424,0x427274748b479799,0xcb4bcb92b2b99b9b,0x849b3b43b3e47b4b,0x747479799b91b81b,0x1092b2b99b9b4272,0x9b0a2e01cb1cb01,0xab08080b05b00b2e,0x110922990907ab7,0xbd1df00151515b,0xb6e07b0a00abf0,0xb1b1b03030301b0b,0x909000a7ba7b07,0x7b2e0151515b10,0x30301b0b02025b2,0xa7ba7b07b1b1b03,0xfbacbfbcb0090900,0x1b81b8a27b27b7ba,0x2b86baa75b70b1ea,0x1cb1cb1097a799a8,0xbbb02007b025f1e0,0x1b1b0808083e025,0x80807ab7ab07b,0x1cb1cb0110920299,0xb2e07b0a006cf2e0,0x808080b0005b000,0x900090907ab7ab1b,0x4044400e4b492029,0x744133030b40b242,0x4bcb4bcb4499007,0x4744404080842424,0x4bcb4b4722790907,0xb40b44044404bcb,0x7227909074740808,0xfe1b12b2b6e15e1b,0x2b16b2b2b6b1e10a,0x2e11e1b01b1b012b,0x1b01b012b2b1100,0x3e1b01b2e01b01b,0xb6b10011b1b001b0,0xdf3b1102b016b2b2,0x592df3b105e10a3,0x1101001b10011b1,0xb3b001a3ba3b13b0,0x2e11e1b01b1b013,0x1b01b01b01b02e10,0x1b000e1b01b2e0,0x1aabaab10012e1b,0x32e152a3dfa1501,0xea0a2e0606892dfa,0x1b000aa0a2e03301,0x10b1002e11e1b01b,0x1b01b01b01b00b1,0xe1b003e1b01b2e,0xb0b5b5b0b10010,0x511153a3df3b1501,0x606692df3b06105,0xa3b03b331e06063e,0xa5fb503b3b330a3b,0xbaa07b0aa67b6afb,0xa3df3b153ea3b333,0x2df3b06111011154,0xdf3b06063e060679,0x3b3baa3b1e06ff0,0x15151633b033303b,0xf9b0a6a1e607b660,0xa7ba7b1e03a22d,0x18a3df3b11663030,0x1b1b0b2e11b11b5e,0xb2e10b3ba0b13b0b,0xb9a3df3bdb13b113,0x17a3df3bdb1113b3,0x3b032dfadb3bfb3b,0x1992df3bd22df111,0x3b11ac22df3b7b3b,0x3ba0e3ba1e3b7b0e,0x3f3b113bf4f3ba7b,0x5aa3df3b15eda112,0xe10010101e155111,0xb0b1b1b0b13b331,0xb3e13b131310b3ba,0xa3dffb2e13113b13,0x2e17b11a113bfb16,0xb11a113b17b1a1fb,0xb113b111a17b2e17,0xb3ea1e17ba3ba3b7,0x1b1e11e1b17b7b17,0x2fe1b0b110b1e11e,0x5e1b0b5b5b0b1e10,0x1df3e15b110b110b,0x1e1bb111b105b0ea,0xb1c22df53f5b0b0b,0xf0b3140df131e015,0xe11e603232df332d,0xb0ae603e61e15e01,0x1e17e06661ea5e07,0xb1e1fa1df1a11515,0xdf0b15b0b0b110e0,0x31a33faf22df1d22,0x1301b0b301b0b31,0x155335151501b1b0,0x1b01b01e1b0b155b,0x1b1b05b1b00330,0xb0b11337b11b001b,0x1b3130b1e1b0b5b5,0xb1b151511b1e31b3,0xb1b0b01b00e1b17,0x111a7ba7b7b5b17b,0x2df140df1b01b313,0xe01e11e62e031b73,0x1ea5e07b0de61e15,0xb07b8866117e03e6,0x632dfcc2e0667b7,0xe67b66600140df00,0x30b2e3887b8b37b1,0xb228833732df0b33,0xb44422242441b4b4,0x932df9b00b77470,0x43b3b9b2c4779b7b,0xe0b47b40b4bfb0b4,0xb8b2e0b8b0ba771,0xe402241b1e4b220b,0xba32df9b0b0b40b1,0xa9b5b74740e7b0b7,0x1b1b01e1b448ba8b,0x1b00b110b1002e10,0xe1b002e1b01b,0x11b01b2e01b01b,0x220100b0b5b5b0b1,0xb1b0001b02201b66,0x61e07b7b1b666001,6]) (by decide +kernel)
def n40_d7_16 := decStates xRoots6 wBank 10 48 [0x5014072f405028bd,0x6140127c80a6d97,0xd602f4031b0bd0,0x2019ea5e8067017a,0x7401170bd0049a2f,0x7e8702e17a000b84,0x401078fd03401078,0x71fa2f03a0f1fa01,0x30401e3f4030741,0xbc0f17a0683c5e8,0x78fd01400078fd,0x7a018000f1ba0180,0x4bd2847d0141e2,0x276806068027e8a8,0x7405004bd0140000,0x2800089fa019c65,0x40302cbd014112f4,0x1850081fa018165a,0x3d00c0d2f4541f40,0x1fa028985e80a031,0x301400374be01400,0x1056806140006680,0x98ed014262f4281,0x45e8064093a01850,0x14bd038052f40397,0x17c0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_16 : LevelN true n40_T 7 n40_d7_16 := n40_g7 (decHints n40_P 1395 [0x9b2e011e01c011c0,0xa00b00b0e91df0,0x1000101000100110,0xdf01c2e00b00b010,0xf0a1e01c06c011b3,0xb00b012e0381d,0xdfc32df0b0009b0,0xe32df166604c66ab,0x69b042df00f32df0,0x9b000242df8b06,0x600342df9b0000b0,0x4227b2e64643e26,0x42df4842df40b40b,0x64b4b2261b22d9f9,0x221b1e61b661b444,0xe24411440b440b04,0xb6660b668b0b6661,0xf1e2005c0b091df2,0x261b222b0b2bc42d,0xb0b1b61b661b1b62,0x3b55662b0b1e2001,0x2e3838533e52b3df,0xb2b0b33b33000606,0xdfa5533b3b3330b2,0x2e383803533e55b3,0x2b2b0b3a33000606,0x3e3f42dfa3a3330b,0x352e35555b3e51e0,0x5b3e04e35b3e302e,0x30b5b5b0b02e3000,0xb52b535b2e3f42df,0xb62b61b81b87b2bf,0xa2b5b0e0b2b0b5b9,0x2b32b32b3052df2b,0x3df2301016b3df2b,0xfe51df2b3061b28b,0xc40b1b620e0b152d,0x180844119c1b69,0xb2b0001001880810,0xb844fb9b4b4b09b2,0xb0b885b8abab7b89,0x11ab3df220b0b8b8,0xcb3df020030b0100,0x102b0030b61b61b2,0x30100111019b3df,0xb330300606161013,0x102b1e02b0152df0,0xe010101808001101,0xb0001000b0818081,0xc19b10b1b1b0b220,0xb15b0b1e1fb1a14,0xfcf1b0b1bd32df0b,0x1b0b1b0b1b0b1b0b,0x1a9baabc1b0b1b0b,0xba11a1b1b5b0ba1,0xbbb8b15b0b0b5b5b,0x3b0c2c3df3b0c3b0,0xdf0b3bbbaab3b0cf,0x8b3bbbaba3b0ba72,0xb3b3b95f3b9b3b8b,0xb8b8babaab0b3ba0,0x191df4c3c3dfa3b3,0x452df3babbb3b3b2,0xb3b3b4c3df3bdb3b,0xb3b3bdb3df3bdbad,0x2df3b652dff5faad,0xb3b8b8bfda3b3b99,0x3b3b9b3b3b882df3,0xa252df0e3ba3b3ba,0xc1a552dfa3be1f3b,0x13b6c3b15c3df3b6,0x3bbb1110103bbb1,0xba41df3b9b0e3b0,0xa352df3b00a0b3ba,0xb664641e2a3bbb3b,0x52df044a40b04227,0xfdb6c3df22bbbb4b,0xcfa92df6c0dffb3d,0xf3b8b0b0e82df0b7,0xdf45f362df0b582d,0x72df1d52dff1f252,0x21df17c3dfeb3df9,0x1df262df2d1df6c4,0x10106d1df062df5d,0x3b9b9bf2fc32df,0x352df0b09b0baa3b,0x2df9b9ba9b9baf9f,0xc126c20c3df24d16,0x32df10101b1b6c16,0xdf0b0b2200291dfe,0x9b9b8bbb00bba162,0x541df9b9b462df8b,0x2dfbbbb562dfbbbb,0x3df6c1011044bb66,0xb19b110016c6c11c,0x12e010106c19b18,0xb391df101f32df01,0x2df8b9b9b8bbb00b,0xbbb8b941df9b9bc5,0xbbbb0bb8b0762dfb,0xdf000bb09b0862df,0xdf462df0162df042,0xcd42df0b372df172,0xc9b9b0cabaaab0b0,0xb5b5b0b3b8b8b3b4,0xdf0b9b0bab0ba0b0,0xb1e0b8b0b8b0b781,0xb0b3b8b8b3baabaa,0xb0b3b8b8b3b0b5b5,0xb220b8b8b0b0b5b5,0xbb491df9b119b1b1,0x229bab9bab00bb9b,0x3b5b5b9b0b9b0b9b,0xb9b9bc72df9b2c0b,0x10db1a1449b3b9b3,0xa03baaab9bab0010,0xb9baba5b5ba3bbb0,0x1110a01e10baa0b0,0xdfe72df110011100,0xba10b117f9b11f72,0xb100e5f119c3df0,0xb6c2c116cbb5b5b0,0x2c0142df2c0115b5,0x5b2cd52dfbb552df,0x9bbb9b1e02009b,0x6c16c10111e09b9b,0xb110018bbb1bbbb1,0x1bb0bb1010106c19,0x591df101242df2e0,0xb562dfbb8bbbbb8b,0x72df0ebb00762dfb,0xbbbb8beaf9b9b1,0x644602fe209b09b0,0x4040040408e6066,0xb12c15e02224a48b,0xb3baa3b10103bbb3,0x9b000a0b003b3ba3,0xb662df9b9b3ba03b,0xbb9b2c9b9b862df9,0x2003b0e9b1e0bb8b,0xa691dfbe644602fe,0xc4272df45b40b404,0x62e20a0a08b00b42,0xb6e200aa00aa2c66,0xb10b0b110b0b110,0xb0b10b10b10b10b1,0xdf0b00f0b00b0b00,0xb0100b0b110b1652,0x10000b5b0b0b0010,0x11e62df11109b03e,0x15b0b101b000101a,0x1e0]) (by decide +kernel)
def n40_d7_17 := decStates xRoots6 wBank 10 48 [0x597c052f447014bd,0x7a1b80a5e8060297,0x849d2e87d0e0052,0x40700a5c86c3e86c,0x4be2907e004a42f,0x5f4c03f2c23f002b,0xc41f8531f80114c,0x104e5f0040084e7f,0x23ccbe010272f80,0x185f004008187b0,0x42f8040000c3f802,0x505f0045997c0201,0x184be010682f8021,0x22097c0114c5f009,0x412f81d104be00,0x8aa5f0033117c0,0x154be074552f8,0x70040517c010fe5f,0x3e009372f804028b,0x17c0200e5f004039,0x42f802158be01263,0x3a5f0022e97c00cc,0x2651]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_17 : LevelN true n40_T 7 n40_d7_17 := n40_g7 (decHints n40_P 1657 [0xba81f5b1010db1a1,0x3b1e0ba362df3ba3,0xe82dfa03b0882dfa,0xdb1a105b5b0b9b0a,0x2dfa3b1ea9ba1010,0xaa0ba9bbba03b098,0x9b01b1b6c19b1220,0x2df36f9b101342df,0xb22a9ba372df9b16,0x3e00b5b03b03b9b5,0xe0b00b00b10b110b,0x1e010b0100b0b111,0xa9b10109b5bdb1a1,0x82dfa3b0e0ba0b5b,0x5b9b0a9bbba03b08,0xb11001db1a10110a,0x10100b15b0b6c19,0xfa00a0b00b01012e,0xb5b5b0ba9baf52d,0x5b0b08b00b0a0a,0xb1001fb1a101b1b0,0x6c12c10b5b15b5b0,0x5b05b1b2e01b01b0,0x1df1b01b442df01b,0xb0babb00752dfa88,0xba2cac62df0b5b5,0x1b2e0a0a0bb8b05b,0x19b11001fb1a101b,0x1b01b00b15b0b6c,0xbf1b01b542df2e,0xbad62dfa00a1b01b,0xb0a0a0b5b5b0ba9,0x5b5b0b0bb8b05b,0xf1b92df2e1db1a10,0xb15b0b0b110b7d1d,0xdf3bbb11992df3b0,0xb110babb0dfaa92,0xb13b13b0b5b5b0b,0xb110b0b8b10b0b11,0xb0b5b0b0b15b0b0,0x50ceb3b0c3b0b00f,0xc9b3b3b0caab3bcb,0xb2be92df2baab3b5,0xbab3b3bd92dfaba3,0xca1e3baba2b2b0e3,0xcc92df2b4c9b9b0,0x3b0c7c3babaaab2b,0x2b5c9b2b6b2b2b6b,0x6b3b5c9b3babaaab,0xc2bab2ba2b6b2b2b,0x3baba3b1e2b3b2b7,0x6b2b2b0e6b2b2b6b,0x1515cb55eb3b116b,0x11b51b51111b11b1,0x551a3ba3b13b551e,0x55155115e1b13b3b,0xaab15510afe1b2e1,0x552e15e1b5151aab,0x57b10afe1b5510b1,0x5150b0b5b5b0b115,0xb4bcb54beb3b0c3b,0x113b4b9b4b4b0c1a,0x4b113bfb1111c13b,0x3b4b114ba3ba3b4b,0xb1c110c4b9b9b4ba,0x9ba4b4b13b14b4ba,0x4b12e4b14b14ba9b,0xe14b4baba4b9b4b1,0xbab4b14b3b19b1a2,0x13b14a2df3b4bab4,0xb110b19b9b1111df,0xb0b3b113bdbaadb0,0x19b1a10b110b0b15,0xb10b10b0b15b0b1e,0xb3b113b1e0b10b10,0xf50b8b10b0b5b5b0,0xc3f2dfaba3b5433d,0x554b52fb5113beb0,0x3df833df554b54b5,0xdf2e5fc1df0c55f6,0xdf0e4b5554ba5b53,0x5ea2df5511e51bb1,0xf3e5ec1df5a55515,0x1dfdb55993dfb83d,0x1df155510b50b51d,0xb5da2df0b551550b,0xdc0c0e4b54b154b4,0xe13b4b1a4ba4b14b,0x551dc0c1e15ebab3,0x1bb2df10c11ab1e1,0xdf4b169fab1e4b11,0xe4b54b154b4b17b2,0x554bdc0c4b5ebeb1,0x4b14ba4bc53df4b1,0x4b14bcb2df4b0c1e,0xf0b1ab2df4bab4b1,0x673df3b8b0b1a83d,0xf1eb2df0b573dfdb,0x51128b2df1c1db2d,0x83df111551bd1511,0xbbc1dfdb11a93dfc,0xb2df11a1110b18c0,0xdf16b2df10c2df1f,0x4b54b154b4b119b2,0x4b1554b0c4b4b54b,0xb0c4b14ba4bd53df,0x2df4b14b3c2df4b4,0x3c2e4b54b155512c,0x54ba4ba4b14b0c4b,0xa151155513b514b5,0xa0bdb1483df111a1,0x51151113b15510b1,0xeb0bdb11551db1a1,0x4b1db1db11db10b5,0xa33df2e4b54b154b,0xba4ba4b1554b0c4b,0x444242331a4b14b4,0x2f63df3f2df52440,0xb344e38385345525,0xfc2df43330b2b2b0,0xb24b244424240b3,0x30b40b1b81b80b4b,0xb1df03340b1e48b3,0x30202ea3df0b025,0x35252993df0b5200,0xb3338381b0b38555,0xe30b3fc2df418f40,0xb3b4b244424230b2,0x6064b044b4bcb52e,0x44a3ba3b4441e040,0xab4b244424203b40,0x6064b044b4b252eb,0xdfab5cab4441e040,0x24202d2df4044351,0xb1b61b60e4b24b24,0x24ab1e43cf00ab4a,0xe02020b3dffa3df0,0x212a93df673df122,0x6061b10611101,0xe05c02d2df4ab4ab,0x54b2b3df51c505c2,0xa55511511e5971df,0x1e54bfb553b3e5a5,0x4b5a5fb2e515fb51,0x1c556d2df555fb55,0xdb5d83df2e511e51,0x57d2df55a50b50b5,0xb3b3df51c555d2df,0x15154b1e5871df54,0x1e50c5a5e53df2e5,0x54b1e54b1559d2df,0x3b3e515155515151,0x5551515551551155,0x553b1e50b50b5151,0x5671df514b3df51c,0xb50b512e5db5a1e,0xb3df51c55db55db5,0x5551c55571df54b5,0x73dfd33df55ab54b,0xa512e5681df0c551,0x60655cd2dfa2e5,0xb55eb3b552e38380,0xb2b0b33b3353555c,0x6060333b3b3330b2,0x73dfa552e3838000,0x2b2b0b3a33533e51,0x5337e2dfa3a3330b,0x1e5858fb6a65fbfb,0xb2b2b0b5332e5a5a,0x550]) (by decide +kernel)
def n40_d7_18 := decStates xRoots6 wBank 10 48 [0x60e05d2f8001749e,0x40f17c010020f1f,0x78be01000078fe0,0x97c010de5f008,0x4fe03402004fe19,0x1a804009fc368040,0x13b890008013f8,0x7006010027f00001,0x2004fe0dc02004f,0x1dc1e804009dc170,0x6010012f80400001,0x18010027b0080095,0x6c0b2f8042d0be1,0x40103a5f0360596c,0x8be1907e00a662f,0x117c368045f01a0,0x22f890008be0d4,0x18045f0000115c00,0x43008be0dc022f80,0x17c0d8fc170045f0,0x3f804130be01006,0x24020007f0680200,0x70be00c04000de2,0x20217c1103857044,0x38042f834010be01,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_18 : LevelN true n40_T 7 n40_d7_18 := n40_g7 (decHints n40_P 1688 [0x2e30005b7e0301e3,0x555b3e54e35b7e30,0xdf30b5b5b0b52e35,0x2b6fb2b35b2e37e2,0xbdb52b52b82b8fb6,0x2ba2b5b0e0b2b0b5,0x2b2b32b32b38e2df,0x2aab11c13b16b3df,0xdf17b3df5554b54b,0xc14b4bab4b4b18b3,0x5111c1a155111c10,0xb3df1ab3df1ce2df,0x21c0b0b1c10b1c19,0xb3df1bb3df555151,0x1db15511a11c111c,0x1ae2df0b1c10b11c,0x4b2c3df3b533df4b,0x3b15aab3be21df3b,0xba1331df3b58a3df,0xdf0c3bab3b3b7ca,0xc3babaaba0e3b03,0xf523df3ba3ba0c3b,0xb723df0baab3b37,0xb3b8b8b3bbbaba3b,0x3b3bcb0c53beb0c3,0x8b8babaab0b3ba0b,0xbab3b3ba3b3bbb3b,0x1ab14b4b0c1ab4b4,0xdf4bfb51553b113b,0xfb5ab551fb1df7c2,0xdf3b02f633df3b4b,0x3bafe2df3b3ba7b2,0xe71dfa3b1afc33df,0x1fa3b3b6a3df3bfb,0x3b3c0e3beb3ba3b9,0x3b3b843dfa0e3b4b,0xc4b3b3b4ba0dd3fa,0xba0f2df4b3b3c3b3,0xfbb2dfb5f3c3dfa3,0x53df3b2891dfdd2d,0x3bfe2dfaab7af3bf,0xf113b5fb231df1eb,0x9f0c0c4ceb3b061d,0xeb3b0f2df31faaba,0xfb3b3b115511fbfb,0xeb7c7cfb6af1e5cd,0xfb021dffb4b554b5,0x3bc63dfafb1f2dfa,0xf3b7f2df3ba8b2df,0xdf3b87f3b73fdb3d,0xb9f2df3b84faa5f2,0x3b09f3bf8f7a3df3,0xc73df0e3b8b8bada,0xa0e3b873dfdb1e3b,0xb3bb3f3ba3ba0e3b,0x3df1adba3beb3bad,0x53bbbbb3b113b1d6,0xb553bbbbb3b11151,0xdb4b3b3c683df1e3,0xbbb5a5a0b3ba0b4b,0xa3bbb3bbb3bac1f3,0xfafae2dfda2dfa3b,0xb5af2f2df3b2a1df,0x1dfaa9b2df6b2df3,0xdf8f2dfdb1b1df62,0x3ba9dbf2dfadb0c0,0xd2df3b031df4f2df,0xdbecf06faff2dfa5,0xcf2dfadbc4faf2df,0x6f2df3bbbbbaaa1f,0xdba3ba3b4bdb3b3c,0xb2ea4cfadbade2df,0x155115c2df11aebd,0xb15ebaa4b4b1e51e,0x1e63df11a4b554b4,0xbdb15152b1dfdbdb,0xb5eb0baa3b553bd,0xbadbdbde2dfc1fdb,0xb463df4bdbdbadbd,0xc3dfab1013df1ab4,0xb1e51515151590f0,0xab863dfab4b55abc,0xabeb55ab55ebab7c,0xebd03df7cab513df,0xdf1ab1f03df15115,0x313df115510c1113,0x515157c42f11c3df,0x55ab5551512e5151,0x5eb7cab413dfabeb,0xeb7c0c613df0ceb5,0x3df4beb5eb5213df,0xaba1515aabab4b73,0xb4b3b553b0c5eb1e,0xaaa0c4baba4baab4,0xab1515a4b933df4b,0xb553b0caa0c5ab4b,0xfbe2df0b2ea0caa3,0xdf0cabaaab0ba61d,0x8b8b3b0ce11df623,0xb0ba0b0b5b5b0b3b,0x8b0b0c0b823df0ba,0x3baabaab1e0b8b0b,0x3b0b5b5b0b3b8b8b,0xb0b5b5b0b3b8b8b,0xb1acf6b3df0b8b8b,0xc3df1e3b0c0cab1a,0x3dfab1ec151551f3,0xb5eceb14b54bebe0,0x34ff53dfa4b553b4,0xcf7b3dfe3f633dfa,0x10e0c4b0c4b0c0cb,0xdfab14b4bec15151,0x4b4b114b54beb813,0xa2af063dfa4b553b,0x14b14b11a2fb33df,0xbab51d0f3e10c1ab,0xf1a4b551551eb554,0xdf14b2e1c33df154,0x1fb0c1df114b18c2,0x54beb1ab51e150c5,0xa4b55162f273df3e,0x3df4b1e33df1b6f1,0x4bf3b4b5c3df3b25,0xaf33df3bebeb3b3b,0x188f3b5aa3df3b15,0xb3b5eb553bebeb3b,0xb3c3b3baa3b4bab4,0x3b4b030df3b0c3c3,0x3b3ba043df3bebeb,0xfea2dfeba53ba555,0xdf3a1dfb61dfce2d,0xf2c2df3b1dfaaab2,0xdf3bcb1dfebfb33d,0x5d0df67f4c3df243,0x80f743df443dfa3b,0x1dfaa6d2df6c1dfa,0xf65fe33df9d2df18,0xcf9a3df343df3b59,0xdfcd2dfa3baf0df9,0xeba0d0da50f8d543,0xdf3b1ea3baa3beba,0xdf7c0df873df143,0xf943df643dfa3b8c,0x8b3dfebeba3afa01,0x2df6b1dfcb2dfdcf,0x4ba4b6c6cdb1df3c,0x51ed2dffd2df5aaa,0xb121f991dfa91df1,0xbab4be13dff13dfa,0xc063df0c3c741df4,0x443dff33df221df0,0xf3b79ffa0df743df,0x48f53b5e43dff43d,0x15a51114b10e4beb,0xdf110c4b14bab51e,0x53df111543df321,0xbf53df4b55eb1515,0x4b0eaba31f1515a4,0xfa3ba531fa0ca4b5,0x54b53ca3ba3b843d,0x4b063df4b3b3beba,0x5581df273df8c1df,0xfab0c0c20f31f151,0x3cc9f4b54beb023d,0x43dfaaa0ca0c4c8c,0xb0df943df643df0,0xb53c153df3b511df,0x54b150c0cebcbf54,0x54b0c4b563df2e4b,0x4b57c4b763df4b15,0xebab1512e5151515,0xb4bab4b55ab5554b,0x963df0c4b55eb4ba,0xb5eb5663dfeb7c0c,0xaa111515abda1a1e,0xbb5a5b63df3baadb,0x110baa0badbadb3b,0x5a5eb1df1e16c2df,0xf1e1ff2df1a55111,0x1db1db1bb515073d,0xfac0b44fa115b0b1,0x3b8b1139fba3df83,0x15592f118c3df51d,0xdb2df24f9b3df50b,0xbbe4f5b15b17b1df,0xbdbdb1c1df8bbb8b,0xf549f5b1c5b5b0b0,0xbb91df50e2df1e2d,0x1bb5bbb5f2dfa3f5,0xb11d58cbb58cbb1e,0x73df4b3b4b693df4,0x3b3b93ffb3b3b4be,0x3b4ba4b3b3b5bffb,0xb1e4ba503df4ba4b,0xb4b4b3c3ba3ba3bc,0xe4bfb4bfb4ba3ba3,0x73df4b3b4bd73df2,0xba4b8c4b2c1df4bf,0x3b6bffb3bfb4b4bf,0xcfbafbcaffbad2df,0xf3c4b3ca4b3c3ba8,0xa4ba3c4b3c4b603d,0xfa3ba873df3b1e4b,0xfab3df0ba8c8cab4,0x8b1dfaaeb2df0be9,0xb43facdb3b8b8b3b,0xb15150b5b5b0e0bd,0xac03dfbb7f2df1c5,0x15aceb53b53ba94f,0xdfccfbb3df515b0b,0xedb1db19b1dffb2,0xdf0af8f2df151511,0x2fa713dff31dfb93,0x518c0b1153b53ba7,0xb10b0b110b0b110b,0xb10b10b10b10b10,0xf0b10f0b50b0b50b,0x5150b0b110b19f2d,0x5550b5b0b0b5510b]) (by decide +kernel)
def n40_d7_19 := decStates xRoots6 wBank 10 11 [0x611c042f892010be,0x7c018085f2780217,0x1f838010be0dc042,0x4228fc228424f044,0x5010bc038042e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_19 : LevelN true n40_T 7 n40_d7_19 := n40_g7 (decHints n40_P 514 [0x1115db517d2df5e1,0x51a11913df1af2df,0x11e515b0b1515551,0xba3ba15154c1df1a,0xc73dfa3b1e0badb3,0xb0bdb5aebbba53b5,0xdf1a1dbb93df55b5,0xb1eadbaaa15155c1,0xa53b5083dfa3b4b4,0xfcb3df5aa0badbbb,0x8b8bab1df0c2df29,0x1c5b0e0b10b1dbdb,0x1df8c1512e2df8c5,0x3df8c5bbbbf2dfc9,0x53b53bbb5ba8cad1,0xb110b11158ceb15b,0xf2df0e0b50b50b10,0x10b5150b0b110b1c,0xa15157c1df1a11e5,0xa3b0e0ba0b5badba,0x5aebbba53b5c73df,0xe4bfb4bfb4ba5bdb,0xb793df4b3b4b20f2,0xbfba4b8c4b3c1df4,0xdf3b20ffb3bfb4b4,0xa8cfbafbbaffbbd2,0x3df3c4b3ca4b3c3b,0x4ba4ba3c4b3c4b70,0x73df3b0e4b3c3c3b,0xf5a8c8cab4fa3ba8,0xb1a15c61df11fa2d,0xb5b15b5b0b1551f,0x2e51515db1c93df1,0xdfa15150b5b55b0b,0x7f0e5b0babb55df2,0x8b55b0badbadb0b0,0x110b2df2e5a5a5bb,0x11551fb1a15d61df,0x50b15b0bdb1d93df,0xa0b50b51512e5151,0xadbadbabb55ef2df,0xb5a5a0be0f0e5b0b,0x55b5b0b5bb8b55b0,0x3df2e14b1df1a155,0x15b0b0b110bdb1ba,0xb3bbb117a3df3b0b,0xb5b0b0b110badbad,0xb0b110b13b13b0b5,0x5b0b0b110b0b8b10,0xb10f0b0b5b0b0b1,0xb8b0b281df0ba0b,0xf0bdb0b8c3df0b8b,0xb0b5b0b2bf0b9c3d,0xb8bdb3df3b0b60f0,0xfb3dfadbadb3bbb8,0xb3b0b5b5b0baaafa,0xb0b8b3b8b3b8b3b8,0xb43fdbacdb0b8b8,0xb5b5b0b0b5b5b]) (by decide +kernel)
def n40_d7 : List (List Nat) := ((((n40_d7_0 ++ n40_d7_1) ++ (n40_d7_2 ++ (n40_d7_3 ++ n40_d7_4))) ++ ((n40_d7_5 ++ n40_d7_6) ++ (n40_d7_7 ++ (n40_d7_8 ++ n40_d7_9)))) ++ (((n40_d7_10 ++ n40_d7_11) ++ (n40_d7_12 ++ (n40_d7_13 ++ n40_d7_14))) ++ ((n40_d7_15 ++ n40_d7_16) ++ (n40_d7_17 ++ (n40_d7_18 ++ n40_d7_19)))))
theorem n40_l7 : LevelN true n40_T 7 n40_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n40_l7_0 n40_l7_1) (LevelN_append n40_l7_2 (LevelN_append n40_l7_3 n40_l7_4))) (LevelN_append (LevelN_append n40_l7_5 n40_l7_6) (LevelN_append n40_l7_7 (LevelN_append n40_l7_8 n40_l7_9)))) (LevelN_append (LevelN_append (LevelN_append n40_l7_10 n40_l7_11) (LevelN_append n40_l7_12 (LevelN_append n40_l7_13 n40_l7_14))) (LevelN_append (LevelN_append n40_l7_15 n40_l7_16) (LevelN_append n40_l7_17 (LevelN_append n40_l7_18 n40_l7_19)))))
def n40_x7 := toC16 n40_d7
set_option maxHeartbeats 0 in
theorem n40_len7 : 923 = n40_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n40_g8 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 923) (nx := n40_x7) hs n40_cfg n40_l7 n40_len7 rfl
def n40_d8_0 := decStates xRoots6 wBank 10 48 [0x588bf9a07f99c7f,0x7e0a92a5fac43f81,0xa4bd020292f4951,0x21497e008525f846,0x20292f4000a4bf07,0x100285f8300a13e1,0x467050bb1e8142fc,0x783a0a17e008285f,0x3b000142fc000509,0xfe0092c5f87a0a1,0x504cbf294132fc96,0x4a0997e258265f89,0x48132fc7a04cb70,0x6248265f82e0997e,0x7c2a04cbf19c132f,0x5f82a0997e040265,0x4bf09c132fc2304c,0x197e340265f81809,0x132fe6904cbf2981,0x265f8140997e640,0x204cbf158132fc07,0x3c0997eb18265fcd,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l8_0 : LevelN true n40_T 8 n40_d8_0 := n40_g8 (decHints n40_P 3079 [0x21bcb0e1b11bcb1b,0x90e1b7b2e1b22e1b,0x5e1b6b1b1b11b91b,0xe10afe1b12b2b6e1,0xb12b2b16b2b2b6b1,0x1b20cb0e1b11bcb1,0x7b1b71b73e1b201e,0xb301b1b033311b1b,0x52b55335151531b1,0x3301b01b030031,0x31b331b31b31b01b,0x8b13311b331b3331,0x5b4ab32b318b2b2b,0xb6102df4ab24b4b2,0xdf4ab66ab1b7b1ba,0x4b44b442c00abdf1,0xab4ab444ab42b444,0xb1e47b444b3e4ab4,0xb2bf40df6bcb2b49,0x2be40df6b6bcb4b6,0x1b2b663df1b6b2b8,0x6b2b5d6b6b886b2b,0x1e4843df6b92b96b,0x44b2b4b7b2b44b4b,0x2b4bb1f4b2c4b4b4,0x49b2e42b47b46b2b,0x2bab442b6b42b49b,0x4ab4ab1e2b7b2b7b,0x3b6b2b2b6b42b46b,0x1013bb03b21125b0,0x22df03ba443b6300,0x4d000bb000101009,0x3b0003b03b7d000,0x230df6bcb2b03b7e,0xb80bb6b6bcb16b2b,0xb01b2b763df1b6b2,0xf6b72b76b6b2b886,0x111e046f6b6b403d,0x1230df1a101100,0x9b0a2e06b2b2b11,0x106b02b00bb0bb0,0xb3b003b2b02b2e01,0x26b02b00e6b2b2b6,0x70df8e272268e242,0x1e4222461e43e28,0x5e61e4de21e45b44,0xdf5b2209b040f5e4,0x3e63e25b02fe2542,0x1e00b61f5b445b0b,0x4a6e644601fe28b,0x4b402b00b42b40b4,0xb2df424234034454,0xa2df3b4242cd2df1,0xc2df04999444774d,0xf81f4b24b421f47,0x2404b044b4b24b20,0x440444242c0fa0f4,0x4441e040606a1e40,0x40dd40445b2b2b5b,0x5b40b47b4444b44b,0x4bb8b444774503df,0x4b24b45b41f2dfa4,0xb42424247b0e4b2,0xb61b60b1e48b445b,0x42b1e4bb005b42b1,0x2df0a03003005010,0x99900743df5b0af,0xb12101d5b0923df0,0xf0001110121291f5,0xbb000202fd5b0240,0x6061b1060b2e0,0xb2e02b0dd451f45b,0x22ba3df001fe202,0xce644604fe2bb22,0xb04004ed071f0404,0x5b2e0bb022249b48,0xe351e393993331e0,0x1e01e533939ae302,0x38b2b8b2b2e36b33,0x5e31e51e31e036b,0xe9f7b387800fe31e,0xe343035353773838,0x133993d6f7b37771,0x33d0f37b860061e5,0x50b2b2b0b37b3388,0xb0b2e37ba4e3005,0xb7b44b0bfb0b59f,0xb0b8b0b7b770e0b4,0x7b0b650bfb50b0b8,0xb81b1b8660b0b52f,0xb6b0b0b8b330b2b0,0x88b0b0b6b4e0b8b0,0xb7e866e80e1df5b8,0xb2b1b1e651b2b1b1,0x1e68882b1e31b2b1,0x60b52b55335fb5a5,0xb2b0ba33a2e6332e,0x303535332b30b0b2,0xd2df2b2df3838334,0x7733ba2df3b3838d,0x33999334b2dfab37,0x5e2f64f55136c2df,0xf10f38000606533e,0x3a2e360f2e3838e0,0xb3330b2b2b0b37b3,0x250df0b3350f8d37,0x7b1e0b40b9c44b0b,0xb8b0b8b0bab770b,0x60b6b0b5250df50b,0xe0b8b1b81b80b69b,0xb6b0b0b8b330b2b3,0x19e302e35338b1e0,0xf3e51e31e0393933,0xf3e01e352e355554,0xff0f4e302e300034,0xf30badcd0b7e362,0x30303535336b2e35,0x99310b38f2df3a33,0x531e544f0b550b33,0xe0306062af0b062e,0xb5e3838b0f0b382,0x6b0b38d0ba1f7b0b,0xe836b0b3e30b0b6b,0x1e61b8838836e866,0x65e31e61e55e31e5,0xbbb7b8b5e360f31e,0x52e301f5b5e38888,0xeb53b3bbb3df0c3b,0xb3b311343b082df4,0x2df3b3bbbab3b5b3,0xda0df3b0c3ba3b5c,0xcaab3b030df3b0c,0xaab3b5c9b3ba0c3b,0xbc6faba3b2b74f2b,0xa3b6b2b1e3bab3b3,0x6bcb2ba1e3bab4af,0x6b2bcb3df030df6b,0x182df6b22bcbcb0e,0x2b1b2b82b26b6b2b,0xf6b6bbb6b6b82b1b,0x4c9b9b0c6b6b2b70,0xbaaab2b0c030df2b,0xb6b2b6b3bbbbb3ba,0x2b5c9b2b030df6b2,0x6b3bbb9b3babaaab,0xb2bab2ba2b6b2b2b,0x3baba3b1e2b3b2bb,0x6b2b2b0e6b2b2b6b,0x46b42b0af4a2246b,0xb1b3244224b4b222,0x4b444bb99bb48b31,0x447742b47b4444b4,0xb0df5b446b2b449b,0x448b4bba4444b4bb,0x2b2bbbf2b2b882b4,0x652bb40df5882b6b,0xb0b0b81b1b862b2c,0x2bb40df0e2bbb992,0xb7771e2b42b9b44b,0xbb2e2b7b2b03fab2,0x2b2ba0e2b530df2b,0xabab992b0b7b2b0b,0xba5995b6bab2b30f,0xab78b31134aba45a,0xa4b77ebfaab999ab,0x2baba2b4aba44bab,0xb2b6b2bab5b777ab,0x7ba0cabbab0df5ba,0xb6baa7778b777aba,0x1306ba056ba5c9f5,0x92b96b6b2b0b0b31,0xb44b5bdb4b5b6ba9,0x775b2b5b7b2b45b9,0xb6babb5b5b2b2bab,0x5b0b5b6b0baaa9b5,0xb581df76b72b6b2b,0xb0b42b6b44b2b6b2,0xfe76b2b8b2b0b2b2,0x4b7b0b44b4b45b05,0xb2b2b0ba4b8b4b0b,0x42b4a48b40b47b40,0x2b2e0b8b0b8b0b0b,0x2b5b1df4a2240b2b,0x244224b4b22246b4,0x5c45c885c0e1b7b8,0x44b44b4440a1df33,0x2b4a4bb447747b44,0xb2b4441e4b44b5b4,0x45c7b5c530df7b42,0x882b88ab1b1b2b44,0xb7b45abfb51b1b5b,0x7ab88ab0e1bab84a,0xbfb4b77fb1df33ab,0xab72b774ab7b44ba,0xb2b6b2bab5baabbb,0x772b0efb7b8af5ba,0xa1b1b2b777ab7ab7,0x5fba51b1ba332b33,0xb8b8b81b1b867ba6,0xb44bafb4baa3b993,0x2b2bab77ab7ba4a7,0x2ba2bafb5b2b2b5b,0x1df2b2b8baa8baaa,0xb1b862ba652ba51e,0xb2b2ba332b0b0b81,0xb2b45b2b42b5b2b4,0xe2b5b2b5b2b775b2,0xb1e2b5b2b7b2b5b1,0xb1b2b882b0b5b2b0,0x2bfb2882b1b1b2b1,0xb0b81b1b822b7b22,0x7b2b444e1df332b0,0xab772b447b2b4b2b,0x2b4fb2e2ba2b7b2b,0x42b0b440b7b7b2b4,0x4b25b45b2242246b,0x2244102df4ab224b,0x1df00ab7ab61b1b6,0xb42b7744b44b77ef,0xb4445b4ab4ab744a,0x747b44b4b44b4442,0x6b3b2b777ab49b77,0x2f12df3ba002b00a,0xa31b1b329ba229ba,0x4822df3ba999a3ba,0x7ba2b9ba4ba4c4b4,0xab77ab13f2baaaaf,0x4a4a9b5b2b2b5b44,0x226ba2444aaa44aa,0x6b0b0b61b1b626ba,0xe2b4b5bdb4b44a00,0xa5bab775b2b5b7b0,0xb2b42b45b6b44a5b,0x4b26b5b0b440b5b6,0x2b852df42b88422b,0xe1b2b824428846b4,0x52df332b40b882b0,0x43c44b43f44b4444,0x7742b4444b2b2b4b,0x2b446b2b44a4bb44,0xb0e2b7b1e42b4d1f,0x4ab22424b4b24440,0xab22246b42bd40df,0x61b1b62244562df4,0xb477462df00ab7ab,0x4b44b43c44bcaf44,0x4bb4742b47b4774b,0xb4f2f5b446b2b44a,0x777ab7ab45c47777,0xe72df4a22424b4b2,0xb1b324422246b42b,0xb4b4443b993b4a31,0x742b47b4444b4b44,0x4a44a45b42b4a447,0xf72df46b24b4b244,0x6b40b61b1b62442,0x444b4b44b4b444a0,0xb4a4a447742b47b4,0x4b4b24440b442b45,0x42b4224e40df46b2,0xa006b46b61b1b66b,0xb4444b4b44b4b444,0xb774a4a447742b47,0x6ba4b4446b42b445,0x4446b6b2b6b42b4b,0xa6ba6ba6ba6ba6b2,0x2b2ba6bdb4ba4b44,0x7ab2b7ba0e2babab,0xb446b5b7741ea5b7,0x82b42b7b452bfb56,0x82b1b1b2b7b2b2b8,0xb882b1b7b1b2b88,0x7b2b77c82df332b7,0x47b4fb2b2b7b2b4b,0x2ba2b7b2b72b772b,0xb2b7777b0e2b6b0e,0x2b62ba652ba57770,0x882b12b2b12b2b88,0x3b992b0b0b81b1b8,0xa2b2b4bc40df0e2b,0xba2bab771e2b49b4,0x50ba2b0b2b2ba2e2,0x87b2b2b62ba652ba,0x2ba332b0b0b81b1b,0xb3c2b4bbaf2bdb0e,0x2b4a4f2b9b45b2b2,0xb770e2b5c2b2b72f,0xb2b0b3e2ba2ba2ba,0x2ba652ba52b5b0b5,0xb0e2b882b1b2b2b6,0xdb0e2ba332b0b0b6,0xc2b2b49b4a2b2b4b,0xba2ba2bab770e2b5,0xb0b2b2bab2b2b772,0xb2ba1b12ba2b0ba2,0xe2b1b1b2b6b2b2b1,0xa0e2ba2b12ba2b80,0x2b4a47b2ba2b2b4b,0xba2b5b770e2bab1e,0xfb22ba0e2b772ba2,0xb81b1b827b7b229b,0x6a1b1b2b1b1ba662,0x446a2df339b7b9b6,0xfb9bfb4b7b4b7b9b,0xab77ab442e2b42b4,0x9b5b2b2b5babb7ba,0x7b44]) (by decide +kernel)
def n40_d8_1 := decStates xRoots6 wBank 10 48 [0x7074132fc0104cbf,0x7e000265f83a0996,0x2fe6b04cbf0b0132,0x23f87a0997e14026,0x7c25060af3687f50,0x5f8640c17e188305,0xbf048182fc20060,0x417e248305f82e0c,0x182fc08060bf0a81,0x305f8460c13e0a8,0x60bf030182fc27,0xe0c17e050305f8d,0x78182fc560609f0,0x6030305f8020c17e,0x7c00060af130182f,0x320bf360fe018304,0x26e2fe6d1fd641fd,0x3e5f8065297a04,0x3f07c7d0001f2f40,0x17e1b89a5d870269,0x71ec0003cbb0000f,0x248965781]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l8_1 : LevelN true n40_T 8 n40_d8_1 := n40_g8 (decHints n40_P 3539 [0x2b31134aba45aba5,0x3b5b992b99ab6b3b,0x3bab999ab3b7ab5b,0x27fab0c4b775c2df,0xca0c7abab3cab4b,0x2b7b2b7abab49b4a,0xb5b777aba7bab7ab,0x7707f5bab2b6b2ba,0xb6ba4baa777ab7ab,0xb6b0b6ba0b46ba44,0xb5b4b0c4b777a8b8,0xb5b49b45b6bab77a,0x70b5b2b7b2bab77a,0xb7ab777a5ba5bab7,0x6b2b6b2b6b2b4e78,0xb7770b2b2b0b6b2b,0x9b0c7776b2b8b2bc,0xb0b0ca40df0b4c9b,0xb0ba8b8ba0b5b5b0,0xb5c9b0b5b0b2b6b2,0xba8b8ba0b5b5b0b0,0xb8b0b8b3e0b2b2b0,0x2b0b7778b0b8b2e0,0x1306ba056ba50b2b,0xbd43df5b6b0b0b31,0x5b6b3b992b96b6b2,0xb3c5b4bc4f5bdb4b,0xdf5b9b45b6babb5,0xba9b5b0b0df5b40c,0x5b2b17f5b7b2b5b6,0xa7ab75b6b5b5bf6f,0xb5b2b2b0b5b6b0ba,0xba6ba6b5b2b2b6b5,0x6ba6ba6ba6ba6ba6,0xb1e6b2ba6b6b2b9a,0x49b4a6badba4bdb4,0xab75ba2b7b2ba9ba,0x2b2b6ba6b6babab7,0x56ba52b2b5b775b,0x6b2b8b8b311306ba,0xb6b70fa6ba992b6b,0x9ba6bdb4ba4babb6,0xeab7b2ba2b9b4a4a,0x1e2b8ba6b8b75b70,0xb9b229b4c25b775b,0x9b9b8b8b31b1b329,0x9b2bf33dfbb9b999,0x53df9ba992b99a6b,0x4bb9b4c4b9b4b448,0xb2b7b2b9b9baaa4a,0xb79b7ab733f9bab7,0xb2b5b9b9b448b448,0x867b7b65fbfb55b2,0xbbb99bb8b8b81b1b,0xf7ba992b99a6b7b2,0xfb4b7b4b7b7b063d,0x2b7b47b47b7bbbfb,0xab7b7bbb7baaa2ba,0x2b2b8b7b7b8b7ab7,0xb6b2b7b2b94f5b7b,0xb4b6b2b3c6bcb2b5,0x246b2be40df6b24c,0x7782b1b2b1b2b82b,0x92b96b6b2b772727,0x44b4b4777a33df6b,0xb3c4b1e72b4b7b2b,0xb43c6b2b6b2b4ba4,0xb2b4a49b43e72b47,0x2b7b2b1e71bf6b46,0x6b2b2b6b7e71e2ba,0xcb4b6b2b3c6bcb2b,0xb246b2b282df6b24,0x787877782b1e1b82,0x33df6b92b916b2b7,0x1b1b2b44b4b47779,0xb2b4b14b14b1e72b,0x1e71b41b43c6b2b6,0xb2b1e76b42b41414,0xb1b2b1b1b2b1b2b1,0x16b2b2b63f6b7e71,0x6b2bbb8b585f96b9,0x2b2b306b2bbb8b05,0xfe9bb8b2b8b6b2b3,0xb5a5355305105b03,0x9b0a030030b52b5e,0xb30b313130b02b0,0xbb08b2200b2b2b0b,0x200221122206b02b,0x5011e0aa77a6006,0xb2b000990a030030,0x3e0a00011bb8b006,0xb32bbb32b883000a,0xb833840041e58836,0x3035351e30b8b772,0x3e4f339993313330,0xb33a33300552b32b,0x2bbb3b8b772b3330,0xb453bbb5778b6b3b,0xb7778b3b311343bb,0x53beb59993bbba8,0x8b93b99311303b9b,0x55bb8b3b2b6b2b3b,0x93b3311a82f00aeb,0xbbb08b2209993b99,0x8200221122206b02,0x91df445c88001b01,0xa0003350103305cf,0x6b2b000990a7f0,0xb03003110101bb8b,0x335c130031e0e1f2,0xb12bbb18b1b1b2b0,0xb8411451151b1b16,0x331f1fab77ab81b1,0x1991331101105115,0x3e1bb8b12b6b2b11,0x2b133f1f1133a313,0x1e51b318838831b3,0xb3b88331b3186006,0x3035359998b8b3b8,0x2b33319331319930,0x93b3399930055333,0x32b1b32b8839998b,0x338200225528831b,0x35351e30b8b442b8,0x32b1e39931313330,0x3009b03033552b33,0x448b6bab2b3330b3,0x29b4c2bbab8b442b,0x77ab61b1b629b9b2,0xaa59b4c500bd9bab,0x2b8b3b993b003113,0xb77f4c9b4c9b8b2b,0x9b9bd4f9b9ba0a09,0x2206b02b9b009b00,0x8b221125b08b220,0xba443b30032200bb,0x399010599b2f93,0x3b03b87f3005bf,0x990110002b0008b9,0x8b10009993b33009,0xb0110206b8b2016b,0xbb15b5b8b8b6b8b6,0x300e6b1bb8bc20df,0x90908ba8ba8b3011,0xdf1a1011001108b,0x2e09b0a2e01001c2,0x832552a00a1e0101,0x28836b32bbb32b8,0x442b88331b32b820,0xeb35b7f351e30b8b,0x367f3a3330355353,0xbb2b336b2b33399,0xb2b3e30077f0333,0xbbb08b2202112333,0xb600620022206b02,0xd0df011e05cab77a,0x30030011010eb05e,0xb006b2b0009909b0,0x97f5c000a000bb8,0x8b22021120005c3e,0xb08b22206b02bbb0,0x3ba443b30032200b,0x300399110510999,0xb8b006b2b0090a0a,0xe59993b33000999b,0x32b7b32b88340041,0xb8b772b83388836b,0x300355353551e30,0x32b32b3399313330,0x60061e53330b1e3a,0x88831b32b132b883,0x8b2b8b2b8833132b,0x30035535539990b,0x3312b33931313990,0xe59990b33399912b,0xb2b8b2b4e3131e01,0x3d7f35331e035b38,0x5e36bf303e31e55e,0x12ae3939ae31e030,0xb016608008200221,0x2df449b6601b02b1,0x110510013309b5a,0x331e093f2b033303,0x10002b1e09901010,0x3bbb453bbb50339b,0xb778b6b3b2b31134,0x7778b3b5b3b8b772,0xeb5990d93bbbab8b,0xb9553beb3b5c7f3b,0xa83f003b09b0aeb3,0x93b99333b9111313,0xbb8b3b2b6b2b3b8b,0x22a4c29993b3b999,0x2ba77a61b1b62a9b,0xbba8b772b778b6ba,0xa0a0a9b4c5a500aa,0x93b1e01313a9ba9b,0x5a00a8b2b2b8b3b9,0x77a81b1b84114511,0x18b772b7716b12ba,0xdf10111515331abb,0x13a31173f11015d0,0xbb8b11991111e311,0x8b2b133a16b2b12b,0x2bbb8b2b8b6b2bbb,0x6b2b0b2b2b0b8b6b,0x999cb999bb8b2b8b,0xb720df0b4c9b9beb,0xb1e5b0bdbaaeb0be,0xb0b5b0b2b6b2b0b0,0xe5b0b9baa5c0b5c9,0xb5b0b2b6b2b0b0b1,0xb0b5b0b0bf1f0ba0,0xb0b6b0b0b5b0b0b5,0x90b2b2b0b0b5b5b0,0xb6b6b2012b6b2b99,0xb6b2b02b2b026b02,0x92b2b90201d0e6b2,0xf1011006c116c022,0xb11001e20df1e20d,0x3f00e20df6b2b6b2,0xf9b09b97f00e1f09,0x6bbb6b0bb0bb00d4,0x2b4bf6b32e01010,0xb6b82f0083f6b2b3,0x56b902b900e6b2b2,0xb20cb56b2bbb8bcb,0xb1b2b83206b2bbb8,0xb72b78b6b2b831b2,0x1e96b929221e9bb8,0xe9eb5eb535530510,0x3003bb8b56b2b51,0x8b06b2b01e99b09b,0xb332b331e91313bb,0x96b98b2b2b8b1e92,0xb306bbb056bbb53e,0x1e9bb6b7b6b31b1,0x9fb57b531b1b3051,0x31e97b07b030031e,0xbbb8bcb55e91b31b,0x6b2bbb8b20cb56b2,0x8b6b2b831e1b8320,0xe9898999bb8b72b7,0xb57b531b1b305102,0xbb8b556b2b551e9f,0xb001e97b07b03003,0x91b31b3bb8b006b2,0xe91b1b331b1b331e,0xb8b6b2b6b2bbb8b1,0x56b2bbb8bcb55e97,0x83246b2bbb8b24cb,0x5e95e7831b2b1b2b,0x91e73553454b4777,0x3403bb8b56b2b51e,0xbb8b46b2b41e91e7,0xe72b332b331e91e7,0xf40204b2dc403e97,0x4cf1df406006202d,0x434444b459b09b04,0xab48b44499404430,0x209b49b1e40444b4,0x2bb22e93df5e265e,0xfa3df22ea3df5b4e,0xbb8cfbe644602fe2,0x42c47cf4bb48b404,0xb0bbbb0bb8b0bb8b,0x30050102220bbb,0xac5b01e2df0a03,0x1d5b09923df00999,0xf0df5b1201109900,0xdf0a2e011101212f,0xb0b092f5b02025f0,0x5b00f8f000bb0005,0x61b1065b0b0039f,0xb09cf45cf45b0006,0xa2e0101005b2e05,0xac5b92f5baf0df,0xb039f5b088f00bb,0x5b20bdb1a101105b,0xb25b219af5b740df,0xb740df10bb015b0,0x10105b0b1740df5b,0x65b6049f5b1b0b60,0xb0b0b000b3e01b0b,0x9f3b40be5f5b45b5,0xb0b5b5b0b3bbb000,0x5b8b5b2e0bb5b8,0x475f6e644616fe2,0xbb05b40b0df45b4,0x2b42b7b44b2bfb2b,0x2b0e2df7b2b7771e,0x78772b82b81e2b7b,0xfb52b5453df2b2b8,0xba0e2b7b62b67b2b,0xb2b0b7b1b81b82b2,0x2b92b919f2bbb0e0,0x85b2e81bde82b2b9,0x2b5533515151e618,0x6332e60b1b1b50b5,0xb0b2b2b0b13318e,0x310b32b30b0b1b1b,0x303035353888311b,0x931b0b3ed2df3a33,0x5355393330b99339,0x355531e558f0b5,0x30606b4f0b063,0x3a2f0b383845f3a3,0xb0b3330b4e35b0b,0x30b3a3f0b701dfbc,0x3a30303535330b2e,0x3e356f5ba2f0b08f,0xdb5a5051c00b330b,0x5555f5bf30df5b55,0x3bb355b0bf30df5b,0xb5f30df5b5f30df5,0xe3f5b6018f0a05b0,0x305b0b65b60cbf5b,0x111df5b0b3f03bb,0xf5b79f5b5b0b5b0b,0xbbb3316f3b5b0bf4,0x3bb5b8b0b5b5b0b3,0x602fe8335b8b5b2e,0x35f30df5f30df51e,0x332e65b5f30df553,0x1df5b53f3335f2e6,0x3993bb35b5bf6f51,0x31e97b99899986e9,0x33737339992e351e,0x1e35e51e31e01e31,0x8baa8b5e35e0]) (by decide +kernel)
def n40_d8_2 := decStates xRoots6 wBank 10 48 [0x70004b2bc0812cbf,0x7e000325f8062597,0x94af020252fc191,0x41297e0084a5782a,0x60252fc03094bf01,0x5fcde378062d17e1,0x4bf004312dc15210,0x717e0ece05f80018,0x712fc000c8bf0043,0x405b8021d97e0ec,0x3080bf054202fc17,0xe1017e060405b84,0x202fc56080bf0,0x3b8ca3f8061017e,0x1c7a2fc151e8bf51,0x18665f8063d17e0,0x47f0907f004242fc,0x1176a30ff390fea2,0x122fc01048bf19c1,0x245d8000917e0e8,0x72fc7d00c122f43d,0x26397]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l8_2 : LevelN true n40_T 8 n40_d8_2 := n40_g8 (decHints n40_P 3565 [0x4b2dc40229224949,0x62244202df40220,0x5ff1df09b0777060,0x99407430437744b4,0x4b044b4ab48b4449,0xf77700042c777404,0x9382df2e9eb99028,0x9996b99bb990d6e,0xbbb5eb5a53553051,0x5bb8bbb5021dfbbe,0xa03003bb8b5ebbb,0xbb08bbb0bbbb028f,0xb1131313bb8b048f,0xb13313311bb365fb,0x9998baa8b78ba7a8,0x62bb0002202012,0xb006b2b004421f06,0x96b2b0909053df5,0x5151010153df2c09,0x8b08b404002c0001,0xab04401103030300,0xf2c00048fbb07ab7,0x5dba54490909e11d,0xba0b0b3113015fa0,0x5b93b99a96b6ba75,0xc031df5bdb5b95b,0x5b5bdbabb5b30f5b,0xe5f5b5cf96f5b5af,0xb37f5b5b95fabb5b,0xf4f5b701dfe21df5,0xb5ba5b0b5bad5b5b,0xb3ba721df3ba5b0,0xab0e5ba5b5ba5b0b,0xabcba30fab30facb,0xab2ae7fab482dfa2,0xab0e5b8a1bab1ba8,0x7a95b70fa7ab7a6b,0x30f0c30f0c95b7ab,0xabaaab30f0c30f0c,0xdb5b30fabb30fbba,0x1df0cf30f5b0c30f,0xaaab421df321df62,0x51f02f5babbbbaab,0x5babbbbaabaaab5b,0xaba14fab5ba1fb5f,0xe5baba5b5b221dfa,0xb09494409095baa0,0x2df00220122f1dfa,0xab7706006220030,0x30030a5115bd00,0xb0b09909331df09b,0x1e0a00010010b6b6,0x999b1e0431df02c,0xe0b2f7e9299922e9,0x1df0030003999011,0x1530032e06b5e033,0x3035e03003151515,0xb6e9eb991ea03030,0x99797997b2df2e97,0xebeb5355305100d9,0x55ebaeb53cfb31df,0xf03003a5eb5eb55a,0x331dfa0c8f531d,0x13a0f9f0431df00a,0xa999131311311313,0x220122ea6ba6ba,0x9770909a77060062,0x515a000713dfa077,0x30300a0a000101,0xb0b09909b8f0a0a0,0x2202012a0000b6b6,0x2df440600625b000,0x43df6b01d5b000ad,0x2c000151510107,0x303030b00b2e0bb,0xa6b6bfbf0f9f11,0xb0096b2b090902b0,0xb2b45b9b44b5bdb4,0x5b2b2ba775b2b5b7,0x56b5abbd43df6b0e,0xa13132c06b0a9bdb,0xb2b5b0e0b6b0b5ba,0xb96b9a31df6ba2b6,0x22020126b5b96,0x9d2df440600625b,0x46f6b01d5b02221e,0xb002c00015151010,0x10303038b08b2e0b,0xdf6b6bf31df04cf1,0xb090906b2b000d31,0xb41e91e79e9006b2,0xbb56b51e73553454,0x1e7bb46b41e73403,0x244b2dc041e71313,0x463441043d22df44,0xb04ba4a4622df044,0x4a5f0007b0004004,0x4403b03b44040774,0x7707752e703b4404,0x44e79776d2df2e70,0x114b6af14b1e0400,0x4040414b14b12e0,0x77ce040404040040,0x5012e0941df01ea7,0x3dfa0202a0300300,0x999005b0b0202e4,0x33df6b00013df0,0x121247fa125b0b0,0x2a41dfa02a000111,0x6061b1062e020,0xe0a00941df0a7a7a,0xb47b4444b44b40a2,0xa48b44774f3f5b40,0xe4b24b24b4745b7,0x8b445b0b4424247b,0x5b45b1b61b60b44,0x44544b445b1e4bb0,0x7747994ecec43403,0x4b2a4cc2df479979,0x4b4b24b2351df69f,0x3bf3b44242404b04,0x4060641cf0444044,0x57f5c5c05f4441e0,0x3035353098f4044,0x8f43df0b38381333,0xdf33999335b0b383,0x86f0b550b30b3e03,0x489f0b0455531e5,0x7b0b38a333000304,0x30b3a7a70b333838,0x4b0b450df0b30b2e,0x770b1b1e0b40b9c4,0x70b0b78b0b8b0bab,0xb450df0b5450df5,0x5b0e0b80b80b69c6,0x330b2b1e0b8bab0b,0x53530e0b7b0b0b8b,0x3777391b13334303,0xdc2df37739993799,0x3533e5e8fd8f55a3,0xdf3b338380006060,0xcf1e3a8fab333751,0x2b0b37b333b51df2,0x73a51df7b3330b2b,0x1e7177877786e737,0x1777441144551155,0x5153454b42e19393,0x3434031515533513,0x31311312e3141403,0x4b2dc04227224747,0x32244d22df44224,0x904b05a4a4949934,0x44061df3007b0039,0x4503b03b94040777,0x93b999490049991e,0xb4747942dfa4747,0x641b42442244b25b,0x54b4b50b46b4a444,0x1df4a7774431134a,0xa1e44b443b993b26,0x7743e7aa04441444,0x4eb452e41e706e74,0x771e4b5e04444b44,0xe407e49492e40447,0x61e59e0444c5f3,0x3188837371318876,0x2b2b0b93b9988331,0x90034035535530b,0x1313931137773399,0x61e59993b399933,0x3737c92df3a88760,0x2b2b0b3a33833888,0x534b35c61df3530b,0x33434a61df3035,0x39937afa37771e30,0xbeb52e3a33a33313,0x9311303b582df053,0x76b770f3b3b70b79,0xb3b0b0d93b5b0b3b,0x555b0b3b6b133df6,0xb4b3b5d61df3beb5,0xf3bfaf400aeb3b93,0x6cf3b93b43b4b61d,0x153f3b37b3b1311a,0x221df3ba73b73b33,0xb293b2e93b9993b7,0x42244d73df442244,0x5b42b421f444641b,0x3df47476b2b4747,0x54b544b4b4903dfa,0xe4bb44c5f4447b4b,0x131d5fd2f314a4a1,0x7abf25f404447b7b,0x93b93b82f6cf7474,0x50df3bbb8bcb3b44,0x3f3bbb8b23bcb8b1,0xb1b8b1b8b88b28bc,0xbb8b73b78b6b3b88,0xb98b98b78b5b5b8b,0xdfc1f150dfc1f78,0x1f8bc1f150df8b15,0x3b8b8b3b150dfaac,0xbbb8bbb150dfbb8b,0xaa671df8bccffcf8,0xb8b3b8b8b3b571df,0xe8b29f8ba8b8bbbb,0x3bbb8b8b871df3b5,0x5b0e8b5b8b8baa8b,0xe93553454b402fe7,0xf41e93403bb5eb51,0x71e913131e9bb4f5,0x3f1df3b474700474,0x244e22df442244b2,0xba43b99444341b32,0xbaa7b7ba0b48b1e4,0x6b6b0b44477406f0,0xbfb5aaa2e48b40b,0x60b0be73df7b0b65,0x80b70b710b0b8876,0xb990b2b0b81b1b88,0xb47b40b4bfb0e0b8,0x8b2e0b8b0ba771e0,0xf442244b20ba1e0b,0x444641b42244f73d,0x4503df6b45b4bb40,0xb1e48b4447b2e4b,0xe71df6b0b6b5b0b4,0x42b4447b6b7b0b6b,0x448b6b8ba6b5b747,0x244f73df442244b2,0xbd2df40444641b42,0x4b44b45d6b45b224,0x4381df84f2e47b2e,0x6becf6b7b6b46b1e,0xb44181df7b6b7b6b,0xb281df6b2b474742,0x9f544d31df6b6ba6,0xa31134a682df45aa,0xb799a977a97796ba,0xadb191dfaa9fa3b3,0x81dfaabbac1faa9f,0x1df0bab81dfa57ff,0x8babb881dfaa0b09,0xafa3ba5b0b3baa8b,0xdfa3bababa8b8ba4,0xba9f5bcb0ba3be81,0x82df5b20bcb5b5b0,0xb1b0b80b25b5b0b7,0xb70b75b90b80b1b0,0xb78b90b98b70b95,0xba9fdba9fdb5b5b,0x8badbaadb0bdba9f,0xb5b5b0ba9fa8bbb,0xa12f0b781df7bf0b,0x5b5b0ba8b8ba2bfa,0xb8b0b0bf0ba0b0b,0x5b0ba8b8ba1e0b8b,0xb8b8b5b0b0b07f0e,0xcb0e1b11bcb1b0bb,0x901b1b66644461b6,0xb0e1b6b0e1b11b90,0xb4b444b2e6461645,0x66466414b14b1004,0x4666436f646462e4,0x14ab4ab40416e64,0x333cb01b000cb001,0x70701b0f60df606,0xe6001b0001b06660,0x5150330151536631,0x3632e6332e636631,0x301ea03306362e36,0x6cb0e1b11bcb1b30,0xb71b70e1b61b661b,0xe611b90901b1b7b1,0xde60b110b1002e18,0xb5b5b0b1001ce65b,0xe626f1b6660100b0,0x1b1b1e66b8e68885,0x2e1b2e61b660e1b1,0xe16661668881b1e0,0x66b91df7e62e1002,0x4b401011e7b10016,0xf8b2df4242043354,0x40a2df3b4242b03d,0xc2df409944774704,0xb1df4b204b44ba4e,0xb0454b24b21b1df0,0xa1df3a1df4234434,0x10844a1df4442428,0x10007b000408081b,0x1df5c5cd91df4433,0x44b40e91df433478,0xfe2df42427b4444b,0x7745b0b4242c03df,0xb44b0b46b4a48b44,0xb4440e4b24b24b4,0x42429a1df5a1df42,0x9c7b1b81b846a1df,0xcf33d91df45c7b9c,0x33501045c1e4c,0xb23df02021a2df0a,0x9005b0b0202253df,0x3df6b002a2df0099,0xdf1201015b0b0023,0x111012123b1df2b1,0xea1dfaa1df023003,0xca1dfba1df1e0202,0x30008081b10800,0xdf4321df4d91df13,0xe635c033305c0e91,0x3660663633e68881,0x73df66f60df06636,0x330151566612e6b,0x6332e61515103030,0x6fa1df6606636366,0xe7b033000337b066,0xf2a1df0030308881,0x2e265e2030031a1d,0x225b5e2bb22683df,0x66644606fe2883df,0x686b91df5e6fa1df,0x44a1dfc91df68668,0x7a1df42b46a1df40,0xb0ca1dfba1df42b4,0xe202b0da1df0e1f2,0x9e89e21e89e21e84,0xb472f45b4334b1df,0x511db3df1153bb35,0x11333833114114eb,0x1df3b15a1a1b92df,0x1010115511158b,0xe1751df3b31b11b3,0xb331a3ba3b13b331,0x13b3]) (by decide +kernel)
def n40_d8_3 := decStates xRoots6 wBank 10 48 [0x305cbf9cc7f31c7f,0x20b97e6282e5f84,0x74172fc0105cb70,0x62102e5f8000b97e,0x3c7f3b87f00c172f,0x2497f3a8ff3a0fe2,0x4492bc01124bf08c,0x925f83a2497e00,0x7f51c7f00c492fc0,0x4e339773b0fea40,0x300c672fc0119cbf,0x2c5f82c3f86e3397,0xc162ec161ec030,0x73c8ff3c0ff3b8fe,0x202a2f67a1fcfe1f,0xe8545f8021517e0,0x4080fcbf0002a2fc,0x78021f97e0a87e5f,0x411fc08304bf0fc7,0x460417e0a8105f9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l8_3 : LevelN true n40_T 8 n40_d8_3 := n40_g8 (decHints n40_P 3628 [0x1beb3df11b1bcb1b,0x1b201e1b20cbcb1e,0x6b0e1b11b1b3330e,0xb1b301b1b05b0e1b,0x315155335151531,0x1b003301b01b030,0x1b31b2e31b31b31b,0x1b3131aabaab1331,0x1b21bcb0e1b11bcb,0x1b90e1b7b2e1b22e,0xe15e1b5b1b1b11b9,0x1e10afe1b0b110b5,0x1b0b110b0b5b5b0b,0xb0b1e1bf42df5c1e,0x1b6644266221b125,0x1bd32df6b1b1b100,0x6bb1df51155b0b1b,0x441331ab77ab8668,0x1464664bb1df461b,0x6bbc4e1b11b11b1e,0xbc0e1b11b11b0b1b,0xdfbc1b4151511e1b,0xb78780e1b61b41c1,0x133187781b1ba0e1,0x511511abab111b1b,0x938981b11b774114,0x2df1199911738389,0xab1511a1fc2df1b9,0x411177511155c1df,0xab81b11b81770141,0xfab7773112e731b8,0x77737770bfab0c1d,0x11551cb1df7ab7ab,0x8981177700110055,0x5103e19391318393,0x154c1df151351530,0x300315151531351,0x3118310100330101,0x713131331331a8f8,0x881dfabeb1dfab77,0xabfb4b1313db1df1,0x1b0b1b774ab7b44b,0xb80b81b6b1b8ab8,0xdf6bab0ba8b8bab7,0x5fb7b5b0bab6b2f2,0x47b4fbfbab7ab5fb,0x8ab81bab1b8ab7ab,0x9f33ab7ab7770b1b,0x51157ab777ab772,0xdf11b0b1b3311011,0xb11b11b353dfc23,0x333df6b10b19915b,0xf6c1df15115b0b11,0xf2c1df144e157c1d,0xb8a3132e16143c1d,0x7ab331b845f81b11,0x11db1df1cb1df7ab,0xb11b3f1f13331f1f,0x1b11b11b2b4e1b11,0x51511b5bbc1bbc3e,0xb7b1e1b41b41b1b1,0x878abab1178781b1,0x21b121b1b3131117,0xb6644236f61b6226,0x1b1b6b2b1b1b1001,0xb6b2b1e1bd92df5b,0xb16e92dff92df1e1,0x464617b666151561,0x84646bb1df6bb1df,0xab7ab111b1b68686,0xdfacb5443131117,0xe626cb5c60dfabc6,0x93939b1dfab8e822,0xb7ab7a1b5ba92dfa,0x35ab5a51e81e65b5,0x332e61e85b5db553,0xa338c1dfabbe82e6,0xa30e5baba5b5b7af,0x22e626cb51e1cb53,0x16b2e173731b18e8,0x3515151e81e65b11,0xe6332e61e8151553,0xaabaab113311de82,0xb0e1b11bcb1b3131,0x272781e7841e684c,0xe1b11b90901b1b87,0xb6646645b0e1b6b0,0xb14b1004b1e76661,0x464641e766466414,0x71b5e61b663e7646,0xf11b1bcb1b01015e,0x1b20cbcb1e1bfb3d,0x221b01b1b083df0e,0xb71b70e1b56f0e1b,0x1b1b033311b1b7b1,0x55335151531b1b30,0x301b01b030030b51,0xe31b31b31b01b003,0xb11337b11b331b3,0x1b1b03130b0b5b5b,0x21b023031b1b0303,0x1b660441b602662,0x8b866868b511501b,0x6668b6660990a8ba,0x930343535000a660,0x318387738781b139,0xf3b55313191e3777,0x1e06065994e5cc1d,0xe91e38381b138099,0x3b3e98b3ba8b93b4,0x3037b5fb3593b93b,0x3183718783199930,0x92df3137b1337173,0xc1dffb5355305109,0xfb57b55a553bfb5b,0xa003b07b03003a5,0xf837b183a07b07b0,0x999131311311312c,0x44ba8b4b2ea3ba3b,0xb31b0b1b8b8b4a8b,0x77ab30b31b8b1b38,0x5fb50b8b8b0e0b8b,0x81b88b67b68bfb8b,0x98ba8b8b0b8b0b1b,0x5350e8ba8ba0e8b9,0x1b0b331319930303,0x330b938381b13838,0xe5dc1df8b5533313,0x6ac1df8b0655591,0x338381b138000906,0x8b93b8baa8b33999,0xdf60221b0298b2e9,0x660441b602266183,0xb03031b1b001b01b,0xb6661515163031b1,0x6866068b68b1e607,0x7ba7b07b1b1b6868,0x5333cb366909000a,0xf35e823633323cb3,0x1b38883373739b1d,0x31e51e81e6339393,0xe61e31e61e81e51e,0xa8b1e3ec1df3be81,0x1b333cb2e35b38ba,0xb399983633383cb3,0x3892929893373731,0x1b331e6331b3331b,0x36331e51e91e5333,0x62d1df661e91e633,0x1e91b2e33e91e366,0x33cb31e98b7b7b8b,0xe723033323cb31b3,0x31b382e98982e781,0x331b334004331b33,0x1e71e31e51e91e73,0x1e33e93e704041e9,0x1b11b1b1e96e7977,0x1e32e1b3e681b80e,0x533515151e66e81b,0x886b7e86880b52b5,0x13312e63367b2e68,0x1532b30b0b2b2b0b,0xa2b1b11b11411451,0xdf3b2b1b11bf03df,0x99197b11ab771982,0x511153d1dfa15331,0x1b81b80016161e15,0xb2b0b1a33a3131e1,0x621b2b21aa3310b2,0x441b61b25b61b622,0x52b513e62b001b2b,0x1e617b6b91df1e61,0x686868661b60b60b,0x1a2b2b7b2b5b1b1b,0x1b61e1b6632b312b,0xb3e80e1b13e1b61b,0x2b2b0b5e161b1b6c,0x61b61b61b61e1b0b,0x1b661b661b61b61b,0xb1e1b0b2b2b0b1e1,0x1b8881e1b0b2b2b0,0x2e686cb0e1b11bcb,0xb1b71b70e1b61b68,0x268611b90901b1b7,0xe1661b61b4e68626,0xb05fe612b2b11002,0x1b6661b6661b6661,0x7b10011b6661b666,0x1b2b202b017b2b2b,0x1b61b25b61b62262,0x6662262b001b2b44,0x612b2b161b1b6168,0x66c91df66ed1df66,0xb61b62b62b1e617b,0x1e61b61b61b61b61,0x17b2b2b7b6661b1b,0x611b11b6602b012b,0x11b7b1b7b1b61b1b,0x7b16116666b1b11b,0x67b626f16b2e1fb1,0xf5d1df66b616167b,0xb6b9d1df7b117d1d,0x2b1b16b1bd1df7b6,0xdf1b1bc91df62b1b,0x2b1b2b1b2b1b6891,0x26f682e62b1b2b1b,0xb2e1fb17b1626f11,0x6b12b6b2b116b2b2,0xdf7b67b6d1df626f,0x618cf6fd1df164d1,0x6b5d1df0e6b666b6,0xb2b2b6b7b118d1df,0x6b2b6b2bad1df6b6,0xb2b2bcd1df6b7b6b,0x6b2b12bdd1df6b16,0xe1b11bcb1b66611,0xe781e7241e1b24cb,0x81b11b91b90e1b82,0xb41b1b480e1b6b1b,0xb4b14b14b1e712e1,0x41e71b441b4412b2,0x1b3e71b41b41b41b,0x312b2b15e71b6b5e,0x33323cb31b333cb,0x893373731b399923,0x1e0831b3338382e9,0x1e31e51e91e51e3,0x3e91e31e01e91e03,0x2b2b8b1e93331b33,0xb510b12bcb51e98b,0x72b10b5e822e626c,0x931b0ba82df2b70b,0x151e81e688812b93,0x61e80b52b5533515,0xb1331be82e6332e,0xb3312b310b0b2b2b,0x23633323cb35333c,0x38883373731b35e8,0x51e81e6336b3335b,0xe31e61e81e51e31e,0xa8b1e37b3de81e61,0xb0bfb2bcb51e38ba,0xb0b5e822e626cb55,0x35b0b7b2b70b72b1,0x1e81e6888bb2b939,0x80b52b553357b5a5,0x33abe82e6332e61e,0x30b0b7b2b2b5b0ba,0x7b6266747764632b,0x7b5e67476461e266,0x4466644624b42666,0x6247b47b4047b222,0xb29b212024b24262,0xb47b4047b6e6446f,0x3535309b02e1df47,0xb138381b13838330,0x3399933113777331,0x1df6e1df5213137b,0x23433535552527e,0xb344e38387b2e02,0x33e1df43330b2b2b,0xb8447b0b4b0b7b0b,0xb1b80b81b0b1b80,0x8b0b8b0bab770b1b,0xb40bfb0b2fb21e0b,0xb87b7b0b27b20b40,0x448b330b2b0b1b81,0x133303535340b0b4,0xb38381b0b383813,0x20b3330b1e39931b,0x555352528e1df0b5,0xdf0b022e1df03033,0xb0b38000302025e1,0x4421df40b3338381,0x4030b2e30b33e1df,0x24b4b112df4bab29,0x7b1bab6a02df4ab2,0xb9bab4404066ab1b,0x441404444b44b9ba,0xb4ab4ab444044404,0x49b9b49b1e47b444,0xb2211232df13b274,0x63001013f22df03,0xe0104ba3ba3b4440,0x409e1df000ee1df3,0x40003b03b4400040,0xc3df0c3b503b040,0xf13b3ec3beb53b3b,0x244d52df33b1863d,0xc4ba3ba3b444000,0x13bdc3b4b1f1df3b,0x3b499f3b9b43b0c1,0x3b7b111010003bf,0xa3b4004a3ba3b440,0x3dfdc0f1df0ccb4b,0x9bcbcbdc4bdc3b1c,0xf1bde1df180ec99f,0x88ae1df01b1963d,0x6b3b6ba5b3b44400,0x4b04b1044b4b45ba,0xa4b9b4b1004b4b44,0xb404044044040404,0x43b1012e01440a49,0xce1df3b4ab4ab40,0x4b26b4ab331df03b,0x1b1b6b02df4ab24b,0x42c00abaf1df4ab6,0x44ab40b4444b44b4,0x4b444ab1e48b4ab4,0x5bcb0b49b1e47b44,0xb5bcb4b5b0ba50df,0xb1b0b1b0b80bf3f5,0xb5b0bd40df5b5b80,0x4b4b1e4bb8b90b98,0xb4b444b0b4b7b0b4,0xb40b4b5b0ba4b8b4,0x5b5b4a48b2e40b47,0xb8b0bab440b0b5b4,0x40b48b4ab1e0b8b0,0x7dc040b8b8b0b45b,0x643241e274799479,0x49b4a44499940223,0x7441e67b606201e2,0x22209b09b2204077,0x409b29b220222426,0x27476b6b47475b0b,0xb404a224646241e,0xdf29b1e24446b444,0xdf49b777441e6870,0x24262e22c009baf1,0x9b2c229b22]) (by decide +kernel)
def n40_d8_4 := decStates xRoots6 wBank 10 48 [0x7004082fc27020bd,0x7e000105f83a0417,0x2fc03020bf0a0082,0x63f8060417a65010,0x387d1b87f5307f52,0x5f9923f82a6497e3,0x4bf0bc152ec23054,0x297e0e82a5f8020a,0x152bc00054bf0181,0x2a5f8060a97e000,0x79ec7f0b4152ec38,0x721197ea78ff3e0f,0x4232fcf508cbf1,0x6030465fcfa1197e,0x7c0008c9f130232f,0x5f86e1197e018465,0x7f00c232f43808c,0x78fea80fe710ff3f,0x6b1fd3f1fcf11fe7,0x4e5fa803f9e43f8,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l8_4 : LevelN true n40_T 8 n40_d8_4 := n40_g8 (decHints n40_P 3403 [0x5e4222461e4242e2,0x22606fe2512df1e2,0x61e4222012df6e27,0x9f1df5e47b5e67b6,0x31437744b45077f0,0x74242994292dc3b4,0x4ab4ab44499943b0,0x4b2212dfab4b244b,0xb427b44b4b74b4b2,0xdf77744242a02dfa,0x7b7b171b61b64602,0x772bfab9bab7770,0x4b44b431dfbf1df7,0x425b0b44ab40b774,0x8b4ab742426b6b42,0xb244b4446b4440b4,0x427b44b4b74b4b24,0xf77744242b02dfab,0xabab71b61b64702d,0x7ab1e7571df00ab7,0xab003113aa5bdbd5,0x15fab4d23df45b0b,0xce1df3b9b40b4e7f,0xd0b6b6b0b3b999b9,0x412df312dfbd2bdb,0x1df9f1df2ebd2bd2,0xdfc02df9b2a0a02e,0x2c0e9b25f0df2f02,0x62c40fe02dfd02df,0x1b618f67b002df1b,0x28fbf1df7ab7ab00,0x41e209b9b0009b9b,0x1e4999402236432,0x9b48b747994797dc,0x29b0202e24264e24,0x274747cf1df041e6,0x6241e209b09b09b2,0xb4445b4049b22464,0x6b2b47475b5b1e42,0x22242226266e2747,0x3e69b29b2e29b29b,0x4747df1df9b47b7b,0x1152209b02c9b2c7,0xb8b09900030030a5,0x9948f1df0ab8b2b2,0xa000120201404990,0x7ab0606020209b00,0x4b42209b1e09b070,0x2436f7b783df4622,0x5b9b4bb9bbb49b22,0x9b745b9b5b449b44,0x242627b27f73df74,0xc29b2870df22c24b,0x70df4c2870df9b24,0x67b67b67b67b4468,0x7b402df502df667b,0xc4602df4d1df7b66,0x802df49b4702df42,0xdf84f749b74902df,0xcd4f9b9be02dfd02,0xe2cb1e22c9b9b2c2,0x22846444845e2cb2,0x5b44494945f1df42,0x612df12fe2447474,0xe45b2e45e61e4222,0xe2cb2e2cb20a05b1,0x4dc4222846444845,0x2446b4445b444747,0x712df45e61e414fe,0x44b444cb40a0a5e4,0x72784644484777cb,0x5b44494941427878,0x6444b44b2e46b444,0x4442e4b004b1e71e,0x144414445e764446,0xa12df444c12df444,0x44b01015e75e61e7,0xf41411e741b4644b,0xe761b1b642d4912d,0x73c4b3c4b14b14b1,0xe71b61b61b61b61e,0x6b03b173f1b12df5,0x3b2211332df13b2,0x43b63001013132df,0x10100422df03ba4,0xbd12df000e12df3e,0xb03b4e03b3e03b03,0xc3df540df5b5bcb0,0x5b5bcbcb5b15b0b2,0x63df1b5b0b80acac,0x5b5b0b885b01b0bb,0xb5b8b772df5b70b7,0xdb1a101100111e0b,0xa2e00b15b0b1001,0xe010100b05b2e09b,0x5b0b3b003b0b00b2,0x95b0b008b00b0b5b,0x6201e29096b6b090,0x22044a1e6e32df60,0x32a1e20006b0000b,0xdf0a99900a44a366,0xfa022a2220222422,0x60010005000222d,0x9e1df0333f60df6,0xd12df066600a5f00,0x151e63663007d000,0x6363631515033015,0x6363334e6362e363,0x3322df01ea03301e,0x63df003990105030,0x72dc3b0952df300c,0x77703b2427742,0x32df3b1203b03b94,0x2df3b02195512124,0x3039994000202f2,0x99a3ba3b94990900,0xb4ba750df4b93b49,0xbaad63df7ba0b8b8,0xb0a05b0b3ba52df0,0x4ab77ab00b0c3fa3,0x2750df20b6b6b0b4,0x48b4a29b2a750dfa,0x3b993baa1b31b38b,0x606201e2aa4aa444,0xc40040777441e67b,0xa0a22949774779d,0x22634322024244e2,0x4a4a49949622df04,0xe63df0039901050a,0xb003b03bb52df300,0x902026b6b02025b0,0xdf3b120006b0000b,0xb021119911212632,0x2e900202132df3,0x3b33099006031103,0x3b3e93b3b993b4a4,0x9990b2f1b2f01999,0x3b322df00b22df00,0x3b672df03b0ce1df,0x3b206b3b2923df20,0x100110006b3b6b00,0x32dfb2f1b2f1a101,0xfa1b2f9b13bb2f15,0x2df9b209b0a2e0b2,0x22df9b03bf8f2003,0xdf101010222dfa07,0x3b1001001b3f0c22,0xb201e29991ea3baa,0x449b1e6f63df606b,0xb5b1e02b0005b220,0x63e29096b2b09095,0x6663a2a2e2029b22,0x9b049b4522df1163,0x9922df9b000722df,0xba2b4a1e4b229090,0x4774c52df2baa7b7,0x2df43b5b2b2b5b44,0x4b24204077477412,0x4a41b343424244a4,0x4949a22df43baa1e,0x86662e01000104a9,0x666007b000ee1df0,0x6004d000e12df0,0x6061e11e01e11e06,0x606066006606060,0xb22df01ea5e0664e,0x865e2cb2e2cb21e0,0x74745f1df082e6,0x6fe20090905b0222,0x4a48b40406e64461,0x9cb01000cb2e05b0,0x6366f60df6068399,0x8989290070707b08,0x51e6006b0005b029,0x15151e9151536636,0x1e63e97b2e633e63,0x7b1e963631e96363,0xcb44b444cb41e91e,0x2e72783044483777,0x46b4445b422e9292,0xe91e730034444b1e,0x3e73344334b54b51,0x1e7444932df443e9,0xb4b1e95e703031e9,0x72df5c5b7444b5bd,0x45b5b0b5c5b7b5b5,0x2a244a5ba5b5b40b,0xb0b61b1b626ba2db,0x5b49ba25b42a00a0,0xb10ba5b0b0baa5b4,0x61b666983df60b10,0xb7b0b7b0b86661b,0x660b21b261b66100,0x661b1b6660b66262,0x621b000b1b440b1b,0x1fa5a360df510b26,0x3dfaa5b3b0b31132,0xbf52df3ba5ba0b11,0x93b372dfaba777aa,0x32dfa360df2443b9,0xa29b2abb11a2a2f,0xa7b111b61b6a4a40,0x40040b6b6b0b4400,0x45b1e4baaa32dfaa,0x7745b40b7b5b7b5b,0x4a5ba5bd40df45b4,0x45b44242444b2424,0x4a40b4a441b4464,0xe62a1e2a5b25b424,0x40b472df4a777441,0xae40df4a7747745b,0x44622a24246e2a00,0x6b445b0b4404a226,0x684a54b4b5aa41bf,0x747745b40b477486,0x42441331a72df4a7,0x4a12df44242424b2,0x41414446444644a,0xdf5b0b1146b40b4,0xb301d5b5b15b0b24,0xb0b5b0b5b0b300b0,0x9095b00b20902920,0xb1a1011001105b8b,0xbb010b5b15b5b0bd,0x202c0a2e0240df10,0xbb000b5b205b5b,0xb05b0b01010222df,0xfa0b5b5b0b1e00b5,0x2bb5b8babb00a32d,0xb005b5c445b1e61e,0x28b29b2a26269e2b,0xdf5d1df6b3e63e2a,0x6b0a6b5b46b4b32,0xb866860b50b15222,0x22e61330b7b0b7b0,0x1b6262660b60b21b,0xb40b6b0b1b61b1e6,0xe4b6601b00b10b41,0x47742b5b7b2b42b1,0xf72df45b44a5ba5b,0x5b4242442b44b242,0xb5b1e40b41b4466b,0x5bbb4044c32df4a6,0x83df0b6220b5b224,0x5b0b5b5b0b65b0b9,0xb5b0bbb8b0b572df,0xa262770df2cb3e28,0xb20b22b2a28b2db2,0x68b6bb1df6a66b22,0x2b62b6b60b60b68b,0xb2b2b0ba8b8ba6b,0x2b2b5b0b6b2b2b6b,0xb2228b2b2b6b0b6b,0x61b6cb1b10e1bcb1,0x71b71b7b1b82e686,0x6261b1b909010e1b,0xb1002e15e626868,0xe66b3e67b8e60b11,0xb0b6b6b0b1001c,0x777cb44b444cb401,0x422e727841b44484,0x44424449494122df,0x71e4b4444b44246b,0xe43e77b2e45e4b1e,0xb6b2e7b1e74446b3,0xc6b6b342df5e77b6,0x83999cb01000cb02,0x70708f1df0831e0,0x206b0002022e9290,0x151e9151530031e0,0x6b003e91e0300315,0xe903031e90303000,0xe9442df99a6b6ba1,0xe6865e2cb2e2cb22,0x62df5b74745b0b82,0xfe2bb8b90905b0b0,0xb40b404a6e644619,0x2cb20bb8b05b0b45,0xdc082e6865e2cb2e,0xb0005b0222007474,0xf08e644614fe2006,0x2df04a4a4004742d,0x222cb2e2cb21e084,0x45b0b82e6864e25b,0x905b0bd40df5b747,0x1e25b14fe2bb8b90,0xb45b0b404a8e6446,0x20bb8b05b0b4f2f5,0xdf48e85e2cb2e2cb,0xb4445b4449393b42,0x89e28882881e2446,0x33c42df4be8be21e,0xe42df1e4d42df444,0x5e2cb2e2cb2367f3,0x373b42df34e83888,0x336b3335b3888337,0x8be21e89e21e81e2,0xb1e3052df35e834e,0xcb21e3152df34a48,0x45b0b5e85e2cb2e2,0x935b0b252df2b747,0x21e81e2888bb2b93,0xb433abe8be21e89e,0xb35b0b4d1f2b45b0,0xeb350d3df3533bb2,0x24c3df3c3df52353,0xf383833435345525,0xf3b3838213df9b2d,0xc42df4377733b42d,0x2df3052df3399933,0x404442423334a30d,0x337b2e38381b1384,0x330b2b2b0b343313,0x3352df43]) (by decide +kernel)
def n40_d8_5 := decStates xRoots6 wBank 10 48 [0x3000272fc1d09cbf,0x665f85e3d87a1397,0x30b70040c2fc013,0x617e0e8185f802,0x7e801f403030bd00,0x5f8e83eaa23f8f23,0xbf074682fc011a0,0x94c5fa9c3f80034,0x7f3207f00ca62f40,0xff410fe780ff408,0x31fc711fd011fd4a,0xa3fd083f8cc3fd0,0x21c7f57c7fa187fa,0x45f8023f97f440ff,0x28bf0740a2fc0102,0x5fd143fd123f8000,0x4bf074072fc0101c,0x58fe1c00e5f80003,0x1589f004562fe8,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l8_5 : LevelN true n40_T 8 n40_d8_5 := n40_g8 (decHints n40_P 3657 [0xb43c44b1d3df44b4,0x4440b4b0b24b20b4,0x848313df0b48480b,0x42df44777445b0b4,0x3f2df0b448b48b4d,0x44242440b45b0b44,0xb41e0b8b1b81b84,0x3df35340b1e48b33,0x3df0b52353eb352d,0xa33303555352525c,0x53df0b3838e42df3,0x33999335b0b38385,0x33433df0b33152df,0x29f1df033305b0b,0x800030202752df0b,0x40b0b4e38381b0b3,0xb2e30b3352df40cf,0xe56e31e51e63e830,0x3df8838836e86882,0x2e66e37b2e6888c7,0x888b7b7b8b5e37b3,0xe3552df652df3e38,0xdf5e70df51e61e82,0xdf5e70df55335e70,0xdf2e6332e6de8e70,0xfa52df061df33952,0x3b52df06f13fc52d,0xb453d3df44b4387f,0x24b26c3df3b4b24e,0xb43403444b044b4b,0x42df04712df44dc3,0x242e52df3b4a4a47,0x3b4441e040606444,0xf44b403b4044a3ba,0xb4b244b4eb454d3d,0x774b4b24b28c3dfa,0x942423403774b04b,0x9994474dc3b42929,0x4a41d2df4742df04,0xe74242b62dfab420,0x77006064662df42,0x7712fab5cab7771e,0x162df7ab7ab7770,0xe0401044eb051e04,0x2e0114b7c3df14b2,0x400477714b14b1,0x949004009499004,0xdf00400400404040,0x2df0404040004762,0x362dfab777de0486,0x1e0262df0b81dfab,0xb43c44b5d3df44b4,0x4770e4b74b24b244,0x2425dab42420b47b,0x6b44a48b4745b0b4,0x427b45b0b444f2df,0xf47774242c62dfab,0xab7ab1b61b64962d,0xab777ab77671df00,0x10eb056d3df0107,0x1212ac3df9c3df12,0x202bd03003001110,0xb0202653dfe23df0,0x842df00999005b0,0x5b0b00533df6b0,0x172dfd62df0200a0,0xf62dfe62df1e0202,0x7ab0006061b10600,0x262df0162df7ab,0xa70df4e205c2e05c,0x22870df2e2607fe2,0x46a42df225b5e2bb,0xdf662df6d1dfee64,0xc4962dfc5f404862,0x2df745c74a62df45,0xdf097f5c0f62dfe6,0x61e715fe205c0072,0xacb4b0bb05b5e75e,0xd40dfabcb4bd40df,0x4bfb4b7b4b44b4b4,0xbdb4ba4bbb4b4b44,0x46babe40dfa245b4,0xe5b8a1bab1ba8ab2,0xdfa9ab9af52dfab0,0x7b425b7ab7424642,0xf1df44472df447b4,0xf4572df5c4a4bb4a,0xabb7baab44ab5b61,0x4372dfab5b5c7b5b,0x4ab45b5b261df4ab,0xcb010cb05baa5b5b,0x4b444b1e0400400,0x2490902414b14b1e,0x707424dc0082e080,0x4045b0006b00020,0x4004040404044044,0xf04ab4ab04048e04,0x61e714fe21e0672d,0x972df5e7872df75e,0xb4b2454b405d0df0,0xb9454b24b2cc3df3,0x2727742423403994,0x12df4477744dc3b4,0xb72df3b42a4a4947,0x403034999444242,0x4999a3ba3b949909,0xe4b24b244b4b493b,0xdfa42420b47b4440,0x447745b0b4242d13,0x448b442420b46b4a,0xe43b993b4a1b31b3,0xdc3df3b1205104a1,0xa030039911191212,0xb020246f3b0202a0,0x33df6b00b2f905b0,0xc72df3b025b0b006,0x31b1030009990202,0x93b93b4a43b33060,0xbcb1bb8bcb193b2e,0xa101100110970df3,0x8b1bb11001970df1,0xb180206b3bbb8b20,0x78bf52df3b801b11,0x205b5b8bbb8b73b,0x2c0a2e028b98b9,0x8b0bb0422df00bb,0xb3b003b1012e0101,0x45b08b05b8b8baa8,0x4b2fc3dfa4b2454b,0x23403444b044b4b2,0xf3b4242913dfa424,0x42a4099447745f1d,0x41e04060644a1e42,0xa40440b6b6b0b44,0x22612df5e260afe2,0x542df6b225b2e2bb,0xb40b404a6bbe6446,0x6b02b00b42b46b42,0xb4b44b4b422202b0,0xdfdbcb4be40dfac,0x4b444bfb4b7b4be4,0x6ba4b6b4ba4b2c4b,0x44562df47b47b40e,0x6b6b4a49b4102df4,0x8a1b7b1ba85ca6b4,0xdfa5ba2424d40dfa,0x424f12dfa9a9ad72,0xc7ba7b447b2a76b7,0x6b4a4a4aa6b6baa2,0x8bcb10110a6b6ba4,0x110430dfbbcb1bb,0x1001430df1430df1,0x9b2e00e6b8b16b1,0x6b6b0bb000bb09b,0xbb801b11b1808b6b,0xbbb8b7bb78b272df,0xb90205b8b2020bb8,0xb1012e0101028b98,0xb8b8b6b6b8bbb00b,0x10cb04004bb08b0b,0xe94b445300300cb0,0x4404340399915151,0x8304043e9202df4,0x929dc0242400831e,0x35b0006b00029797,0xa4a1e903031e9034,0xcb2e01e9382df94,0x10b1e01e13e0cb01,0x1fe0902090200b1,0xf1df070700082e08,0xde05b00209090206,0xcb0057e00b5b5b0b,0x91515300300cb010,0xe031e0399915151e,0x35b2e03e9302df2,0x7000836b1df2e088,0x22e9292f1df070,0x31e903035b02020,0x3e95b9b9b5b1e903,0x4b044cb44b4cb2e4,0x242e4b004b1e404b,0x41b4803fe4742474,0x4dc4424747424844,0x12e01e45b4446b44,0x44b4403b03b7e410,0xb4b044cb44b4cb1e,0x7772e4b004b1e704,0x2df2e43e7477b2e4,0x1b481e4d73df44d2,0x4244424e72478444,0xe75b4446b444dc42,0x582df5e71012e01,0x44cb44b4cb2e409b,0xb1e4b1e40b4b4b0b,0x4247474240b4b4b0,0x441b482e45bce474,0x9494442474742484,0xb8b0b1e45b44bb4,0xb8b8b0b7e41e0b8b,0xb4cb4444b44b4440,0xe4b1e71e4b44cb44,0xe77b4447b4447775,0x44e22df444bb4445,0x1b4845b444f73df4,0x94944422e7278444,0x75b42424443f1df4,0xe75b7b7b5b1e7b1e,0xb1b46645b9b9b5b5,0x51e81b1bcb1b11bc,0x6624151553354b44,0x3346446441e86624,0x93931b1b8e864646,0x85b0e1b6b0e1b11b,0x314ab4ab143311be,0xb1b11bcb1b466431,0x4b4b444b1e61b1bc,0x6641b6614b14b100,0x6464647b44464664,0x2424868676748464,0xe1b11b90901b1b86,0x16e64465b0e1b6b0,0x1e6010147b47b404,0xe51e81b3cb333cb3,0x8632333231e51e31,0xb35e82e62e31e61e,0x3331b38883373731,0xa8b1e37b3be8331b,0xb333cb31e61e38ba,0x1e51e31e51e31b3c,0xf663e37b2e64e363,0x383939383666183d,0x832323833373731b,0xb8b00fe31b3331b3,0xbcb1b1e61e38b7b7,0x5151e81b1bcb1b11,0x666260b52b553351,0x4e6332e6861e8662,0xb7b1b71b70e1b5e8,0x331ee811b93931b1,0x632b30b0b2b2b0b1,0xbcb1b11bcb1b611e,0xb2b11002e11e61b1,0xe61667bae61b6612,0x626f61b6668665b5,0xb1b7b1b71b70e1b8,0x8626268611b90901,0x15b2b2b5b10019e6,0xeb35fd3df35302b0,0x3533e57d3df3b553,0x637b1df34a83df30,0x331131b133300060,0x38882df3b3a3a37b,0x30b2b2b0b33b4e38,0xb5535355333b3b33,0x34035372e58d3dfa,0x9899383877700404,0xb33999331731b138,0x38387bab38a37b37,0xb2b2b0b7771e3777,0xb7b0b3b82df73770,0xbfb0b5fb50b7b0b4,0x8770b47b40b47b40,0xb1b80b87b0b0b80b,0xb8b0b8b0b70b1b0,0xb0b1b85b0e0b7b0e,0xb70b0b7771b80b87,0x5355370b1e78b330,0x5531e59d3df0b553,0x4283df0b0430035,0xb38381333000306,0xb339935b0b38387b,0x387b0b3833a30b30,0x3b82df7ab70b3338,0x2b1b111b30b2e30b,0x1b2bfb2bcb17bacb,0x2b2b2e1ab1a12b1b,0xb7b2b21b7ba21b5b,0x1b11b11bab1ba2e1,0x82b1e1b82b5b1b2b,0x92b91982df2b0e1b,0xb82b72b72b82b7ba,0xb1b2b1b1b2b1b1b2,0xa11ab1b2b1b2b1b2,0x2b2b0e5b2b2b5b5b,0x53e3cb353cb31e01,0xe32303231e51e31e,0x9393831e01e31e03,0x33837373831b3383,0xa8b02fe35b3336b3,0xdf3b553552e38bab,0x6063403593e5bd3,0xb138787738389900,0x3137b93113777331,0x9399933383811381,0xb9990b2b2b0b93b9,0x50b4b350df0b93b3,0x40b350df0b5350df,0xb80e0b69c60b49c,0xb10b0b80b810b0b8,0x1b81e0b8b0bab770,0x90b2b0e0b8b0b1b8,0x35530e0ba0b0b8b9,0x55591e5cd3df0b55,0x606383df0b063003,0xb383813139900090,0xb33931b0b383810,0x9383810b3810b331,0xb93b0baa0b33399,0xb52b4bfb2b90b2e9,0x7b62b62b47b4fb52,0xb81e2ba2ba770e2b,0x2b12b2b878772b82,0x2b0ba1b81b82b2ba,0x2b9e82df2b3b0e0b,0x1cb505102b2b92b9,0x51531b1b312bcb51,0x201120152b553351,0x3301010300312b,0xdf2b831e1b83102b,0x830e1b1172b71982,0x331b31b382b92b93,0x311b331b331b331b,0x2b35b18b2b2b8b13,0x53eb350e3df35313,0xf303533e5ed3dfa5,0x60334b1df34b83d,0x423dfa3838330006,0x777339b1df3b3838,0xf33999338c1dfab3,0x1e3a3e383813ec1d,0xa3a3330b2b2b0b3a,0xdf35331e033f82df,0xe35555b3e55e32e3,0x305e3c83df303352,0x97e302e30005b3e0,0xe35b6e39392e3939,0x3f82df30b5b5b0b5,0x35b2e]) (by decide +kernel)
def n40_d8_6 := decStates xRoots6 wBank 10 48 [0x30dc562ec38158bf,0x463f80604976048f,0x5487fa347fa307f5,0x69f0fea98ff470fe,0x7c6c1fe8f1fcc51f,0x3f85a3f9ca3fac03,0x401078bf3d47fa40,0x78000f17e0e83c5f,0x12fc6f1fc011bcb,0x25f81a0097e0e8,0x4af000012fc35,0x6e0097e018025f80,0xf4012bc43004bf0,0x23faac3f8980096e,0xc7f1d4771d47fa4,0x490fe058ee058fe7,0x565074bf1781d2fe,0x386e0e97e0183a5f,0xef1fc38074b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l8_6 : LevelN true n40_T 8 n40_d8_6 := n40_g8 (decHints n40_P 3807 [0xb2b4b3e3df2bfb2b,0xdf2b7b4fb52b52b4,0xb2b7b2b2b42b4d83,0x2ba770e2b7b62b65,0xe2b1e1df1e2ba2ba,0xe0b2b0b5b1b81b81,0x2b3092df2ba2b5b0,0xa53e81e62b2b32b3,0x1b50b52b55335fb5,0x88e6332e63e80b1b,0xe1df6b881b2e813e,0xb0b0b2b2b0ba33a0,0x1b30b32b30b0b1b1,0xc70df53e81e68883,0xdf56b55335c70df5,0x36402df2e63e8c70,0x5f33192df9e82e63,0xfe71df6b6b392dfd,0x34bf6b3592df692d,0xdf4c4e6c70df1e6,0xb1c004cc70df4cc7,0x2b6b2b56b6b2b2b6,0x502df8e6c70df6b5,0x6b666b6e6583df66,0xf00292df26f6bbe6,0x92df6b6b2b2b6bd2,0x6becf6b6b2b6b2b4,0x2df6b06b2b0792df,0xe1b666306b2b3089,0x2b7e11bcb0e1bcb6,0xe1b20e1b24e1b12b,0xb1b1b6b9e1b7b00f,0xb91b10e1b81b81b7,0x81b71b71b80e1b91,0x12b2b1a2b2ba1e1,0xbcb1b31b1b301b1b,0x5335151511bcb0e1,0xb2031b001b3152b5,0x1b01b01b1b201b1,0xb31b31e1b01b0033,0x331b1b331b333131,0x1b71b71b7b1b1b6b,0x938331b1b838310e,0xb8b133181b991b1b,0x2e31e032b318b2b2,0x1e91e533cb31b3cb,0x1e033230322e31e5,0xe91b2e39991e01e9,0x7979891b38384e33,0xb3e91b3331b33389,0xcb2e31e01e98baa8,0x1e51e31e533cb353,0x1e31e033230322e3,0x37ee3938393831e0,0x383939383ab1df37,0x5b0b1e3992df31b3,0x3cb2e31e03e30b5b,0x1e51e91e533cb31b,0x1e91e033230322e3,0xb2e33e91e39991e0,0x82e9891b37373331,0xb1e97b91b3838333,0xb305101e90b7b7b0,0x1511cb511cb531b1,0x2030031515533515,0x1031301010112011,0xb371b8371b831010,0x31b31b331b331b31,0xb10e1b817173831b,0x33b92df1116b1115,0x341b1b431311ea11,0xcb0e1bcb1b130e1b,0x43151553351e711b,0x1b1b241b1b243440,0x6e71b41b403341e7,0xd0f31b1b31b33313,0xb838311b82e7871b,0x71b1b6b0e1b5b0e1,0x1b0b1b111b31317e,0x1270df5bcb0b0b1b,0xb1e1fb1a15b0bcb,0xa2df5b22e1b0b15b,0xb25b21b993df5b7,0xb11b11b7b1ba1b5b,0xb5b0b1bd92df5b1,0xb1b0b71b80b71b8,0x1b1b0b1b0b1b0b1b,0xb70b75b80b1b1b0b,0xbbb8b90b915b0b85,0x8af0e5b0ba11a0e1,0x1b40bbb8b15b0b0b,0xe1bcb1b12e1b41b,0xb14b14b1e711bcb,0xb1b241b41b40b4b1,0x1b41b41e71b1b241,0x1b11e1b6e71b41b4,0x1b82e7871e1b5b1b,0x81b5b0e1b91b91b1,0xb110b5e71b1b81b,0x601fe2cb222cbae2,0x22683dfbe2822282,0x26e62e4648444842,0xb44494940a2df422,0xf01a2df7e46b4445,0x661b664444b440a7,0xb1e44b4cb444cb46,0x7448464e42e4b004,0xe4783df7e4747484,0x241b5e61b664e461,0xb444949414248484,0x6e201017e46b4445,0x222803fe2cb222cb,0x83f60df06683de28,0x3636306336343666,0x20074740a2df0636,0x3430006b0005b022,0x3032a2df04a4a44,0xcb0631b61b6631e6,0x50330151510cb000,0x6869383632e63151,0x31b66304e6332e69,0xb663036303631b66,0x60070707b01b6631,0x6b0005b02683832,0x6e230301e7b03300,0xb22803fe2cb222cb,0x6861e25bae282825,0x45b0b8e644666866,0x905b0ba91df5b747,0x40b404a222bb8b90,0x60bb8b05b0b445b4,0xb0e1bcb1b6661b3e,0x60b110b1003e11bc,0x6983df9e6866684e,0x1b1b5e61b3e61b2e,0x9010e1b71b71b7b,0x1268686261b1b9,0x10100b0b7b7b0b1,0x5e3df4e3df120510,0x233343410551212,0x202393dfe83df,0x62e0808440f83df,0x70001b106061b106,0x4433101009901770,0x43347bf9b9b3a2df,0x4b7b4b7bfb04a2df,0xb40b40efb2fb2fb,0x2493df093df7b20e,0xb8447b193df7b27b,0xc61b7b1b60b61b81,0xbaab77ab1b0b1b69,0x7b9b0b6b6b0ba8b8,0xb7b444fcf333a2df,0xf6e3df1205100149,0x3030111012127e3d,0x2893df593df0233,0xe0793df693df1e02,0x10103308081b1081,0x1b0b06061b10606,0x3a2df0b00011e099,0x9b04a2df4621df4,0xe3df3b0c539b0333,0xdf3b0c3b3beb3b59,0xab3bd30df3b0c8e3,0x3bab2df4a0c3bbba,0xf3b3bd3f3b4a93df,0x3b13aab3b05f8a2d,0xb1e51df3b3073df,0x3bbbaba3b0b9a2df,0xf3b3b14fab3b6b0e,0xa0e3b8b8ba3b871d,0xbab5b0b3b3baa2df,0xcd30df0ca3b3b8b8,0xb0cd30df0bd30df0,0xdf5bd30df5bcb0b0,0xb5b0bcb5bcb5bcf3,0xf3b8bbb8b3babaaa,0xb5bd30df5b0bd30d,0xbd91df3a2df0b5b0,0x3df5b813df5b20b0,0xaaab5b0b25b25b4a,0x5b5b0b3b8b8b3bab,0x473df5b1b0b80b0b,0xb0ba0b1b0b85b80b,0xb5b1e0b8b0b8b0ba,0x5b5b0bbb5b8b30f5,0xb5b5b0b3b8b8b3b,0xdfab0c4b0b8b8b0b,0xb50c5ab3cab4baf3,0xf2df4a0cabb7aba,0xb7abab4cb2df4ab4,0x7bab71313ab0b7b0,0xb6b3b9ab95b0b3ba,0x6bab0b7778b90b96,0x7ab5b0bab6b5f2df,0x871df3bab999ab3b,0xc4baa7ab7778b1e7,0xeec4bdf3dfae3dfe,0xe83df0eec5ec5110,0x9b4e52df3b43a1df,0xab0762dfab099f3b,0x1010a0fb93df1e3b,0x4244007b7b131311,0x9f81df9b9b8a2df4,0x740047079793b2df,0xfa8c0df2d2dfa799,0xce3df15531dfbb2d,0xe1515551115ff3df,0xdf3b314140010102,0x7b7e1ab1b11b3882,0x9a2df17b81e310f1,0x179091df74f523df,0x1999177b33179397,0xb51db2df1e6f1a77,0x53beb3b5104df3be,0xeb3b54f3df3beb55,0x13df0aeb3b993b3b,0xdf3bbc2df4003b0a,0xb993b3b75f3b4d93,0xb13111313aeb2df3,0x93b135f3b3273df3,0x3b75b0b3b99333b9,0xb93b70b76b6b3b7,0xb0b3b6b733df6b3b,0x9714f3bab73b73b5,0xeb9993b2e93b3b2e,0x3b0deb0deb0deb0d,0xeb204dfee3df0d0d,0xdbebaaebeb0d3b0d,0x5f3df3f3df0ddb3b,0xaeb0ddba0d3b0deb,0x91df4a2df352df0d,0x3dfbb2df3b3e1dfe,0x62dfce1df3b98fb1,0x1df941dfaa262df1,0xcfc93dffb2df3bbf,0xc2df1c2dfa3b09f9,0xdb2df3ba32dfadd3,0x2dfab82df3ba51df,0xf3bdb1dfcb1dfa7d,0x373df173df7b0c2d,0xf82dfa7b3b16fa3f,0x3b999a50f8d2c2df,0x73b6b3b7a23df73b,0xfa6b3b6b4c2dfa3b,0xdfa8d2df7a3be81d,0x6c6c9991ea73b721,0xf2304dffe3df21f2,0xf521f21f1121f221,0x4a1dff83df21f521,0xcf25a3dfb93df9b2,0x862df662df09b21,0x6aaa4a4bbbb602df,0x92df37b7b111b61b,0xdf8d1df131192df2,0xb5b2b2b5b44007d1,0x2d2dfea2dffa2df3,0xf291df6b2b3b6b2b,0xfab4004391df491d,0x1df7ab75b2df6b2d,0x2df1c2dfeb2df718,0xf9c2df3bf9f83f3c,0x154494cf93b98c2d,0x551115404df0f3df,0x1414001616151511,0x11b8b51df81b11b8,0x7b331113a3117b1e,0x2df0b3b0b2b2b0b1,0x91df1b1b11b1b10b,0x7ab7b331691df0b5,0x9ac2df1112c2df71,0x504dfa31fa339191,0x5a31fa20fa31fa4c,0x362dfa5c9baa531f,0x523df2ba42d2df4a,0x3a5d2dfeb1dfaa2b,0x3baa2dfa3b1ea131,0xabab1ea5baaa6b2b,0x7a3b4c2dfa3b7979,0x305103b3b9a9797a,0xfbfb52f3dffb5355,0xfb5fb2e97b557b55,0xb07b037b007b3bb5,0x7b01e97b007b007,0xb91131131831837b,0xdf1e9160f37b1397,0xbbc6f5d2dfbb9681,0x2df991e7b71e9799,0x3454b42e93d2df4d,0x7571156f3df15355,0x340315151531351e,0x42e7872df7071414,0x7171831831414033,0xa1e7371313133133,0x37d2df13e792e71e,0xbacb535530510131,0x9ab55a55ebabcb5e,0x2030035b5eb5eb2e,0x2f1dfab20c13dfa,0xad2df01e9ab00a0,0x31131b1831b1835b,0x2e971e913131e911,0xe95b5b7ab7a5b5b7,0x41e95b5baba5b5b3,0xb4b8b4b7b4b44b4b,0x1e73c3bcb4bbb8bc,0xbb4b3c3b4bbb8b4b,0xbb8b248b47b48b4b,0x48b41e73f1df3b24,0xb1b8b88b8b4bb43b,0xb7b8b8b1e71b8b88,0x5b8b8e71e8b7b8b8,0xb8b7e75b8b98b98b,0xcb51e81e65b0e8b5,0xb7b55ebabcb5ebeb,0xbb5eb51e9ebab55e,0x61e97e62666261e8,0xbab72e9790bfe81e,0x5e95bbb6bab6bbc5,0x3fab0e2df7bbbab,0xeb51e81e61e9bb7b,0x61e8bb5eb51e9eb5,0xbb1e9be81e61e91e,0x6e21e9bbd9ffd2df,0x93df16fe2cb222cb,0x344364834483222e,0xe97922263631e964,0x43e9446b4445b472,0xb53553454b41e91e,0x5704df8f3dfebebc,0x4eb455ebabcbebcb,0x3bb5eb51e9eb4b5,0xcab24ec5e2df2434,0xf1df404ae2df404d,0x41a3df7e2df41e9c,0x31b1831b183bb71f,0xe913131e91133143,0xe2df5bab79292971,0xab5e95bbb6bab6b8,0xbb433fabee2df4bb,0x55305101e96e2df9,0xe9ebeb59f3dfeb53,0xe2df03003bb5eb51,0xce2df01e9be1df09,0xe91313bbed02a3df,0xfde2dfbb1e913131,0x1e9be2df9bbfa0d,0x7b7bcb531b1b3051,0x9ab557b55fbabcb5,0x7b203003bb5fb51e,0xab007b007bab207b,0x31b1b837b07b01e9,0x91b1b31b1b31b1b8,0x898971e91b31b31e,0x7b6bab6b7b5bab79,0x1e97bab7bab3e95b,0xf4b5b4bf3f4b0c0c,0x93df5bf3ff3f4bf3,0xb5b45b0b45a1df0,0xb8b8b0b0babab5b,0xb7b0b5b9c7b5b0b,0xb5bbb5b2449b5b7b,0xa45b5b476b7ab44b,0xb1fb0b745b7a8b8b,0xb1b0bfb0b4b7b0b0,0xb5b0e0b47b40b1b7,0xb0b0bab0b1b0b1b0,0xb10b80b0b7b1e0b8,0xe0b7b76b70e0b8b0,0xbdb70b0b78b0b8b1,0x4b5b6b5b2550df2d,0xdf193df550df4b6b,0x5b0b5b29b20b26a1,0xb48b8b702df962df,0x5b6b1b61b60e0b40,0xb7b0b6b392df6b0b,0xbb005b2b2b9d1df6,0x5b76b7ab42b2b3e4,0xb5fb5448b6b8ba6b,0x7b60b4b6b0b0b6b0,0x1b80b46b40b6b0b6,0xb330b2b5e0b8b1b8,0xb71e0b6b59f1e0b8,0xb4b40e0b8b8b0b76,0x4b5b0b0b4b7b0b44,0xb2b2b0ba4b8b4b0b,0xb45b40b47b41e70,0xb1e70b42b4a48b4,0xb1e71e0b8b0b8b2e,0x1df75b1e78b0b8b0,0x75b4e70b2b2b0b58,0x8bf20df0cf20df0c,0xdfacb8b8b0cf20df,0xabaaabbb8bcbaf20,0xbf20df6b8ba8b8ba,0x91df5a2df8bbb8b6,0x8b2af13dfa28b8bf,0x8ba8b8baabaaabbb,0x88b1b8b88b8b6b6b,0xb5e8bab8ba8b1b8b,0xb8b78b78b5b8b0e6,0xbab78b98b98b78bb,0x8b1e6b8bbba8b8bb,0xbb0e8bbb8b]) (by decide +kernel)
def n40_d8_7 := decStates xRoots6 wBank 10 48 [0x70407f3087f1887f,0x683fd263f8060817,0x1606f1607fa507f3,0x74b0fe738ff4a8fe,0x7d591fc0d1fc2b1f,0x317e0000c5f8bc3,0x62fc03018bf0a0,0x38fe1a8fe750fe65,0x3f0004c2fd651fe9,0x17e028005f806261,0x2fc47000bf03800,0x5f86e0017e0180,0xaf00c0027c380,0x6160fe6500057850,0x7c481bc481fce81f,0x748fe0184c5f84c3,0x4c61fc1c1bc1c1fc,0x1023f9022fd303f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l8_7 : LevelN true n40_T 8 n40_d8_7 := n40_g8 (decHints n40_P 3854 [0xa60df0ccb51e81e6,0xdf7b5a60dfabcb5,0xb55335a60dfab5a6,0x2666261e8a60df56,0xfab07fe82e6336e6,0x7ab24fbc9393ba2d,0x4b2dfab77b1b0e6b,0xf7b1e6babd6f7b33,0x222cb6e236b38f2d,0x46484448418fe2cb,0x94da2df42226e62e,0x5e4746b444744494,0xb4b406b0af2df46b,0xccb4bfb4b7b4b44,0x45d44b5dabcb4b5d,0x6b4b5d4b5d4b5d4b,0xf2df247b47b45d4b,0x3df445bab24f3fd,0xf4103df4df1df443,0x8abb32df46b4522d,0xb44ab1bab89c1b7b,0xb6b6b9c7b9c7b9ca,0x3dfea2dfab0e6b7,0x6b7abbcfacf9ab92,0x4ab45b2dfab74242,0xef2df40e6b4ababf,0xd25d25d5dfbf6b6b,0x293df5d4b6b4b0e5,0xb29b2a62df27a1df,0xb9ba62df5b7f1df5,0x3a3df902df802df9,0x6bb32df6b46b47cf,0xb492df6b9c1b61b6,0x2b2bad1df6b7b6b6,0x44225bdcf00fa2df,0xb42b2b25f6b2df74,0xbff2df46b2b6b6b2,0x4f31df6b6b003df6,0xb0b1b1b0b1b111b4,0xb1fb0bcb17b7bcb0,0x1b0b16b0b1e1ab17,0x1b7b0b21b7b7b22e,0x6b1b11b11bab1b7b,0x1b80b1b1b80b0b1b,0xb1b1b0b1b1b0b1b,0x1e1b0b1b0b1b0b1b,0x7b8b90b910b2df0b,0x11ab70b80b80b70b,0xb8b10b0b1e6b0b7b,0xebebcb5355305100,0xe9ab55a55ebabcb5,0x3df203003a56b51,0x8f1dfab20123df7,0x83a06b01e9ab00a0,0xe91131131b1831b1,0x7ab72e971e913131,0xa1e6bab3e97a1e6b,0xb44b4b41e9803df9,0x5bcb0b1e70b4b7b0,0x4b8b4b5b0bcb4b3c,0x7b45b0b4b3c5b0ba,0x4223df5b241e70b4,0xb45b4a48b45b0b2,0xb0b80b1b0b80b1e7,0xfe71e0b8b0b8b0b1,0xbb8b90b98b5b0b02,0x40bbb8b8b5b0b777,0xb333cb31e71e8466,0xe71e82e52e35353c,0x462e343632333231,0x88802fe708fe8646,0xe03df3336b3335b3,0x71e8466433e4f333,0x71e83c53c553351e,0x5e7be8646463341e,0x466436c0df3d03df,0xcb53c2bcb51e71e8,0xb53c2b553355b0b,0x662466241e71e85b,0x704fe86646646334,0xbb2b93935b0b00fe,0x22cbae232b30b888,0x666861e714fe2cb2,0x5b022200fe79e68,0x21e0013df0006b00,0xe714fe2cb222cbae,0xb00fe79e68666861,0xb222bb8b90905b0,0x1044b4b40bb8b05b,0x4b3c2ccb4b1e704b,0xb3c103c04b3c3bcb,0x41e7070404a4b3c4,0x3df04dc3b24ec2c2,0xe7a42c4622df0461,0x7b001b1801b1801,0x72777277710107b0,0x5ba6b3b6ba5b3bae,0xb4b8f03b0513df3b,0xb4b444b04b1044b4,0xbec4ccb4bec9bcb4,0xdf044c4b9b4b1004,0x62df0408a1df4393,0x9fdc9ba02df4044b,0x4f22df040b72df49,0x4409bc0f45a3df9b,0x12e01b1801b1801,0x2499e2df95e2df1,0xb40f2df404ec0249,0xb5b9b74242072c49,0xa13df5b9b6b9b6b9,0xb4b4c8f09b0b13df,0xb0b1e70b4b7b0b44,0xb4b5b0bcb4b3c5bc,0x5b0b4b3c5b0ba4b8,0xf3f5b241e70b47b4,0xdf5b4a48b45b0b24,0xb80b1e75b0b4e13,0xb0b8b0b1b0b80b1b,0x7e7277727771e0b8,0x77bb8b90b98b5b0b,0xb950df40b8b8b0b7,0xb4b7b4b4950df4b4,0xf3f9bcb4b4b444bf,0xf4bbb4bf3f4ccb4b,0x3df7b45b4b9b4bb1,0xc62df47b9a1df449,0xb9b40e5bb02df444,0x5b5b49b5b49bbb4b,0x89b1b7b89c7b447b,0x7b5b7bbb7b9c1b7b,0xb9b245ddf2df5b9b,0xb45b4bb4cb2df246,0xb9bb99b413df2c49,0x5b742429b75bc3f9,0xfadb2db5a55b9b9b,0xa0adbadba2a2804d,0xa26a3dfa9b2abda0,0xa1b61313a2ca9ba2,0xaa7a7a1e01b6a67b,0xb71afaa7a75b0ba,0xb3b99a9513df3ba7,0x20aa000aa0b6b6b0,0xb0202224241e265e,0xe2df04222e634329,0x949613df0474747a,0xb747994797ec0449,0x209b0a09b2249b48,0x9b870df4241e267e,0x7b7b4e6446a2a1e2,0xc74747303df9b422,0x2b44e13df5b44042,0xb2b4747f3f9b446b,0x15220a0a9b2c7476,0x202a0a000120215,0x90707a0006060303,0x23df0a8b2b2b8b09,0xa1e0a07079907970,0x51e731b1b3454b40,0x515313511cb511cb,0x2411241e73403151,0xb831e71414033411,0xb331b331b1b831b1,0x7877787771b31b31,0x3df1116b1115b1ae,0xb1b301b1b0131332,0xcb0e1bcb1b151531,0x1b31515533511b,0x1b1b201b01b031b,0x31b01b003301b1b2,0x1b333132e1b31b7b,0x1b91b1be0f31b1b3,0x71b1e7b133183938,0xb0e1b5b1b71b8383,0xb44b4b431311b1b6,0x5bcb0b1e70b1b1b0,0x14b14b5b0bcb4b3c,0x41b45b0b4b3c5b0b,0x24823df5b241e71b,0xe70b45b414145b0b,0xb1b1b80b1b1b80b1,0xb0b1b1b0b1b0b1b0,0xb7e7877787771b1,0xb777bb8b90b915b,0x1e15e1b0bbb8b15b,0xb2e11bcb0e1bcb1b,0xb20e1b26e1b0b110,0x5b1b1b18e1b7b8e1,0xe180e1b81b7b2e1b,0xb91b11b0b7b7b0b1,0x71b81b81b70e1b91,0x4dfa1515150b110b,0x972df102e14b1590,0xa3dfa14b12df1101,0x1b81113a32e14147,0xa7a7a1e31b8a81b1,0x7175b0b1117d2df1,0x3df1170b7231dfa1,0x6b115b0b11991932,0x4b43a13331a0b63f,0x244464b54b54b242,0xa1e41c12df442424,0x1b686868464446a4,0x5b4041747441441b,0x7623df723df442b4,0x3131117476b2b474,0xf5bac1acdbacdb44,0x5acbb5bac5b1f04d,0x593df0b5bacac5ac,0xdfaad62df0baa1df,0x5b92f5b05b0b0c02,0x9b8bbb8b9b3b5b0b,0xf5b2c0e0b032df3b,0x5b105b0b5b5b9a3d,0x13131e3f5b0773df,0xdf5b5af953df5b00,0xba15fa2e2dfbbfb2,0x6b99b93b002009b5,0x5b2c905b5b096b9b,0xb150b110b99001d,0x515110b10b5114df,0xf0b100b110b0b10b,0x10110b1b0b00b3d,0x5b0b310b10b0b10b,0xb10b1b0b1ba2f0b3,0xb30b5b0b30b0b10,0xdf0b37f7b0b0bf0f,0x83310b0b110b10c2,0x90b30b0b39190b33,0x4df5bdb4b93330b9,0x5a5abb5b4b5b4b31,0xdf5b953df45bdbdb,0xf0a0abb5b45b42b3,0xb7b5b5bf23df832d,0x13135b79f5bbc7b5,0xa70b7a5b0b5bcd5b,0x5b1e0b3ba8d2df3b,0xdfa3b5b5b30fa5ba,0xb90e5ba9a96b9a23,0x4df5b1d2dbdb95b5,0x16b11dbb5b25b251,0x1df693df1d56b55b,0xb9b2d02dfe62dfba,0x8b9b5b25b24b3df5,0x5b0b5b00b09b8bbb,0xb6973df5b1b60b0b,0x692df6b310101b65,0x2f45bbd1df6b131,0x5b6b6b5bbb1c2df4,0xe02b2ba6b6bef2df,0xb93b06b2b6b6b2b3,0xf0b150096b2b6b92,0x50b1110b10b5614d,0xb65b3df0b160b51,0x1b80b0100b1110b6,0xb30b11b80b81b0b,0xc2df0bb5f7b1e0b3,0xb3e32b0b0b110b12,0xdb4b3339190b30b0,0xb5b4b5b4b714df5b,0xb9b4db56b55b6bab,0xba9b5b45b46b3df5,0x7b2b342df06b05b6,0xb5b511df5b2b7b5b,0x5baa7a75b13136b5,0xe5b2b2b0e0b6b0b,0xb3b5b2b2b6bc9f6b,0xb5b96b96b9a23df6,0x1d1011006c116c06,0x5b1d1c04df1d11d1,0x1f11d6b11d101d01,0xca1df0793df001db,0x2df2c02cf62df00,0x239f209a3df2c20e,0xaa3dfbb833df005b,0x100e5b722df0bb0,0x1111df0573df101,0x301592df792df32e,0x95ff23df5bcd1df1,0x8f003c2dfeb2df5b,0x1df6b6bff2df6cf4,0xe6b902c0000e6b28,0xb5eb535530510900,0xeb2e98bbb5bbbb5e,0xb03003bb8b5eb9b5,0xb2bb20bb9b209b09,0xbb833df9b09b2f98,0x1313bb8bbb0aa3df,0x331331e91bb3bb13,0x96e2df98bbbbb8b1,0x8b9b9b8b2e9be2df,0x530510996b6e9bb9,0xb5b55b5b5eb5a535,0xeb2e95b0b56b2b50,0xb05b5b09b0a03003,0x2e95b0b06b2b00b5,0xb35b0b31313442df,0x5b0b1e90b30b30b5,0x3df90b2b2b0b0b5b,0xb95b985f95b5e980,0xdb70fdb70fdb70fd,0xfdbcb3bdbaadb70f,0xfbb3b70f3bcbdb70,0xb70f6ba70f3bbb70,0xf6a2df452df70fa6,0xaa462df4e1df0a1d,0x3dfd33df23bef1df,0xbf12df3b22f0dfa5,0x22df3bbbf33dfbb3,0xdfaac82dfa6b6ba8,0x1df1be33df83bfb1,0xa3bbbbb3b1b3b860,0xb30fa7a5b3ba6b6b,0x3bebfaa5c2df3b73,0x76b93b0e6ba6b6ba,0x81e6a1e6b3b9a76b,0x353cb333cb31e51e,0x333231e61e82e52e,0x6e835e82e62e3632,0x733373ba2df35e83,0xb6b6b8b1e36c2df3,0x1e3931b333938888,0xfe2cb222cbae236b,0x68e2ba3df07e2008,0x686a73df06686644,0x740074da2df0be68,0x6b4a4400447c2df0,0xdf0906b000902224,0xf0cfe2006b000923,0x3df6664466e2ba3d,0x2df404ca2df4e667,0x6b0923df46b41f,0xcb146f1a10110011,0xf0146f3bcb146f2c,0xa2e0a16b146f1046,0xacca3dfac2c202c0,0xb643df005b3bbb20,0xa06b0922df0bb0b,0x2e01b1801b180101,0x3afa7aea2df3b101,0x11df008c2df3b73b,0x93b0e6ba6b6ba3be,0xc00e6b03b902026b,0x1b1f2cb1f22c22c6,0x2dfda1df2cb1f16b,0xb24b3df2c9b22c07,0xbbbda3dfbb9b5b2b,0x1b61b66ba6b06b09,0x1df6b101892df6b0,0x9c2df42c4fa2dfdd,0x2b2ba6b6b003df2c,0x2c900022021d5b2c,0xb6b6b2b06b2b6b2b,0x531b1b30511e06b2,0x3510bcb511cb5151,0x1030030b5151531,0x10313010b2011201,0xb1b831b31b30b010,0x1b331b1b18356f11,0xb1b331b331b3131,0x2df170b11710b2df,0x1b0b6b6b0b1133ac,0x130b938380b90b0e,0x4b7b4b44b4b436b1,0x4df3c3ccb4b1e7fb,0xbcb3ccb4b814dfd0,0xb4b4b3cbb4b4b3c3,0x7b47b4a4b6b4b3c3,0x4c53dfa43df241e7,0x43dfbb44122df3b2,0x7a46b4a22df3b44c,0xb8401df1b7b83b1e,0xbb7b7be82df3b1b3,0xfe7a6b6ba7b3b19f,0x3df3b9a1e6b93b05,0xb4b4a31dfa1e6ba2,0xc4b1e7fb4b7b4b44,0x6b4b3c3c4be04df3,0xdf41e77b47b43c4b,0x2df46b4022df4b43,0x1df7bd82df1e7c3,0xe77b6b6b092df7b5,0xa31df6b6ba23df5,0xb2e9eb5a53553051,0x55b0bcb5eb5bcb5e,0xa030035b0b5eb5b,0x53df5b201e9ff1df,0xb0b25b207b3df5bd,0x135b0b0053df5b05,0xb0b831b0b831e913,0x5b0b1e90b330b331,0xe5b0b70b30f5b75b,0x799979990bab0df0,0xe9eb5a51e81e66e9,0x55b0bcb5eb2bcb51,0xe6861e85b0b5eb2b,0x9e85e62666261e91,0xb0b1e91e85b6e85b,0x2b0b70bdaf2b72b5,0xf12fe2888be90b2b,0x631e96343222ea3d,0x21e94dbf45b1e963,0x5b0afe2cb222cbee,0x3432e2ea3df5b7e2,0x6633668366831e96,0xf5b745b0b1e96633,0xb0df5b445b0b7468,0x222de944b]) (by decide +kernel)
def n40_d8_8 := decStates xRoots6 wBank 10 48 [0x30a0bf0147f5707f,0x7e108be1c0505f80,0xc3d2fc0e1fc211,0x63f806b317eae8fe,0x2c7fa687fa647f59,0x250fe760ff4d8fe7,0x69d1fe9c1fc421fc,0x78b63fd3e3fd3c3f,0x7fa807f56c7f18c7,0xbe218ff510ff508,0x51dea41bea31bd67,0x76070005d85a3dd4,0x1987d0dc3d2ec0e1,0x5e8060f17a2e0fa,0xc282f4051f40500,0x2e8fc2a8fc208fc0,0x87e008012f8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l8_8 : LevelN true n40_T 8 n40_d8_8 := n40_g8 (decHints n40_P 3388 [0x1e9eb5a535530510,0xb55b0bcb5eb5bcb5,0xb0a030035b0b5eb5,0x20ac5bac5b201e99,0x5b753df5b05b0b5b,0x831e913135b0b5b0,0x330b331b0b831b0b,0x8f5b75b5b0b1e90b,0x29990b5b5b0b70b3,0x6c1ac16c06e92999,0x1ac1ac10110ac0,0x1ac4ccb1ac9bcb11,0x93df0752df05b19b,0xdf05e1df0ea1df08,0xa41df06a3df9b172,0xbb0c72df0f02df9b,0x5b00e5b132df0bb0,0x105b5bfd04b3df9b,0x101b1801b182e010,0xe2dffaf00bc2df10,0xdfe7f9b79b4e2df3,0x6f2c5b9b9b5b7a71,0xb09b05b206b9b204,0x2626ae2902029b95,0x8b2e20202e29b29b,0xdf116363631e68b2,0xf5f0404ce2df07e2,0xdf9b02249b4103df,0x909643df9b000833,0x6b2b00753df5b090,0x96b2b0909ac9b00,0xa4444b2421e4b229,0xb2b7b2b424249ba4,0x47ee2df9b41b3437,0x4bb9b9b3e48b4747,0x2b2b5b94949c43df,0x774779b53df49b5b,0x31b1b3051049b949,0x14dfeb51e9fb57b5,0xdf00552df35beb59,0xdf01e97b07b031a1,0x5b1e0df08b3dfe53,0x73df1b31e91b31b3,0x1e93d2df91b01f38,0x101e95b2e0df7b5b,0x1e9fb5a531b1b305,0xb5a14df5beb5bcb5,0x5eb5b555b0bcb5bc,0x1df00652df35b0b5,0xf5b201e97b0a032a,0x25b209b3df5b263d,0xb00f53df5b005b0b,0x1b831e91b31b35b0,0x31b1b5b8356f5b1b,0x1b01f5b335b1b1b3,0xb5b0b1e94d2df91b,0x5b5b0b70b8bf5b75,0x989995b0b94f5b7b,0x1b1301b1b08e9899,0xcb1b53351515131e,0xb30b51511bcb0e1b,0x1b01b01b31b01b01,0x1b1b201b1b200330,0x7b31b1b7b31b01b0,0x1e1b3131b3131b1b,0x62fb0f331b1b5b33,0xb7b1b11337b11b1b,0xb0b7b7b0b70e1b71,0xb3130b831b1b8311,0x2169383381b991b1,0x6fa1df1e61515120,0xb1e6262bb062607b,0x86861b0606668b68,0xb4047b07b1b1b686,0xdf5b0909000661e7,0x3df2c006b2b00f53,0x4669096b2b090916,0xb51e91e73553454b,0xb5b55b0bcb5eb5bc,0x1e91e734035b0b5e,0x45b0b24563df5b24,0x91e75b0b4363df5b,0x331b0b831b0b831e,0x77be902fe70b330b,0x4b54b54b2424b47,0x32df442424240444,0x30304468b48b4449,0x407472e40411030,0xb44363df5b490900,0x4747463df2c446b2,0xcb07fe2447476b2b,0xe963430cfe2cb222,0x6836683663366331,0x446b2b44bb8b1e96,0x2de9746b2b74bb8b,0xe9eb5eb51e81e622,0x2bcb5bb0b56b2b51,0x91e61e8bb0bcb56b,0x4fe866266624e61e,0xbb0b0b2b2b0b1e90,0x888be970b6b2b72b,0x1e9eb5a535530510,0xb2bcb5bb8b56b2b5,0xb0a03003bb8bcb56,0x20bb8b06b2b01e99,0xe91313bb8b206b2b,0x31b2b832b332b331,0x2b2bbb8b1e91b2b8,0xb6b2b72bbb8b8b6b,0x7999796b5e96b978,0xb222cb05fe299979,0x8e61e700fe278e2c,0xdf6b00fe76686668,0xb33df6b06b2b0033,0x84664222906b2b90,0xb56b2b553351e71e,0xc0bcb56b2bcb53c0,0x6466463341e71e83,0xe704fe8662466246,0xc33df0b32b30b00f,0x4b4b4888936b2b93,0xbb4b1e72b4b7b2b4,0xb3c6b2b6b2b4ba4b,0x43c6bcb2b6b2bcb4,0x2b4a49b41e72b47b,0x2df6b246b2b246b4,0x2e2ba2b7b2b1e704,0xfe71b2b82b1b2b8,0xe6b2b2b133df6b0,0x77796b6b2b92b70f,0x3fe2cb222cb05fe2,0xdf66644622822280,0x6681e6866b7e6b73,0x46b404ec2df26f6b,0x2b746f2df6b442b4,0x6b2b0233df6b746b,0x906b2b90043df6b0,0xb1b1b2b1b111b222,0x6b2b2b2e1fb17b12,0xdf6bcb2b6b2bcb1,0xb11b7b1b7b2e1b37,0x32df6b1b6b2b1b11,0x2df6b21b6b2b21bd,0x2b1b2b1b2b1b2b14,0x2b1b1b2b1b1b2b1b,0x1fc2df71b82b71b8,0x6b2b2b2f2df6b7b1,0xdf6b76b82b72b80e,0x43df6b16b2b2b333,0xe00e1b916b2b92b1,0xcb31e51e31e51e31,0x1e31e01e353cb333,0x38ee3032333231e0,0x8b2b2b8b1e393839,0x84e37333737f2df3,0x1e81e631b3938393,0x1b0b52b553351515,0xe63e811bcb0e1bcb,0x66266625e63367b2,0xb2b2b0b133104fe8,0x30b70e1b71b7b1b0,0x88931b1b9311b32b,0xb1e42b4b4b2b1e48,0xb444cb44b2b2b2e4,0x742474201fe44b4c,0x41e2b7b2b7b2b1e4,0x247428e41b484448,0x243df46b2b2b6b74,0xb494944494343df4,0x2b2b11e01e15e046,0x3fe010cb000cb01,0x80008ae09020902,0x9f2df06b2b2b6b3e,0x2023e06b00700070,0xe81e206b00902090,0x3e822cb222cbae21,0x3e800fe2012df2e2,0xf6b7e86b7e8c73df,0xb43f2df0b4330d2d,0xb2b74bf2df0b46b2,0x36b2b3433df0b746,0x8936b2b93443df0b,0xe2cb222cb03fe288,0x66866689e64460af,0x44f2df6b4041d2df,0x46b2b745d6b46b2b,0x6b06b2b0533df6b7,0xfe2906b2b90543df,0xe2bb9e2cb222cb06,0x4a66866687e6446e,0x4cf2df6b42b46b40,0xb0633df6b746b2b7,0x6b2b9046f6b06b2,0x7b57b51e81e62229,0xb2bcb50b52b55335,0x332e61e8fb0bcb56,0xb04fe866266623e6,0xb6b2b2b7b0b7b337,0xb70b1b2b72b7b0b0,0x2b93943df0b32b30,0x5151e81e6888936b,0x2bcb50b52b553351,0x6332e61e810bcb51,0xee813e866266623e,0xdf0b0b2b2b0b1331,0x310b70b12b72b603,0x8931b2b9310b312b,0x2b2b11002e15e688,0xe611bcb0e1bcb1b1,0x126f1bbe61b00f,0x71b7b1b6b2b2b6b1,0xb9011b02b0170e1b,0x4c9b9b4c666901b1,0x31faa4c2b4c31f2b,0x6b6b2b2b6babbbba,0xb31f6bcb2b6b2bcb,0x9ba9baa5c2b5c9b2,0x2b26b6b2b2b6babb,0xba2b242df6b22b6b,0xe2ba2bbb2b0c1df2,0x1ea1b2b82b1b2b82,0x90e6b2b2b5f2df6b,0x733df6b76b92b72b,0x2b76b71e6b2b2b6b,0x26b6b2b6b96b72b9,0x963631e9634312fe,0x12fe21e946b4bb1e,0xbb1e963631e96343,0xe71e846641e946b4,0x1e71e8bb5eb51e91,0x1e95e79e864641e9,0xeb51e91e71e84664,0x64641e91e71e8bb5,0x161161e95e79e8,0x60df11001fb17b11,0xb67b60606f60df1f,0x32df6f63df606067,0xa63df660007b07be,0xdf7b00c63df0b6f0,0xe63df7baaf7bd63,0x5b10bdb1a2e105bf,0x6f5b11b14df5b56f,0xb56f11bb115b0b5,0x5b0b156f5b0b0b11,0xdf5b1b0b002df1a1,0xf5b1b1ab3df5b773,0x22df11bb115b0b49,0x573df5b0b0b110bc,0xf5b7b5b5b0b5b0b1,0x1173df3b5b0be21d,0xb5b0b0b110b3bbb1,0xa2f5b0bbb5b8b0b5,0xb5b110b110b110b8,0xf0b0b5b0b10b5b8,0x1fb17b11b111b0bf,0x1b5b156f111b1b2e,0x2e1b11b11b7b1b7b,0xdf273df5b1b973df,0x1b1b7b7b65f11373,0x1b1b15b17f7b5b7b,0x1b873df5b1bb15b1,0x1561b1b61b62fb0f,0x15151b331b533515,0x3603361b61b61e1b,0x1b661b661b61b603,0xb8b1b331b11337b1,0x31318881e1b8b7b7,0xb0e1b31b1b31b11b,0xb356f1e1b31b1b35,0xb44b4b48881b31b1,0x4bbb4b1e7fb4b7b4,0x7b47b45b4b3c4b3c,0x3df44f1df4bb41e7,0xb7be73df1e75b4f7,0xb5e75b52f7b5b7bb,0xdf51e61e85bbbbb5,0xdf55335d60df5d60,0x2e69e862e85b5d60,0x61df33b83df2e633,0xf5b5ba4fd83df5ba,0x2626236bfbb3c83d,0x21202fb27b262262,0x4c2a70df2b24c22b,0x86668ae6222a70df,0xbb6636f2e6ed1df6,0xf5b686686865b7e6,0xb2b193df7b00f83d,0xdf7b2b2b293df7b2,0xc093f2b0793df693,0xbdbac0b22202b02,0x5bac5b5b0bdbaadb,0xb0bac5b6c5bc14df,0xcdbac3b8bbb8b3b5,0xb0b5bac5b0bacdba,0xb5b0b2c1df0ba0b5,0xf0bab3df5b0b3df0,0xb8b0b5b0bcbf5bb4,0xd1df0b8a3df0b8b0,0xb0b34f0b0b5b0b0,0xb96f5b2b3df5b5b,0xbbb8b8bc93df3b5b,0xb0ba7e0dfaf93df3,0xf5b5bbb5b8b0b5b5,0xbbb8b3b5b5b0b292,0xb5b8b5bbb8b8b9d3,0xb5b9a3df5b0b5b0,0x6cac6cac6cac6c5b,0x6cac6c6cbbbb6cac,0xf283df5b6cac5bac,0x83df3c1df89f7a3d,0xf483dfac1dfbbbb3,0xdf5b1d1df9bf1b3d,0xbbbd93df5b2af5b3,0x3b3df0a3dfb61dfb,0xf6b3df5bb71dff7f,0x80fbbca3df5b0c0d,0xb3df5b5bbbbb5bbb,0x26c26c262125bfd4,0x28b29b2122022120,0xb06060616166c29b,0x3df616162d1df06b,0xbb00bbfd1df16158,0x2a3dfbb1a3dfbb,0xa3df8b9b9b8b0ebb,0xb8b222381df9b9b3,0xbb0bb8b0aa3dfbbb,0xbbb0bb9b0da3df0e,0xb9b5b0bb8b05bbb8,0x5b0bb9b0ac4b3dfb,0xe2512df2e23e84e2,0x30d3df9e89e21e85,0xd3df443f41d3df43,0xe644612fe23b7f32,0xf45d3df4044d3df6,0x80ed0df06d3df4ca,0x5de82e6336e6861e,0x55335991df51e3df,0xf330e3df5b5b60df,0x5bbaf3e3df5bc61d,0xdf3d7fbb32e3df5b,0x1df0b1df4e3df3c3,0xdfae3df6c3df3b6e,0x1df3b351df69fdf3,0xab6afaa7c3dfab1f,0x3b0c441dfbe3df0c,0xa81ffe3dfa3bebeb,0xf3dfce3df7d3df3b,0xab8b1df3be8fd8ff,0xc4c1dfaba6f3dfa,0xdfeb3b0ceafde3df,0x3dfabc1df3beb2f3,0x3bcb2eebaba64f0f,0x4dfa8e3df3b3c3c,0xab191dfada0df3b5,0xbabeb3caebaaba3d,0xdeb3baabaab3c3be,0xa0c1f3dfa3c3beb3,0xb31dfa3baee3df3b,0xf1b1df5e3df4c3df,0x2df3c3c8c3df7e1d,0x41dfef3dfbc3df21,0xfebebcc3df812df5,0xf304dffc3df432d,0xf3c3c8d3dff32df0,0xdf004dfad3df5c1d,0xbebbd3df9c1df741,0x404dfed3dfcc1dfe,0xeb3c3d3d3d1dfe2f,0xcaf3df3cebeb3d0e,0xdf3cebeb3d3c27f3,0x1df7c0df604dfbf3,0x7feb204df104df84,0x3cfebc]) (by decide +kernel)
def n40_d8_9 := decStates xRoots6 wBank 10 2 [0x41f804000be]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l8_9 : LevelN true n40_T 8 n40_d8_9 := n40_g8 (decHints n40_P 179 [0xdf0b2b1df6e3df0b,0x5b5b0b312dfaa9c3,0xdf5bc14df5bf04df,0x8b3b5b0b9af5bff0,0x4dfdb532df3b8bbb,0xc04df5b0bdb78fa0,0x6c1df0ba0b5b0b5b,0x4df5b114df0b5b0b,0x5b0b55f5b58f0bb1,0xbb04df0b8b0b8b0b,0xb54f0b0b5b0bdb0,0x1df5b314df5b5b0b,0xb8b3f3df3b5b0b03,0xb5b0badbadb3bbb8,0xbeb5b5bbb5b8b0b5,0xf3bbb8b3b5b5b0bc,0xb5b8b5bbb8b8b90,0xdf5b0b5b6d5b0b5b,0x1df3b1df7e3df5c3,0xf47f804dfac3df8e,0x2dfbbbbdc3df412d,0xf23f014dfec3df63,0x5b91f514df5b732d,0x1df86f904df9d3df,0xdc1dfbbbbcd3df7c,0x1dfa6f214dfdd3df,0xdf5b44f614df5bfc,0x21dfbbbb5f3df4f3,0x414df7f3dfd61df0,0x14df5b971dfde0df,0xbbb42fbb6d5bc4f7,0x5beb6d5b5bbbbb5]) (by decide +kernel)
def n40_d8 : List (List Nat) := (((n40_d8_0 ++ n40_d8_1) ++ (n40_d8_2 ++ (n40_d8_3 ++ n40_d8_4))) ++ ((n40_d8_5 ++ n40_d8_6) ++ (n40_d8_7 ++ (n40_d8_8 ++ n40_d8_9))))
theorem n40_l8 : LevelN true n40_T 8 n40_d8 := (LevelN_append (LevelN_append (LevelN_append n40_l8_0 n40_l8_1) (LevelN_append n40_l8_2 (LevelN_append n40_l8_3 n40_l8_4))) (LevelN_append (LevelN_append n40_l8_5 n40_l8_6) (LevelN_append n40_l8_7 (LevelN_append n40_l8_8 n40_l8_9))))
def n40_x8 := toC16 n40_d8
set_option maxHeartbeats 0 in
theorem n40_len8 : 434 = n40_d8.length := by decide +kernel
def n40_d9_0 := decStates xRoots6 wBank 10 40 [0x704c7f0507f0a47f,0x7e268fe528fe0c0f,0x1fc311fc251fc4b1,0x43f8f43f8403f864,0x1c7f1247f05c7f04,0xa8fe040fe150fe3,0x40c1fc271fc231fc,0x78143f94c3f8d03f,0x7f0787f1587f01c7,0xfe030fe0e8fe008,0x51fc281fc001fc4c,0x6e3f8063facc3f87,0x3287f0e07f0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l9_0 : LevelN true n40_T 9 n40_d9_0 := levelStep_fast (nl := 434) (nx := n40_x8) (decHints n40_P 3521 [0x226281e2cb2e2cb2,0xe23d1df222722282,0xf7f1df1e2022df91,0x2606fe204f228f1d,0x51f6e2a0f2242f5e,0x461f40440f6e6446,0xdf8cb806b0dd46b,0x828886888cb88896,0x898882d1df88873e,0xe6760df886f1df88,0x960df5960df51e81,0x1e8960df56b55335,0xe8a1f3e82e6332e6,0xb6b00fed3381ffd6,0x371f6b391fadc0f6,0xc41f6b41f41fcb6b,0x6b681dfc6f26bcb3,0xdf0b0df86b24af9d,0x72f8fa0df2d6b6a1,0x6b98af8d6b32ff2f,0x1f3c7775f1df13f9,0x41f3c41f3c41f3c4,0x41f3c41f3c3c773c,0xf41f41f6b41f6b3c,0x7754f52ff0ff6fe2,0x6f2afcd03f44f34f,0x1f7774f64f6b6bb,0x9f62fd0f33fda0df,0x710f707fb0f6b6bd,0xbd1fe0f1e7f2f72f,0xbc2fbbcb6b60f6b6,0x1dfbb26bcbbbc2f6,0xfbb86b2bb90f6b78,0xb8d6b8bb7d6b7a1d,0x3fbb1d1dfbb76b7b,0xc2febc2feb9996d7,0xbc2febc2febc2feb,0x2f6bbbeb99ebc2fe,0xe1f7c0dfc2fbb6bc,0x77f8c0dfbaf0c0df,0xbbc4f991bf27faaf,0x6f6c0dfbb6b67f6b,0xf9963f43f17fd4fe,0xbb71f6b6b82fbbca,0xbb6b6bbba4f99f1f,0xe2cb294f1e973fbb,0x22282226281e2cb2,0xf1e29228c1df2227,0x2df1e2f12dfc02d,0x3f22910fe2002df1,0x963631e963432228,0xb8cb81e94cd4bb1e,0xe828886888cb888e,0xf6c1df1e8222df74,0x8d02df8889887c1d,0xeb51e81e6ff1df88,0x61e8bb5eb51e9eb5,0x8897e81e61e91e68,0xf93fbb1e9888b7f,0xcb999eb9cb2e9bbd,0xf9892999881df929,0x97773d9989998a1d,0xef1df999e02df99,0xb2e9eb7753553051,0xdf7703003bb5eb5e,0x773bb09bf01e92e0,0x79913131e0df2e91,0xe98bf9710f7bb91e,0xbf929cb999eb9cb2,0x999aa1df98929992,0x2e94c1df97979998,0xeb5eb5355305106d,0x30035b5eb5eb2e9,0xf7f2e97e0df078f,0x3131e913135b023f,0x60fa6f5b1e938f91,0xcb2e2cb294f3e95b,0x22272282226281e2,0x2df222cd1df2229,0x270cfe2dd1df222f,0xf5e78cf75e61e75e,0x8883c8cb80aaf07c,0xe872e828886888cb,0xf9d1df1e8122df91,0xf888012df888ad1d,0x351e71e84664bd1d,0x341e71e83c53c553,0x5e75e873e8646463,0x773c7cb7317f3e5f,0x787277712f727cb7,0x773d2e78777ca1df,0xb48d1df777112df7,0x7eb7fb4b7b4b44b4,0x3c4b3c4beb994b1e,0x41e7af0df77b47b4,0x2e775f449f409f99,0xd7b39f7b9988f9cf,0x4f992f1e793e77be,0x727cb7773c7cb79a,0xf21e7722dfe81df7,0xe78777ea1df787f5,0x432f775c1df77793,0x1e7fb4b7b4b44b4b,0x5b4b3c4b3c4bbb4b,0xaf4bb41e77b47b4,0xb7bdaf1e75b419f4,0xf7e75bc0f7b5b7bb,0x2e2cb25bbbbb5be0,0xf2227222622888cb,0x1b1df2229222fa1d,0x3b1df222212df222,0x82288ae2822283e2,0x8684822235f7e282,0xf45f6866866816f6,0xa3f4f0f4b3f40418,0x70df1cb1b00c0df0,0xf1b26cb1170df1b1,0x77726701df1b091d,0xdf191b91e3f1b888,0x312dfbbfa2f1bba1,0x16da1df511df2d1b,0xdf81b170df1b861,0x1170df2e1fb77117,0x167b7768668170df,0x88778879f628f616,0xb4f1b81b81b81b87,0x1f758f9cf717cbf,0xdf3cb1b143f155f7,0x326cb3e60df1be60,0x1b99923f4f0291df,0x88a91df371b73e3f,0x7d1b412df365f1b8,0x81b1b865169a1df3,0xe60df55995fb57b5,0x7b67b68668e60df5,0xb8021df60cf60996,0xb81b898899881b81,0x1e0df99221df3af1,0xdf7b62f7b321df7b,0xdf1cb1b9caf9421,0x1b26cb1660df1b66,0x2f1b2653f1b491df,0x1b77ba2f1b760df0,0xb9165f1b991df7b7,0x86116888f91df191,0xdf2e1fb17b181b1b,0x845f6695f85b1660,0xb637f616167b67b6,0xb881b81b81b81b85,0xb7b115affd8802f1,0xb81bb15b5bb0f7b5,0x8688cb888080df8c,0x89888f81df88873e,0x8512df888191df88,0x7b21e81e2391df88,0xdf2080df25232fb2,0xf9f62662822e8080,0x33fbf9e862626232,0x3c8f7b52f7bb8f7b,0x66f4b66f4cb23baf,0x7b0b1df486777cb2,0xfa31df22284701df,0xb81df49a7f94d31d,0x4d612df4f31df4cf,0x66f2266f227bf49d,0xf266f24b272627b2,0x26a5f266f266f266,0x2eaf27227722f9f6,0xf2941df741df2c9f,0x7b67b67b77685f42,0x72e0df7c3f7b67b6,0xf541df734f7441df,0xcb27e0df27f841d,0x99cb2d70df1d70df,0x22df2b1df2cf0869,0xf571df81cf6f4f03,0x768f70d31dfb31d,0xf005f3bf222e71df,0xe20bf090f80f712d,0xd70df2d70df26212,0xd70df2d70df21292,0x9922c9f2d3f26262,0x61698f2751df2922,0x9f9969f161609961,0xf0af2afa8f351df0,0xcb2f7f9c4f986f89,0x2fcb276f5b76f76f,0xdfe51df8604f25fd,0x31df5b8653f5b4b1,0x6fe8f75b7061dff,0x1dfbb95b9bb05f5b,0xf276f26276f5e238,0x5b276f276f2bb276,0x2bb285f2c5f26262,0x51f2225fd2f2298f,0xdf6bb679f6261df6,0xbbb7af5b6d6f6021,0x5b5b64fabf5b75fb,0xb85b6c0dfbbbbd5f,0x8cb8cb8d22df828c,0x2889e28882881e28,0x889888acf88873e8,0xf888812df888bcf8,0x5e2a5f2e22e828dc,0x324f95f5e829f3e8,0xdf3ccf4e2f4e9f43,0x2e22df222cb237c0,0x2226280afe2cb2cb,0x1df222922266f228,0x1df222912df222c6,0x71df7e272262e2d6,0x1dffcf6e6776222b,0x7971dfaf0df70787,0x8c0df0a71df754f,0x62808fe2cb222cb2,0x226af22272228222,0x222a12df222d70df,0x64465e297e2b61df,0x81df499ecf2e6996,0x91bf9281df444f41,0x62808fe2cb222cb2,0xa41df22272228222,0x6f22a51df2229222,0x64461e2581dfbe27,0xb4b6f45b40459f6e,0x70df8cb81e60bb05,0x5888470df1e8cb84,0xf5470df55335fb77,0x7763e8286888470d,0x8170df2e82e63366,0xdf888431df888988,0xe8788531df888b12,0x74f736f737691df9,0xb81e63e6f3891df7,0xdf53e8cb8070df8c,0xdf55995070df5070,0x8286888070df5070,0x8873e82e6992e63e,0xdf888e60df88ebf8,0x893e8331df888c12,0x91df88f99b91df5e,0xdfdafda0dfe91dfc,0xf8cb81e6963f9d91,0xcb8cb8f22df8b60d,0x5b60df5b60df53e8,0x68885b5b60df5533,0x63e808f828822df8,0x88873e82e6332e68,0x8621df888988848f,0xe83a1df7e8660df8,0x1df5b39f330a1df1,0xb31a1df5b5bd9f2a,0x8622180df22382fb,0x6cb2180df6cb2826,0x80df21202fb27b26,0x22e822828180df21,0x62922df626262626,0x6868686868682226,0x69666701df67671e,0x666d12df666f4f69,0xb1df7b005b1df53f,0x1f07b1df7bf6f7b6,0xeb3deb3deb3deb0e,0xf032df3d3dcbeb3d,0x3d3dcb3dcbeb132d,0x93d9eb3ceb77ebeb,0xf24f3deb3deb3deb,0x2671dffbf18f5b1d,0xcf25cffd1dfbb1df,0x77871dffcfd31df3,0x9f69f99ecfc3f8cf,0x91df7af40ffb1df5,0x8f8f7e1dfcb1df85,0xdf7691dfe3f111df,0x9b91dfcbfb4f73c1,0xdf221df3af92c1df,0x995af81f0c1df0a1,0xdf9b1df8b1df7779,0x1df8d50fe12df1c1,0xdf7799977601df50,0x1dfdb1df707f7ab1,0xc32f3c38f9f1f9eb,0x5b32f3c32f3c32f3,0x2f5bcb3c32f32fcb,0x32fbbbb3c3c773c3,0xf32f5b3c32f32f5b,0x25bb8fb3f6b1dfe9,0x22f0df1e1dfcc1df,0xdf77971dff31df5b,0x51dfbbbb181df441,0x85b5b61fec1df5b3,0x85f0df9e1dfdc1df,0x1df58f7736fa2f5b,0x1df5b321dfbbbbc9,0x41ff2f72f5b00ffc,0xfbb95b9bb9b1df5b,0x7bb7ab1df777ff0d,0xb77f2f72f0d1df77,0x72627b2e25bbbbb5,0x3c23c7cb277cb272,0x72262623c23c23c2,0x23e1df2766f77722,0x2e7c5f24e1df2d3f,0xb67b6e11df787778,0x1df6e72227b67b67,0x770e1df7779777ed,0x1df2e1df77ab0df7,0xb844b4b478f77f5e,0xc7cb777cb2e781b1,0x83c4b3c4b14b14b3,0x7277784f722e7846,0xe1df4141457f747f,0xf77788788261df4b,0xb81b81b81b87170d,0x1df6e73c1df78881,0x778e1df77797776e,0x4f1ae1df77bb0df7,0xeb6deb6deb6deb1d,0x6dcb5b6deb6deb6d,0xcbeb332df232df6d,0xeb96d9eb6d5bcb6d,0xcf6d5beb6d6d5b6d,0x71dfc8fa3f7b1dfc,0x5b541df7cf2e1dfa,0xa22df302dfce1df2,0xb6bf5bf2e4fb22df,0x93f1df9281df05f5,0x2f1df99f5b86f89f,0xe1df891dfd5f5bdd,0xfde1df85b55fe5fa,0xdf522df422df802d,0xf65f5bc7fd7f8ed0,0x1df5b421df99d91d,0x5b5b91fad0f1df1a,0x7f15f7ee1df9b1df,0x99eb1dfdb1df75be,0xd1f1f1df5b92f8bf,0x1df2e9c2f73fbb5b,0x23252e29973fbb4f,0xb299cb29292eb2eb,0xf23262bb2eb2eb9c,0x99922922eaf23e1d,0x22df402df29d70df,0x982e91313bba0f2c,0x2e91313721df9899,0x99979ac1df99c1df,0xb03f502dfbb9af97,0x2df2e93f1df9222b,0xb865169987f99920,0x9cb2e9fb57b581b1,0x9f8bb5eb5eb9cb99,0x2e97b67b6816f662,0x2df6b51df929992,0x9889881b81b8bb69,0x622df1b89e60df99,0xf2e92c1df91ba1f8,0x3f7bbb799979bc1d,0xdf702df3e98887b3,0x9997f5d0df1e9602,0x71e91e73553454b4,0xbb5eb5eb7cb777cb,0x2777271e91e73403,0x1e7bb4b02df4d8f7,0x31314f78777871e9,0x2df71e9799e79771,0xa70df2774bf777a0,0xf26204f22a70df22,0xb204f204f204f204,0xcb204f6bcb204f26,0x5f2922df6204f04f,0xdf24e1dfb71df263,0xdf402df2941df741,0xdf22751df83f2c22,0x6fd2f25fd2f22581,0xf628f6be1df625f7,0x637f66b60cf6902d,0x2df6b4a1df5a1df8,0x31dfb5fe21df86d1,0xbfb02dffb1df96f0,0x19f6b6bec1df49f9,0xd6b76b4d1df5d1df,0xb2f1df99f7401df9,0xdfaf1df23f67f6b6,0xde0df90f6b96b9f1,0xb181b1b861162229,0x1760df16b2e1fb17,0xdf1cb1b760df1bcb,0x6167b67b68668760,0x12df1b26d6f66b61,0xb81b81b86cf1b26d,0xdf881bb7f8622df1,0x60df1b02f1b883a1,0x1df7b110c1df02f6,0xb6d1df7b7b6b6bfc,0xb10f1df77b2d1b71,0x17d1b91bbf1df116,0x4b7b4b44b4b48889,0xb4b3c4b3c4b1e7fb,0x3c7cb777cb73c4b6,0x4502df41e77b47b4,0x277727abf46b4a8f,0x3f7be91df1e7faf7,0x877b6b6b2a1df7b9,0xd1df3e71af78777,0x7a6f6b6b1f1df4e7,0x792e7df1df7cf1df,0x35530510741f7dbf,0x9bb56b51e9eb5eb5,0xf03003eb9cb999cb,0x6b01e9841df05e1d,0x3a61df9299929bb0,0x89998913131e9131,0xb6b6bbb1e9231df9,0xf997999797d1df9b,0x9c2f5e94f1d]) n40_cfg n40_l8 n40_len8 rfl (by decide +kernel)
def n40_d9 : List (List Nat) := n40_d9_0
theorem n40_l9 : LevelN true n40_T 9 n40_d9 := n40_l9_0
def n40_x9 := toC16 n40_d9
set_option maxHeartbeats 0 in
theorem n40_len9 : 40 = n40_d9.length := by decide +kernel
def n40_d10_0 := decStates xRoots6 wBank 10 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l10_0 : LevelN true n40_T 10 n40_d10_0 := levelStep_fast (nl := 40) (nx := n40_x9) (decHints n40_P 42 [0xf71fe0fa1f02fecb,0x8d00f40f62f50f81,0x2de2fcd91f80f34f,0x10fed61fb0fd0fad,0xd54f60fc0f90f2af,0x1fdd42f64ff0ffd7,0xdb6f52fa0f4d44f0,0x51f9]) n40_cfg n40_l9 n40_len9 rfl (by decide +kernel)
def n40_d10 : List (List Nat) := n40_d10_0
theorem n40_l10 : LevelN true n40_T 10 n40_d10 := n40_l10_0
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 11 := lowSearch n40_B n40_l10 (by decide +kernel)

def raw : Nat := 72043278709220074
def wit : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [5, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 10]⟩, ⟨.and, [3, 1]⟩, ⟨.not, [13]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [12, 16]⟩, ⟨.and, [11, 17]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n40_T) (V := 13) (p0 := 1) (p1 := 11) (p2 := 15) (p3 := 63)
    (by decide +kernel) (by decide +kernel) n40_B n40_L h hlt

end PEqualNP.Outside.V_meta_129462__k13

theorem PEqualNP.Outside.V_meta_129462__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72043278709220074 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72043278709220074 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129462__k13.upper, PEqualNP.Outside.V_meta_129462__k13.lower⟩
