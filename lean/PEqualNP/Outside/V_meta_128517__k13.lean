import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128517__k13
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
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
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
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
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
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := nm2_two_nots hnm C legal correct
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

def w0 : Nat := 0xaaaaaaaaaaaaaaaa
def w1 : Nat := 0xf2f2f2f2f2f2f2f2
def w2 : Nat := 0xa8a8a8a8a8a8a8a8
def w3 : Nat := 0xf0f0f0f0f0f0f0f0
def w4 : Nat := 0x8888888888888888
def w5 : Nat := 0x2222222222222222
def w6 : Nat := 0xfcfcfcfcfcfcfcfc
def w7 : Nat := 0xc0c0c0c0c0c0c0c
def w8 : Nat := 0xcccccccccccccccc
def w9 : Nat := 0xecececececececec
def w10 : Nat := 0x8a8a8a8a8a8a8a8a
def w11 : Nat := 0xa0a0a0a0a0a0a0a0
def w12 : Nat := 0xa0a0a0a0a0a0a0a
def w13 : Nat := 0x3030303030303030
def w14 : Nat := 0xf4f4f4f4f4f4f4f4
def w15 : Nat := 0xaeaeaeaeaeaeaeae
def w16 : Nat := 0xeeeeeeeeeeeeeeee
def w17 : Nat := 0x4444444444444444
def w18 : Nat := 0xfafafafafafafafa
def w19 : Nat := 0xdcdcdcdcdcdcdcdc
def w20 : Nat := 0xbabababababababa
def w21 : Nat := 0x5050505050505050
def w22 : Nat := 0xe0e0e0e0e0e0e0e0
def w23 : Nat := 0xb0b0b0b0b0b0b0b0
def w24 : Nat := 0xeaeaeaeaeaeaeaea
def w25 : Nat := 0xc0c0c0c0c0c0c0c0
def w26 : Nat := 0x8c8c8c8c8c8c8c8c
def w27 : Nat := 0xff00ff00ff00ff00
def w28 : Nat := 0xf000f000f000f000
def w29 : Nat := 0xf8f8f8f8f8f8f8f8
def w30 : Nat := 0x7070707070707070
def w31 : Nat := 0xe0e0e0e0e0e0e0e
def w32 : Nat := 0x4c4c4c4c4c4c4c4c
def w33 : Nat := 0xddccddccddccddcc
def w34 : Nat := 0xbbaabbaabbaabbaa
def w35 : Nat := 0xffaaffaaffaaffaa
def w36 : Nat := 0x5500550055005500
def w37 : Nat := 0xffccffccffccffcc
def w38 : Nat := 0x3300330033003300
def w39 : Nat := 0xaf00af00af00af00
def w40 : Nat := 0xbb00bb00bb00bb00
def w41 : Nat := 0xeeaaeeaaeeaaeeaa
def w42 : Nat := 0xff44ff44ff44ff44
def w43 : Nat := 0xeecceecceecceecc
def w44 : Nat := 0x44cc44cc44cc44cc
def w45 : Nat := 0xcc88cc88cc88cc88
def w46 : Nat := 0x3322332233223322
def w47 : Nat := 0xaa00aa00aa00aa
def w48 : Nat := 0x22aa22aa22aa22aa
def w49 : Nat := 0xaa00aa00aa00aa00
def w50 : Nat := 0xcc00cc00cc00cc00
def w51 : Nat := 0xcc00cc00cc00cc
def w52 : Nat := 0xf5f5f0f0f5f5f0f0
def w53 : Nat := 0xff000300ff000300
def w54 : Nat := 0xff00aa00ff00aa00
def w55 : Nat := 0xffff0000ffff0000
def w56 : Nat := 0xaaa0aaa0aaa0aaa0
def w57 : Nat := 0x5fa05fa05fa05fa
def w58 : Nat := 0xfa00fa00fa00fa
def w59 : Nat := 0xc8ccc8ccc8ccc8cc
def w60 : Nat := 0x505fafa0505fafa
def w61 : Nat := 0x5555505055555050
def w62 : Nat := 0xfaf0faf0faf0faf0
def w63 : Nat := 0x55aa55aa55aa55aa
def w64 : Nat := 0x8844884488448844
def w65 : Nat := 0xf0f00000f0f0000
def w66 : Nat := 0xfcfca8a8fcfca8a8
def w67 : Nat := 0xfcfc0000fcfc
def w68 : Nat := 0x5a5a5a5a5a5a5a5a
def w69 : Nat := 0xffffaaaaffffaaaa
def w70 : Nat := 0x5f0a5f0a5f0a5f0a
def w71 : Nat := 0xf5a0f5a0f5a0f5a0
def w72 : Nat := 0x5f5f0a0a5f5f0a0a
def w73 : Nat := 0xff00aa00ff00aa
def w74 : Nat := 0xf5f5a0a0f5f5a0a0
def w75 : Nat := 0xffa0a0a0ffa0a0a0
def w76 : Nat := 0xffaaaaaaffaaaaaa
def w77 : Nat := 0xfff0f0f0fff0f0f0
def w78 : Nat := 0x5f5f5f005f5f5f00
def w79 : Nat := 0x50fa50fa50fa50fa
def w80 : Nat := 0xf0a0f0a0f0a0f0a
def w81 : Nat := 0xfa50fa50fa50fa50
def w82 : Nat := 0xffff00aaffff00aa
def w83 : Nat := 0xff550000ff550000
def w84 : Nat := 0xf5f0f5f0f5f0f5f0
def w85 : Nat := 0x5050fafa5050fafa
def w86 : Nat := 0xf0f0a0a0f0f0a0a
def w87 : Nat := 0xfafa5050fafa5050
def w88 : Nat := 0xfff0fff0fff0fff0
def w89 : Nat := 0x5550555055505550
def w90 : Nat := 0xafaaafaaafaaafaa
def w91 : Nat := 0xa0aaa0aaa0aaa0aa
def w92 : Nat := 0xaaaaa0a0aaaaa0a0
def w93 : Nat := 0xafafaaaaafafaaaa
def w94 : Nat := 0xa0a0aaaaa0a0aaaa
def w95 : Nat := 0xfa00fa00fa00fa00
def w96 : Nat := 0xfffafffafffafffa
def w97 : Nat := 0xffff00faffff00fa
def w98 : Nat := 0xff050000ff050000
def w99 : Nat := 0x500050005000500
def w100 : Nat := 0xffff0500ffff0500
def w101 : Nat := 0xfaff0000faff0000
def w102 : Nat := 0xfafa0000fafa0000
def w103 : Nat := 0xfffffafafffffafa
def w104 : Nat := 0xff00fa00ff00fa00
def w105 : Nat := 0xff00fa00ff00fa
def w106 : Nat := 0xfafa0000fafa
def w107 : Nat := 0x505000005050000
def w108 : Nat := 0xaaaaaa00aaaaaa
def w109 : Nat := 0xfffafafafffafafa
def w110 : Nat := 0xfafafa00fafafa
def w111 : Nat := 0xfafafa00fafafa00
def w112 : Nat := 0x505050005050500
def w113 : Nat := 0xff000a00ff000a00
def w114 : Nat := 0xff000a00ff000a
def w115 : Nat := 0x5555000055550000
def w116 : Nat := 0xfffff0f0fffff0f0
def w117 : Nat := 0xff0a0a0aff0a0a0a
def w118 : Nat := 0xf5f5f500f5f5f500
def w119 : Nat := 0xff505050ff505050
def w120 : Nat := 0xafafaf00afafaf00
def w121 : Nat := 0xf000f000f000f00
def w122 : Nat := 0xf0faf0faf0faf0fa
def w123 : Nat := 0xc040c040c040c04
def w124 : Nat := 0xcae0cae0cae0cae
def w125 : Nat := 0x80c080c080c080c
def w126 : Nat := 0x5d0c5d0c5d0c5d0c
def w127 : Nat := 0xfafaf0f0fafaf0f0
def w128 : Nat := 0xfefefcfcfefefcfc
def w129 : Nat := 0x5555aaaa5555aaaa
def w130 : Nat := 0x5454fcfc5454fcfc
def w131 : Nat := 0x303020203030202
def w132 : Nat := 0xf0f0fafaf0f0fafa
def w133 : Nat := 0x888c888c888c888c
def w134 : Nat := 0x2323222223232222
def w135 : Nat := 0xf0a0a0a0f0a0a0a
def w136 : Nat := 0xf0a0a0a0f0a0a0a0
def w137 : Nat := 0x50505000505050
def w138 : Nat := 0xf0fafafaf0fafafa
def w139 : Nat := 0xf0505050f0505050
def w140 : Nat := 0x5550505055505050
def w141 : Nat := 0xaaa0a0a0aaa0a0a0
def w142 : Nat := 0xa0a0a000a0a0a
def w143 : Nat := 0xfafafaf0fafafaf0
def w144 : Nat := 0xf5f5f5f0f5f5f5f0
def w145 : Nat := 0xafafafaaafafafaa
def w146 : Nat := 0xffa0ffa0ffa0ffa0
def w147 : Nat := 0x5f005f005f005f00
def w148 : Nat := 0xffffa0a0ffffa0a0
def w149 : Nat := 0x5f5f00005f5f0000
def w150 : Nat := 0xff000000ff000000
def w151 : Nat := 0xffffff00ffffff00
def w152 : Nat := 0xff000000ff00
def w153 : Nat := 0xff000000ff0000
def w154 : Nat := 0xaaaa0000aaaa0000
def w155 : Nat := 0xaaaa0000aaaa
def w156 : Nat := 0xff0aff0aff0aff0a
def w157 : Nat := 0xf500f500f500f500
def w158 : Nat := 0xffff0a0affff0a0a
def w159 : Nat := 0xf5f50000f5f50000
def w160 : Nat := 0xfaaafaaafaaafaaa
def w161 : Nat := 0xaaa0aaa0aaa0aaa
def w162 : Nat := 0xaafaaafaaafaaafa
def w163 : Nat := 0xaa0aaa0aaa0aaa0a
def w164 : Nat := 0xffff00f0ffff00f0
def w165 : Nat := 0xff0f0000ff0f0000
def w166 : Nat := 0xfafaaaaafafaaaaa
def w167 : Nat := 0xa0aaaaa0a0aaaaa
def w168 : Nat := 0xaaaafafaaaaafafa
def w169 : Nat := 0xaaaa0a0aaaaa0a0a
def w170 : Nat := 0xff00fff0ff00fff0
def w171 : Nat := 0xff000f00ff000f00
def w172 : Nat := 0xf0f0f000f0f0f0
def w173 : Nat := 0xaaaaaa00aaaaaa00
def w174 : Nat := 0x5555550055555500
def w175 : Nat := 0xf0f0f000f0f0f00
def w176 : Nat := 0xf000f000f000f0
def w177 : Nat := 0xf0f00000f0f00000
def w178 : Nat := 0xf0f00000f0f0
def w179 : Nat := 0x5f5f5f00000000
def w180 : Nat := 0xaaaaaaaa00000000
def w181 : Nat := 0xaaaaaa00000000
def w182 : Nat := 0xf50af50af50af50a
def w183 : Nat := 0xffffffff00000000
def w184 : Nat := 0x8c408c408c408c4
def w185 : Nat := 0xf5f5f5f500000000
def w186 : Nat := 0xffff000000000000
def w187 : Nat := 0xf5f5f500000000
def w188 : Nat := 0xf050f0500000000
def w189 : Nat := 0xf3fbf3fb00000000
def w190 : Nat := 0xc040c0400000000
def w191 : Nat := 0xf0faf0fa00000000
def w192 : Nat := 0xcae0cae00000000
def w193 : Nat := 0x4c0c4c0ccccccccc
def w194 : Nat := 0xaaffaaff00000000
def w195 : Nat := 0xfff0fff0ff00ff00
def w196 : Nat := 0xf0f0f0f00000000
def w197 : Nat := 0xfcfca8a800000000
def w198 : Nat := 0xf0f0a0a00000000
def w199 : Nat := 0xfcfcfdfd00000000
def w200 : Nat := 0x303020200000000
def w201 : Nat := 0xfcfcfcfc00000000
def w202 : Nat := 0x555f5f5f00000000
def w203 : Nat := 0xfff5f5f500000000
def w204 : Nat := 0xf0f0f00000000
def w205 : Nat := 0xf0505050f0f0f0f0
def w206 : Nat := 0xa0a0a000000000
def w207 : Nat := 0xcccccc00000000
def w208 : Nat := 0xf0fafafaf0f0f0f0
def w209 : Nat := 0xa0a0a00000000
def w210 : Nat := 0xffffff00000000
def w211 : Nat := 0x5a005a005a005a00
def w212 : Nat := 0xa500a500a500a500
def w213 : Nat := 0xffa0a0a000000000
def w214 : Nat := 0xa0a0a0a000000000
def w215 : Nat := 0x5f5f5f5f00000000
def w216 : Nat := 0xa000a000a000a00
def w217 : Nat := 0x5a505a505a505a50
def w218 : Nat := 0xafafafaf00000000
def w219 : Nat := 0xff0aff0a00000000
def w220 : Nat := 0xcccccccc00000000
def w221 : Nat := 0xa000a000a000a
def w222 : Nat := 0xaff0aff00000000
def w223 : Nat := 0xff00ff00000000
def w224 : Nat := 0xf5f50a0af5f50a0a
def w225 : Nat := 0xa0a0a0a00000000
def w226 : Nat := 0xffff0a0a00000000
def w227 : Nat := 0xa0affff00000000
def w228 : Nat := 0xa0a0a000a0a0a0
def w229 : Nat := 0xff0a0a0a00000000
def w230 : Nat := 0xf3f3f3f300000000
def w231 : Nat := 0xc0e0c0e0c0e0c0e
def w232 : Nat := 0xf050f050f050f050
def w233 : Nat := 0xfcfefcfe00000000
def w234 : Nat := 0xc8c0c8c0c8c0c8c
def w235 : Nat := 0xa0f0f000a0f0f0
def w236 : Nat := 0xfff5f0f0fff5f0f0
def w237 : Nat := 0xf351f35100000000
def w238 : Nat := 0xa0f0a0f00000000
def w239 : Nat := 0xa0f0a0f000000000
def w240 : Nat := 0x5f0f0000ffff0000
def w241 : Nat := 0xf0f0f0f000000000
def w242 : Nat := 0xf0f0a0a000000000
def w243 : Nat := 0xffffaaaa00000000
def w244 : Nat := 0xf0f0f5f500000000
def w245 : Nat := 0xfcfcececcccccccc
def w246 : Nat := 0xf0f0000ffff0000
def w247 : Nat := 0xff0c0000ff0c0000
def w248 : Nat := 0xcf00cf00cf00cf0
def w249 : Nat := 0xff0c0c0cff0c0c0c
def w250 : Nat := 0xaa00aa00aa00aa0
def w251 : Nat := 0xff00ff00ff00ff0
def w252 : Nat := 0xa00aa00aa00aa00a
def w253 : Nat := 0xa0aa0a00a0aa0a0
def w254 : Nat := 0xf0ff0f00f0ff0f0
def w255 : Nat := 0xa0a00a0aa0a00a0a
def w256 : Nat := 0xaaa0a0a000000000
def w257 : Nat := 0xf0f0f000000000
def w258 : Nat := 0xaa0a0a0aaaaaaaaa
def w259 : Nat := 0xaaa0a0a0aaaaaaaa
def w260 : Nat := 0xff440000ff440000
def w261 : Nat := 0xff5f0000ff5f0000
def w262 : Nat := 0xacacacacacacacac
def w263 : Nat := 0x5f505f505f505f50
def w264 : Nat := 0xafa0afa0afa0afa
def w265 : Nat := 0xff00ff0000000000
def w266 : Nat := 0xffff000affff000a
def w267 : Nat := 0xfff50000fff50000
def w268 : Nat := 0x5555555500000000
def w269 : Nat := 0xa0a00000a0a0000
def w270 : Nat := 0xa0a00000a0a
def w271 : Nat := 0x3333333300000000
def w272 : Nat := 0xffff00000000
def w273 : Nat := 0x2323232300000000
def w274 : Nat := 0xaf00af0000000000
def w275 : Nat := 0xcceecceecceeccee
def w276 : Nat := 0xcc44cc44cc44cc44
def w277 : Nat := 0xfcf4fcf4fcf4fcf4
def w278 : Nat := 0xfcfefcfefcfefcfe
def w279 : Nat := 0xf0faf0f0f0faf0f0
def w280 : Nat := 0xfc54fc54fc54fc54
def w281 : Nat := 0xf4f4fcfcf4f4fcfc
def w282 : Nat := 0xaeae0c0caeae0c0c
def w283 : Nat := 0xfcfcf8f8fcfcf8f8
def w284 : Nat := 0x3333222200000000
def w285 : Nat := 0xfc0cfc0cfc0cfc0c
def w286 : Nat := 0xc0cfcfc0c0cfcfc
def w287 : Nat := 0xfcfc0c0cfcfc0c0c
def w288 : Nat := 0xfcfcfc00fcfcfc00
def w289 : Nat := 0xff0cff0cff0cff0c
def w290 : Nat := 0xff0c0000ff0c
def w291 : Nat := 0xf300f300f300f300
def w292 : Nat := 0xf3f0f3f0f3f0f3f0
def w293 : Nat := 0xf3f3f300f3f3f300
def w294 : Nat := 0xf0f0fff0f0f0fff0
def w295 : Nat := 0xfcfcf0f0fcfcf0f0
def w296 : Nat := 0xccfcccfcccfcccfc
def w297 : Nat := 0xcc0ccc0ccc0ccc0c
def w298 : Nat := 0x4c444c444c444c44
def w299 : Nat := 0xc0c0c000c0c0c
def w300 : Nat := 0xaa0a0a0aaa0a0a0a
def w301 : Nat := 0xcc0c0c0ccc0c0c0c
def w302 : Nat := 0x55555500000000
def w303 : Nat := 0xfcfcfcf0fcfcfcf0
def w304 : Nat := 0xa0a0aaa0a0a0aaa
def w305 : Nat := 0xa0a0a0aaa0a0a0aa
def w306 : Nat := 0xff88ff88ff88ff88
def w307 : Nat := 0x7777000077770000
def w308 : Nat := 0xbbbb0000bbbb0000
def w309 : Nat := 0xa000a000a000a0
def w310 : Nat := 0xa0a00000a0a00000
def w311 : Nat := 0xff50ff50ff50ff50
def w312 : Nat := 0xafaf0000afaf0000
def w313 : Nat := 0x50f050f050f050f0
def w314 : Nat := 0xf0a0f0a0f0a0f0a0
def w315 : Nat := 0xffaa0000ffaa0000
def w316 : Nat := 0xaa000000aa0000
def w317 : Nat := 0x88cc88cc88cc88cc
def w318 : Nat := 0xa0f0a0f0a0f0a0f0
def w319 : Nat := 0xeeeecccceeeecccc
def w320 : Nat := 0x4444cccc4444cccc
def w321 : Nat := 0x5050f0f05050f0f0
def w322 : Nat := 0xffaaff00ffaaff00
def w323 : Nat := 0xcccc8888cccc8888
def w324 : Nat := 0xf0f0a0a0f0f0a0a0
def w325 : Nat := 0xf0f05050f0f05050
def w326 : Nat := 0xa0a0f0f0a0a0f0f0
def w327 : Nat := 0xff55ff00ff55ff00
def w328 : Nat := 0xffc0ffc0ffc0ffc0
def w329 : Nat := 0x3f3f00003f3f0000
def w330 : Nat := 0xf3f30000f3f30000
def w331 : Nat := 0xffff0c0cffff0c0c
def w332 : Nat := 0xfcf0fcf0fcf0fcf0
def w333 : Nat := 0x30f030f030f030f0
def w334 : Nat := 0x3030f0f03030f0f0
def w335 : Nat := 0xffccff00ffccff00
def w336 : Nat := 0xcccc0000cccc0000
def w337 : Nat := 0xf0f0fcfcf0f0fcfc
def w338 : Nat := 0xf0f03030f0f03030
def w339 : Nat := 0xff00ffccff00ffcc
def w340 : Nat := 0xff003300ff003300
def w341 : Nat := 0xcccc0000cccc
def w342 : Nat := 0xccc0ccc0ccc0ccc
def w343 : Nat := 0xfff00000fff00000
def w344 : Nat := 0xf0000000f0000
def w345 : Nat := 0xf0000000f00000
def w346 : Nat := 0xfcfcccccfcfccccc
def w347 : Nat := 0xc0ccccc0c0ccccc
def w348 : Nat := 0xfff0ff00fff0ff00
def w349 : Nat := 0xcccc0c0ccccc0c0c
def w350 : Nat := 0xff0fff00ff0fff00
def w351 : Nat := 0xcccccc00cccccc
def w352 : Nat := 0xcccccc00cccccc00
def w353 : Nat := 0xf0f0f000f0f0f000
def w354 : Nat := 0xaaaa00aaaaaa00aa
def w355 : Nat := 0xf0f000f0f0f000f0

def s0_T : Nat := 0x5858585858585858
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [0x8,0x10,0x40]
def s0_QM : List Nat := [0x1,0x2,0x4,0x20,0x80]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w0,w1],[w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w4,w0,w3],[w5,w0,w3],[w0,w3,w6],[w7,w0,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [0x10]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [0x3210]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 0x4646464646464646
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,6],[0,3,4,5,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [0x2,0x4,0x40]
def s1_QM : List Nat := [0x1,0x8,0x10,0x20,0x80]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w0,w9],[w10,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w11,w0,w8],[w12,w0,w8],[w0,w8,w6],[w13,w0,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [0x10]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [0x3210]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 0x5e5e5e5e5e5e5e5e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4,6],[0,5,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [0x2,0x4,0x8,0x10,0x40]
def s2_QM : List Nat := [0x1,0x20,0x80]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w0,w14],[w15,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w0,w16,w3],[w17,w0,w3],[w0,w3,w6],[w7,w0,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [0x10]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [0x3210]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 0x606060606060606
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [0x2,0x4]
def s3_QM : List Nat := [0x1,0x8,0x10,0x20,0x40,0x80]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 63 2 6 64 65 4095 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w18,w6],[w12,w7]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w8,w3,w18],[w12,w8,w3],[w0,w3,w6],[w7,w0,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 4 [0x1010]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [0x3210]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 0x7676767676767676
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [0x2,0x4,0x10,0x20,0x40]
def s4_QM : List Nat := [0x1,0x8,0x80]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w0,w19],[w20,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w0,w8,w18],[w21,w0,w8],[w0,w8,w6],[w13,w0,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [0x10]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [0x3210]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 0x3a3a3a3a3a3a3a3a
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,3,4,5],[0,2,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [0x2,0x8,0x10,0x20]
def s5_QM : List Nat := [0x1,0x4,0x40,0x80]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_2 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 0x6c6c6c6c6c6c6c6c
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5,6],[0,1,4,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [0x4,0x8,0x20,0x40]
def s6_QM : List Nat := [0x1,0x2,0x10,0x80]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3,4]]
def s6_d_1 : List (List Nat) := [[w11,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w11,w0,w8],[w11,w8,w3],[w11,w8],[w12,w0,w8],[w21,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 2 [0x0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 5 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 5 [0x43210]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 0x2c2c2c2c2c2c2c2c
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [0x4,0x8,0x20]
def s7_QM : List Nat := [0x1,0x2,0x10,0x40,0x80]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 31 3 5 32 1057 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1 : List (List Nat) := [[w8,w22],[w19,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w8,w16,w3],[w5,w8,w3],[w11,w8,w3],[w21,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 2 [0x10]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [0x3210]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 0x1a1a1a1a1a1a1a1a
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [0x2,0x8,0x10]
def s8_QM : List Nat := [0x1,0x4,0x20,0x40,0x80]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 31 3 5 32 1057 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w0,w23],[w24,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w0,w16,w3],[w17,w0,w3],[w0,w25,w3],[w13,w0,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [0x10]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [0x3210]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 0x7c7c7c7c7c7c7c7c
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [0x4,0x8,0x10,0x20,0x40]
def s9_QM : List Nat := [0x1,0x2,0x80]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 7 5 3 8 4681 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1 : List (List Nat) := [[w23,w8],[w26,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w4,w8,w3],[w17,w8,w3],[w11,w8,w3],[w21,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 2 [0x10]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [0x3210]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 0x1212121212121212
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,4],[0,2,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [0x2,0x10]
def s10_QM : List Nat := [0x1,0x4,0x8,0x20,0x40,0x80]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 63 2 6 64 65 4095 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3]]
def s10_d_1 : List (List Nat) := [[w16,w6],[w5,w13]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 2 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w8,w16,w3],[w5,w8,w3],[w0,w8,w6],[w13,w0,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 2) (nx := s10_x_1) (decHints s10_P 4 [0x1010]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 4 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 4) (nx := s10_x_2) (decHints s10_P 4 [0x3210]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 0x585a585a585a585a
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4,6,11,12,14],[0,2,5,7,8,9,10,13,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [0x2,0x8,0x10,0x40,0x800,0x1000,0x4000]
def s11_QM : List Nat := [0x1,0x4,0x20,0x80,0x100,0x200,0x400,0x2000,0x8000]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w0,w8,w3,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [0xae0]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 0x5e005e005e005e
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
def s12_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4,6],[0,5,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [0x2,0x4,0x8,0x10,0x40]
def s12_QM : List Nat := [0x1,0x20,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w0,w8,w3,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [0x7e0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 0x5e5a5e5a5e5a5e5a
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,4,6,9,10,11,12,14],[0,2,5,7,8,13,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [0x2,0x8,0x10,0x40,0x200,0x400,0x800,0x1000,0x4000]
def s13_QM : List Nat := [0x1,0x4,0x20,0x80,0x100,0x2000,0x8000]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w0,w8,w3,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0xae0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 0x58005800580058
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,4,6],[0,1,2,5,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [0x8,0x10,0x40]
def s14_QM : List Nat := [0x1,0x2,0x4,0x20,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 8191 3 13 8192 67117057 549755813887 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w0,w8,w3,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x7e0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 0xe8a0e8a0e8a0e8a
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (0xcccccccccccccccc,3,[0,2,3],false) := mkSlice (w := 2) s15_B s5_B s5_L (by decide +kernel)
def s15_Z : List SliceD := [(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,7,9,10,11],[0,2,4,5,6,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [0x2,0x8,0x80,0x200,0x400,0x800]
def s15_QM : List Nat := [0x1,0x4,0x10,0x20,0x40,0x100,0x1000,0x2000,0x4000,0x8000]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w0,w8,w3,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [0x0]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 0x646064606460646
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s16_B s3_B s3_L (by decide +kernel)
def s16_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(0,[(2,0,2)]),(1,[(1,1,2)]),(0,[(1,1,2)]),(1,[(2,1,2)]),(0,[(3,1,2)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,6,9,10],[0,3,4,5,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [0x2,0x4,0x40,0x200,0x400]
def s16_QM : List Nat := [0x1,0x8,0x10,0x20,0x80,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 10 10 2047 5 11 2048 17600780175361 36028797018963967 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,10,11,14,12,13,15,16,17,18,2,3,4,5,6],[7,8,9,19,20,21]]
def s16_d_2 : List (List Nat) := [[w0,w9,w28],[w10,w8,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 1) rfl rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 2 = s16_d_2.length := rfl
def s16_d_3 : List (List Nat) := [[w0,w8,w29,w27],[w30,w0,w8,w27],[w0,w8,w22,w27],[w31,w0,w8,w27],[w5,w17,w3,w27],[w0,w9,w3,w27],[w32,w0,w3,w27],[w20,w8,w3,w27],[w10,w8,w3,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 2) (nx := s16_x_2) (decHints s16_P 2 [0x32]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 9 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w4,w0,w8,w3,w27],[w0,w8,w16,w3,w27],[w5,w0,w8,w3,w27],[w17,w0,w8,w3,w27],[w11,w0,w8,w3,w27],[w0,w8,w3,w18,w27],[w12,w0,w8,w3,w27],[w21,w0,w8,w3,w27],[w0,w25,w8,w3,w27],[w0,w8,w3,w6,w27],[w7,w0,w8,w3,w27],[w13,w0,w8,w3,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 9) (nx := s16_x_3) (decHints s16_P 42 [0x8741040110650132,0x103b2b01101b0b01,0x1a96b01105b4b10,0x7b]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 12 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w0,w8,w3,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 12) (nx := s16_x_4) (decHints s16_P 24 [0xba0e010098746532,0x12e011e0ab9b8]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 0x766076607660766
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s17_B s5_B s5_L (by decide +kernel)
def s17_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0x3333333333333333,3,[0,2,3],false),(0x5555555555555555,3,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,5,6,8,9,10],[0,3,4,7,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [0x2,0x4,0x20,0x40,0x100,0x200,0x400]
def s17_QM : List Nat := [0x1,0x8,0x10,0x80,0x800,0x1000,0x2000,0x4000,0x8000]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 8 8 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,2,3,8,9,1,4,5,6,7,10,11,12]]
def s17_d_2 : List (List Nat) := [[w0,w33,w28],[w34,w8,w28]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 2 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w0,w33,w3,w27],[w34,w8,w3,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 2) (nx := s17_x_2) (decHints s17_P 2 [0x43]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 2 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w0,w8,w16,w3,w27],[w0,w8,w3,w27,w35],[w36,w0,w8,w3,w27],[w0,w8,w3,w27,w37],[w38,w0,w8,w3,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 2) (nx := s17_x_3) (decHints s17_P 13 [0x9245087135061]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 5 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w0,w8,w3,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 5) (nx := s17_x_4) (decHints s17_P 19 [0xb11e0a2421e01231,0x52e01b10]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 0xecc0ecc0ecc0ecc
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,6,7,9,10,11],[0,1,4,5,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [0x4,0x8,0x40,0x80,0x200,0x400,0x800]
def s18_QM : List Nat := [0x1,0x2,0x10,0x20,0x100,0x1000,0x2000,0x4000,0x8000]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_3 : List (List Nat) := [[w0,w8,w3,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 0x58f058f058f058f0
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[4,5,6,7,11,12,14],[0,1,2,3,8,9,10,13,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [0x10,0x20,0x40,0x80,0x800,0x1000,0x4000]
def s19_QM : List Nat := [0x1,0x2,0x4,0x8,0x100,0x200,0x400,0x2000,0x8000]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w0,w8,w3,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [0x8e0]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 0x46cc46cc46cc46cc
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s20_B s1_B s1_L (by decide +kernel)
def s20_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,6,7,9,10,14],[0,1,4,5,8,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [0x4,0x8,0x40,0x80,0x200,0x400,0x4000]
def s20_QM : List Nat := [0x1,0x2,0x10,0x20,0x100,0x800,0x1000,0x2000,0x8000]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w0,w8,w3,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [0x8e0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 0x23cc23cc23cc23cc
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s21_B s7_B s7_L (by decide +kernel)
def s21_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,6,7,8,9,13],[0,1,4,5,10,11,12,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [0x4,0x8,0x40,0x80,0x100,0x200,0x2000]
def s21_QM : List Nat := [0x1,0x2,0x10,0x20,0x400,0x800,0x1000,0x4000,0x8000]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w0,w8,w3,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0xae0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 0x5ef05ef05ef05ef0
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (0x3333333333333333,4,[0,2,3],false) := mkSlice (w := 0) s22_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (0xcccccccccccccccc,4,[0,2,3],false) := mkSlice (w := 2) s22_B s9_B s9_L (by decide +kernel)
def s22_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false),(0x3333333333333333,4,[0,2,3],false),(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(2,[(0,0,1)]),(1,[(0,0,2)]),(2,[(3,0,1)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[4,5,6,7,9,10,11,12,14],[0,1,2,3,8,13,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x4000]
def s22_QM : List Nat := [0x1,0x2,0x4,0x8,0x100,0x2000,0x8000]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 6 6 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1,2,6,4,3,5,7,8,9]]
def s22_d_2 : List (List Nat) := [[w39,w16,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_2 : LevelN true s22_T 2 s22_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [0x4]) s22_cfg (LevelN_nil true s22_T 1) rfl rfl (by decide +kernel)
def s22_x_2 := toC16 s22_d_2
theorem s22_n_2 : 1 = s22_d_2.length := rfl
def s22_d_3 : List (List Nat) := [[w0,w39,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 1) (nx := s22_x_2) (decHints s22_P 1 [0x3]) s22_cfg s22_l_2 s22_n_2 rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 1 = s22_d_3.length := rfl
def s22_d_4 : List (List Nat) := [[w11,w0,w8,w3,w27],[w0,w8,w3,w18,w27],[w12,w0,w8,w3,w27],[w21,w0,w8,w3,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 1) (nx := s22_x_3) (decHints s22_P 12 [0x630121212512]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 4 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w0,w8,w3,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 4) (nx := s22_x_4) (decHints s22_P 18 [0x2113e098730e1211,0x7e00e1]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 0x60c060c060c060c
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s23_B s3_B s3_L (by decide +kernel)
def s23_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,9,10],[0,1,4,5,6,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [0x4,0x8,0x200,0x400]
def s23_QM : List Nat := [0x1,0x2,0x10,0x20,0x40,0x80,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 4095 4 12 4096 68736258049 281474976710655 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w0,w8,w3,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [0x8e0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 0x70c070c070c070c
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s24_B s9_B s9_L (by decide +kernel)
def s24_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,8,9,10],[0,1,4,5,6,7,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [0x4,0x8,0x100,0x200,0x400]
def s24_QM : List Nat := [0x1,0x2,0x10,0x20,0x40,0x80,0x800,0x1000,0x2000,0x4000,0x8000]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w0,w8,w3,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x7e0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 0x76cc76cc76cc76cc
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s25_B s9_B s9_L (by decide +kernel)
def s25_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(2,[(0,0,1)]),(1,[(0,0,2)]),(2,[(3,0,1)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,6,7,9,10,12,13,14],[0,1,4,5,8,11,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [0x4,0x8,0x40,0x80,0x200,0x400,0x1000,0x2000,0x4000]
def s25_QM : List Nat := [0x1,0x2,0x10,0x20,0x100,0x800,0x8000]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 6 6 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,1,2,6,4,3,5,7,8,9]]
def s25_d_2 : List (List Nat) := [[w40,w8,w18]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_2 : LevelN true s25_T 2 s25_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 1 [0x4]) s25_cfg (LevelN_nil true s25_T 1) rfl rfl (by decide +kernel)
def s25_x_2 := toC16 s25_d_2
theorem s25_n_2 : 1 = s25_d_2.length := rfl
def s25_d_3 : List (List Nat) := [[w0,w40,w8,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 1) (nx := s25_x_2) (decHints s25_P 1 [0x3]) s25_cfg s25_l_2 s25_n_2 rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 1 = s25_d_3.length := rfl
def s25_d_4 : List (List Nat) := [[w4,w0,w8,w3,w27],[w0,w8,w16,w3,w27],[w5,w0,w8,w3,w27],[w17,w0,w8,w3,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 1) (nx := s25_x_3) (decHints s25_P 12 [0x630121212512]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 4 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[w0,w8,w3,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 4) (nx := s25_x_4) (decHints s25_P 18 [0x2113e00e12119873,0x7e00e1]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 0x20c020c020c020c
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s26_B s7_B s7_L (by decide +kernel)
def s26_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,3,9],[0,1,4,5,6,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [0x4,0x8,0x200]
def s26_QM : List Nat := [0x1,0x2,0x10,0x20,0x40,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 8191 3 13 8192 67117057 549755813887 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w0,w8,w3,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x7e0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 0x3a003a003a003a00
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[9,11,12,13],[0,1,2,3,4,5,6,7,8,10,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [0x200,0x800,0x1000,0x2000]
def s27_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x400,0x4000,0x8000]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 4095 4 12 4096 68736258049 281474976710655 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_3 : List (List Nat) := [[w0,w8,w3,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 0x112a112a112a112a
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s28_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s28_B s10_B s10_L (by decide +kernel)
def s28_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,0,1)]),(0,[(1,0,1)]),(1,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(1,[(1,1,2)]),(0,[(3,1,2)]),(1,[(3,1,2)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,3,5,8,12],[0,2,4,6,7,9,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [0x2,0x8,0x20,0x100,0x1000]
def s28_QM : List Nat := [0x1,0x4,0x10,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 10 10 2047 5 11 2048 17600780175361 36028797018963967 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0,1,10,11,16,12,13,14,15,17,18,2,3,4,5,6],[7,8,9,19,20,21]]
def s28_d_2 : List (List Nat) := [[w0,w40,w25],[w25,w41,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_2 : LevelN true s28_T 2 s28_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 1) rfl rfl (by decide +kernel)
def s28_x_2 := toC16 s28_d_2
theorem s28_n_2 : 2 = s28_d_2.length := rfl
def s28_d_3 : List (List Nat) := [[w0,w8,w3,w42],[w0,w40,w8,w3],[w0,w43,w3,w27],[w44,w0,w3,w27],[w0,w45,w3,w27],[w46,w0,w3,w27],[w47,w36,w8,w3],[w8,w41,w3,w27],[w48,w8,w3,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 2) (nx := s28_x_2) (decHints s28_P 2 [0x32]) s28_cfg s28_l_2 s28_n_2 rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 9 = s28_d_3.length := rfl
def s28_d_4 : List (List Nat) := [[w4,w0,w8,w3,w27],[w0,w8,w16,w3,w27],[w5,w0,w8,w3,w27],[w17,w0,w8,w3,w27],[w49,w0,w8,w3,w27],[w0,w8,w3,w27,w35],[w47,w0,w8,w3,w27],[w36,w0,w8,w3,w27],[w0,w50,w8,w3,w27],[w0,w8,w3,w27,w37],[w51,w0,w8,w3,w27],[w38,w0,w8,w3,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 9) (nx := s28_x_3) (decHints s28_P 42 [0x32012b01101b0b10,0x401410108701653b,0x6b0110105b4b01a9,0x7b]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 12 = s28_d_4.length := rfl
def s28_d_5 : List (List Nat) := [[w0,w8,w3,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 12) (nx := s28_x_4) (decHints s28_P 25 [0x1e09487011e06532,0xe0100ab9b8ba01]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 0x3a2a3a2a3a2a3a2a
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
def s29_Z : List SliceD := []
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := fun _ h => by cases h
def s29_C : List (Nat × List (Nat × Nat × Nat)) := []
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,3,5,9,11,12,13],[0,2,4,6,7,8,10,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [0x2,0x8,0x20,0x200,0x800,0x1000,0x2000]
def s29_QM : List Nat := [0x1,0x4,0x10,0x40,0x80,0x100,0x400,0x4000,0x8000]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_3 : List (List Nat) := [[w0,w8,w3,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 0x152a152a152a152a
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s30_B s10_B s10_L (by decide +kernel)
def s30_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,5,8,10,12],[0,2,4,6,7,9,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [0x2,0x8,0x20,0x100,0x400,0x1000]
def s30_QM : List Nat := [0x1,0x4,0x10,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4 : List (List Nat) := [[w0,w8,w3,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [0x2e0]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 0x5e585a005e585a
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (0x3333333333333333,6,[0,2,3,4],false) := mkSlice (w := 0) s31_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (0xcccccccccccccccc,6,[0,2,3,4],false) := mkSlice (w := 2) s31_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (0xff00ff00ff00ff,5,[0,1,2,4],false) := mkSlice (w := 0) s31_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (0xff00ff00ff00ff00,5,[0,1,2,4],false) := mkSlice (w := 8) s31_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false) := mkSlice (w := 0) s31_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_5 : SliceProp true s31_R s31_T (0xffff0000ffff,5,[0,1,2,3],false) := mkSlice (w := 0) s31_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_6 : SliceProp true s31_R s31_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s31_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_7 : SliceProp true s31_R s31_T (0x5555555555555555,4,[1,2,3,4],false) := mkSlice (w := 0) s31_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_8 : SliceProp true s31_R s31_T (0xcc00cc00cc00cc00,4,[0,2,4],false) := mkSlice (w := 10) s31_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_9 : SliceProp true s31_R s31_T (0xff000000ff0000,4,[0,1,2],false) := mkSlice (w := 16) s31_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_10 : SliceProp true s31_R s31_T (0x3333000033330000,4,[0,2,3],false) := mkSlice (w := 16) s31_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_11 : SliceProp true s31_R s31_T (0x333300003333,4,[0,2,3],false) := mkSlice (w := 0) s31_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_12 : SliceProp true s31_R s31_T (0xcc00cc00cc00cc,4,[0,2,4],false) := mkSlice (w := 2) s31_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_13 : SliceProp true s31_R s31_T (0xff000000ff00,4,[0,1,2],false) := mkSlice (w := 8) s31_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_14 : SliceProp true s31_R s31_T (0xc0c0c0c0c0c0c0c,3,[0,3,4],false) := mkSlice (w := 2) s31_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_15 : SliceProp true s31_R s31_T (0x4444444444444444,3,[2,3,4],false) := mkSlice (w := 2) s31_B s5_B s5_L (by decide +kernel)
def s31_Z : List SliceD := [(0x3333333333333333,6,[0,2,3,4],false),(0xcccccccccccccccc,6,[0,2,3,4],false),(0xff00ff00ff00ff,5,[0,1,2,4],false),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0xffff0000ffff,5,[0,1,2,3],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0x5555555555555555,4,[1,2,3,4],false),(0xcc00cc00cc00cc00,4,[0,2,4],false),(0xff000000ff0000,4,[0,1,2],false),(0x3333000033330000,4,[0,2,3],false),(0x333300003333,4,[0,2,3],false),(0xcc00cc00cc00cc,4,[0,2,4],false),(0xff000000ff00,4,[0,1,2],false),(0xc0c0c0c0c0c0c0c,3,[0,3,4],false),(0x4444444444444444,3,[2,3,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_15
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(0,[(1,0,2)]),(0,[(0,0,1)]),(0,[(3,0,2)]),(1,[(1,0,3)]),(1,[(3,0,3)]),(0,[(1,0,1)]),(1,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(9,[(2,1,2)]),(10,[(2,0,2)]),(11,[(2,0,2)]),(8,[(1,0,2)]),(12,[(3,1,2)]),(9,[(1,1,2)]),(13,[(1,1,2)]),(1,[(1,1,3)]),(1,[(3,1,3)]),(11,[(1,1,2)])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,4,6,11,12,14,17,18,19,20,22],[0,2,5,7,8,9,10,13,15,16,21,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [0x2,0x8,0x10,0x40,0x800,0x1000,0x4000,0x20000,0x40000,0x80000,0x100000,0x400000]
def s31_QM : List Nat := [0x1,0x4,0x20,0x80,0x100,0x200,0x400,0x2000,0x8000,0x10000,0x200000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 37 37 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[2,4,3,5,6,8,0,1,10,9,11,7,12,13,15,14],[22,21,24,23,51,17,37,42,44,27,46,38,39,52,40,41],[43,45,47,48,53,57,59,19,32,49,54,55,56,58,60,61],[62,63,64,66,86,89,92,93,96,123,128,139,30,20,50,65],[67,70,71,76,79,84,85,94,95,97,98,99,100,102,103,105],[106,107,108,109,110,112,114,115,120,121,122,124,126,133,134,135],[137,140,142,148,31,68,69,72,73,75,77,78,82,83,87,88],[90,91,101,104,111,113,116,118,119,125,127,129,130,138,141,144],[145,146,147,149,150,151,152,153,154,28,29,33,16,18,74,80],[81,117,131,132,136,143,155,156,157,158,159,160,161,162,163,164],[165,166,167,168,169,170,171,172,25,26,34,35,36]]
def s31_d_3 : List (List Nat) := [[w0,w52,w6,w53]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 1 [0x8]) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
theorem s31_n_3 : 1 = s31_d_3.length := rfl
def s31_d_4 : List (List Nat) := [[w11,w8,w18,w54,w55],[w7,w56,w18,w27,w55],[w57,w0,w8,w3,w55],[w58,w0,w59,w3,w55],[w60,w0,w8,w3,w27],[w12,w61,w6,w27,w55],[w0,w19,w52,w27,w55],[w7,w0,w62,w35,w55],[w63,w64,w0,w3,w55],[w7,w63,w0,w3,w55],[w65,w0,w3,w66,w27],[w67,w0,w52,w6,w27]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 1) (nx := s31_x_3) (decHints s31_P 2 [0x8bb]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
theorem s31_n_4 : 12 = s31_d_4.length := rfl
def s31_d_5_0 : List (List Nat) := [[w68,w0,w8,w18,w27,w55],[w68,w0,w8,w27,w55],[w36,w11,w8,w18,w27,w55],[w11,w8,w18,w27,w55,w69],[w70,w0,w8,w3,w27,w55],[w0,w8,w3,w71,w27,w55],[w72,w0,w8,w3,w27,w55],[w11,w0,w8,w3,w54,w55],[w73,w11,w0,w8,w3,w55],[w0,w8,w3,w74,w27,w55],[w0,w8,w3,w27,w75,w55],[w11,w8,w3,w27,w76,w55],[w11,w0,w8,w27,w77,w55],[w78,w0,w8,w3,w27,w55],[w12,w7,w0,w18,w27,w55],[w79,w0,w8,w3,w27,w55],[w80,w0,w8,w18,w27,w55],[w0,w8,w3,w81,w27,w55],[w0,w8,w3,w18,w27,w82],[w0,w8,w3,w18,w27,w83],[w0,w8,w84,w18,w27,w55],[w85,w0,w8,w3,w27,w55],[w86,w0,w8,w18,w27,w55],[w0,w8,w3,w18,w54,w55],[w73,w0,w8,w3,w18,w55],[w0,w8,w3,w87,w27,w55],[w0,w8,w52,w18,w27,w55],[w7,w0,w18,w27,w88,w55],[w56,w8,w3,w18,w27,w55],[w89,w8,w3,w18,w27,w55],[w90,w8,w3,w18,w27,w55],[w91,w8,w3,w18,w27,w55],[w92,w8,w3,w18,w27,w55],[w61,w8,w3,w18,w27,w55],[w93,w8,w3,w18,w27,w55],[w94,w8,w3,w18,w27,w55],[w0,w8,w3,w95,w96,w55],[w0,w8,w3,w18,w27,w97],[w0,w8,w3,w18,w27,w98],[w58,w99,w0,w8,w3,w55],[w0,w8,w3,w18,w27,w100],[w0,w8,w3,w18,w101,w27],[w0,w8,w3,w102,w27,w103],[w0,w8,w3,w18,w104,w55],[w105,w0,w8,w3,w18,w55],[w106,w107,w0,w8,w3,w27],[w8,w3,w18,w27,w76,w55],[w108,w8,w3,w18,w27,w55],[w0,w8,w18,w27,w77,w55],[w0,w8,w3,w27,w109,w55],[w110,w0,w8,w3,w27,w55],[w0,w8,w3,w111,w27,w55],[w112,w0,w8,w3,w27,w55],[w12,w0,w8,w3,w113,w55],[w114,w12,w0,w8,w3,w55],[w12,w21,w8,w27,w35,w55],[w12,w21,w115,w8,w27,w55],[w12,w0,w8,w3,w54,w55],[w73,w12,w0,w8,w3,w55],[w12,w0,w6,w27,w55,w116],[w12,w89,w8,w3,w27,w55],[w12,w90,w8,w3,w27,w55],[w12,w61,w8,w3,w27,w55],[w12,w93,w8,w3,w27,w55],[w0,w8,w3,w27,w117,w55],[w12,w8,w3,w27,w76,w55],[w12,w0,w8,w27,w77,w55],[w0,w8,w3,w118,w27,w55],[w80,w21,w0,w8,w27,w55],[w21,w0,w8,w3,w27,w82],[w21,w0,w8,w3,w27,w83],[w21,w0,w8,w84,w27,w55],[w86,w21,w0,w8,w27,w55],[w21,w0,w8,w3,w54,w55],[w73,w21,w0,w8,w3,w55],[w21,w0,w8,w52,w27,w55],[w0,w8,w3,w27,w119,w55],[w21,w8,w3,w27,w76,w55],[w108,w21,w8,w3,w27,w55],[w21,w0,w8,w27,w77,w55]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_5_0 : LevelN true s31_T 5 s31_d_5_0 := levelStep_fast (nl := 12) (nx := s31_x_4) (decHints s31_P 119 [0xb120762670bb4b4b,0xb48529bb2b402b81,0x3902ba1b12067012,0x671610763902ba1b,0xc1b0c66742bbb1e,0xca2b02b3c1c1c1e6,0x1e02b02b4c42b2b4,0x53902b0e0cbcba02,0x5c852b481b0ba58,0xba1b39002ba1b067,0xa1]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5_1 : List (List Nat) := [[w0,w120,w8,w3,w27,w55],[w0,w8,w3,w62,w35,w55],[w7,w0,w3,w62,w27,w55],[w7,w0,w62,w27,w55],[w63,w0,w8,w3,w55],[w7,w49,w0,w3,w35,w55],[w7,w121,w0,w3,w35,w55],[w7,w80,w0,w3,w27,w55],[w36,w0,w8,w3,w122,w55],[w7,w0,w3,w122,w27,w55],[w123,w0,w3,w122,w27,w55],[w47,w7,w36,w0,w3,w55],[w124,w0,w3,w27,w55],[w7,w0,w3,w84,w27,w55],[w125,w0,w3,w84,w27,w55],[w126,w0,w3,w27,w55],[w7,w36,w0,w3,w88,w55],[w0,w8,w3,w127,w27,w69],[w0,w3,w127,w6,w27,w55],[w0,w3,w127,w128,w27,w55],[w129,w0,w8,w3,w27],[w130,w0,w3,w27,w55],[w65,w0,w3,w6,w27,w69],[w86,w0,w3,w6,w27,w55],[w0,w3,w66,w27,w55],[w65,w0,w8,w3,w54],[w131,w86,w0,w3,w27,w55],[w115,w0,w8,w3,w132,w27],[w0,w3,w132,w6,w27,w55],[w0,w3,w52,w6,w27,w55],[w0,w52,w6,w27,w55],[w115,w0,w3,w6,w27,w116],[w61,w0,w3,w6,w27,w55],[w0,w93,w3,w6,w27,w55],[w7,w56,w0,w3,w27,w55],[w7,w89,w0,w3,w27,w55],[w7,w0,w90,w3,w27,w55],[w7,w91,w0,w3,w27,w55],[w89,w133,w0,w3,w27,w55],[w134,w0,w93,w3,w27,w55],[w135,w0,w8,w3,w27,w55],[w8,w136,w3,w27,w76,w55],[w8,w3,w27,w76,w109,w55],[w137,w8,w3,w27,w76,w55],[w135,w8,w3,w27,w76,w55],[w0,w8,w3,w138,w27,w55],[w108,w8,w3,w138,w27,w55],[w108,w8,w139,w3,w27,w55],[w140,w0,w8,w3,w27,w55],[w141,w0,w8,w27,w77,w55],[w0,w8,w27,w77,w109,w55],[w142,w0,w8,w27,w77,w55],[w140,w0,w8,w27,w77,w55],[w0,w8,w3,w143,w27,w55],[w0,w8,w3,w144,w27,w55],[w0,w145,w8,w3,w27,w55]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_5_1 : LevelN true s31_T 5 s31_d_5_1 := levelStep_fast (nl := 12) (nx := s31_x_4) (decHints s31_P 135 [0xc5eb1b1bdb77db76,0x77fb7567fbdbfb56,0xe71b675f4fe4fe4f,0xb86a6784b1b0e4b0,0x2f7ca3b3ba6683b3,0xc86683b10f10f769,0x92f99440e8dc8cc7,0xcba105fa8ca66868,0x8164b64b0c11b7ab,0xb2b03902ba1b067a,0x67a1b02b03902ba1,0x1b392b03902ba1b0,0x76a]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5 : List (List Nat) := (s31_d_5_0 ++ s31_d_5_1)
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := (LevelN_append s31_l_5_0 s31_l_5_1)
def s31_x_5 := toC16 s31_d_5
theorem s31_n_5 : 136 = s31_d_5.length := by decide +kernel
def s31_d_6_0 : List (List Nat) := [[w12,w0,w8,w3,w27,w55],[w0,w8,w3,w146,w55],[w147,w0,w8,w3,w55],[w0,w8,w3,w27,w148],[w149,w0,w8,w3,w27],[w11,w0,w8,w18,w27,w55],[w11,w0,w8,w3,w27,w35,w55],[w36,w11,w0,w8,w3,w27,w55],[w11,w0,w8,w3,w27,w55,w69],[w115,w11,w0,w8,w3,w27,w55],[w11,w0,w8,w3,w150,w27,w55],[w11,w0,w8,w3,w27,w55,w151],[w152,w11,w0,w8,w3,w27,w55],[w153,w11,w0,w8,w3,w27,w55],[w12,w0,w8,w3,w18,w27,w55],[w12,w0,w8,w18,w27,w55],[w49,w0,w8,w3,w18,w27,w55],[w0,w8,w3,w18,w27,w35,w55],[w47,w0,w8,w3,w18,w27,w55],[w36,w0,w8,w3,w18,w27,w55],[w154,w0,w8,w3,w18,w27,w55],[w0,w8,w3,w18,w27,w55,w69],[w155,w0,w8,w3,w18,w27,w55],[w115,w0,w8,w3,w18,w27,w55],[w0,w3,w18,w6,w27,w55],[w7,w0,w3,w18,w27,w55],[w0,w8,w3,w18,w27,w88,w55],[w121,w0,w8,w3,w18,w27,w55],[w0,w8,w3,w18,w27,w55,w116],[w65,w0,w8,w3,w18,w27,w55],[w0,w8,w3,w95,w18,w27,w55],[w0,w8,w3,w18,w27,w96,w55],[w58,w0,w8,w3,w18,w27,w55],[w99,w0,w8,w3,w18,w27,w55],[w0,w8,w3,w102,w18,w27,w55],[w0,w8,w3,w18,w27,w55,w103],[w106,w0,w8,w3,w18,w27,w55],[w107,w0,w8,w3,w18,w27,w55],[w0,w8,w3,w18,w150,w27,w55],[w0,w8,w3,w18,w27,w55,w151],[w152,w0,w8,w3,w18,w27,w55],[w153,w0,w8,w3,w18,w27,w55],[w0,w8,w3,w18,w27,w55],[w12,w0,w8,w3,w27,w156,w55],[w12,w0,w8,w3,w157,w27,w55],[w12,w0,w8,w3,w27,w55,w158],[w12,w0,w8,w3,w159,w27,w55],[w12,w21,w0,w8,w27,w55],[w12,w0,w8,w3,w27,w35,w55],[w12,w36,w0,w8,w3,w27,w55],[w12,w0,w8,w3,w27,w55,w69],[w12,w115,w0,w8,w3,w27,w55],[w12,w0,w3,w6,w27,w55],[w12,w7,w0,w3,w27,w55],[w12,w0,w8,w3,w27,w88,w55],[w12,w121,w0,w8,w3,w27,w55],[w12,w0,w8,w3,w27,w55,w116],[w12,w65,w0,w8,w3,w27,w55],[w12,w0,w8,w3,w150,w27,w55],[w12,w0,w8,w3,w27,w55,w151],[w152,w12,w0,w8,w3,w27,w55],[w153,w12,w0,w8,w3,w27,w55],[w21,w49,w0,w8,w3,w27,w55],[w21,w0,w8,w3,w27,w35,w55],[w47,w21,w0,w8,w3,w27,w55],[w21,w36,w0,w8,w3,w27,w55],[w21,w154,w0,w8,w3,w27,w55],[w21,w0,w8,w3,w27,w55,w69],[w155,w21,w0,w8,w3,w27,w55],[w21,w115,w0,w8,w3,w27,w55],[w21,w0,w8,w3,w150,w27,w55],[w21,w0,w8,w3,w27,w55,w151],[w152,w21,w0,w8,w3,w27,w55],[w153,w21,w0,w8,w3,w27,w55],[w0,w8,w3,w62,w27,w55],[w49,w0,w8,w3,w35,w55],[w7,w49,w0,w3,w27,w55],[w7,w0,w3,w27,w35,w55],[w121,w0,w8,w3,w35,w55],[w80,w0,w8,w3,w27,w55]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_6_0 : LevelN true s31_T 6 s31_d_6_0 := levelStep_fast (nl := 136) (nx := s31_x_5) (decHints s31_P 862 [0x443022010b677611,0x1e150b50b1e10b13,0xe23e12b0b2b0b1e2,0xde01e21e11e21e51,0xb90b1e11b0b1b0b,0x80b80b1e11e93e19,0x93e11e490b90b1e1,0xe15e31e45e11e41e,0xb0b1e1a0ba0b1e31,0xb2e11ea3e12b0b2,0x110b4b1e10cbb0e1,0x4c0215f50b3c1c0b,0x90225f5ab4bcb2b9,0x3c5c3492b8cc1c2b,0x2b820ffb6cdb4bab,0x8c3402017c085349,0x13402851ecab4b0b,0x85102b04bab30f22,0xe134028512923402,0x10b2c1161e19b3b1,0xdfc6b5b0220209c,0x1c20201ac6b5b1d,0xbc15b6b3c2d6b5b2,0x6d0b5d4d3d314143,0xb0e13b0e14313411,0x51b67766b13b15b5,0xb4b4b5b5ba88a1b5,0xd9b1e19b11767616,0xd40fa88a1b551b17,0xa2f50f0220207d8,0x34360fb2f1201202,0x2434343c2f70f344,0xb5b02d2f9c8d0d2f,0xb50f80f2e2f35f06,0x80f003ff2f2ac6b5,0x5b6b60f390f46b5b,0xf4355f45f3490fbc,0xf23f13f346d70f13,0x33f9d01b0f6b5ba0,0x2243f435b6b34200,0x209292342b02b0ad,0xb176762e10b1143,0xb02020b34430220,0xf53f3b8b340b8b3b,0xb0e10c10b0b3463,0x20cd0b0bbd3b0b11,0xfb438b3b204cbdcb,0xcd435cd0fc0f3b8b,0xa1b551b677613b11,0xd3b13b3b113b1a88,0xb19b1167763b3b1d,0x13b4b4ba88a1b551,0xf0b10220020e19b1,0x3340bf0f020220e0,0x343443dd01f0b344,0x42000b73f010b11f,0xb131f8b3b0b21f3,0x40b02b03b8b83f22,0xf5d6f5fc200b2923,0x2c41f1bd02200215,0xbe6f561f51f7b4b,0x1f7b4b0225f50220,0x8cc0b7b4b83b5d17,0x1f81f14b7b314134,0x20f314183b2d93f9,0x1a3f085cd1a1f348,0xf7b4bc1fb1f34020,0x4b7b65f221851b3,0x28512923485102b,0xe1b0c3f12120b0b,0x991e07676d1fd3f,0x200c3f209034431e,0xb64b629f1f500e1f,0xb1bd1fd3f1b11e51,0x55f1fa88a1b1b111,0xf1f4b65655eb1b1b,0x151ed5ebeb51b0e5,0x20200b0585a5502f,0x610012921ed59900,0xf9c3443022022677,0x2202f541]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_1 : List (List Nat) := [[w0,w8,w3,w122,w27,w55],[w0,w8,w3,w27,w82],[w0,w8,w3,w27,w83],[w47,w36,w0,w8,w3,w55],[w47,w7,w0,w3,w27,w55],[w0,w8,w3,w84,w27,w55],[w7,w36,w0,w3,w27,w55],[w36,w0,w8,w3,w88,w55],[w0,w8,w3,w127,w27,w55],[w154,w0,w8,w3,w27,w69],[w154,w0,w3,w6,w27,w55],[w0,w3,w6,w27,w55,w69],[w65,w0,w8,w3,w27,w69],[w86,w0,w8,w3,w27,w55],[w0,w8,w3,w54,w55],[w73,w0,w8,w3,w55],[w0,w8,w3,w132,w27,w55],[w155,w115,w0,w8,w3,w27],[w155,w0,w3,w6,w27,w55],[w0,w8,w3,w52,w27,w55],[w115,w0,w3,w6,w27,w55],[w115,w0,w8,w3,w27,w116],[w0,w3,w6,w27,w55,w116],[w65,w0,w3,w6,w27,w55],[w7,w0,w3,w27,w88,w55],[w7,w121,w0,w3,w27,w55],[w0,w8,w3,w160,w27,w55],[w161,w0,w8,w3,w27,w55],[w56,w0,w8,w3,w27,w55],[w89,w0,w8,w3,w27,w55],[w0,w162,w8,w3,w27,w55],[w163,w0,w8,w3,w27,w55],[w0,w8,w3,w27,w164],[w0,w8,w3,w27,w165],[w0,w90,w8,w3,w27,w55],[w91,w0,w8,w3,w27,w55],[w0,w8,w3,w166,w27,w55],[w167,w0,w8,w3,w27,w55],[w92,w0,w8,w3,w27,w55],[w61,w0,w8,w3,w27,w55],[w0,w168,w8,w3,w27,w55],[w169,w0,w8,w3,w27,w55],[w0,w8,w3,w170,w55],[w0,w8,w3,w171,w55],[w0,w93,w8,w3,w27,w55],[w94,w0,w8,w3,w27,w55],[w0,w8,w3,w27,w76,w55],[w8,w3,w27,w76,w55],[w108,w0,w8,w3,w27,w55],[w108,w8,w3,w27,w55],[w0,w8,w3,w27,w77,w55],[w0,w8,w27,w77,w55],[w172,w0,w8,w27,w55],[w173,w0,w8,w3,w27,w55],[w174,w0,w8,w3,w27,w55],[w175,w0,w8,w3,w27,w55]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_6_1 : LevelN true s31_T 6 s31_d_6_1 := levelStep_fast (nl := 136) (nx := s31_x_5) (decHints s31_P 1484 [0x12f5e3f210100b0b,0x2201e276f3f67576,0xb50b50b22b34430,0x1e51e41e251f0b0d,0x421e41e21e41e258,0xf0b1d0b50b50b1e2,0x1e25a1e53e31e261,0xe1f02e21e31e21e3,0x90e0200e2e3f2200,0xb5665504f4b56fd5,0xaa55881e51512f11,0xac5f4febeb5fd1e5,0x1b7614f1b212171f,0x31e0991e07675f67,0xb61b685f1b4b6344,0xa1b1b11b14f11e51,0x201b22f5fd51ba88,0x22f520b902010e0,0xf332f14140b0b990,0xb3376a6795f76a42,0x34331130220332b2,0x352f4393332f880e,0xa1a42f1881e483b3,0xa1b55a24f3ba0e7a,0xf10f3ba88a883ba,0x18100f1e8a0e83b1,0x878734f8cc8cc62f,0x88585851b81b8dc7,0xf3399439343830b3,0x314472f491144800,0x2044677a5f766813,0x4862f81fbc144102,0x91fc0f3ddb1e8494,0x1e00e81b881e43e0,0xe072f2e41e01e484,0xd0f4d6c1e500fe21,0xb5e4581e51e493f,0x76854f44f413130b,0xf34144102201e476,0x3b4394444f843352,0x583b7781854f1a88,0xe83b883bdc881b5,0x64fa4141a1f6d83b,0x32b2b337676aa74f,0xa1882b3311302203,0x20f77a11aa74f64f,0x2f0e83b80ea1b55a,0x93114305fa20faa8,0x9339948882f40b43,0x184f883b82f8dd14,0x6768f6f8181e1dc8,0xa94fa115851b8dc7,0xf111b55a6776183b,0x2fa07fa118181a00,0x2f517d76764b5159,0xb5150e1b4f55a4f2,0x7676585a517f0e1e,0xd4f1bc4f1b1b4b15,0x11511beda88a0e15,0x67611991e011eb1b,0x60034432e0112127,0x1134431e02112677,0x1677622110b900,0xb40f344300b1e201,0x60e22ba4f50b0e20,0x220100166b5f0e75,0xb4f522e0f8d34430,0x2001106776221122,0x6776221211344302,0x2211344302200110,0xe11e41e21e11e511,0x1e21e11e21e41e23,0x23e11e31e21e11e5,0x20e130e12e21e31e,0xf0f50f1b1b001e,0x4431e01221677699,0xb0e70b600c4f1b3,0x40b32e00b0122166,0xba2f1b0b330b0e,0xe190d4f1b0b9000b,0x1a3767611332b2b1,0x16776111e302203e,0x30b2b111e302201e,0x1660b0e70b644113,0xf30b0e1430220133,0x764483b0b0e40bb2,0xf31130220133167,0x41e149884f4401f6,0x344302201e167764,0x201e167761e14811,0x11e5114411344302,0xe41e23e11e41e21e,0x1e11e81e21e11e21,0xe4841e03e11e41e0,0xfaa331e03e13e01,0x5f766a332b2b11f7,0x133102201441677c,0x4416776332b3a94f,0xba110e30b102201,0x3b330b30b2b0bc2f,0xe0b1f21f23f8c2ea,0x6a1b1e30e02b02b0,0x9d5f19d102b93767,0xea1baa23322b3e03,0x2b00391e31ea1e00,0x316f06ff5fe5f0e0,0x1e31e02b2e00e393,0x1e010b26f1677600,0xba0ba0b220e30b2,0x930b31e0c1f0ba0f,0x6f0ba0ba0ba1b0e3,0xa0e39331e046f0b3,0x31e01e31e00ea1ba,0xb3f31fb0fec1e01e,0xb1baa3956f0b9d0b,0x3e076a671b761ea1,0x1e01ea21121e01e3,0x393396f86f76f66f,0x1e30ea1baa1e00e,0xe10e01007e11e35e,0x1e31e01e31e01ea3,0xba6f16776221e039,0x8544223003022010,0x1adb6f167760e24,0xb228544223003022,0x677576680badc6f0,0x4422851001022022,0x2242]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6 : List (List Nat) := (s31_d_6_0 ++ s31_d_6_1)
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := (LevelN_append s31_l_6_0 s31_l_6_1)
def s31_x_6 := toC16 s31_d_6
theorem s31_n_6 : 136 = s31_d_6.length := by decide +kernel
def s31_d_7 : List (List Nat) := [[w11,w0,w8,w3,w27,w55],[w0,w8,w3,w18,w27,w55],[w12,w0,w8,w3,w27,w55],[w21,w0,w8,w3,w27,w55],[w49,w0,w8,w3,w27,w55],[w0,w8,w3,w27,w35,w55],[w47,w0,w8,w3,w27,w55],[w36,w0,w8,w3,w27,w55],[w154,w0,w8,w3,w27,w55],[w0,w8,w3,w27,w55,w69],[w155,w0,w8,w3,w27,w55],[w115,w0,w8,w3,w27,w55],[w0,w3,w6,w27,w55],[w7,w0,w3,w27,w55],[w0,w8,w28,w3,w27,w55],[w0,w8,w3,w27,w88,w55],[w176,w0,w8,w3,w27,w55],[w121,w0,w8,w3,w27,w55],[w0,w8,w177,w3,w27,w55],[w0,w8,w3,w27,w55,w116],[w178,w0,w8,w3,w27,w55],[w65,w0,w8,w3,w27,w55],[w0,w8,w3,w150,w27,w55],[w0,w8,w3,w27,w55,w151],[w152,w0,w8,w3,w27,w55],[w153,w0,w8,w3,w27,w55]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_7 : LevelN true s31_T 7 s31_d_7 := levelStep_fast (nl := 136) (nx := s31_x_6) (decHints s31_P 1627 [0x661171771161bb11,0x1c011210c21101e1,0x4b0b4c31e13c41e1,0xb5c0b2e1cb13b0b,0xbab3e1fb0b6c0bdb,0x5e14bab4bab4bab4,0xb5b5b6b30fec8c7c,0xfc9c2e12c9b1cb16,0xd5b13dbc2dac1d0d,0xb66b75b66b15d6b4,0x6b5b6b5b6b5b6b75,0xf17d16d12cbb9b5b,0xb2f2a2f050f8d140,0xd2f4c2f370f060f2,0x3ff2f80fe2f335f4,0x63b70b73b60b0e10,0xb245f00b90f2c9b,0xf40b413f30b055f2,0xc9b113b0b3b0b323,0xb9d0bb0f0b1a0f12,0x8bad3b143f0b33f0,0x3b8b3b8b3b8b153f,0xf1cd1bd163f13b8b,0xf11f0fe0fddd0fc0,0xe166117177116190,0x30e140e101212101,0xf1a0f2e17b4b4b7b,0x3f31f21f73f11f01,0x7b4b7b3e151f41f8,0x61f5e14b7b4b7b4b,0x706020091f81f71f,0xe010e093f0e06070,0xc0b1b0b50b30e043,0x90b2e0a1f001f0b9,0xe05a3f1b1b51b90b,0x592e01e91e059591,0xa1f011fb0ffc5c1e,0x1e52b1e92b2e0220,0x7262726202205b1f,0x2e212c1f00e201e5,0x20200e22b992bb3f,0x722620e02240e232,0xe265f0e26622727,0xbd3f31e2c3f44e21,0x73f0b0d0b50b50,0x2b90b990b0d1f022,0x201e502205e1f1e5,0x22022b02b992b02,0xe066007077006020,0x30e043e010e0f1f0,0x21f9d1ddb1b551b,0x1b1b51b1e90d1f2e,0x2f0059591e05ed,0x733634331e01e90e,0xe3e3f3136633737,0xba0b0e3032323031,0xb2b0b31f0bac0b80,0xa8f3fa82e312f390,0xe392b2b91e398a9a,0xe983f33f2d6c1e85,0x8fd882e344312f33,0x4646430e4831e90e,0xf30e431e97474647,0xe49314f410e41404,0xf424042475f40430,0x647474640e30e485,0x24240410e422f414,0xbbc0b80b80b0e404,0x4433990b990b41f0,0x1e90e842f88332f3,0xe344334431e93443,0x95f3136373736340,0x80e30323230310e3,0x2b951f43f3dfb8aa,0x852fa8332f2e392b,0x2b2b93a1e398a9aa,0xd4d132b4e324f339,0xfdf3f1b551b1e71a,0xf11b1510e652f42f,0x651b51b7e762f100,0xa3f153f5d15e673e,0x34f1a88aede1fb1f,0x551ba88aa18172f1,0xe10044f0a5f0e01b,0x607070601e91e01,0x20059591e03e1706,0x1e12e01030e043e0,0xe20163f6d11e51e0,0xb64f2e254f202f00,0x220134f0e512b992,0x20101e5726272620,0xb00e22b919912e02,0x4f2e240e230e2022,0x27277226282f0e27,0x1e284f44e20e0662,0x2b02201e11e594f3,0x1e502203e12b99,0x20200e191101022,0x7060b4f0e0a4f0e,0x1b30e043e0200607,0xc1f001bd7d11b55,0x172f1b1b511e90e,0x9191012e059591e,0x4f1c4f0e18aa892e,0x1611e392b2b93e1d,0x98a93e1716161717,0x101212101e13a1e3,0x11e81e31e133e131,0x4f30e431e91cd40f,0xf81c5f2e4b5f42,0x64746434431e9188,0x3e31131199199174,0x3e12404240430e49,0x1771161e5f0e1d5f,0x1f5f21101e166117,0x1e11e841106f0112,0x4831e93e134431e9,0x1e344336e191130e,0x373736326f0e316f,0x80e1032323034336,0x92b2b91c0f8d18aa,0x1a862fa10e304f33,0x3311912b11e398a9,0x2f7c855832b2e311,0x6f036f0e061fd0fe,0x302b3e066f056f04,0x70605a81b580e393,0xe30e0a0070606070,0x1086f076f0e0391,0xe39330e02b1e096f,0x8c1e51e030022e00,0x3443022071fdd80f,0x581e5b6f2e2a6f2,0x2627262623443022,0x2e21234430220727,0x2b3e02e200300c6f,0xe0607070602b0e0,0xec855822e010e02b,0xe431e081fe0ff2f,0x4831e05881b582b3,0x3e02b30e431e030e,0x272726290e290e23,0x50e00e210e290e26,0x9091ff0f03f30f1e,0xe205a1e51e300e2,0x1e3900e201e350,0x30022]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_x_7 := toC16 s31_d_7
theorem s31_n_7 : 26 = s31_d_7.length := rfl
def s31_d_8 : List (List Nat) := [[w0,w8,w3,w27,w55]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_8 : LevelN true s31_T 8 s31_d_8 := levelStep_fast (nl := 26) (nx := s31_x_7) (decHints s31_P 42 [0xcb4c3c1c0cbb6776,0xec768c7cfb6cdb5c,0xc9b76767676730f6,0xdbc2dac1d0dfc9c2,0x5d4d3]) s31_cfg s31_l_7 s31_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 9 := lowSearch s31_B s31_l_8 (by decide +kernel)

def s32_T : Nat := 0x585af0f0585af0f0
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,16,17),(1,25,27),(2,0,4),(3,17,25),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s32_B s11_B s11_L (by decide +kernel)
def s32_Z : List SliceD := [(0xffff0000ffff0000,5,[0,1,2,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[4,5,6,7,12,13,14,15,17,19,20,22,27,28,30],[0,1,2,3,8,9,10,11,16,18,21,23,24,25,26,29,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [0x10,0x20,0x40,0x80,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x400000,0x8000000,0x10000000,0x40000000]
def s32_QM : List Nat := [0x1,0x2,0x4,0x8,0x100,0x200,0x400,0x800,0x10000,0x40000,0x200000,0x800000,0x1000000,0x2000000,0x4000000,0x20000000,0x80000000]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_5 : List (List Nat) := [[w0,w8,w3,w27,w55]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [0x4fe0]) s32_cfg (LevelN_nil true s32_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T : Nat := 0x5e00f0005e00f0
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,16,17),(1,16,18),(2,0,4),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (0xff00ff00ff00ff,6,[0,1,2,4],false) := mkSlice (w := 0) s33_B s22_B s22_L (by decide +kernel)
def s33_Z : List SliceD := [(0xff00ff00ff00ff,6,[0,1,2,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[4,5,6,7,17,18,19,20,22],[0,1,2,3,8,9,10,11,12,13,14,15,16,21,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [0x10,0x20,0x40,0x80,0x20000,0x40000,0x80000,0x100000,0x400000]
def s33_QM : List Nat := [0x1,0x2,0x4,0x8,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x200000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_6 : List (List Nat) := [[w0,w8,w3,w27,w55]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [0x26fe0]) s33_cfg (LevelN_nil true s33_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 7 := lowSearch s33_B s33_l_6 (by decide +kernel)

def s34_T : Nat := 0x5e5af0f05e5af0f0
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,16,17),(1,24,26),(2,0,4),(3,18,26),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (0xff00ff00ff00ff00,6,[0,1,2,4],false) := mkSlice (w := 8) s34_B s22_B s22_L (by decide +kernel)
def s34_Z : List SliceD := [(0xff00ff00ff00ff00,6,[0,1,2,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[4,5,6,7,12,13,14,15,17,19,20,22,25,26,27,28,30],[0,1,2,3,8,9,10,11,16,18,21,23,24,29,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [0x10,0x20,0x40,0x80,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x400000,0x2000000,0x4000000,0x8000000,0x10000000,0x40000000]
def s34_QM : List Nat := [0x1,0x2,0x4,0x8,0x100,0x200,0x400,0x800,0x10000,0x40000,0x200000,0x800000,0x1000000,0x20000000,0x80000000]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_6 : List (List Nat) := [[w0,w8,w3,w27,w55]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [0x29fe0]) s34_cfg (LevelN_nil true s34_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 7 := lowSearch s34_B s34_l_6 (by decide +kernel)

def s35_T : Nat := 0x5800f0005800f0
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,0,4),(3,4,12),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s35_B s14_B s14_L (by decide +kernel)
def s35_Z : List SliceD := [(0xffff0000ffff0000,5,[0,1,2,3],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[4,5,6,7,19,20,22],[0,1,2,3,8,9,10,11,12,13,14,15,16,17,18,21,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [0x10,0x20,0x40,0x80,0x80000,0x100000,0x400000]
def s35_QM : List Nat := [0x1,0x2,0x4,0x8,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x200000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_5 : List (List Nat) := [[w0,w8,w3,w27,w55]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [0x1fe0]) s35_cfg (LevelN_nil true s35_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 6 := lowSearch s35_B s35_l_5 (by decide +kernel)

def s36_T : Nat := 0xe8a00000e8a0000
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,16,17),(1,21,23),(2,17,21),(3,18,26),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s36_B s15_B s15_L (by decide +kernel)
def s36_Z : List SliceD := [(0xffff0000ffff0000,5,[0,1,2,3],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[17,19,23,25,26,27],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,20,21,22,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [0x20000,0x80000,0x800000,0x2000000,0x4000000,0x8000000]
def s36_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 67108863 6 26 67108864 (ofL [4503599694479361,17592186306560,1024]) (ofL [1152921504606846975,1152921504606846975,68719476735]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_5 : List (List Nat) := [[w0,w8,w3,w27,w55]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [0x7e0]) s36_cfg (LevelN_nil true s36_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 6 := lowSearch s36_B s36_l_5 (by decide +kernel)

def s37_T : Nat := 0x6460ccc06460ccc
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,10,14),(3,6,14),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s37_B s16_B s16_L (by decide +kernel)
def s37_Z : List SliceD := [(0xffff0000ffff0000,6,[0,1,2,3],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[2,3,6,7,10,11,17,18,22,25,26],[0,1,4,5,8,9,12,13,14,15,16,19,20,21,23,24,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [0x4,0x8,0x40,0x80,0x400,0x800,0x20000,0x40000,0x400000,0x2000000,0x4000000]
def s37_QM : List Nat := [0x1,0x2,0x10,0x20,0x100,0x200,0x1000,0x2000,0x4000,0x8000,0x10000,0x80000,0x100000,0x200000,0x800000,0x1000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_6 : List (List Nat) := [[w0,w8,w3,w27,w55]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_6 : LevelN true s37_T 6 s37_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 2 [0x1ffe0]) s37_cfg (LevelN_nil true s37_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 7 := lowSearch s37_B s37_l_6 (by decide +kernel)

def s38_T : Nat := 0x7660ccc07660ccc
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,10,14),(3,6,14),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s38_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_1 : SliceProp true s38_R s38_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false) := mkSlice (w := 0) s38_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_2 : SliceProp true s38_R s38_T (0xff00ff00ff00ff00,5,[0,1,2,4],false) := mkSlice (w := 8) s38_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_3 : SliceProp true s38_R s38_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false) := mkSlice (w := 4) s38_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_4 : SliceProp true s38_R s38_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false) := mkSlice (w := 1) s38_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_5 : SliceProp true s38_R s38_T (0x5555555555555555,4,[1,2,3,4],false) := mkSlice (w := 0) s38_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_6 : SliceProp true s38_R s38_T (0xf0f00000f0f00000,4,[0,1,3],false) := mkSlice (w := 20) s38_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_7 : SliceProp true s38_R s38_T (0xa0a0a0a0a0a0a0a0,4,[1,3,4],false) := mkSlice (w := 5) s38_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_8 : SliceProp true s38_R s38_T (0xf000f000f000f,4,[0,1,4],false) := mkSlice (w := 0) s38_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_9 : SliceProp true s38_R s38_T (0xaa00aa00aa00aa00,4,[1,2,4],false) := mkSlice (w := 9) s38_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_10 : SliceProp true s38_R s38_T (0x3333000033330000,3,[0,2,3],false) := mkSlice (w := 16) s38_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_11 : SliceProp true s38_R s38_T (0x5555000055550000,3,[1,2,3],false) := mkSlice (w := 16) s38_B s5_B s5_L (by decide +kernel)
def s38_Z : List SliceD := [(0xffff0000ffff0000,6,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0x5555555555555555,4,[1,2,3,4],false),(0xf0f00000f0f00000,4,[0,1,3],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4],false),(0xf000f000f000f,4,[0,1,4],false),(0xaa00aa00aa00aa00,4,[1,2,4],false),(0x3333000033330000,3,[0,2,3],false),(0x5555000055550000,3,[1,2,3],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_11
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[2,3,6,7,10,11,17,18,21,22,24,25,26],[0,1,4,5,8,9,12,13,14,15,16,19,20,23,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [0x4,0x8,0x40,0x80,0x400,0x800,0x20000,0x40000,0x200000,0x400000,0x1000000,0x2000000,0x4000000]
def s38_QM : List Nat := [0x1,0x2,0x10,0x20,0x100,0x200,0x1000,0x2000,0x4000,0x8000,0x10000,0x80000,0x100000,0x800000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 12 12 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0,1,2,4,3,5,6,7,8,9,10,11,12,13,14]]
def s38_d_6 : List (List Nat) := [[w4,w0,w8,w3,w27,w55],[w5,w0,w8,w3,w27,w55],[w121,w0,w8,w27,w55]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s38_l_6 : LevelN true s38_T 6 s38_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 65 [0xa005822514410e35,0x410e357935533533,0x50e350b005822514,0x21e71e40e15e4793,0x1e21e61e23e61e]) s38_cfg (LevelN_nil true s38_T 5) rfl rfl (by decide +kernel)
def s38_x_6 := toC16 s38_d_6
theorem s38_n_6 : 3 = s38_d_6.length := rfl
def s38_d_7 : List (List Nat) := [[w0,w8,w3,w27,w55]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s38_l_7 : LevelN true s38_T 7 s38_d_7 := levelStep_fast (nl := 3) (nx := s38_x_6) (decHints s38_P 25 [0x3e032281e132b31b,0x3b2e11e082281e1,0x5e]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 8 := lowSearch s38_B s38_l_7 (by decide +kernel)

def s39_T : Nat := 0xecc0ccc0ecc0ccc
def s39_R : List Nat := [0,1,2,3,4]
def s39_E : List (Nat × Nat × Nat) := [(0,24,25),(1,0,2),(2,10,14),(3,6,14),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (0xffff0000ffff0000,4,[0,1,2,3],false) := mkSlice (w := 16) s39_B s18_B s18_L (by decide +kernel)
def s39_Z : List SliceD := [(0xffff0000ffff0000,4,[0,1,2,3],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[2,3,6,7,10,11,18,19,22,23,25,26,27],[0,1,4,5,8,9,12,13,14,15,16,17,20,21,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [0x4,0x8,0x40,0x80,0x400,0x800,0x40000,0x80000,0x400000,0x800000,0x2000000,0x4000000,0x8000000]
def s39_QM : List Nat := [0x1,0x2,0x10,0x20,0x100,0x200,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x100000,0x200000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0]]
def s39_d_4 : List (List Nat) := [[w0,w8,w3,w27,w55]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s39_l_4 : LevelN true s39_T 4 s39_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 1 [0x0]) s39_cfg (LevelN_nil true s39_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 5 := lowSearch s39_B s39_l_4 (by decide +kernel)

def s40_T : Nat := 0x3230ccc03230ccc
def s40_R : List Nat := [0,1,2,3,4]
def s40_E : List (Nat × Nat × Nat) := [(0,20,21),(1,0,2),(2,10,14),(3,6,14),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (0x5555555555555555,6,[1,2,3,4],false) := mkSlice (w := 0) s40_B s28_B s28_L (by decide +kernel)
def s40_Z : List SliceD := [(0x5555555555555555,6,[1,2,3,4],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[2,3,6,7,10,11,16,17,21,24,25],[0,1,4,5,8,9,12,13,14,15,18,19,20,22,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [0x4,0x8,0x40,0x80,0x400,0x800,0x10000,0x20000,0x200000,0x1000000,0x2000000]
def s40_QM : List Nat := [0x1,0x2,0x10,0x20,0x100,0x200,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x100000,0x400000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0]]
def s40_d_6 : List (List Nat) := [[w0,w8,w3,w27,w55]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s40_l_6 : LevelN true s40_T 6 s40_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 2 [0x20fe0]) s40_cfg (LevelN_nil true s40_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 7 := lowSearch s40_B s40_l_6 (by decide +kernel)

def stop_T : Nat := 0x5e585a00f0f0f0
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,32,33),(1,41,43),(2,0,4),(3,20,28),(4,12,28),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (0xffffffff00000000,9,[0,1,2,3,4],false) := mkSlice (w := 32) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (0xcccccccccccccccc,8,[0,2,3,4,5],false) := mkSlice (w := 2) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (0xff00ff00ff00ff,7,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (0x3333333333333333,7,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (0xffff0000ffff0000,7,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4,5],false) := mkSlice (w := 1) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (0xffff0000ffff,6,[0,1,2,3,5],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (0xff00ff00ff00ff00,6,[0,1,2,4,5],false) := mkSlice (w := 8) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (0x3333333300000000,6,[0,2,3,4],false) := mkSlice (w := 32) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (0x2222222222222222,6,[2,3,4,5],false) := mkSlice (w := 1) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (0xcc00cc00cc00cc,6,[0,2,4,5],false) := mkSlice (w := 2) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (0xcccccccc00000000,6,[0,2,3,4],false) := mkSlice (w := 34) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (0xff000000ff0000,6,[0,1,2,5],false) := mkSlice (w := 16) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (0x5555555555555555,5,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (0xffff00000000,5,[0,1,2,3],false) := mkSlice (w := 32) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (0xffff000000000000,5,[0,1,2,3],false) := mkSlice (w := 48) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (0xff00ff00000000,5,[0,1,2,4],false) := mkSlice (w := 32) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (0xcc00cc00cc00cc00,5,[0,2,4,5],false) := mkSlice (w := 10) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (0xaa00aa00aa00aa00,5,[1,2,4,5],false) := mkSlice (w := 9) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (0xff000000ff00,5,[0,1,2,5],false) := mkSlice (w := 8) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (0x333300003333,5,[0,2,3,5],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (0xaaaa0000aaaa,5,[1,2,3,5],false) := mkSlice (w := 1) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (0xff00ff0000000000,5,[0,1,2,4],false) := mkSlice (w := 40) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (0x8888888888888888,5,[2,3,4,5],false) := mkSlice (w := 3) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (0xf0f0f0f00000000,5,[0,1,3,4],false) := mkSlice (w := 32) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (0x3333000033330000,5,[0,2,3,5],false) := mkSlice (w := 16) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (0xcccc0000cccc0000,5,[0,2,3,5],false) := mkSlice (w := 18) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (0x5555555500000000,4,[1,2,3,4],false) := mkSlice (w := 32) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (0x4444444444444444,4,[2,3,4,5],false) := mkSlice (w := 2) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c,4,[0,3,4,5],false) := mkSlice (w := 2) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (0xcc000000cc,4,[0,2,5],false) := mkSlice (w := 2) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (0xcc000000cc00,4,[0,2,5],false) := mkSlice (w := 10) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (0xaa000000aa00,4,[1,2,5],false) := mkSlice (w := 9) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (0x8800880088008800,4,[2,4,5],false) := mkSlice (w := 11) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (0xff000000000000,4,[0,1,2],false) := mkSlice (w := 48) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (0x222200002222,4,[2,3,5],false) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (0x3333000000000000,4,[0,2,3],false) := mkSlice (w := 48) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (0x333300000000,4,[0,2,3],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (0xcc00cc00000000,4,[0,2,4],false) := mkSlice (w := 34) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (0x33000000330000,4,[0,2,5],false) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (0xcc000000cc0000,4,[0,2,5],false) := mkSlice (w := 18) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (0xff0000000000,4,[0,1,2],false) := mkSlice (w := 40) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (0x2222000022220000,4,[2,3,5],false) := mkSlice (w := 17) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (0xcc00cc0000000000,4,[0,2,4],false) := mkSlice (w := 42) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (0x8888000088880000,4,[2,3,5],false) := mkSlice (w := 19) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (0x3300000033,4,[0,2,5],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (0x4444444400000000,3,[2,3,4],false) := mkSlice (w := 34) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (0xc0c0c0c00000000,3,[0,3,4],false) := mkSlice (w := 34) stop_B s5_B s5_L (by decide +kernel)
def stop_Z : List SliceD := [(0xffffffff00000000,9,[0,1,2,3,4],false),(0xcccccccccccccccc,8,[0,2,3,4,5],false),(0xff00ff00ff00ff,7,[0,1,2,4,5],false),(0x3333333333333333,7,[0,2,3,4,5],false),(0xffff0000ffff0000,7,[0,1,2,3,5],false),(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4,5],false),(0xffff0000ffff,6,[0,1,2,3,5],false),(0xff00ff00ff00ff00,6,[0,1,2,4,5],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4,5],false),(0x3333333300000000,6,[0,2,3,4],false),(0x2222222222222222,6,[2,3,4,5],false),(0xcc00cc00cc00cc,6,[0,2,4,5],false),(0xcccccccc00000000,6,[0,2,3,4],false),(0xff000000ff0000,6,[0,1,2,5],false),(0x5555555555555555,5,[1,2,3,4,5],false),(0xffff00000000,5,[0,1,2,3],false),(0xffff000000000000,5,[0,1,2,3],false),(0xff00ff00000000,5,[0,1,2,4],false),(0xcc00cc00cc00cc00,5,[0,2,4,5],false),(0xaa00aa00aa00aa00,5,[1,2,4,5],false),(0xff000000ff00,5,[0,1,2,5],false),(0x333300003333,5,[0,2,3,5],false),(0xaaaa0000aaaa,5,[1,2,3,5],false),(0xff00ff0000000000,5,[0,1,2,4],false),(0x8888888888888888,5,[2,3,4,5],false),(0xf0f0f0f00000000,5,[0,1,3,4],false),(0x3333000033330000,5,[0,2,3,5],false),(0xcccc0000cccc0000,5,[0,2,3,5],false),(0x5555555500000000,4,[1,2,3,4],false),(0x4444444444444444,4,[2,3,4,5],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4,5],false),(0xcc000000cc,4,[0,2,5],false),(0xcc000000cc00,4,[0,2,5],false),(0xaa000000aa00,4,[1,2,5],false),(0x8800880088008800,4,[2,4,5],false),(0xff000000000000,4,[0,1,2],false),(0x222200002222,4,[2,3,5],false),(0x3333000000000000,4,[0,2,3],false),(0x333300000000,4,[0,2,3],false),(0xcc00cc00000000,4,[0,2,4],false),(0x33000000330000,4,[0,2,5],false),(0xcc000000cc0000,4,[0,2,5],false),(0xff0000000000,4,[0,1,2],false),(0x2222000022220000,4,[2,3,5],false),(0xcc00cc0000000000,4,[0,2,4],false),(0x8888000088880000,4,[2,3,5],false),(0x3300000033,4,[0,2,5],false),(0x4444444400000000,3,[2,3,4],false),(0xc0c0c0c00000000,3,[0,3,4],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_39
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_40
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_41
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_42
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_43
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_44
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_45
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_46
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_47
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_48
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(1,[(2,0,1)]),(2,[(0,0,2)]),(2,[(2,0,2)]),(0,[(2,0,2)]),(1,[(0,0,1)]),(11,[(0,0,1)]),(33,[(2,0,1)]),(13,[(0,0,2)]),(0,[(0,0,2)]),(10,[(3,0,1)]),(0,[(0,3,4),(0,0,2)]),(0,[(0,3,4),(1,5,2),(0,0,2)]),(0,[(1,3,4),(0,0,2)]),(0,[(2,3,4),(0,0,2)]),(0,[(3,3,4),(0,0,2)]),(0,[(1,0,2)]),(0,[(1,0,2),(1,1,2)]),(2,[(1,0,2)]),(2,[(3,0,2)]),(0,[(3,2,3),(3,5,0),(1,0,2)]),(0,[(2,0,3),(1,5,2)]),(0,[(1,0,2),(3,2,3)]),(13,[(2,0,2)]),(9,[(2,0,1)]),(11,[(2,0,1)]),(0,[(1,1,2),(2,0,2)]),(0,[(2,1,2),(2,0,2)]),(0,[(1,2,3),(2,0,2)]),(0,[(3,2,3),(2,0,2)]),(0,[(1,2,4),(2,0,2)]),(0,[(3,2,4),(2,0,2)]),(0,[(0,3,4),(2,0,2)]),(0,[(0,3,4),(1,5,2),(2,0,2)]),(0,[(1,3,4),(2,0,2)]),(0,[(2,3,4),(2,0,2)]),(0,[(3,3,4),(2,0,2)]),(0,[(3,0,2)]),(0,[(2,0,3)]),(0,[(0,0,3),(1,5,2)]),(0,[(0,0,3),(1,5,2),(2,1,2)]),(0,[(0,0,3)]),(0,[(0,0,3),(2,1,2)]),(0,[(1,0,3)]),(0,[(1,0,3),(2,5,2)]),(10,[(1,0,1)]),(10,[(0,0,1)]),(0,[(2,0,3),(1,5,2),(2,1,2)]),(36,[(3,0,1)]),(13,[(1,0,2)]),(0,[(2,0,3),(3,5,4)]),(0,[(2,0,3),(1,5,4)]),(10,[(3,1,3)]),(37,[(2,0,2)]),(36,[(3,1,2)]),(40,[(0,0,2)]),(36,[(0,1,2)]),(0,[(2,1,2),(2,0,3)]),(1,[(3,2,3)]),(0,[(3,0,3),(1,5,2)]),(0,[(3,0,3)]),(0,[(3,0,3),(0,0,2)]),(0,[(3,0,3),(2,0,2)]),(10,[(0,0,3)]),(10,[(3,0,3)]),(0,[(0,0,4),(1,5,2)]),(0,[(0,0,4)]),(0,[(0,0,4),(1,1,2)]),(0,[(1,0,4)]),(0,[(1,1,2),(1,0,4)]),(0,[(1,0,4),(2,5,2),(1,1,2)]),(0,[(1,0,4),(2,5,2)]),(0,[(1,0,4),(0,5,3)]),(0,[(1,0,4),(2,5,3)]),(31,[(0,0,2)]),(0,[(2,0,4),(1,5,2)]),(0,[(2,0,4),(1,5,2),(1,1,2)]),(0,[(2,0,4)]),(0,[(1,1,2),(2,0,4)]),(0,[(3,0,4),(1,5,2)]),(0,[(3,0,4),(1,5,2),(1,1,2)]),(0,[(3,0,4)]),(0,[(1,1,2),(3,0,4)]),(0,[(2,1,2)]),(0,[(1,2,3),(2,1,2)]),(0,[(1,1,2)]),(0,[(1,1,2),(1,2,4)]),(0,[(1,1,2),(3,2,4)]),(0,[(1,2,3),(0,5,0),(2,1,2)]),(0,[(0,3,4),(1,2,3),(2,1,2)]),(0,[(3,2,3),(2,1,2)]),(0,[(3,2,3),(3,5,0),(2,1,2)]),(0,[(0,2,3),(3,5,0)]),(0,[(0,2,3)]),(0,[(2,2,3)]),(0,[(1,2,3),(0,5,0)]),(0,[(1,2,3)]),(0,[(2,2,3),(3,5,0)]),(0,[(2,2,3),(3,5,4)]),(0,[(2,2,3),(1,5,4)]),(0,[(3,2,3),(3,5,0)]),(0,[(3,2,3)]),(0,[(0,2,4),(3,5,0)]),(0,[(0,2,4)]),(0,[(3,2,4)]),(0,[(1,2,4),(0,5,0)]),(0,[(1,2,4)]),(0,[(2,2,4),(3,5,0)]),(0,[(2,2,4),(1,5,3)]),(0,[(2,2,4),(3,5,3)]),(0,[(2,2,4)]),(0,[(3,2,4),(3,5,0)]),(0,[(0,3,4),(1,5,0)]),(0,[(0,3,4),(3,5,0)]),(0,[(0,3,4)]),(0,[(0,3,4),(1,5,2)]),(0,[(0,3,4),(3,5,2)]),(0,[(1,3,4),(0,5,0)]),(0,[(1,3,4)]),(0,[(1,3,4),(2,5,2)]),(0,[(2,3,4)]),(0,[(3,3,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,5,6,7,12,13,14,15,20,21,22,23,33,35,36,38,43,44,46,49,50,51,52,54],[0,1,2,3,8,9,10,11,16,17,18,19,24,25,26,27,28,29,30,31,32,34,37,39,40,41,42,45,47,48,53,55,56,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [0x10,0x20,0x40,0x80,0x1000,0x2000,0x4000,0x8000,0x100000,0x200000,0x400000,0x800000,0x200000000,0x800000000,0x1000000000,0x4000000000,0x80000000000,0x100000000000,0x400000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x40000000000000]
def stop_QM : List Nat := [0x1,0x2,0x4,0x8,0x100,0x200,0x400,0x800,0x10000,0x20000,0x40000,0x80000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x100000000,0x400000000,0x2000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x200000000000,0x800000000000,0x1000000000000,0x20000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 170 170 1099511627775 24 40 1099511627776 (ofL [1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[8,10,7,6,11,2,3,4,5,18,13,21,19,14,9,25],[15,1,20,22,26,31,24,27,34,0,36,23,43,16,17,29],[32,33,40,44,28,37,38,30,58,51,42,49,45,12,39,52],[71,54,73,35,163,69,175,178,174,56,53,57,131,98,132,146],[171,172,176,48,185,188,198,66,86,114,142,144,151,152,177,179],[187,197,199,202,46,161,133,173,194,195,200,107,119,50,64,162],[169,170,184,186,189,190,192,196,201,218,96,307,75,92,127,125],[149,154,166,168,47,180,191,193,203,215,224,235,240,250,255,259],[262,278,291,99,148,89,141,158,72,181,128,204,205,216,217,229],[233,234,236,94,238,97,252,117,271,282,295,300,305,306,74,77],[105,116,348,370,164,167,101,182,183,118,206,207,208,209,211,214],[221,228,230,231,237,239,241,242,245,246,251,261,112,263,268,269],[270,283,285,293,298,308,76,79,85,87,90,108,123,126,130,135],[357,138,140,143,380,147,156,157,159,91,129,60,81,124,55,210],[212,213,219,220,222,223,225,95,247,249,253,254,257,258,111,260],[265,266,267,272,273,274,275,276,139,287,288,290,292,294,296,297],[299,301,302,303,304,309,59,61,227,232,78]]
def stop_d_5 : List (List Nat) := [[w179,w180,w8,w3,w27,w55],[w179,w181,w8,w3,w27,w55],[w7,w0,w3,w182,w55,w183],[w184,w0,w3,w182,w55,w183],[w180,w8,w3,w185,w113,w55],[w114,w180,w8,w3,w185,w55],[w12,w180,w8,w3,w113,w186],[w187,w180,w8,w3,w27,w55],[w181,w187,w8,w3,w27,w55],[w188,w0,w3,w189,w27,w55],[w123,w188,w180,w3,w27,w55],[w190,w0,w3,w191,w27,w55],[w192,w180,w3,w27,w55],[w193,w0,w194,w3,w195,w55],[w196,w130,w180,w3,w27,w55],[w196,w180,w3,w66,w27,w55],[w180,w3,w197,w27,w55],[w196,w0,w3,w197,w27,w55],[w198,w0,w3,w197,w27,w55],[w198,w0,w3,w199,w27,w55],[w86,w180,w3,w199,w27,w55],[w131,w198,w180,w3,w27,w55],[w200,w198,w180,w3,w27,w55],[w180,w3,w132,w201,w27,w55],[w202,w180,w8,w27,w77,w55],[w180,w8,w27,w77,w203,w55],[w204,w0,w8,w205,w27,w55],[w206,w181,w207,w3,w27,w55],[w181,w207,w3,w208,w27,w55],[w204,w181,w8,w208,w27,w55],[w209,w181,w207,w3,w27,w55],[w181,w207,w205,w3,w27,w55],[w204,w181,w8,w205,w27,w55]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 36 [0xfb6f2d2d6b3bfb3b,0xbdb3b3b8c660dfb6,0x3b3b13bdbdb3b3bd,0x5b8d3cfcfb3dfbac,0xfb3d5b8dfc3c]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 33 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w12,w11,w8,w3,w113,w55,w183],[w114,w12,w11,w8,w3,w55,w183],[w11,w8,w3,w27,w117,w55,w183],[w12,w8,w3,w27,w75,w55,w183],[w12,w11,w8,w27,w77,w55,w183],[w210,w12,w11,w8,w3,w27,w55],[w211,w68,w8,w3,w27,w55,w183],[w68,w212,w8,w3,w27,w55,w183],[w142,w8,w3,w27,w75,w55,w183],[w180,w8,w3,w27,w75,w55,w183],[w0,w8,w3,w27,w213,w55,w183],[w179,w0,w8,w3,w27,w55,w183],[w214,w0,w8,w27,w77,w55,w183],[w215,w0,w8,w27,w77,w55,w183],[w142,w11,w8,w27,w77,w55,w183],[w206,w210,w0,w8,w3,w27,w55],[w179,w210,w0,w8,w3,w27,w55],[w181,w210,w11,w8,w3,w27,w55],[w12,w7,w91,w3,w27,w55,w183],[w0,w8,w3,w182,w55,w183],[w216,w7,w0,w3,w156,w55,w183],[w12,w217,w8,w3,w27,w55,w183],[w216,w68,w8,w3,w27,w55,w183],[w216,w12,w218,w8,w3,w27,w55],[w180,w8,w3,w185,w27,w156,w55],[w0,w8,w3,w185,w27,w219,w55],[w12,w180,w220,w3,w27,w156,w55],[w7,w121,w0,w3,w156,w55,w183],[w12,w7,w56,w3,w27,w55,w183],[w221,w7,w0,w3,w157,w55,w183],[w180,w8,w3,w157,w185,w27,w55],[w222,w0,w8,w3,w185,w27,w55],[w68,w8,w3,w157,w27,w55,w183],[w12,w218,w8,w3,w157,w27,w55],[w12,w180,w220,w3,w157,w27,w55],[w12,w222,w180,w8,w3,w27,w55],[w223,w12,w180,w8,w3,w157,w55],[w0,w8,w3,w224,w27,w183],[w225,w0,w8,w3,w113,w55,w183],[w114,w225,w0,w8,w3,w55,w183],[w180,w8,w3,w185,w27,w55,w158],[w0,w8,w3,w185,w113,w55,w183],[w114,w0,w8,w3,w185,w55,w183],[w0,w8,w3,w185,w27,w55,w226],[w12,w180,w8,w3,w113,w55,w183],[w114,w12,w180,w8,w3,w55,w183],[w12,w180,w8,w3,w27,w186,w158],[w12,w180,w8,w3,w27,w55,w226],[w12,w65,w0,w8,w3,w113,w183],[w12,w0,w8,w3,w113,w186,w183],[w180,w8,w3,w159,w185,w27,w55],[w227,w0,w8,w3,w185,w27,w55],[w228,w8,w3,w27,w117,w55,w183],[w180,w8,w3,w27,w117,w55,w183],[w0,w8,w3,w27,w229,w55,w183],[w187,w0,w8,w3,w27,w55,w183],[w225,w0,w8,w27,w77,w55,w183],[w0,w8,w185,w27,w77,w55,w183],[w12,w141,w8,w27,w77,w55,w183],[w209,w210,w0,w8,w3,w27,w55],[w187,w210,w0,w8,w3,w27,w55],[w181,w210,w12,w8,w3,w27,w55],[w0,w3,w230,w62,w27,w55,w183],[w231,w0,w3,w122,w27,w55,w183],[w231,w0,w122,w27,w55,w183],[w231,w0,w232,w27,w55,w183],[w231,w0,w3,w27,w82,w183],[w231,w0,w3,w27,w83,w183],[w7,w0,w3,w122,w27,w82,w183],[w123,w0,w3,w122,w27,w82,w183],[w7,w0,w3,w122,w27,w83,w183],[w123,w0,w3,w122,w27,w83,w183],[w124,w0,w3,w122,w27,w55,w183],[w0,w3,w122,w230,w27,w55,w183],[w0,w3,w122,w233,w27,w55],[w0,w3,w122,w189,w27,w55,w183],[w123,w180,w3,w122,w27,w55,w183],[w123,w0,w3,w191,w27,w55,w183],[w123,w188,w0,w3,w27,w55,w183],[w234,w0,w232,w3,w27,w82,w183]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 33) (nx := stop_x_5) (decHints stop_P 225 [0xb3b2d5b51bb1e575,0x872566b562feb5bf,0x5b3a57b0b462f6b6,0xb3a57b0b450af40b,0xfb50f5b5b50f40b5,0xf4c1b2bbb6bfb3d,0x1b860f9c9cc1f4c6,0xc60f6b3c0c9ceb0e,0x1bb1bbeb1b1bd4f4,0xb13c1b193f9c3c0c,0xc9c4cfbfb4c8b2b1,0x2cbddd8b5b4cd4f9,0xf1cdd2cebbd2cdd,0x5b2c70f5b1cbd2c7,0xbfb5b5eb5b5b70f1,0x1f58558b31f6c2c5,0x7b5b3a51af5b3a53,0x3d45b8dfbcd5bcd5,0x2e95cdb8c6b6b66b,0x98c8c0e9cbdb0e8c,0x66b7e9abdb8c0eab,0x8cbb4bb44c4c6b3b,0x9948c2d2d8c1e9db,0x6b3b95cabcbcbab4,0xa3f3bdc2d4c41f3b,0x9a3f41f6b6e4f2d]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w7,w0,w232,w3,w27,w82,w183],[w234,w0,w232,w3,w27,w83,w183],[w7,w0,w232,w3,w27,w83,w183],[w124,w0,w3,w27,w82,w183],[w124,w0,w3,w27,w83,w183],[w235,w0,w8,w3,w27,w236,w183],[w192,w0,w3,w27,w55,w183],[w0,w3,w237,w27,w55,w183],[w124,w180,w3,w27,w55,w183],[w238,w239,w0,w8,w3,w27,w55],[w239,w0,w194,w8,w3,w195,w55],[w240,w239,w0,w194,w8,w3,w27],[w130,w180,w3,w27,w55,w183],[w130,w0,w241,w3,w27,w55,w183],[w196,w130,w0,w3,w27,w55,w183],[w180,w3,w66,w27,w55,w183],[w0,w241,w3,w66,w27,w55,w183],[w196,w0,w3,w66,w27,w55,w183],[w0,w3,w197,w27,w55,w183],[w0,w242,w3,w6,w27,w55,w243],[w198,w0,w3,w6,w27,w55,w243],[w0,w3,w197,w27,w55,w243],[w86,w0,w3,w199,w27,w55,w183],[w131,w198,w0,w3,w27,w55,w183],[w131,w0,w3,w244,w27,w55,w183],[w131,w86,w180,w3,w27,w55,w183],[w0,w242,w3,w245,w27,w55,w243],[w246,w0,w8,w242,w3,w27,w243],[w198,w0,w8,w242,w3,w27,w55],[w200,w198,w0,w3,w27,w55,w243],[w180,w3,w132,w6,w27,w55,w183],[w180,w3,w52,w6,w27,w55,w183],[w7,w0,w3,w247,w88,w183],[w7,w248,w0,w3,w88,w55,w183],[w56,w0,w3,w230,w27,w55,w183],[w0,w3,w249,w88,w55,w183],[w91,w0,w3,w230,w27,w55,w183],[w250,w251,w0,w8,w3,w55,w183],[w251,w252,w0,w8,w3,w55,w183],[w253,w254,w0,w8,w3,w27,w183],[w254,w255,w0,w8,w3,w27,w183],[w142,w141,w8,w27,w77,w55,w183],[w256,w0,w8,w27,w77,w55,w183],[w202,w0,w8,w27,w77,w55,w183],[w141,w180,w8,w27,w77,w55,w183],[w209,w0,w8,w27,w77,w55,w183],[w0,w8,w27,w77,w203,w55,w183],[w142,w180,w8,w27,w77,w55,w183],[w210,w0,w8,w3,w208,w27,w55],[w210,w0,w8,w205,w3,w27,w55],[w204,w181,w0,w8,w3,w27,w55],[w206,w181,w210,w8,w3,w27,w55],[w181,w210,w8,w3,w208,w27,w55],[w209,w181,w210,w8,w3,w27,w55],[w181,w210,w8,w205,w3,w27,w55],[w181,w207,w3,w27,w55],[w204,w181,w8,w3,w27,w55],[w204,w257,w0,w8,w3,w27,w55],[w210,w258,w0,w8,w3,w27,w55],[w210,w259,w0,w8,w3,w27,w55]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 33) (nx := stop_x_5) (decHints stop_P 358 [0xb8c5c5c998c8c2e9,0xc5cdb98c8c0e95cd,0xc2d2d3ab95cdb8c5,0x460dfb6f460dfccc,0xdfcccc8c8cc6f8c,0x6fb6f760df1e8c66,0xdf8ccc6b6b8c8cb,0xc6f8c80f2d2d8c86,0xb80f8c117c7c8c8c,0x6fdb5fbfbdbdbfbf,0xbab6cfbaba6c8d5d,0xe4c1cbc4c4cbb3b3,0xfbdbdb72fbcbbbb1,0x5c5c72f3b63b3bfb,0xc0ebb90fac3b3b11,0xfbfb1edbbbbb82fa,0x1f90f3b6ab9b3b3b,0xbbbb82facbbdbbb5,0xbcbdbbbbb51fac66,0x6fbb1acfb9bacdbd,0xacbbbbcbdbbba0fe,0xbba0fac11bbbb82f,0xd92f16dbdbcbdbbb,0xb3bb3f92f66ba2f2,0xdfcb12db3fa2f13,0xfac17fba70df7a7,0xf4fbc2affb3bb2fa,0xc995ccc99ccdbf4f,0xccc5cdb8c5c5ccc7,0xc1e480f80f098c9c,0x5c5c80f1ecc7c5cc,0xb450bcb7c4bb3b7c,0x5bd1f40b5b3a57b0,0xf5b3afbd1f5bfb3d,0x55bfbe1f5b8d5be1,0x8b8b0b45bc2f8b7b,0x3c6cfb3d50fc2ffb,0xb5b71fb0f61f5b8d,0x2ff1f5b8dcd6c3c8,0x1f2efb3d81f8b5bd,0x5b1e3cd2ff1fb0f6,0xfb3dfbfb0e5b8d5b,0x1e5b0e3cfb3c3c0e,0xfbbc8b8b5e5b1e3c,0x5b3c3c5b5bfb3dfb,0xbc3d5b8d81f71f5b,0xb45]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 140 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w0,w8,w3,w27,w260,w183],[w12,w11,w8,w3,w27,w156,w55,w183],[w12,w11,w8,w3,w157,w27,w55,w183],[w12,w11,w8,w3,w27,w55,w158,w183],[w12,w11,w8,w3,w159,w27,w55,w183],[w12,w11,w8,w3,w150,w27,w55,w183],[w12,w11,w8,w3,w27,w55,w151,w183],[w152,w12,w11,w8,w3,w27,w55,w183],[w153,w12,w11,w8,w3,w27,w55,w183],[w32,w0,w3,w27,w146,w55,w183],[w32,w0,w3,w27,w88,w55,w183],[w7,w0,w3,w27,w146,w55,w183],[w0,w8,w3,w27,w261,w183],[w68,w8,w3,w27,w55,w183],[w11,w0,w8,w3,w122,w27,w55,w183],[w11,w0,w8,w122,w27,w55,w183],[w11,w0,w8,w3,w27,w82,w183],[w11,w0,w8,w3,w27,w83,w183],[w0,w262,w3,w27,w55,w183],[w263,w0,w8,w3,w27,w55,w183],[w11,w0,w8,w3,w27,w75,w55,w183],[w0,w8,w3,w27,w75,w55,w183],[w108,w11,w8,w3,w27,w55,w183],[w11,w0,w8,w3,w27,w77,w55,w183],[w11,w0,w8,w27,w77,w55,w183],[w210,w11,w0,w8,w3,w27,w55],[w78,w11,w0,w8,w3,w27,w55,w183],[w175,w11,w0,w8,w3,w27,w55,w183],[w264,w0,w8,w3,w27,w55,w183],[w91,w8,w3,w18,w27,w55,w183],[w58,w121,w0,w8,w3,w55,w183],[w0,w8,w3,w27,w98,w183],[w12,w91,w8,w3,w27,w55,w183],[w216,w0,w8,w3,w156,w55,w183],[w216,w12,w21,w8,w3,w27,w55,w183],[w216,w12,w7,w0,w3,w27,w55,w183],[w225,w0,w8,w3,w27,w156,w55,w183],[w0,w8,w3,w185,w27,w156,w55,w183],[w12,w180,w8,w3,w27,w156,w55,w183],[w12,w7,w0,w3,w27,w156,w55,w183],[w12,w0,w220,w3,w27,w156,w55,w183],[w12,w121,w0,w8,w3,w156,w55,w183],[w12,w0,w8,w3,w265,w156,w55,w183],[w12,w0,w8,w3,w27,w219,w55,w183],[w7,w0,w3,w27,w156,w55,w183],[w121,w0,w8,w3,w156,w55,w183],[w12,w56,w8,w3,w27,w55,w183],[w12,w0,w8,w3,w122,w27,w55,w183],[w12,w0,w8,w122,w27,w55,w183],[w12,w0,w8,w3,w27,w266,w183],[w12,w0,w8,w3,w27,w267,w183],[w221,w0,w8,w3,w157,w55,w183],[w221,w12,w7,w0,w3,w27,w55,w183],[w0,w8,w3,w27,w267,w183],[w221,w7,w0,w3,w27,w55,w183],[w225,w0,w8,w3,w157,w27,w55,w183],[w0,w8,w3,w157,w185,w27,w55,w183],[w12,w21,w8,w3,w157,w27,w55,w183],[w12,w180,w8,w3,w157,w27,w55,w183],[w12,w268,w8,w3,w157,w27,w55,w183],[w12,w7,w0,w3,w157,w27,w55,w183],[w12,w0,w220,w3,w157,w27,w55,w183],[w12,w0,w8,w3,w157,w88,w55,w183],[w12,w222,w0,w8,w3,w27,w55,w183],[w223,w12,w0,w8,w3,w157,w55,w183],[w12,w94,w8,w3,w27,w55,w183],[w269,w0,w8,w3,w27,w158,w183],[w225,w0,w8,w3,w27,w55,w158,w183],[w0,w8,w3,w185,w27,w55,w158,w183],[w12,w180,w8,w3,w27,w55,w158,w183],[w12,w65,w0,w8,w3,w27,w158,w183],[w12,w0,w8,w3,w113,w55,w183],[w114,w12,w0,w8,w3,w55,w183],[w12,w0,w8,w3,w27,w186,w158,w183],[w12,w0,w8,w3,w27,w55,w226,w183],[w12,w92,w8,w3,w27,w55,w183],[w270,w0,w8,w3,w159,w27,w183],[w225,w0,w8,w3,w159,w27,w55,w183],[w0,w8,w3,w159,w185,w27,w55,w183],[w12,w180,w8,w3,w159,w27,w55,w183]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 140) (nx := stop_x_6) (decHints stop_P 1348 [0x3e31e21e1b1e91b9,0x3e33e290b1e93e5b,0xe31e5b1e31e23e5b,0x4c1714c521e31e21,0xc1f2b60f5350f62f,0x54c15bd4b0dd14c0,0xb4b4c6bb64c4c005,0x5e04b4b12b10e2b4,0xb9b9b0b4b4bdb3af,0xc6bb6004b3b3b4b0,0x4b4b12b12b4b4b4,0xdb7c0e07cdb0db0e,0x4b3b3b4b0b9b9b0b,0xdb4b4bcc696cc909,0x95c5e04b4b191db9,0x93b3b4b99b90b4b9,0xb1e31e21e092b92b,0xe23e05b5b2b5b5b2,0xe01e31e23e5b1e31,0x1e81e11e31e21e31,0x1c1c8b31f1b1b70f,0xe04bae13e03e4b8b,0xb4b1b4b1b6c1b8b9,0x2b1bdc94b8b4b8b1,0x221b2e2b1bbdc4c8,0x2b1b6c9c9cdc4c88,0x1b2b9b9b2b2b991e,0x2b2c2b7b772ba22a,0x1c4c1b0e2b1b2b9c,0x2b991e2b1b8b9c9c,0xe22ba1b2b0b0b2b,0x2b5b2b32b8b3aa2b,0x2b2b1b2b2b1b2b9c,0x3e01e19c9cfb4c1b,0x6b06b001e14b6e1,0xedb9e01ebb4b6ebb,0x866b6b658855e4b1,0xbeb4b37735885855,0x4b4b001b4b004be,0x858bfb6dc1f1b6c0,0xbc1f8b8b88b1bb2b,0x1f5cd2b58b52b0e8,0xb66b6d6b6fb6d8b4,0x8b858b586dfb6b6f,0xebeba3f377325255,0x2b52b2b52b52be4f,0xb0e42b2b8b2e2b8b,0x7b1b2b51b2b0b0b2,0x2b32b0ea2b352b2b,0xb49c9cfb4c9c2b5b,0xbbfb6d2b8dd0e8b0,0xbfb0e46d0b8bdd1,0x3aa38b8b57b7b50b,0x72f8b80af5b5b0af,0xf6dfbfb6d8b0af8,0xdfb8b51f5b82f5b9,0xbfb0e46d0b8bbd6,0x3aa357b7b58b8b0b,0xbb17fb6d8bbd8b8b,0x58859b9bb11b1cab,0x735885588566b6b6,0x1b4b004bebeb4b37,0xdcdb1b4b004b4b00,0xdf440df1b340df88,0xbdbdc1bdbdcdb440,0x6c1b440dfaa552b2,0xb7b0e25522c0f21b,0xb0e0c7b7b221188a,0x1e21e1b2e90cdc91,0x1e290b1e93e5b3e3,0xb3e3ab2e23e5b1e3,0x81e31e25b21e31e5,0x2b51b2b4c2b85eb5,0x2b82b2b9c2baa52b,0x9c9ca0f4c9c2b82b,0x2f1b2b1b0e2b5dec,0x9ca2f4c1b2b9c2b9,0x3fb2f1bb3f1bab9c,0x3c22b4a2fdba0f9c,0x1f4b2eb59c2d1f1b,0xd1f0c3c2b2b0c4be,0x499c49a2f0e1bc2f,0xc2b50e2b522bc2f,0x8c464699e1f0c5eb,0x1f9db8c10109db8c,0x99b90b98c9910106,0x2ec222b2b93b3b8c,0xb5590c61f91b0e0c,0x222b1b2b82eb2827,0x1b2b82b2b89c2b2b,0x5821b6c9c9cb0f4c,0xbdc4c82b1b2bc0f2,0x222beb28822b2b1b,0xdc4c1b2b1b882b2b,0xb2b90e2b1b6c9c9c,0xb7b772ba22a1b2b9,0xb2b1b0e2b9c2b2c2,0xe2b1b6c9c9c1c4c1,0x1b222b1b2b0b2b90,0x2b9c2b5b2b32b8b3,0x9c9cfb4c1b2b1b0e,0x2b92fec2bc0f2e2b,0xc4c71f4c1b2b9c0e,0xb0f10d47b7b9c9ce,0x92b92b71f9fb1cdc,0x2b1e31e21b2b1b2b,0x90b1e95b5b2b5b5b,0x1e31e23e5b1e31e2,0xb961e31e21e31e5b,0xb1e9dc9db96690e6,0x8c3b3b90b0b999b9,0x2b50c95cdb0e8c99,0xd4f93ff1f3cd4f4c,0x1f51bd2f4b2eb1b5,0xf2b2b1b3c1bbd3f8,0xf6f15f4b05f14cf1,0xdb71f491bb1b3c1b,0x2b52193f05f9c491,0xfbb1d2f3c2eb3c0e,0x83eb38f6f22b2b15,0xb2b32b7b8b2b2b4c,0x8b2b82b2b89c2b32,0x9b9b2e2b9c9cfb4c,0xc2b07f1c2baa1c2b,0xc9c4cfbfb4c8b2b9,0xf4cd4f5b72b6c1c9,0x93fd4f4af2c27f17,0xf5af37f8b7eb38b7,0x14af5b2b2b2c4b6a,0x35f25fe3f47f1c4c,0x1c62fe2f2b372b4b,0x56cec56c6c9b449b,0x37f2c2c17fab77ab,0x47fec1c1c6c6c62f,0x1cec6c1d1e1c1d1c,0x1b1ba2a21c7afe2f,0xb1b1b9b999b1b50f,0xf5af2c2c27f7b777,0xc1cdb1be3f0e1b50,0x2b7af25f32b2bdb1,0xbb135f6af2c3eb2c,0x2b772b8b2b87eb78,0x2b82b2b82b2b9c2b,0xb0e2b9c9c1c4c9c,0xbab2b07f8b2b8b2b,0xc9c9cfb4c8b2b9c2,0xb7eb4b38af5b2b32,0xb2b2b2c5b39c57f4,0xe8bfb8af5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w12,w0,w3,w159,w6,w27,w55,w183],[w12,w271,w0,w3,w159,w27,w55,w183],[w12,w0,w8,w3,w159,w27,w116,w183],[w12,w227,w0,w8,w3,w27,w55,w183],[w272,w12,w0,w8,w3,w159,w27,w183],[w0,w8,w3,w159,w27,w116,w183],[w12,w68,w8,w3,w27,w55,w183],[w12,w218,w8,w3,w27,w55],[w12,w0,w8,w232,w27,w55,w183],[w12,w0,w8,w3,w27,w82,w183],[w12,w0,w8,w3,w27,w83,w183],[w12,w65,w0,w3,w6,w27,w55,w183],[w12,w7,w0,w3,w27,w88,w55,w183],[w12,w7,w121,w0,w3,w27,w55,w183],[w12,w264,w0,w8,w3,w27,w55,w183],[w12,w0,w8,w3,w27,w164,w183],[w12,w0,w8,w3,w27,w165,w183],[w12,w0,w8,w3,w170,w55,w183],[w12,w0,w8,w3,w171,w55,w183],[w12,w0,w8,w3,w27,w117,w55,w183],[w0,w8,w3,w27,w117,w55,w183],[w142,w0,w8,w3,w27,w55,w183],[w108,w12,w8,w3,w27,w55,w183],[w12,w0,w8,w3,w27,w77,w55,w183],[w12,w0,w8,w27,w77,w55,w183],[w172,w12,w0,w8,w27,w55,w183],[w210,w12,w0,w8,w3,w27,w55],[w12,w0,w8,w3,w118,w27,w55,w183],[w12,w175,w0,w8,w3,w27,w55,w183],[w273,w0,w218,w3,w27,w55],[w0,w274,w218,w8,w3,w27,w55],[w0,w218,w3,w6,w27,w55],[w121,w0,w218,w8,w3,w27,w55],[w7,w0,w3,w62,w27,w55,w183],[w80,w0,w3,w6,w27,w55,w183],[w0,w275,w3,w122,w27,w55,w183],[w0,w275,w232,w3,w27,w55,w183],[w0,w275,w3,w27,w82,w183],[w0,w275,w3,w27,w83,w183],[w47,w231,w0,w3,w27,w55,w183],[w0,w276,w3,w122,w27,w55,w183],[w0,w276,w232,w3,w27,w55,w183],[w0,w276,w3,w27,w82,w183],[w0,w276,w3,w27,w83,w183],[w0,w3,w277,w27,w55,w183],[w0,w8,w232,w3,w122,w27,w55,w183],[w0,w8,w3,w122,w27,w82,w183],[w0,w8,w3,w122,w27,w83,w183],[w47,w7,w0,w3,w122,w27,w55,w183],[w47,w123,w0,w3,w122,w27,w55,w183],[w91,w0,w8,w3,w122,w27,w55,w183],[w0,w3,w122,w6,w27,w55,w183],[w7,w0,w3,w122,w27,w55,w183],[w0,w3,w122,w278,w27,w55,w183],[w123,w0,w3,w122,w27,w55,w183],[w0,w8,w3,w122,w150,w55,w183],[w153,w0,w8,w3,w122,w55,w183],[w0,w8,w232,w3,w27,w82,w183],[w0,w8,w232,w3,w27,w83,w183],[w47,w234,w0,w232,w3,w27,w55,w183],[w47,w7,w0,w232,w3,w27,w55,w183],[w0,w8,w3,w279,w27,w55,w183],[w47,w7,w0,w3,w27,w82,w183],[w0,w3,w6,w27,w82,w183],[w7,w0,w3,w27,w82,w183],[w47,w7,w0,w3,w27,w83,w183],[w0,w8,w3,w27,w236,w55,w183],[w108,w8,w3,w27,w83,w183],[w0,w3,w6,w27,w83,w183],[w7,w0,w3,w27,w83,w183],[w0,w8,w3,w27,w83,w236,w183],[w235,w0,w8,w3,w27,w83,w183],[w0,w3,w280,w27,w55,w183],[w47,w124,w0,w3,w27,w55,w183],[w124,w0,w3,w27,w55,w183],[w239,w0,w194,w8,w3,w27,w55],[w238,w0,w194,w8,w3,w27,w55],[w0,w3,w281,w27,w55,w183],[w130,w0,w3,w27,w55,w183],[w0,w282,w3,w27,w55,w183]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 140) (nx := stop_x_6) (decHints stop_P 2310 [0x2b379c5b2c4c0b9b,0x2b2b57f5b7eb5b0e,0xb0e0bab5b5b2b2b7,0x7b7b1c3a0e3775b5,0x1bb2f881e1885b5b,0xe4b8b1c1c8b81f1b,0x14e4b1004b4b1e81,0xbd3f1b1bc3f0e81e,0x1e014b1e18b1c1c8,0x8b4b4b8b4b1b1b4b,0xb6c1b8b5e05e13e0,0x4b4b00882202b001,0x22a1b2b9b2b90e2b,0xb9c2b2c2b7b772ba,0xc9c1c4c1b2b1b0e2,0x2b0b2b90e2b1b8b9,0x5b2b32b8b3a22a1b,0x2b2b1b1b0e2b9c2b,0x19b10b9c9cfb4c1b,0xb0f1914494c10bcb,0x805a0f1461f19141,0xba22a01b9b999b00,0x1b04b2c2c4b7b777,0xb004b4b001b4b00,0xb3aa3a22a01b0b99,0x8b1b001b04b5b5b4,0xb08b004b4b001b4b,0x2a01b9b999b001b4,0x4b2c2c4b7b777ba2,0x4b4b001b4b001b0,0x57bec506c9b449b0,0xc04b2c2c4b7b777b,0xc1c004b4bec1c006,0xf4b4b0e06c4b4b1,0xf1c080856cec8b6,0xf59af058b502e8b6,0x8b6b66b6fb7d8baa,0xb58b85ec6c7dfbfb,0x6c2525ec58b5d858,0xfebebf3f37736cec,0x66b6b62b2b5d8bba,0x32b772b352258b2b,0xb8b0e2b9cebeb2b3,0x5052b9c9cfb4c8b2,0x8b0e2b02b2b0502b,0x52b1b51b2b0b442b,0x2b5b2b332b0ea2b3,0x2b858b9c9cfb4c9c,0xbbfb7d82b8bdd3a5,0x7b7b50b440b8bdd1,0xea5d35588b8b855,0x67f1af5b5b1af38b,0xdfbfb7d8b1af8b88,0xb440b5e080808b07,0xb5b4b3aa357b7b50,0xb1e4bfb8b8b4b4b5,0x87f5b77f5b45f4b8,0xb440b8bbd7dfb8b,0xea5d357b7b58b8b,0xb7fb7d0e8bbd338b,0xbbb4e1bb12b88772,0x14b5e14b1aebb4bb,0xb81b1edb02fe4b6e,0xb11b1b4b1b1b4b81,0x8b1b4b04b4b01bbb,0x4b0e1b4b4b8b6c6c,0xe01e14b11b6c1b1e,0xb1ebb4bbb1e09e13,0xedb7ebb5e01005e4,0xbbbb11e4b1b881b1,0x4b8b6c6c8b0e01b1,0xb0e04b1b4b4b001b,0xc6b66b6441b6c001,0xdf0900edb850df7,0x13d3d7c7c1e4db85,0x850df0b9b9b0b100,0x6110110db4db3b3b,0xb9b9b0b099066b6b,0x18c19118c3b3b8c0,0x14142b2b98c1e90e,0x6b165f55f0e91b0c,0xb5e290c6b6dc16b9,0x1427b0c2d2d0c1e7,0xb11b0c7b1b2b2b14,0xfcc0e96b1cc16b96,0x2d0c1e7b3e290c04,0xb92b92b27b220c2d,0x2b1b2b1e21b2b1b2,0xe91b1b2b1b0c2b1b,0x1e90c2e91e2975f1,0xe27b21e0c1e7b1e2,0xb1b2b92b92b1e7b5,0x2b1b1b2b1b2e21b2,0x1b1b2b1b0c2b1b7b,0x90c2e91e2997f1e9,0x7b21e0c1e7b1e21e,0xdf191cc191e7b5e2,0x9965f55f99446d50,0x9975fcb994904fcc,0x8c448c2d2d997fab,0x94db8c5c5c44948c,0xc0e91b0c14142b2b,0x290c46dc66b9469d,0x7b0c3b3b0c1e7b5e,0x9461b0c2b2b14142,0xc985f0e94685f64,0xc3b3b0c1e7b3e29,0x1b2b1b2b92b92b22,0xb0c2b1b2b1b2b1e2,0x1e299b1e91b1b2b1,0xc1e7b1e21e90c2e9,0x92b1e7b5e27b21e0,0x2b1e21b2b1b2b92b,0x1b0c2b1b7b2b1b1b,0x91e290b1e91b1b2b,0xc1e7b1e21e90b2e,0x3e3bde11e7b5e21e,0x3b0b9b9b0b1e90e6,0x5e3b1e93e3b7e91e,0xba2b2b25285f9dc9,0xf2e995f91b0c1ba1,0x27b7b1e290c99ba7,0xc2c2c0c7b777b1e,0x1b21ba1ba2b2b27b,0xf2e914f91b0c7b1b,0x27b7b1e290c90bb7,0x7b0c5b5b0c3aa31e,0x414f95f099dcc7f2,0x9b7fa7f85f99c7f1,0x7c451b2b822bdc94,0x99db8c9904044c4c,0x66dc0e6b960e9dc,0xb3b8c0b9b9b0b011,0xb60e95c98c1e98c3,0xccafdc6b6dc66b96,0x1e9dccaf0404dcd,0x3bcaf0b9b9b0b011,0x44c4cf2ff2fcaf3b,0x55f99db8c99bb4bb,0xab499469dc9965f9,0xe98c2d2d8cabcbcb,0xb3e95c994f0df8c2,0x17c17cdcdcd7fdc6,0xb7c117c1e9dce7f,0xdf3b3bdaf0b9b9b,0x7b556c6cf2ff2f8f,0x4f2f5c6cfc1b1b7b,0xcfc5c0e7b4f2f45c,0x5f0e7ba5f7b7b225,0xe7b22fcfc7b0e7a,0xb0c551b1b7b0e2fc,0x290c4f2f494f2f91,0xb2b1ba1ba0c0c772,0xf999beaf2e91b0c2,0xc7b777b3e290c24,0x1ba20e7b220c2c2c,0x91b0c7b1b2b2b1ba,0x290cb5f990bf7f2e,0x220c5b5b0c3aa33e,0xeaf90dc85fcc7b7b,0x24f90dc85fcc4f7f,0x5b5b8a8a2b2b9b5f,0xb6b60b66b96b60b9,0x77352253322335b5,0xfaf7c995bebeb5b3,0x4f995f9db99b9b99,0x998c9ac90b5c0e92,0xb8c5c5c9db998c7c,0xb5e9db4cdb4c95cd,0xb4cdb8c4ccb9b9bc,0xb9b9bcb2e99b9dbd,0xe98c8e98cacac8cc,0x2e9bcb9bcb5e9cb2,0xb1cac7e9b999b0e9,0xc1e9bdb99dbdb1cd,0xc997cacdbacdbaca,0x9b99b9b1eac1e9b7,0xb991e9b9ac9ac9b9,0x4f9ab90b0b990bff,0x9bc99b5c0e9b5f91,0xc5c9db998cfb998c,0xb72b8b8b95cdb8c5,0x6b66b60bab5b5b72,0x2535d1e37b7b5b5b,0xb5b375d70e37b325,0xb2b0b2b0b2b5bebe,0xb5b2b3a31ea8b2b8,0xe0bab0b0b5b5b2b5,0xe31ea3e5b1e31ea0,0x4c1e31ea1e31e5b1,0xcabab0b5e9db4cdb,0xbdb4cdb8c4c0bab4,0xc0babab0b2e90b9d,0xb9e98c8e98cbcbc8,0xb0e91e0bab0bab0,0xdbfbdbfbbc7e0b99,0xdbbcfb3e0bab99ab,0x1e0bab99abfbdbfb,0x9ab9ab90b90b1ebc,0xa2ba2b338b8b1e0b,0x5b90b90b0bab5b5b,0x7b1e334f337b7b5b,0xaa2b1e5b34f32a2a,0xa330e0b0e9ab0b2b,0xe5b334faaab0e27b,0x30bab5b5b338b8b1,0xe334f37b7b5b5b0b,0x4c5e4bb4cbb4c5b0,0xbb4cbb8c4cbb4cbb,0xc5cab1e4699699db,0xe91e48c3d3d8cab5,0xcab5cab5e41e98c4,0x911cc9c7f9196115,0x8c90bf5c99faf5c9,0xc5c1e198c8c448c9,0x6bcc6b991e195c18,0x80fcc7ccc5c1e1cc,0xe11bfcc8ccc001df,0xc99cc1e12bf117c9,0xfcc8ccc5ccc7ccc7,0xc97cfb95c9fb5c80,0x8d60df7c5c7c5c97,0xe43d13c44fe60df8,0x3c4bf53c3c113bf0,0xf0ea8d8b553c3c1b,0xd3c44f5e3c8b8b08,0xd60df88e60df3bf3,0x1443d41118f3c44f,0x8baa8b53c3c53c3c,0xc44f3e3c02f3c02f,0x63e3bde118f3d0e3,0x3b0b9b9b0b1eab0e,0x9bab0b4cab4cab1e,0x9b9b0b3e3b0bab9b,0xab4cbbbbcb5e3b0b,0x4cab4cab0b60b64c,0x1cab0babcbbbbb0b,0xbb4cbb4cab4cab4c,0xcbbbbb0bbb4cbb4c,0xcbb4cbb54f4cbb0b,0x28f0bcbcb0b1eab1,0xbcbcb0b801dfbcbc,0xde1cb0bcb0b1eab0,0xb6b0b0b1e1bc110b,0xbc2e0b1e12e0b6b0,0xaccc1e0babcc5ccc,0x5cab5cab1e0bbccc,0x1e0b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w86,w0,w3,w6,w27,w55,w183],[w0,w3,w66,w27,w55,w183],[w73,w0,w3,w6,w55,w183],[w0,w3,w6,w27,w55,w243],[w0,w3,w283,w27,w55,w183],[w131,w86,w0,w3,w27,w55,w183],[w284,w0,w3,w27,w55,w243],[w0,w8,w242,w3,w27,w55,w243],[w198,w0,w8,w3,w27,w55,w243],[w0,w3,w132,w6,w27,w55,w183],[w0,w3,w52,w6,w27,w55,w183],[w0,w8,w3,w52,w150,w27,w183],[w152,w0,w8,w3,w52,w27,w183],[w0,w3,w285,w27,w55,w183],[w0,w3,w6,w27,w164,w183],[w0,w3,w6,w27,w165,w183],[w167,w0,w3,w6,w27,w55,w183],[w286,w0,w3,w27,w55,w183],[w0,w3,w287,w27,w55,w183],[w0,w3,w6,w170,w55,w183],[w94,w0,w3,w6,w27,w55,w183],[w0,w3,w288,w27,w55,w183],[w0,w8,w3,w27,w247,w183],[w7,w0,w3,w289,w88,w55,w183],[w7,w0,w3,w27,w247,w183],[w290,w7,w0,w3,w27,w183],[w7,w0,w3,w291,w88,w55,w183],[w161,w7,w0,w3,w27,w55,w183],[w7,w0,w3,w292,w27,w88,w55,w183],[w7,w56,w0,w3,w27,w55,w183],[w7,w0,w3,w150,w88,w55,w183],[w153,w7,w0,w3,w88,w55,w183],[w7,w163,w0,w3,w27,w55,w183],[w7,w0,w3,w27,w164,w183],[w7,w0,w3,w27,w165,w183],[w7,w91,w0,w3,w27,w55,w183],[w7,w0,w3,w170,w55,w183],[w7,w0,w3,w171,w55,w183],[w0,w3,w27,w249,w55,w183],[w108,w7,w3,w27,w55,w183],[w7,w0,w3,w27,w77,w55,w183],[w7,w0,w27,w77,w55,w183],[w172,w7,w0,w27,w55,w183],[w210,w7,w0,w3,w27,w55],[w0,w3,w293,w27,w55,w183],[w7,w0,w3,w294,w27,w55,w183],[w0,w8,w177,w3,w295,w27,w183],[w251,w0,w8,w3,w88,w55,w183],[w251,w0,w8,w3,w55,w183],[w0,w8,w3,w165,w88,w183],[w172,w0,w8,w88,w55,w183],[w0,w296,w3,w27,w164,w183],[w0,w296,w3,w27,w165,w183],[w0,w297,w3,w27,w164,w183],[w0,w297,w3,w27,w165,w183],[w121,w0,w8,w3,w165,w183],[w172,w0,w8,w27,w165,w183],[w298,w91,w0,w3,w27,w55,w183],[w254,w0,w8,w3,w27,w183],[w65,w0,w8,w3,w171,w183],[w65,w254,w0,w8,w3,w27,w183],[w228,w108,w8,w3,w27,w55,w183],[w142,w108,w8,w3,w27,w55,w183],[w141,w0,w8,w3,w27,w77,w55,w183],[w141,w0,w8,w3,w27,w55,w183],[w142,w0,w8,w3,w27,w77,w55,w183],[w299,w0,w3,w27,w77,w55,w183],[w141,w0,w8,w27,w77,w55,w183],[w142,w0,w8,w27,w77,w55,w183],[w299,w0,w27,w77,w55,w183],[w300,w0,w8,w3,w27,w55,w183],[w172,w300,w0,w8,w27,w55,w183],[w172,w0,w301,w27,w55,w183],[w181,w210,w0,w8,w3,w27,w55],[w181,w210,w8,w3,w27,w55],[w302,w210,w8,w3,w27,w55],[w207,w210,w0,w3,w27,w55],[w257,w210,w0,w8,w3,w27,w55],[w204,w210,w0,w8,w3,w27,w55],[w0,w3,w303,w27,w55,w183]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 140) (nx := stop_x_6) (decHints stop_P 2696 [0x6b6b16b660e10110,0x3be6f09b9b049946,0xb9b0e1e6f11e6f3b,0xe1cbdbbbe6fbbbb9,0x61163e15bf5e15c9,0xcb9b9bcbab5c5cab,0x8f8ebb7bfacac6bf,0xbcb9b9bdbcb1ebb3,0xbcb9bcb5cab5cabc,0xe18cae100fe91e19,0xcacac8ccb9b9bcb4,0xbcb9bcb1e98c4e98,0xc5f2e1cb11db9e19,0xfcb9b9bcb1edb4e1,0xd5f8ebb58facac48,0xcbcb9b9bdbcb1ebb,0xbde19bcb9bcb1edb,0x9b9b0b1edb0e63e3,0x1ebb0b1ebb1e3b0b,0xcb9b9bdb0b3e3b0b,0xebb0e16115e3b0b,0x9b9bcb49943e18bf,0xbf11abf2d2d9bfcb,0xbbb1e1cbdb9b9b1b,0x8e1bb2e2c4ebbacb,0xdb1e12c2e12c11db,0x83bf9e2cdb6e2c1e,0xfbb11e2c8d8d83bf,0xcac48fbb1ac1bbcb,0xe72c5ba1b1ba1e2,0x1e2c64f8b5b511df,0xc18f8818f2c8d64f,0xc1bbbb711dfbb11a,0xf5b775ba1b1ba2c2,0xc18f2c2c8d8d2c64,0xc2cac58f2c2c12f2,0xe4c2c8d0e2c64f2,0x6b63e9bfb2af00b0,0x3b2af0110499466b,0x11cb2afcbcbfb3b,0xb0babab2e1f4f101,0xb499466b6b6bcbc0,0xbf4f3b3bf4f0b000,0x1b1bababbbf4fbbb,0xbab5b5b1b1b3377,0xb1e35b5b0b1b330e,0xb5bab221b33ab1e1,0x331e7b5b5b331b35,0xb1cab1bfc771b1b,0xfc221b1b33abfc0b,0xc5cab1e41e91e0fc,0x6b006b003e4bab5,0x6e41e94b4e91e4be,0xb9bcb5e91e01e4b9,0x8e99e09003e4bcb9,0xb5e91e01e4b9e94b,0xe09003e4b0babab0,0x4b6e94b8e94e0ab5,0x9b3e04b0b4b0b1e9,0xb110b49944c6b6b,0xab4c4c004b3b3b4b,0xc4c0b04b4b0b0b4c,0x6b06b001e9b4b4b4,0xe4b0b1e9b0b1e9b0,0xb9b9b0b1eab1e03,0xb0b9b9b0bbe03e4b,0x4b4b0b4b4b0b1e4,0xbab5c5cab1e0b1e,0xe06b006b003e4b1e,0xb1e4b1e0b4bce0bb,0xb9bcb5e91e04b2e0,0x8e99e09003e4bcb9,0xcb00b0b1e4b9e94b,0x110499416b6b109b,0xb0e4cfbfb3b3b4c0,0xc0b0bfb4c0b0b4ca,0x41e91edb4c93f4c4,0xdb8cdbcb9b9bcb1e,0xb9bcb1e46996991e,0xb97e48cacac8ccb9,0x99bcb9bcb7e41e9a,0xb3e31e21e1b1e91b,0xb3e33e290b1e93e5,0x31e5b3e3ab2e23e5,0x4ccdb1e31e25b21e,0x8ccc7c5ccc96461e,0x6b06cc5c449040db,0x98c90b99e5f5c906,0xb990b0b0e9fb2e0b,0xcfbdbccbc8e0bab0,0xbbcfb3e0bab99abc,0xab9e5f9ccfbdbfbd,0xbbcccaccc3e0b7c,0xbbc9ab9bcab90b9,0x99b96e9b0b9b9b2e,0x9b0b9b0b1e9b0b0b,0xb9b9b0b9b990b0e9,0x9dbcc1cdbccac9b0,0xcacdbacdbacacdb9,0x9acacccaccc7c99c,0xb46464944dbcc9ac,0x4080f80fcc7ccca,0xb5c468f4cc7c0e4,0x3e069cc680f80f0b,0x3b4b0b9b9b0b4114,0x4b4b04cccc4b3b,0xe46b944b4b7c7c44,0xd50df99cc6bb6601,0xb1001044099880df,0x3b3b880df0b9b9b0,0xdb880df99b0fdbdb,0x1e478f4cc44db3af,0x3af44980df7c7c5c,0x403af980df5cdb5c,0x45c5c7c5c7c44040,0x80df99b9b944945c,0x9009909cc7c5c5c9,0xc9db8c7c7c2e4009,0x8c9b0e95c5c44db8,0x4b4b09cccc46469,0x4b0b9b9b0b19913e,0x9b4b4b99004b3b3b,0xe4b2e9b999b0901e,0x4b1e9bdb99db1e03,0x4b94b99b99b9e03e,0x990b0901e0b1e4b9,0xbab99ab1e04b7e0b,0xb4e00b5e03e4b1e0,0xb4b94b94b4b90b90,0xcc67c6bbdbbb61e0,0xdc044dbf7c447c7c,0xbf0b9b9b0b011009,0xc44a0fdcdbf3b3bd,0x1e9b7c4dcdbf7c7,0xe03e4b2e9b999b09,0x3e4b1e9bdb99db1,0x4b94b94b99b99b9e,0x3e9b1e40401e9b1e,0x4b1e9b1e41e03e4b,0xc3e4b5e4ae04003e,0xfb5e0b1e4ccfbfbc,0x6b2e478f441efbbc,0xc0e0b7c0b0b6b1e4,0x8e0bbcae4bcccacc,0x1efb1e0bbc2e0bbc,0xcfb0e0bfb0b0b1e4,0xe4bc6e0b4e41efbb,0x1e0b5e41ebc1e0b1,0xb6466b46b640b0e4,0xbbc1fb12efbbc0b6,0x4041ebc1e0b3e4f,0xe0bbc3b3bbc9000b,0xb6b1e46b2e40b441,0x1e0b1efb1e4bc6e0,0xc1e0b9e41efbbcfb,0xb02fe04001e0b1eb,0xb1e44b8e0b1e41e0,0x2e0b4b6e43e4b1e0,0xfbbcfb0bbc1e0b4b,0x2e45e0b1e41ebc1e,0x1e41efb1e0b0e40b,0xcc1e41e0b1e41e0b,0xab99ab1e9bcc1cdb,0xacdbacac0b9b9b0b,0xcc6b996b9b9bacdb,0xaccc0b9b9b0bab99,0x9b9b0b0b999baccc,0xb90b0b1e9bab9b0b,0xb9b0b9ab9ab0b99,0x1cac9b6b66b6449b,0x49b9b1e4acac15c1,0x5c3b3bac09b90400,0xb0b335b5b8b0b9b4,0xb7b7b0b7cb70e0bc,0x337b39b9b39b35b5,0xc1b221baa3e55b5b,0x2a5540c4224001b0,0xf1b1bebf23c20c2a,0xc3c4b1ea1e51e4fb,0x4b4b1ea1e01e44b3,0x4b2e43e04b1b3c3c,0xb1e01e91ea5e01e4,0xe01e1b0c1b1e21e1,0xa001e90c91e21e93,0x1e7b1e21e02020e0,0x47e00e57e01e20c2,0xc3c4b4b1ea1e7b1e,0x1ea1e44b8e44b4b3,0xa7ba7b7b3c3c4b7b,0xc2e1b1e21e01e91e,0xc2e91e23e01e1b0,0x1e7b5e25e01e21e9,0xb0c2e1b1e21e01e9,0xe90c2e91e23e01e1,0xc2e24e07b0e02e21,0xe21e01e91e7b1e20,0xe23e01e1b0c2e1b1,0x25e01e21e90c2e91,0xb1e21e01e91e7b5e,0x91e23e01e1b0c2e1,0x7b0e02e21e90b2e,0xea1e7b1e20c2e24e,0x1b99ab4b6ea0e25,0x1b4b4b1bab1b7b1e,0xb9ab97b3e04b1b0c,0xc7b5e04b90c94b4,0xe0b1e0303de04b7b,0xe31ea3e5b1e31ea1,0x5b2ea1e33e5b30b1,0xc7c4c446b445b2e3,0xb411412bdc1449c9,0xc9c3b3b2b0b2b9b2,0x7c49c2b2b7c442bd,0xcb0b0cf8b8b121df,0x5b5b4b1ea1e70bcb,0x1ea1e00bcb8b0b4b,0xa3e04b8b5b5b4b4b,0xe04b4b5b5b4b0b1e,0x9b7bab7bab7b1ea5,0x7b1ea0e79b9b7bcb,0xcbcb9b4b4b2c2c4b,0x2c2c4b4b1ea1e09b,0x2c4b4b1ea3e04b4b,0xb3771ea5e04b4b2c,0xa3a3770b30b38b38,0x5b5baa1e75b35b3,0xb2b0e41e2b5b5b0,0xb2b7b1b2b58b2b0b,0xb2b332b0ea2b3552,0xc8b2e2b8b2b9c2b5,0xb0b440e2b9c9cfb4,0xb0ea2b352b1b58b2,0xb0e2b9c2b5b2b332,0x49c9cfb4c8b0e2b8,0x8b67f8b88b558b0b,0xb62b2bfb4cfb6d2b,0xb0e52b8662b0e6b2,0xebeb2b3773522582,0xfb4c8b0e2b8b2b9c,0x2b8b72f3a88b9c9c,0x40b0e4fb4cfb7d8b,0x1fb12efbbc0b6b0e,0x41ebc1e0b3e4fbbc,0x4fbc3b3bbc1e0b1e,0xb0bfb0e46d0b8b7,0xcf3aa38b8b57b7b5,0xb74f8b8b88f5b5b1,0x4f6dfbfb6d8b2cf8,0xb57b7b50b440b8b7,0xf5f338b0ea5d38b8,0xcf0e8b74f3cf5b5b,0x41e0b7dfbfb7d8b4,0xb1e4bc6e0b3e40b4,0x41efbbcfb1e0b1ef,0x1e0b1ebc1e0b9e,0x20e50882b566b6b6,0xb04bebeb2b377352,0x8b04b4b008b2b002,0xb7b50b440b7e08b0,0x4b4b5b5b4b3aa357,0xe04b8b1e4bfb8b8b,0x1e0b1e41e0bde043,0x6e44b8e0b1e43e4b,0xb0e5b8b4b2e0b4b,0x5cf45f98f90f0b44,0x335b0ea8d353c3c5,0xfbfb5b5b8b8b0e5b,0xb5b5b3c5b06f0e5b,0xb87f8b51f8bfb8bf,0xb5bfb3d1e5b1e3c8,0xcf6cffbbcbcfb5b8,0xd5b5b1e3c9cf8cf7,0x6f6e5b16ffb2e5b8,0xdbcfb4e5b3c2e5b2,0xc1e5b1e3cbcbcfb3,0xc5e8b5b8b6e5b1e3,0xb04fe5b0e3c8b3c3,0xe5b1e3c0efb3dfbf,0x3e0b0e45e5b1e3c1,0xe5b0e40b440e0b3d,0xe5b1e46e5b16ffb3,0xb1e41e5b1e41efb1,0x8b90f5b03f1e41e5,0xbbc0e43d0ba8f8b,0xc3c7b3cfc55b5b0b,0xe5b335b0ea8d3553,0xf5b03fbc3d5b03f3,0x40b0bbcacf8b8b45,0x53c3c55b5b0b443d,0x1e5b26f06f5b3aa3,0x3bde1bc3d0e5b03f,0xb9b9b0b1e90e63e,0x3b3e93e3b7e91e3b,0x5e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w304,w0,w8,w3,w27,w55,w183],[w305,w0,w8,w3,w27,w55,w183]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 140) (nx := stop_x_6) (decHints stop_P 65 [0x5225788766b6b600,0x2b004bebeb2b3773,0xb2b62b2b4b4b001b,0x352258778662b0e6,0xb2b1b9cebeb2b377,0x1bab9c9c1c4c1b2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 242 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w0,w8,w3,w29,w27,w55,w183],[w30,w0,w8,w3,w27,w55,w183],[w0,w8,w3,w27,w306,w55,w183],[w307,w0,w8,w3,w27,w55,w183],[w0,w8,w3,w14,w27,w55,w183],[w0,w23,w8,w3,w27,w55,w183],[w0,w8,w3,w27,w42,w55,w183],[w0,w308,w8,w3,w27,w55,w183],[w12,w11,w0,w8,w3,w27,w55,w183],[w12,w11,w8,w3,w27,w55,w183],[w11,w0,w9,w3,w27,w55,w183],[w32,w11,w0,w3,w27,w55,w183],[w32,w0,w3,w27,w55,w183],[w11,w0,w8,w3,w27,w146,w55,w183],[w0,w8,w3,w27,w146,w55,w183],[w309,w0,w8,w3,w27,w55,w183],[w147,w11,w0,w8,w3,w27,w55,w183],[w310,w0,w8,w3,w27,w55,w183],[w11,w0,w8,w3,w27,w55,w148,w183],[w149,w11,w0,w8,w3,w27,w55,w183],[w149,w0,w8,w3,w27,w55,w183],[w11,w8,w3,w18,w27,w55,w183],[w11,w49,w0,w8,w3,w27,w55,w183],[w47,w11,w0,w8,w3,w27,w55,w183],[w11,w154,w0,w8,w3,w27,w55,w183],[w155,w11,w0,w8,w3,w27,w55,w183],[w11,w0,w3,w6,w27,w55,w183],[w7,w11,w0,w3,w27,w55,w183],[w11,w0,w8,w3,w27,w88,w55,w183],[w121,w11,w0,w8,w3,w27,w55,w183],[w11,w0,w8,w3,w27,w55,w116,w183],[w65,w11,w0,w8,w3,w27,w55,w183],[w11,w0,w8,w3,w150,w27,w55,w183],[w11,w0,w8,w3,w27,w55,w151,w183],[w152,w11,w0,w8,w3,w27,w55,w183],[w153,w11,w0,w8,w3,w27,w55,w183],[w0,w3,w18,w6,w27,w55,w183],[w0,w8,w28,w3,w18,w27,w55,w183],[w121,w0,w8,w3,w18,w27,w55,w183],[w58,w0,w8,w3,w27,w55,w183],[w0,w8,w3,w102,w27,w55,w183],[w216,w12,w0,w8,w3,w27,w55,w183],[w12,w0,w8,w3,w27,w156,w55,w183],[w0,w8,w3,w27,w156,w55,w183],[w221,w12,w0,w8,w3,w27,w55,w183],[w221,w0,w8,w3,w27,w55,w183],[w12,w0,w8,w3,w157,w27,w55,w183],[w269,w12,w0,w8,w3,w27,w55,w183],[w269,w0,w8,w3,w27,w55,w183],[w12,w0,w8,w3,w27,w55,w158,w183],[w270,w12,w0,w8,w3,w27,w55,w183],[w12,w0,w8,w3,w159,w27,w55,w183],[w0,w8,w3,w159,w27,w55,w183],[w12,w21,w8,w3,w27,w55,w183],[w12,w49,w0,w8,w3,w27,w55,w183],[w47,w12,w0,w8,w3,w27,w55,w183],[w12,w154,w0,w8,w3,w27,w55,w183],[w155,w12,w0,w8,w3,w27,w55,w183],[w12,w0,w3,w6,w27,w55,w183],[w12,w7,w0,w3,w27,w55,w183],[w12,w0,w8,w28,w3,w27,w55,w183],[w12,w0,w8,w3,w27,w88,w55,w183],[w176,w12,w0,w8,w3,w27,w55,w183],[w12,w121,w0,w8,w3,w27,w55,w183],[w12,w0,w8,w177,w3,w27,w55,w183],[w12,w0,w8,w3,w27,w55,w116,w183],[w178,w12,w0,w8,w3,w27,w55,w183],[w12,w65,w0,w8,w3,w27,w55,w183],[w12,w0,w8,w3,w150,w27,w55,w183],[w12,w0,w8,w3,w27,w55,w151,w183],[w152,w12,w0,w8,w3,w27,w55,w183],[w153,w12,w0,w8,w3,w27,w55,w183],[w26,w0,w3,w27,w55,w183],[w0,w8,w3,w27,w311,w55,w183],[w0,w312,w8,w3,w27,w55,w183],[w0,w218,w8,w3,w27,w55],[w21,w0,w3,w6,w27,w55,w183],[w121,w21,w0,w8,w3,w27,w55,w183],[w0,w8,w3,w62,w27,w55,w183],[w313,w0,w8,w3,w27,w55,w183]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 242) (nx := stop_x_7) (decHints stop_P 5479 [0x6b1816b4e10e6166,0xe6bb0e63e3b5e181,0xbb666b1e66bbb6b5,0xedb0e63b2e6bb5e6,0x5bb1e3b0b9b9b0b1,0xb7bb30b5bb2bb2bb,0xbeb3beb0e3b30b7b,0x5e3b0b9b9b0b3b3,0xb6b00e66b080806b,0x502020504e66b66,0xeb0eb0e03070703,0xe3b5e1011e01e63b,0xb0b9e03bee600e63,0x21e11e65e3b0b9b9,0x1e1526b2526b2e21,0xb0e66b9e64663e3b,0xb7c2e202e23b6e66,0x36e2420e61e3b1e7,0x2eb2eb23b2327272,0x66b373736b31e3b2,0xe39b0e3666b66b0e,0xe30e650e3235300,0xe35e11e63b3eb3eb,0xfe6bb663e3b311,0x1e31e3b1e31e7b3b,0x8681e61e31e3b37b,0xe83b6e86b0e86b6e,0x66b0d6b5e60d0e61,0x5e60d660d2e66b1e,0xb0b7c1b1b7c0e63b,0xb21b57c1e3b0b9b9,0xb79b79b30b54c21,0xb3b3beb3beb0e3b3,0x6b0e85e3b1b9b1b0,0x1e83bce81e66b0e8,0x504e66b66b6b00e6,0xe030707030502020,0xee600e63b0eb0eb0,0xe3b1b9b1b0b9e03b,0x8586b858e8681e65,0x7e64661e83b2e86b,0x646626b0e66b2e62,0xe7b7c2e202e23b5e,0x2f37e2420e61e3b1,0x2eb23b2327722726,0x8786b8781e3b22eb,0x61e83bce8681e66b,0x9b0e31e66b66b30e,0x30e650e3235300e3,0xe6ab663b3eb3eb0e,0x1b7b3b6e630e67b5,0x3b1e31e3b1e37b1b,0xb1b2b0e81e11e31e,0x4b2b8b2b1c2b22f2,0xe811000d1004b2b,0x4b08b01c0ec01b0,0x2b82b82b4e81814b,0x84b10082b82b82b8,0xf2b0e812b4c1eb0e,0xdd2bc1f2b60f2b50,0x83e04b4b2b4b4b2b,0x4c14c13e04bae00e,0x4b4b14b4b14c14c1,0xe4bcd31f70fbd9e0,0xe093e061000d005,0x2d0e0ab0e0cb0e04,0x2e01012b12b4b0e0,0x4b2b12b12b12b12b,0xbdbbbdb3e04b12b1,0xbbb4b4bbb1dbb1db,0xdb1ddb6d9e04bbb4,0x13e01e16b0105e4b,0xe041f3e01004bae,0xb0e00b0e09b0e07c,0x4b6e12e0104b0e03,0x4bfb1c1cfb9e01e1,0x3bbe66b66b3e65e,0xc0a3f03e3b5e1011,0xb0b3b03b00b09b07,0x99001b05e3b0b9b9,0xb01b223e041fdb00,0x1b4b00c07b06c051,0x1b4b82b80e2b0e0,0x808004b4bbb11b10,0xc1b8b4b1b1b6c0e0,0xb01e91b4b1b4b1b6,0xe2521b2e21b201b1,0xe901e1b0c2e1b50,0x6b2626b262e20e4f,0x5282e2021e90c2e9,0xc00c07b07b05282,0x2723220c5e27b1e2,0x7b22eb2eb20c2327,0xb26b6b22621b221e,0x772231e202266226,0xeb2eb0e2c6f32272,0xb1e21e092b92b0c2,0xb2b1b0c2b1b2b1b2,0xe90c2e91e23e01b1,0x1b1e7b5e25e01e21,0x81bbbb12b882b20,0x1e4b8b1c1c8b0080,0xe07c7c004400ec0,0xb03c0ab0a1e01b55,0x4b4b2b2b0e01b4,0x34b4bed22f004b4b,0x336b36b6b33638b3,0x3e350e3235303366,0xb2b0b2b5b3eb3eb,0x2b1e37b2b7b2b1e0,0xe7b3e05b5b2b5b5b,0xe01e31e03e5b1e31,0x1c01e31e5b1e31,0x6c0e09b9b00cbcb,0x2c038b08b771e0a,0xb82b80e2b0e08b4b,0x4b4bbb1bb1004b4,0x1c1b22f1ced08080,0x882b708b3e4b001b,0x1b8b800818bbb12b,0xb04b8b4b8b006c1b,0xe00b0b00abab008,0x5b1e08b330ab07b,0x8b4b2b2b0e08b4b,0x38b4b6c8b004b4b0,0x6b36b3638b37370e,0xe323538373738363,0xe0b5b3eb3eb3e350,0x8b1e31e7b08b8b01,0xb00b0bab0b03e5b3,0x7b07b03e5b1e31e7,0x7b1e35b05b0301e3,0x83e00e35b331e5b3,0x83e04bae0d6f801e,0x6e89e08084bae11e,0xb4b1b6c1b8b1e84b,0x5504b8b4b8b1b4b1,0x82b552b2201b2b2b,0x1b22b5881e1412b1,0xb3c2b7baa2b552b2,0x1b1b2b01e182b9c2,0x1b2b1b2b88002b2b,0xb0e82b881b2b1b2b,0x21b8b9c114c82b82,0x82b50522b252b520,0xf72f2b01e1fd12b1,0x6c2b2b88002b2b90,0x4b2b51f8b2b2b82f,0x81e1412b182b9c2b,0xbaa2b552b0e22b58,0x82b0e819c2b3c2b7,0x9c114c82b2b1e82b,0x2b770772b3301b8b,0x881e1ab12b182b33,0x332b0e72b3a2b1ba,0xd12b182b9c2b5b2b,0x2b2b1c1c2b01e1f,0xb4b2b886c2b1b2b0,0x82b82b0e82b889c2,0x78b2b2b7079c114c,0xb2b01e182b30372b,0xb2b1b2b002b2b8b8,0xb182b8b2b8b2b888,0x3a2b1ba881e1cb12,0x2b5b2b8b32b0e72b,0xe82b2b882b88189c,0xe00d009c114c82b0,0xcb0e040e090e0112,0x4b0e03b0e0ab0e0,0x14c14c1bb1bb2e01,0x4b14b14b4b14c14c,0x1dbbdbbbdb9e0100,0xbb4b4bbbfd1dbbfd,0x4bdb1ddb6d4bbb4b,0xe10101e1a0f0105e,0x40e0e4f3e01004ba,0x3b0e00b0e09b0e0,0xe14b6e12e0104b0e,0x5e4bfb1c1cfb9e01,0xa3fdb0044001b0,0x7b0a092f1b05225,0x82b82b0e01b4b03c,0x4b4bbb11b1001b4b,0xb6c0e06c1b01b0e0,0xb4b1b4b1b6c1b8b1,0xbbb12b882b1b01b1,0xb8b1c1c8b0e01b1b,0x7c7c004400ec01e4,0xb03c07b0a0522500,0x4b4b004b4b0e01b4,0xb001c0ed22f001b0,0xa07b0e09b0b00cbc,0xb4b05b08b8b03773,0x4b4b82b82b0e08,0xb1e06c4b4bbb1bb1,0xb1c1b22f1ced8b08,0x882b1c08b1e4b001,0xb1b8b08b18bbb12b,0x8b04b8b4b8b006c1,0xb0e00b0b00abcb00,0x8b4b05b03773a07,0x8b04b4b008b4b0e,0xe46d0b8bbd6c8b0,0xa2f5501b1b0b0bfb,0x6c0e58b08b0b3f8b,0xb0e7ed35522f27b2,0xb1bbcf5b5bbcf338,0xf8b2b88b82b1bbd8,0x8bbcf1b1b8b8b8b2,0xb18b1fd8bbb1fb6d,0x3f06dfbfb8bfb6c8,0x2f6c8b08b0d1f8bc,0xb8b1b1b6c8b8bed2,0xbe1fbcf8b8b4b4b8,0xed8b6c22f1b8b8b1,0xb1c0e4db0b1b70f,0xb0377352251b1b9b,0xab1bc2f770771b01,0xf1b1bccf5b5bccf,0xdb1bccf82b82b1b7,0xcfd1bbb11b11b11c,0x1b8b1b61f01b0db1,0x51b4b1bccf1b6c1e,0x7b51c57b6c7b50,0xc6c01bbbb12b882b,0x4b4b1c1b1b8b8b01,0x1c0e41d0b6c31f6c,0x71c352251b1b9b0b,0x5b5be30df7b36c0e,0xe1b31f6c1be30df,0xc1c6c1c1d6ce30df,0xc8b1b1b8b6c1c1d1,0xa31b3aeda3031c6,0xed011bbb12b882b0,0xd1b4b1b8b0e1b01b,0xbfb0e4db0b1bcde,0x55ed0e21b51b1b0b,0xdf5b5bf30df3773,0x30df0e1bcd1b1bf3,0xbdbfbdb1bfbdb1bf,0x101bed8b0e1bed1,0x140dfae1bb12e011,0xc0db0db01e10d2e1,0x6b1bb14b04b0fb01,0xab0e190e141616b1,0x3b1140df0e1cb0e1,0xbb140df8ebb113b1,0x4bfbdb4b4b2edb1e,0xe01b0081b801c4b,0xe0101bb0bb01b4b,0xf1b0e04b4b41b4db,0xb04b08b06c01b0b0,0xa7b5225001b01b04,0xe1b4b1b3c3c4b1ba,0xbbb171f1bc0f0e80,0x58588251b51b1b1b,0xb6c6c8b00ad1bc0f,0x1b640df4b4bc0f8,0xdcdb1b640df0e01b,0xb01becdbdc41b4db,0x5f1f21b2551b1b01,0xb3c3c640df1baa7b,0xb226252e8581b6c1,0x2ad25266226b26b6,0x22727722320e850e,0x80c2eb2eb0e2d2f3,0x20e19111e80c01fe,0x7bf1f2e296e11e21,0xe20c2e27b21e0c1e,0xae870e876e81e7b1,0xb3630e1ab111e85b,0xe31e16b363636b36,0x3731c3735b2e1311,0xe31c337b1b1b7b3,0x30e850e323531e5b,0xe31b335b3eb3eb0e,0xb22b2b5b2e31e5b0,0x1b2b12bbb181f2b2,0x2b8b2b1c2bec2b1b,0x2b4c440e2b9c2b4b,0xb552b2bd3f1b2b1b,0xe2b9c2b3c2babaa2,0xc9c15f4c9c2b05f0,0xdb99db1b50f5dec9,0xb222bd3f1b2b1b1b,0x6f7b6c6c7b51bec1,0xb0e1b50f07f0c0cf,0x27fdb1b17f8080e2,0x37f1bdb4afbb11b1,0xb8b1b5af2b2b8080,0xe91b4b1b6af1b6c1,0x2521b2e21b21e1b1,0x1e91e1b0c2e1b50e,0x6b2626b262e2947f,0x52e3f2e21e90c2e9,0xe21e0c1e7b825282,0xc232727232e20c5,0x2b2b1e7b22eb2eb2,0xb0dbb2b125f2b2b5,0xb2be2f35f2b112b2,0x8b2b2b7af6c2b2b1,0x90e2b9c2b4b2b8af,0x2b222b2b1b2b4c2b,0xc2b7b2b6c2b57f1b,0xc1b2b1b0e2b9c2b0,0x1b221b6c9c9c9af4,0x266226b26b6b2262,0x32272772231e2ad2,0x2b0c2eb2eb0e2aaf,0xb1e21b2b1b2b92b9,0xb2b1b0c2b1b2b1b2,0x2e91e29f3f1e91b1,0x1e0c1e7b1e21e90c,0x22f60f1e7b5e27b2,0xb552b21e1b7c447c,0xafabaaab57f1b2b1,0xb1b60f2e0df3c3cb,0x67f2b2b82b80dcf1,0x10decbb177f7d45f,0xcf80807d87fbb1ec,0xc8b1c1c8b2b2bece,0xb2b65fec55f4b4be,0xdbb2b104f2b2b72,0x1b2b1c1c2b112b2b,0x9c2b4b2b8b2b6c2b,0x2b8b2b0b2b4c0e2b,0xb2b75f8b2bab2b7b,0xb0e2b9c2b5b2b332,0xb339c9cfb4c8b2b8,0x66336b36b6b33638,0xb3e350e323531c33,0xb0b2b0b2b5b3eb3e,0x37b2b7b2b8b2b8b2,0xb5b5b2b5b5b2b1e,0xb1e31e7b0e0bab0b,0xe31e5b1e31e7b3e5,0xb9b1cc1f1e31e5b1,0xba6c6ca8b8b9bcbc,0xf30e8b772b75f8b2,0x8b8bc1f95f2c2c97,0x1d1ca7f8080e2b1c,0xd1cbb1bb11c10e1c,0x5d808014f1c1d1c0,0xc1b1c1bb7f1cec1c,0xf1c3f0df2b2bc7f1,0xb32b2b1c4b4b4f0d,0x8b2b12bbb1d7f2b2,0x2b1c2bec2b1b2b8b,0x9b2bcb0e2b9c2b4b,0x772b2ba2b6ca8b2b,0xb9c2b2c2be7f8b2b,0xc9c1c4c9c2b1c0e2,0xb8b0babab0b8bdd9,0x2bab7b7bab78b1c8,0x5bdafe7f8b2b8b33,0xb800e8bdd8f0df5b,0xfb24f8beaf2b2b82,0xf7ffbfb8b8b1bb1,0x6c1b1b8b8bb5f808,0xc8bfaf8b4b8b2b2b,0xe31e8b1e0b0bf8b6,0x8b1e31e7b738b370,0x30e0bab0b0b3e5b3,0x1e31e7b6b3636b36,0xb837383733e5b30b,0x31e5b0e334f331e7,0x3eb3eb3e350e3235,0xb2e31e5b37b1e35b,0xe81e1d6f8001df85,0xc1c8bdcf1b1b05f0,0x4bce805e83e4b8b1,0x8b9e04bae13e01bf,0x8b1b4b1b4b1b6c1b,0x1b2b2b552b4b8b4b,0x5881e182b550222b,0x7baa2b552b21b22b,0xb01e182b9c2b3c2b,0x2b881b02b2b1b1b2,0x2b1b2b1b2b1b2b1b,0xb9c114c82b82b2e8,0xb520252b522b21b8,0xb01e10d12b182b52,0x82bf02b2be2f35f2,0x8b2b2b44f6c2b2b8,0xe182b9c2b4b2b4bf,0xa2b552b0e22b5881,0xe82b9c2b3c2b7ba,0x9c114c82b2b1e82b,0x772b772b332b1b8b,0x2b1ba881e182b330,0xb5b2b332b0e72b3a,0x1e10d12b182b9c2,0xb2b1c02b2b1c1c2b,0xb9c2b4b2b886c2b1,0x9c114c82b82b2e82,0x2b37078b2b2b72b7,0x2b8b8b2b01e182b3,0xb888b2b1b2b8b02b,0xa881e182b8b2b8b2,0x8b32b0e72b3a2b1b,0xb2b1e82b9c2b5b2b,0xe09c114c82b0e82,0xc0d4c6bbb6b161e1,0xdab4c47d94c9db44,0x6f4cab24fcb4ccb1,0x36f93f3b4b3b4b3,0xd1bb10dbb010110,0x6f4c14c14c14c14c,0xd0db00e136f14b13,0xdb4b04b008f01d07,0xd1dbb0d1dbbdbbb,0xdbb4bbb36f93fbb,0xdb4b4b7ddb1ddb7d,0xb16b1611d4b4b36f,0x27f415f0e10e0616,0xbfb477ff3f9af47f,0x13f0bfb9b1c9b1c0,0x3f13f3b4b3b4b13f,0x110013fae10d5e11,0x54f01e113f6e1010,0x4b04b0fb01c028f0,0xf4b4b13ffb1c1cfb,0x447c001c4b4bfb13,0x7b522501b1b01b7c,0x2b804b3c3c4b7baa,0xd0bb04b4b001b08,0xec0e04b4b0e0101,0x1b04b04b08b01c,0x1b1bdb44db004b4b,0x8552b55ecf0e21b5,0xf7baa7b558222b82,0xb01b1b0b8f3c3cb8,0xb8f81b82b825f1b2,0xb8fbb11b154fdb1b,0x6c6c1bec1b01b0db,0x8f1b6c1b8b1b6c00,0xb0f801df01b4b1bb,0x11000dbb002b880,0xf8b005bf6c001b0e,0xdb44db004b04b06b,0xc4b7baa7b522501b,0x1b4b001b04b3c3,0x1b4b06c1b0e04b4b,0x558222b8ec8552b,0x237f51b1b7c447c0,0x6f7baa7b55ec2e3f,0xc0e8ec2b46f3c3c4,0x1b1b1bbbb181f2be,0x4b4bec8b1c1c8b00,0xd46f46f01b1b046f,0xc1b01b07d46f28f7,0x1c0bcbcb0b005de,0xb3773a7b7ba08b1c,0x8b082b804b5b5b4,0xe01010d0bb08b4b0,0xc01b0e04b4bfb8b0,0xb008b04b04b08b06,0xb8b0bcbcb0b004b8,0xb5f0e71c3a7b7ba8,0x8772b778332b34f3,0x8b0fcf5b5bfcf81c,0x1c82b8d7f1c2b08b,0xbb1bb11c1d1cfcf8,0xe8b08b06c6c1d1c,0xcf001b1c1bec1c5d,0xb8808b8b01c4b4bf,0x1b1e011000dbb002,0x4b01c038fec007bf,0x8b0bcbcb0b004b0,0x5b5b4b3773a7b7ba,0xc1c004b4b008b04b,0x4b4b8b1e06c4b4b1,0x838772b778332b,0xb7ba8b8b0bcbcb0b,0xc8f338b0e714f3a7,0x8b0e88b2bc8f5b5b,0xb1c8b18bbb104f2b,0xf8b4b8b006c1b1b8,0x8f8bc8f08b8b0c8,0xc8b8b08b0c8ffbfb,0xb1b1b0b440b8bbd6,0xf8b2b58f8b48f552,0x7b26c255ec558bd5,0x50df338b0e75d35,0xb1b1bbd050df5b5b,0xb88bf8b2b88b82b8,0x7d8b050df1b1b8b8,0xc8b18b10d8bbb1fb,0xb9bf07dfbfb8bfb6,0xec6c8bbbf8b0abf8,0x8b8b1b1b6c8b8b5d,0xcbf050df8b8b4d4b,0x5d8b6cec1b8b8b1b,0x51b1b0b440b1b70f,0x71bab1b2b3773522,0xdfab1b511df772b7,0xb70f250df5b5b250,0x1b250df82b82b0e1,0xd1bbb11b11b11cdb,0x8b1b64f01b0db1c0,0xb1b250df1b6c1e1b,0x1c57b6c7b52b51b4,0xbb12b882b7b2b7b5,0xb1b8b8b01c6c01bb,0xb6c31f6c4b4b1c1,0x71c352251b1b0b44,0x5b5b350df7b36c0e,0x1b6c1b1b31f350df,0xc6c1c1d6c350df1b,0xb1b1b8b6c1c1d1c1,0x1b3a5da32b31c6c8,0x1bbb12b882ba2ba3,0xb1b8b0e1b01b5d01,0xb0b440b1bcd5d1b4,0x7735221b2555d1b1,0xd450df5b5b450df3,0xfbdb1b450df2e1bc,0xe1b5d1bdbfbdb1b,0xe66b66b3e61b5d8b,0xc01b01e83bae83bb,0xb0b3b03b00b09b07,0xe85ce85e3b1b9b1,0x20119101e80c4e85,0x296e16b2626b262e,0xb07b050e25202e20,0x6e27b20e80c00c07,0xeb2eb20c23272723,0x3fe870e8781e7b22,0x636b36b3631e85b0,0x50e32353037370e3,0x105b3eb3eb0e30e8,0x5b2e11e31e1011ab,0xb05b0301e37b01b0,0xf81e31e5b37b1e35,0xdf1e16e81bf9e8d8,0xb811df04b4b01711,0xf108b1c4b8b4b1b1,0x5f01b05e1011911d,0x1b6c1b8b8b01c0e,0xe090e0a0fbb2e010,0xb1e0ab0e0cb0e040,0x2e0911df4b1e02d3,0x9e01001e14bae101,0x4b1edb1ebb4b8ebb,0xb881b92f0340df5e,0x6c8b0e01b1bbbb11,0x44001b01e4b8b6c,0x7b0a05225007cdb0,0xb00e5f4b003c3c00,0x1b04b4b001b4b01,0x21b86e1b1e41b6c0,0x3ce8f1b1ea1e581b,0x464468f1e41b1b3c,0xe8f2e41e56b4646b,0x3c3ce8f3ea6e51e4,0x1b3a7a7a3a5e5e8f,0x51b1beb3ceb3ce8f,0x8080201ea1e5a2e,0x6006b06b6b00601b,0xb0e0307070308e56,0x1b1e01e44b0eb0e,0x1b3c3c4b1b1ea1e5,0x1e44b2e41e53e01b,0x1ea5e54e0a003e5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w7,w49,w0,w3,w27,w55,w183],[w0,w3,w6,w27,w35,w55,w183],[w0,w8,w314,w3,w27,w55,w183],[w80,w0,w8,w3,w27,w55,w183],[w0,w8,w3,w27,w315,w55,w183],[w47,w0,w275,w3,w27,w55,w183],[w47,w0,w276,w3,w27,w55,w183],[w0,w276,w3,w27,w55,w183],[w47,w0,w8,w3,w122,w27,w55,w183],[w0,w8,w3,w122,w27,w55,w183],[w47,w0,w8,w232,w3,w27,w55,w183],[w0,w8,w232,w3,w27,w55,w183],[w316,w0,w8,w3,w27,w55,w183],[w47,w0,w8,w3,w27,w82,w183],[w0,w8,w3,w27,w82,w183],[w47,w0,w8,w3,w27,w83,w183],[w0,w8,w3,w27,w83,w55,w183],[w0,w8,w3,w27,w83,w183],[w47,w0,w3,w6,w27,w55,w183],[w47,w7,w0,w3,w27,w55,w183],[w47,w0,w8,w3,w150,w55,w183],[w47,w153,w0,w8,w3,w55,w183],[w317,w0,w3,w27,w55,w183],[w0,w8,w3,w84,w27,w55,w183],[w318,w0,w8,w3,w27,w55,w183],[w0,w194,w8,w3,w27,w55],[w154,w0,w319,w3,w27,w55,w183],[w320,w154,w0,w3,w27,w55,w183],[w320,w0,w3,w27,w55,w183],[w0,w8,w3,w127,w27,w55,w183],[w321,w0,w8,w3,w27,w55,w183],[w0,w8,w3,w27,w322,w55,w183],[w154,w0,w3,w6,w27,w55,w183],[w7,w154,w0,w3,w27,w55,w183],[w0,w3,w6,w27,w55,w69,w183],[w0,w323,w3,w27,w55,w183],[w0,w8,w324,w3,w27,w55,w183],[w86,w0,w8,w3,w27,w55,w183],[w0,w8,w3,w54,w55,w183],[w73,w0,w8,w3,w55,w183],[w0,w8,w3,w27,w55,w243],[w0,w8,w3,w132,w27,w55,w183],[w0,w8,w325,w3,w27,w55,w183],[w155,w0,w3,w6,w27,w55,w183],[w155,w7,w0,w3,w27,w55,w183],[w0,w8,w3,w52,w27,w55,w183],[w326,w0,w8,w3,w27,w55,w183],[w0,w8,w3,w27,w327,w55,w183],[w115,w0,w3,w6,w27,w55,w183],[w115,w0,w8,w3,w150,w27,w183],[w152,w115,w0,w8,w3,w27,w183],[w0,w8,w3,w27,w328,w55,w183],[w329,w0,w8,w3,w27,w55,w183],[w0,w25,w8,w3,w27,w88,w55,w183],[w0,w3,w6,w27,w88,w55,w183],[w176,w0,w3,w6,w27,w55,w183],[w0,w177,w3,w6,w27,w55,w183],[w0,w3,w6,w27,w55,w116,w183],[w178,w0,w3,w6,w27,w55,w183],[w65,w0,w3,w6,w27,w55,w183],[w0,w3,w6,w27,w55,w151,w183],[w153,w0,w3,w6,w27,w55,w183],[w0,w8,w3,w27,w289,w55,w183],[w0,w8,w3,w330,w27,w55,w183],[w7,w0,w8,w3,w27,w88,w55,w183],[w176,w7,w0,w8,w3,w27,w55,w183],[w7,w0,w3,w27,w289,w55,w183],[w7,w0,w3,w291,w27,w55,w183],[w7,w0,w3,w27,w55,w331,w183],[w7,w0,w3,w330,w27,w55,w183],[w7,w0,w28,w3,w27,w55,w183],[w7,w0,w3,w27,w88,w55,w183],[w176,w7,w0,w3,w27,w55,w183],[w7,w121,w0,w3,w27,w55,w183],[w7,w0,w177,w3,w27,w55,w183],[w7,w0,w3,w27,w55,w116,w183],[w178,w7,w0,w3,w27,w55,w183],[w7,w65,w0,w3,w27,w55,w183],[w7,w0,w3,w150,w27,w55,w183],[w7,w0,w3,w27,w55,w151,w183]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 242) (nx := stop_x_7) (decHints stop_P 5860 [0xf8fae145e160e161,0xe100e468f404141,0x43b0e40b0e49b0e4,0xf8f4e145e1f8f43b,0x8fab7c7cab1e41e1,0x1e4fb2e4f8f3d3df,0x43e142e17cab3dab,0x11e44e18c115c8e1,0xc5cabc11df100e10,0x411e48c3d3d8cab5,0x1e48c4e46b0e16b1,0xe1cb0e1ab15e4141,0xb5cab113b13b18c0,0x4bce850e854e85ca,0x60606b06b0601e8,0xe84b7e12213e06b,0x30707030501e250,0xe01e204b0eb0eb0e,0xc7b20c20c27b27b6,0x161885850e84b7b0,0x1e25ec0e8616b16b,0xf37b71c71c37b5ec,0x23feb0ceb0c23f23,0x111e823f01fe823f,0x23f7e1221e1c11df,0xf7b1c1c7bec1e2ec,0xc27b27b23f0c0c23,0xce8fc7b0c7b20c20,0xe832e85837858587,0x1221e1ab111e85b0,0x36b363636b36b363,0xe3a22a5b2e1311e,0x31e5b0e3a1e3031c,0x2a2a0e321e353235,0xe35b3eb3eb0e30e8,0x278f0e26122422a2,0x2ebf7b4e2e11df0e,0xc0e22d0e2fbf7b1e,0x212e212b12b14140,0xb10c2b17b2b1b12b,0x1e24121df1e41b12,0xc1e7b1e21e40c2e4,0x21221e7b5e2421e0,0x74f0e20cf0e26b12,0x88f7b1e21cf7b4e2,0x2e25e10c0e23b0e2,0x193e10c117b1e121,0x1e7b1e296e11e20e,0xe61e7b5e27b21e0c,0xf663e3b2e1222e11,0xb9b7b42243bde62c,0x3b23b24241e3b7b9,0x2278f9221b21e3b2,0x20f5f2f5f3e20cf9,0xc24cf7b223cf7b1e,0x1b2285852b2b0c20,0x94198f91b0c7b1b2,0x8851e290c415cf14,0xb0c3c3c0c7baa7b5,0x1b90f72f1b99db27,0xf81b506f1be2f35f,0x1b7b1b221b81b5c0,0xad1b0c1badad1b6c,0x96dc97cfdc6cf9dc,0xb969cf6dc6b8cf6b,0x9ad8c95c97b92296,0xf1e2c0f0e2ad90c,0xc0cad7ba5fa5f7bc,0xb5c0f82825c0fad0,0xdad37b7a5f7a5f37,0xf7badadeb0ceb0ca,0xb20c20c26f27b216,0x1df9221b2fc7b0c7,0xe2adf5f274f922e1,0x7b2203f7b4e2f5f0,0xb2b85850c20c2a8f,0x411b0c7b1b21b222,0xc631df941acf149,0xc0c7baa7b5885229,0x1b99db27b220c3c3,0xb02bf1e080508050,0xb4b1b6c1b7b1b221,0xb06b0604b1b0c1b4,0xb92293e06b060606,0x24b90c94b4b95c97,0x707030508282500e,0xe204b0eb0eb0e030,0x20c20c27b27b6e01,0xb3363a334b7b0c7b,0x1df0e366336b36b6,0x320f0e323300e373,0x92b92b5b3eb3eb0e,0x2b3e31e21b2b1b2b,0x90b1e95b5b2b5b5b,0x1e31e23e5b1e31e2,0xa221e31e21e31e5b,0xe21cf91e2ebf91e2,0xfa2e203f0e23cf0,0x2b92b0c0e22c0e22,0xea2a2e21b2b1b2b9,0x1e91b1b2b1b0c2b3,0x90c91ea1e29831df,0xe2a21e0c1ea1e21e,0xf1b82f1b999b1ea5,0x4f84f1e7a22a1b44,0x1df99b84f1b2c2c8,0xe7a22a9a31df9b93,0x2a84f92c2c84f9b1,0x784f2c2c84f1e7a2,0x91e2a221e72a2a3e,0x4cf0e288f91e2fbf,0x5b0e27a2e2a8f0e2,0xb1b2b92b92b0c0e2,0x7b2b0ea21b2e21b2,0xe91b1b2b1b0c2b1b,0x90c2e91e29b31df1,0x7b21e0c1e7b1e21e,0xb8b1b990b1e7b5e2,0x5337353a22a1b8b1,0xb0e3a3a3a0e37353,0x22a90b0bab90b3e5,0x3a0e36b3636b363a,0xdf0e3a22a3e5b33a,0xe5b33a3a2e303c31,0x3a320e3835383531,0x5b3eb3eb3e32a2a3,0x1f1b990ba0e3a0e3,0xbaa3a22a1b4bf1b5,0xb5b20f20f3d31df8,0xbe31df90b20f1b5,0xb30b93a22a9f31df,0xa22a20f95b5b20f0,0xb20f3141df041df3,0xb32a2a3a2320f5b5,0xe96cf9090e45b35,0xdf4946b46b6b1e40,0x931dfcb1e90e1241,0x93b0e9e31dfab1e9,0x1414414c14c8c93b,0x5c4c5c14c41e10e4,0xe40e1db14c18c4c1,0xc3d3d8cab5c5cab1,0xcab1e496e48cae48,0xdf1341df1615cab5,0x98f09141661e1441,0xe10631dff3f97cf,0x31df9b831df5c0b9,0x1df0bb31df5c9b9a,0xf8c3b93b8c56f9f3,0x42e156fae143e156,0x9941e156f117c6e1,0x8c8c56f5c7c7c5c4,0xc9494fb949fb456f,0x421e420e57c5c7c5,0xb57b7b216f7b27b4,0xc7b27ba7277aa257,0xb8b1b8b1e4fc7b23,0x8b1b4ea1e5858551,0x4fb1e48b1b3c3cfc,0xea3e51e4fb4e43e5,0xe5255fc3c3cfc7b2,0x8272778221ea7ba3,0xf3e2a60df40e20e5,0xe20c4e27273e226,0x94491e20e57e2828,0x91e1b0c1b3ea1e1b,0x4940c94a4a4fb994,0x643e61ea1e0c1ea9,0x1e51e83b6e61e50e,0x3b1ea1e51e83b2e8,0xe500fe81e3b5e51e,0x1e14111e802f2e81,0xe56b161616b46b16,0x3c02f3ea6e546e11,0x3a7a7a3a5e502f3c,0x2feb3ceb3c02f02f,0x605e81ea5e502f0,0x8e566006b06b6b0,0xeb0eb0e03070703,0x1e84b2e81e57e84b,0xa003e546e11e53e0,0x9e809f81ea5e54e0,0x541df141e11e83e5,0x11ea1e53c641df3c,0xea1e51e11e50e141,0xc0e361338b331e51,0xe340e390e31c0e31,0x2b12b12b5b0e32d3,0xb2e31312b12b12b1,0xbab0b0b5b12b15b2,0x7b3e5b1e31e7b0e0,0x1e5b1e31e5b1e31e,0x34e1ab3e16b312e3,0x31c0e31335b2e11e,0xe37b0e37b0e31c0e,0x2e3135e15b0e33b3,0xe5b1e31e7b1e15b1,0xdf3e61e31e5b1e31,0xb31135e13bde6741,0x9b9b3ab7b7bab3e3,0x31e3b37b7b31e3b3,0xc1c0bab8b0b3b33b,0xc88b71c8b1c1c8b1,0x8b38b7b7bab88b71,0x8b5b5b170df1c38b,0xbab1c0b1dab0b1c,0xb61c60b6b1c6bab6,0xb0b3ab7b7b0b6ba,0xe31dab5b5b1c0b3,0x331c1c33ab1e7bab,0xab170df5b5b170df,0xc71c835ab27b27b5,0xbeb5b170df1c8371,0xbab37b7b31c1ceb5,0x80705b35b37b5b5,0x6b06b6b0060708,0x83502020500e366,0x4b0eb0eb0e083707,0xab01c1e00bcc8b0b,0x4b4b38b8b38b7b7b,0xb7b0b3e04b8b5b5b,0xb5b4b0b30b0b3cc7,0x330e07b004b4b5,0xb5b4b37b7b31e033,0x1e1b1e95b35b37b5,0x1ea352725272e2a2,0x1e91b1b5b5b0c1b3,0x36b2626b262e291c,0x2e2995b5b0c93aa,0xc5b5b0c3aa3ab2e2,0x252831e233222e30,0xa322eb2eb20c2835,0xb0b1dab00b0ecba3,0x6b6babbbab0b0aba,0xb841dfabab4c6b0b,0xb0e14ab90b9ab40,0x4c1dab3b0b3babab,0x14c14c1bb1bb14c1,0x1370df4c110ecb0e,0xcb0b1eab0e11d14c,0xdfbcbc370df0bcb,0xbbab0bbbabbbab37,0xbbb370dfab0babcb,0xeab0bcbcb0babbba,0xf0b1161cb0bcb0b1,0xae1ab5e16161941d,0xe0b1c0b00b10b1bc,0xe140e0b1c0b40b00,0x1bc0b3b0b3b0e0b0,0x5cab1e1bc0e10b9e,0xbcacacbc1e0bab5c,0x1e0b5cab5cab1e0b,0xc5f5e1cb0e15c9e1,0xb9bcbab5c5cab4e1,0xfa41df100e101cb9,0xbb17ebbc5facacc5,0xb16b0e16b1b41df1,0x9bdbcb1ebbc5fbb6,0xf192e14141cbcb9b,0x1cb15cab5cabc41d,0x1dfc5f119bcb9bcb,0x1e6112d3b113b1d4,0xdf661e83b81e75e8,0x3b1e71ea3bde6e41,0xe81e71e3b1e7a71e,0xb0601e84b81e704f,0xe13e06b060606b06,0x20500e74b2e11e71,0xeb0eb0e05e75020,0xea1e71e03e71e04b,0xf16b166115e81e71,0xa5a0e7616b6bf41d,0x2c12f12f5e75a2a2,0x7be812f12feb2ceb,0xa41df111e812f81e,0x71ea12f2e11e74e1,0xe7a712f2c2c12f3e,0x1e73e55e81e71ea1,0x50e14111e8870df8,0xf1e71e542e11e71e,0x5e5870df2c2c870d,0xe7a2a212121e81e7,0xdf81e75e8a2a2a2,0x70e1c41df111e897,0xdf1e7970df2e11e,0xe81e7970df2c2c97,0xf111e866f83e78a9,0x1df2e11e74e1d41d,0xc2c151df1e71ea05,0xe71ea1e7a7251df2,0x71ea88b38b8ae8b1,0xb8b8b2c2c19f8b1e,0x8bcbfb9b351dfcb9,0x71ea6b8b68b6b8b6,0x719fcb2c2cfb9b1e,0xf2c2c19f3e71ea0e,0xf8b5e75a2a2a5a19,0xe78b8beb2ceb2c19,0x80301e8b1e71ea1,0x1e71ea08b1e0808b,0xb0608b8b2c2c4b8b,0xea3e06b060606b06,0x4b4b2c2c4b4b1e71,0xe05e7502020500e7,0x3e71e04b0eb0eb0,0xbcbcb1e71ea1e71e,0xbcb9b351dfcb09ba,0xcb6bbb6bbbcb9b0c,0xe14cb99b9cb49bcb,0xfcb3b9b3bcbcb9b0,0x4c1bb1bb14c14c29,0xb1e1cbcb15c4c5c1,0xb0e11d14c129f4cc,0xfcb9b9bcbab5c5ca,0xbcbbbcb29facac29,0xfcbbbcb9bbbcbcbb,0x9b9bcbcbbbcbbb29,0xcb9bcb5cab5cabcb,0xb09b10b162e1619b,0xbfb9b49b00e9bfb9,0xb9b3b0e9b0e140e9,0x1acae1cb5e1fb9b3,0x1e1ac3e10b117c5e,0x1eac0b9b9b0b1e7c,0x9b0b1eac0b9b9b0b,0xf6e870e87ae89b0b,0x61e1451df111e833,0x131131e16b1616b1,0xab1e1bab0e833f2e,0xf5b5b33f331c1c33,0x335ab21b21b5ab33,0x5b33f33f3371c71c,0x1df333f33feb5beb,0x5bab3651df7b1b55,0x7870e85b35b31b5b,0x6006b06b6b006088,0x7033502020500e86,0x84b0eb0eb0e03370,0x31e13e01e84b01fe,0x30e01b004b2e1311,0x4b37b1b31e033003,0x5ce85b35b31b5b5b,0xe80c88a1e8785878,0x6b26262e20e19111,0x92e131136b26b262,0xb0c3aa3ab2e202e2,0x330e23230e80c5b5,0x335225220f3231e2,0x1a3a322eb2eb20c2,0xe100e1451df101e,0x40e190e1bb16b16b,0x39f13b13b0e1ab11,0xab4e139f1cb00fe1,0xcbc39f0bcbcb0b1e,0xb1ebb0b1ebb39fb,0xbcbab0b1ebb39fbb,0xb0bcb0b1eab0babc,0x551df330b2e30e7c,0xb5b6e324e320f4e3,0xa1b1ea331b2e35e1,0xe30e0bab0b0b3e5b,0xa3e33e5b0ea1baa3,0x3e30e71e5b0ea1ba,0xe71b2e71b775b2ea,0x39b1b31b1b34e737,0x32a31b1b3651df1b,0x5e1bfc5b35b1b3a2,0xb1b1b5b5bfc1b1ea,0xb1eacb1c0babcb0,0xbfc1eaabcb5b5bfc,0x201101e61eafc5b5,0x3e3b1e180e28212e,0x6e66b0e66b9e6466,0x526b2526b2e2023b,0x20e63b03b07b07b0,0xb23b232727236e24,0x8380e31e3b22eb2e,0x36b3666b66b0e613,0xe650e323536b3737,0x1e63b3eb3eb0e30,0xb663e3b1e31e1011,0xe37b07b03b00fe6a,0xb37b1e33b03b0301,0x91db0db1b01e31e3,0x52250030f404b4b1,0x44b03c07b0a0440,0x40e044b6b66b60e,0x4b99b90b940e05c4,0xb95e40dbdb093b3b,0xbab5c5cab10e919d,0x430f4dbdb4b4b8cd,0x5c05c5c02e400400,0x4646b6e44b04b0ab,0x2e40e01e48c4e46b,0xc0e9cb0e9ab91e49,0xc4b4bab993b93b98,0xdf42e0db0e010e05,0x851dfcb1e0400751,0x3b0e0951dfab1e0,0x5c5cab5e41e04b0e,0xc0043e04003e4bab,0xe4b9ae44b8e44e05,0xab3e0a51df010e01,0xbcbcb0b2eabcbcb,0xe0b51dfab2e03e4b,0x3b0e0ab0040e090,0x5e0cb3e00b004b0e,0xcbcbab0bcbabcbab,0xbcbcb0b3e4b0bab,0x4b4b0b4b4b0b1e4b,0x5c5cab1ecb01d1c0,0x9b1dcbcb9b9bcbab,0xb680df1d1cbcb9b1,0x5c5c00e9b1d1c4b4,0xb0ecb00cb00ab5c0,0xb9b3ecb4b04b0cba,0x6bcb69b6b9b1ecb9,0xf0ecb4b4b680dfcb,0x99b40ecb9b9b920d,0xe05c4b4bab9cb49b,0x680dfcb9b4b4bcb0,0x10e0cb9b3b4b3b4b,0x1e076fcb2e01d0e0,0xcb00441e0d51df9,0x1ecb1e04b0e03b0e,0xcb9b9bcbab5c5cab,0xb6e05c009b003e4b,0xcbcb9b9b3ecb1e0c,0x7e4bcb9b9bcb3e4b,0x51dfab10b1abab0b,0x6b0b6bcb60b0ecbe,0x4ab90b9ab40babab,0xb3b0b3b4bab0b0e0,0xbcbab008ffb049fa,0x49f0bcbcb0b2eabc,0xe0b49ffb4b4b49f,0xcb00cbcb00ab0ab0,0xbcbabcbab4b04b0,0xb49fab0babcbcbab,0xbcbcbab0babcb4b4,0xb4b0bab4b4bab0ba,0x9b9bcb5e41edbcb0,0xb8cdb10e919ab9cb,0xb9b9bcb2e49b41ed,0xacac8cab900e909c,0xe46b4f51df99e48c,0x94497e48c46b46b0,0xb9ab99bcb9bcb4e4,0x909db91912e93b93,0xb46b0e400e9920df,0x3b93b0e91e490e46,0xb495e41edb920df9,0x41edb8cdb0bcbcb0,0xbcbcb0b0e490e40b,0xe48cae48cbcbc8c0,0xe6cb0bcb0b95e494,0x80e28212e21e1611,0xe627e64663e3b1e1,0xb5e646626b0e66b2,0xb6b2526b25242e23,0xb2e2420e61e3b1e7,0x772272061df33e23,0xe3b22eb2eb23b232,0x31380e31e1611e61,0x6ab663e3b1e31e18,0x67b2e66b2e636b3e,0x3736b3733b6e630e,0xe3b0e39b331e7b6b,0xb0e30e650e323531,0xe31e3b1e33b3eb3e,0x54400db1b1bdb3b2,0x66b26b5565540e29,0xc7c7baa7b6b56b62,0x191dbdb44db8c3c3,0xb6961e401e40db8c,0xc45c6b46b6966b46,0x5c0e404044b47c45,0x3b8c99b90b94005c,0xb0660db01044093b,0x40e06606b6b06b6,0xb03b00b0b009b9b0,0x2250400cc1b1bdb4,0xb4b3c3c4b7baa7b5,0x40040404b4bdb44d,0xe044b44b45c45c1e,0xe646612e69405c40,0xe13b5e67c6646643,0x49161df943e3b02f,0xb0b6bcc096b4047c,0x90b40e61e3b0b9b9,0xdf0b7c0b3e3b0b94,0x61df9b7c9b9b9261,0x642e61669e3b0b93,0x3b2e6ab5e640e646,0x46b4043e3b02fe1,0xb0b0e4461df446b4,0xb0e40e61e3b0b9b9,0xb0b2e45e3b0b0e49,0x67c66cb2e61667e3,0xfe13b2e60b660b6e,0xb7ccc7ccc3e3b02,0xb6b0b01e0b9b0b,0xb0b42e0b1e3b6b0b,0xb0e61e3b0b0b40b9,0x60b66ab6612e6be3,0xe13b5e60b0e6ab2e,0xb6b0b00b3e3b02f,0xb0babcc5ccc6b0b0,0xb40b1e3b0e0b9b0,0xb5e3b0e640e0b9b,0xc0cc7ccc7c7e3b1e,0xcab1e4040751df07,0x9f010e03e4bcc7cc,0xbab7c7cab1e43e05,0xb0e09b0e042e03e4,0xe04004b0e03b0e00,0xdfdbdb7c2e4b6e49,0xdf49161df91e4d50,0xb661df696b464461,0x4b30f7c5c7c7c5c6,0x4054fdb030f30f4b,0xf3f919761dfdb499,0xf30f5c7cdb5c1db,0x40040030fdb4b4b3,0x4b05c7c07c7c02e,0xdf949861df40e04b,0x5c9b90b5c9494961,0xb4b3b930f8c0b99b,0x4007c4b4b5c30f93,0x2e0a61df0e010e04,0x1e0b61df9b1e030f,0xb0e03b0e0c61df0b,0x4994040ccdbcc7c4,0x41e03e4bcc7ccc5c,0x3e4b5c7cdb5c499,0xb494944e07c0043e,0x4646b4642e4b9494,0xab0e47c2e41e7c6b,0x7c4b4b7c7cab7c7c,0x4d61df41410e469f,0xb0e49b0e40e030f4,0xdc069f43b43b0e40,0xfab7c7cab1e4028f,0x69fdc4b4b69f69,0xb04b0ab07c040044,0xc4b4bab1e47c2e44,0xb076f00b01e0b7,0x3e0fb010e04bce0b,0x3e4b1e0bab5c5cab,0xe00b0040e091f3e0,0x5e00b3e04b0e03b0,0xb4b2e0b1e4b1e0b,0xb9b0bcb0e9b0b9b,0xb9b0b0b9b0b0b9b,0x9b0b6b9b60b6b9b6,0x7c01cfb0ac9b0b4b,0x9b0b9b9b0bfb7cfb,0x4bacac10e9b19b1c,0x7c7c07c7c0acfb4b,0x4b04b02e0b000b00,0xe9b49b0b0e9b7c0b,0xe0ac4b4bac7c9b40,0xb4bac9b9b0b4b0b0,0x1df9b009b9b3b4b3,0x7c4e01c0e010e0b5,0xf61df41e0e61df,0x9b0b4b0e03b0e09b,0x9b0b9b0b09b09b0b,0x4b0b0b9b0b0b9b0b,0xcfb7c1e04b4b0b4b,0x3e4b0b9b9b0bfb7,0xb9b0b1e00b6e07c0,0xb0b4b4b0b1e4b0b9,0xb0b60b6b0b60b4b4,0xe0bbcce0bab3e0b6,0xb9b0b0bfb0b10b10,0xb0e040e0b91f0b40,0xfb0bc0b3b0b3b0e0,0xb1e0bab5c5cab0fb,0xb05c0fbfb4b4bbcf,0xb04b00b000b0b00a,0x4b4bab0b91f1e0b4,0xdf40b461e45e0b5c,0xb0e40b1e46464071,0x41410e41efbbc8e0,0x4fb1e414171df4fb,0xfbbcfb0e0bfb0b0b,0x4371df486f4041e,0xe4861df1e4471df4,0xcacbc0e0b7c0b0b0,0x43b3b1e40b2e4bca,0x40b44571dfbc443b,0xb9b0bbc2e0bbc6e,0x69b62e0b4991e49b,0xb671df0e9b699b9,0x1cdb1cac9b0b9b9b,0x9b0b9b9b0b4994db,0xdbacac19b9b9191c,0x9b9b0b4994acdbac,0xc91f9b099b909b0b,0xb0b90b9440b441ea,0x9b0b9b0b0e494940,0x9b93b9b3b9ac9b]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w152,w7,w0,w3,w27,w55,w183],[w153,w7,w0,w3,w27,w55,w183],[w0,w8,w3,w332,w27,w55,w183],[w333,w0,w8,w3,w27,w55,w183],[w0,w8,w3,w295,w27,w55,w183],[w334,w0,w8,w3,w27,w55,w183],[w0,w8,w3,w27,w335,w55,w183],[w0,w336,w8,w177,w3,w27,w183],[w178,w0,w336,w8,w3,w27,w183],[w0,w8,w3,w337,w27,w55,w183],[w0,w8,w338,w3,w27,w55,w183],[w0,w8,w3,w339,w55,w183],[w0,w8,w3,w340,w55,w183],[w341,w0,w8,w177,w3,w27,w183],[w161,w0,w8,w3,w27,w55,w183],[w342,w0,w3,w27,w55,w183],[w0,w8,w28,w3,w88,w55,w183],[w56,w0,w8,w3,w27,w55,w183],[w176,w0,w8,w3,w88,w55,w183],[w0,w8,w3,w150,w88,w55,w183],[w153,w0,w8,w3,w88,w55,w183],[w0,w8,w3,w27,w343,w55,w183],[w344,w0,w8,w3,w27,w55,w183],[w163,w0,w8,w3,w27,w55,w183],[w176,w0,w296,w3,w27,w55,w183],[w176,w0,w297,w3,w27,w55,w183],[w0,w297,w3,w27,w55,w183],[w345,w0,w8,w3,w27,w55,w183],[w176,w0,w8,w3,w27,w164,w183],[w0,w8,w3,w27,w164,w183],[w176,w0,w8,w3,w27,w165,w183],[w0,w8,w3,w27,w165,w55,w183],[w0,w8,w3,w27,w165,w183],[w176,w121,w0,w8,w3,w55,w183],[w91,w0,w8,w3,w27,w55,w183],[w167,w0,w8,w3,w27,w55,w183],[w0,w177,w3,w346,w27,w55,w183],[w347,w0,w177,w3,w27,w55,w183],[w347,w0,w3,w27,w55,w183],[w0,w8,w3,w27,w348,w55,w183],[w65,w0,w8,w177,w3,w27,w183],[w0,w8,w177,w3,w27,w116,w183],[w92,w0,w8,w3,w27,w55,w183],[w169,w0,w8,w3,w27,w55,w183],[w0,w349,w3,w27,w55,w183],[w0,w8,w3,w170,w55,w183],[w0,w8,w3,w171,w55,w183],[w178,w65,w0,w8,w3,w27,w183],[w94,w0,w8,w3,w27,w55,w183],[w0,w8,w3,w27,w350,w55,w183],[w65,w0,w8,w3,w150,w27,w183],[w152,w65,w0,w8,w3,w27,w183],[w8,w3,w27,w76,w55,w183],[w108,w0,w8,w3,w27,w55,w183],[w108,w8,w3,w27,w55,w183],[w351,w0,w3,w27,w55,w183],[w0,w8,w3,w27,w77,w55,w183],[w0,w8,w27,w77,w55,w183],[w172,w0,w8,w3,w27,w55,w183],[w172,w0,w8,w27,w55,w183],[w210,w0,w8,w3,w27,w55],[w173,w0,w8,w3,w27,w55,w183],[w0,w352,w3,w27,w55,w183],[w0,w8,w353,w3,w27,w55,w183],[w175,w0,w8,w3,w27,w55,w183],[w354,w0,w8,w3,w27,w55,w183],[w0,w8,w3,w294,w27,w55,w183],[w0,w8,w355,w3,w27,w55,w183]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 242) (nx := stop_x_7) (decHints stop_P 4866 [0x41410e460e49b464,0xe400e4771df4041c,0xbac43b43b0e49b2,0xb0b9b0b4e49b0b9b,0xc9b0b9b9b0b0b9b0,0x9b0b1e4fb1cfb1ca,0xfbacfbacac1c0b0e,0x91f0b0e9b0b1e4ac,0xac0b1e40b3e41eac,0xb90b0b699b9b0b9b,0xfb0b1910b0b960b0,0xb0b900b0b97c0b09,0xb3b93b0b0b90e49,0xb490b91e41e0bbc,0x9fb4dbfbdbfbbc7e,0xfbdbbcfb1e0b4fb9,0xb7c49961df94fbdb,0xb944bcacacbc1e0,0x1e0bbc949bc40b44,0xe580e184e10e6166,0xb5e640e63e3b1e11,0x42e63e56b1e66b46,0x51e3b3ea6e53b2e6,0xb3a7a7a3a6b2e56b,0x5e53b3beb3beb0e3,0xe6108080e01e3b,0x56b1e51e66b66b6b,0xb0e0307070306b2e,0x1e51e01e63b0eb0e,0xe51e600e63e3b1e1,0x54e0a003e53b6e61,0x184e1611e61e3b5e,0xe63e3b31131e180e,0xb1e66bcb6b5e6cb0,0x63b5e6cb66cb2e66,0x871df3ab1e7bab0e,0x5cb1e3b33cb9b9b3,0x6b6bcb35cb27b27b,0xb0e3b6b37cb9b79b,0xb920df33b3beb3be,0x3b33b31e3b3cb7b7,0x6b6b00e6108080e0,0xb3502020504e66b6,0xeb0eb0e06b370706,0x31131e11e01e63b0,0xb003bee600e63e3b,0x7b31e03300330e07,0x1e63b33b31e3b37b,0x380e28212e21e161,0xe627e64663e3b311,0xb5e646626b0e66b2,0x3b3aa3ab2e202e23,0x1e2330e23230e61e,0xb26b3522526b6b23,0x33b33b322eb2eb23,0xe8b1e30b8b1e0b1e,0x330e73e5ba7b7ba1,0x1df0e36b0e36b36b,0x6b1e36b335bae387,0x7b7baa0e0bab0b0b,0x1e342e30e73e5baa,0x5ba5ba1e5ba7b7ba,0x76b76b6b0e79b3e7,0x8b8b31e7444e731e,0xbcc0bcb9b8b9b0b3,0x5b5bacac1ea8b1c8,0xb9b3cb9b30e7ac8b,0xbcb5b35b9b3a3a39,0xb3ea9b9b0bcb9b0,0xbcc3eacb9b5b5b9b,0xe10e61661eaac5b5,0x3e3b1e71e180e184,0xe66bab6b5e6ab0e6,0x63b2e675e6a666b1,0xa1e3b3e7ab71ea0e,0x776b77ab75a2a2a5,0xeb3beb0e3b776b6b,0x1e71e3b1e7a73b3b,0xe11e0801080e01e6,0x6b06b0e63e3b1e71,0xe63bee600e66b2e6,0xb76b0e7502020500,0xe03b0eb0eb0e0776,0xe71e3b1e71e03e71,0xe3b1e71222e11e61,0x22a3bde6a60df663,0x23b1e7471e3b1e7a,0x51e10e61661e723b,0x50e64663e3b1e71e,0xe71e53b2e672e63e,0xb7737e75e51e3b1,0xb8b0b0babbe7ab77,0xbfb8bcc30b0b30e0,0xfb8b5b5bbcfb1ea8,0x6b30b0b6b0b6b0b3,0xb0b3ea0e0bab0b0b,0x3a430e7ab0b5b5b0,0xb5bcc1ea5b35b34a,0xb46b4640e51eabc5,0x5e50082b81b20646,0xb3c79f2b3a7a7a3a,0xb001e479f9ceb2be,0x79f2b3ea3e5002b1,0x59f0e4079f1b2b3c,0x1e51e479f2e41e50,0x1ea5e54b03c0a0a0,0xb6e61e566b66b3e6,0x53e3b1e11e501103,0xb5e53b03b0a0a01e,0x221b1e01e51e41e3,0xb1b3c3c4b4b1ea1b,0x44b3e42243e03e54,0x71df971df552551e,0xc2a2a5e04e5a2e5a,0xb0e21ea4b23c24b0,0xb82b61b6b2b6b962,0x1b1e252b81b52b51,0xf2b31b72b71b32b5,0x2b1b1beb2beb1b89,0x25f2b1b1b2b1b2b9,0xb2b1b2b1b1e22b1b,0xdb1b1b2b1b89f2b1,0xb92299761dfdbdb9,0xdb90c989fdb95c97,0x9f7b6c6c7b1b221b,0x21b26c1b89f0c0c8,0x6c7b0c7b21b21b1b,0x1df7b4e2eb3e57e2,0xb1e21e094491e2b7,0x3e01e1b0c1b1baa1,0xe594940c94a491e2,0xb1e20c2e24e0a000,0x1b6c1b6c1e4a7ba7,0x2ea1b7b226c1b3e5,0xe46c1b3c3cfc6c1b,0xe424243e54861df1,0xe599f502e51e4fc6,0x55fc3c3cfc7b5ea1,0x227a722a3e52557b,0x1ea7ba7b23c2fc7b,0xe57272270e20ce2,0xe21b21e1b94491e2,0x99491e1b0c1b1ea1,0xc94a4a42e24961df,0x21e0c3ea0e594940,0x1ea1e20c2272270e,0x2a1b8b1b8b1b990b,0xe3a33838b380e3a2,0xa90b0bab90b3e5b0,0x363636b36b363a22,0x3a22a3e5b3a1e36b,0x2e3a335337353537,0xe321e35323531e5b,0x5b3eb3eb3e32a2a0,0x3631b38380e3a2e3,0x3e3233a33636b36b,0x21e1b1e95b3eb3eb,0x290b1e93e5b1e31e,0xb3e31e23e5b1e31e,0xe21e31e2321e31e5,0x5061b6b2b6b962b0,0x1b1e252b5082b81b,0xf2b31b72b71b32b5,0x1b1beb2beb1b190d,0xb002b1b001b2b92b,0x2b1b2b1b2b1b1e22,0xb901b1b2b1b190df,0x97b92290a61dfdbd,0xdb90c9190dfdb95c,0xb00c07b06c01b220,0xc7b21b21b21b21b4,0x21b0e21b0e26c7b0,0xd71df7b4e2022642,0x22d0e2e71df7b1e2,0xe1b1e21e01e40c0e,0x2e41e23e01e1b0c2,0xe07b00202e21e40c,0x10e21e7b1e242e24,0x4e20226b4221b0e2,0x81df7b1e2f71df7b,0xe01e90c0e23b0e20,0xe01e1b0c2e1b1e21,0x2e21e90c2e91e23,0x1e20c2e24e07b002,0xe122101101e61e7b,0xbbe66b66b663e3b2,0xb03b07b09b042203,0x31e3b23b23b24243,0x6b6b33631b38380e,0xe323303366336b3,0xe95b3eb3eb0e340f,0xe03e5b1e31e21e01,0x302e23e5b1e31e23,0x1e31e2a21e31e03e,0xdf91e21b0e21b0e2,0x2022f71df91e2d71,0xc0e22c0e240fa2e,0xc1b1ea1e21e01e9,0xc91ea1e23e01e1b,0xe24e0a00202e21e9,0xb01b999b1ea1e2a2,0xfa9f1e7a22a05bf1,0x1df90a9f1b2c2ca9,0xe7a22a0b61df9b85,0x20a9f92c2ca9f9b1,0x2a1e74b02c01e7a2,0x21b0e21b0e21e72a,0x81df91e2e71df91e,0x7a22b71df0e20220,0x1e01e90c0e25b0e2,0x3e01e1b0c2e1b1e2,0x202e21e90c2e91e2,0x7b1e20c2e24e0a00,0x2a08b1b01b990b1e,0x3a0e3838b380e3a2,0xb0bab903e5b33a,0xe36b3636b363a22a,0xa27b203e5b33a3a0,0xa0e373535337353a,0x3535b05b00e303a3,0x2a2aa33a322e3532,0xe35b3eb3eb3e35b,0xbf1b01b990ba0e3a,0xf40f38b1b3a22a06,0x1df9040f1b5b5b40,0x93a22a0c61df0b95,0x40f95b5b40f0b30b,0xa3181dfa2b71df20,0x234b05b03281df0a,0x35b340f2a240fa3a,0x20202a71df5055b,0xfa0020e020e50020,0xb6e527e50202181d,0x3c4b4b1ea1e01e44,0xe44b2e43e04b1b3c,0x6b44640e51ea5e01,0x82b66381df46b46b,0x3a5e581b22bad06f,0xbeb3c94f2b3a7a7a,0xf1b2b3e494f9ceb2,0xb3ea3e51b81f2b71,0x1e494f1b2b3c94f2,0x494f2e41e54d61df,0xf3c3c94f1ea1e51e,0xb0e31ea1e5a2e594,0xb7060b6b2b6b8b62,0x22b27b52b7082b88,0xf2b3372b78b3358b,0x8b8beb2beb5b690d,0x2b8b000b2b8b2b,0x8b338b7b2b7b7b2b,0xb2b5b690df2b332b,0xfb0ba51df4c08b8,0xb30b0b34c7b7b0b,0x7b0690df4c5b5bfb,0xb34b05b0308b3ab0,0x35b37b5b5bab37b7,0xb1e0338b38b0e35b,0x333e5b1e31e7b1e0,0xe340e390e360b330,0x2e3037e05b0e32d3,0xe5b30b1e31e7b1e0,0xe0b5b2e31e5b1e33,0xe31e7b3e06b30b31,0x38b310e33e5b30b1,0x33e5b1e31e7b1e03,0xb3e37b0e37b0e303,0xe02e3031e05b0e33,0x3e65b2e31e5b1e31,0xe101103bbe66b66b,0x3ab07b03e3b31131,0x37b7b33b03b0309b,0x1b01e93b33b31e3b,0xa380e2821b2e201b,0x901b1b5b5b0c1b3a,0x2626b262e2091f0e,0x2995b5b0c93aa36b,0xa0aa352725272e20,0xe233222e30c05b03,0x2eb20c2335252331,0xe70b6e3a3a322eb,0xe31e0b5b6e30e7eb,0xe33e5ba7b7ba1e01,0xe73e5ba7b7ba3e03,0xba5ba5e01e3a2e30,0x1e030030bcb8b0b5,0x8b5b5b4b4b1e71ea,0xb71ea3e031e034b,0x74b4b5b5b4b0b1e7,0x481df707a030030e,0xa1e71e07372e0303,0xb1ccb62b4e74b71e,0x82b661c9b6b2b6b6,0x2a2a5a88b32b1c1c,0xeb2c990df2b5e75a,0x8b2b8b2b1c9ceb2b,0x1ea8bd7f2b1c8b2b,0x8b2b2c990df2b3e7,0xeacb1c9b1dcb9b1c,0x1dcb2c2c1c9b1e71,0xf2c2c990df1e71ea,0x62b4e71ea1e7990d,0x88b3069b6b2b6bcb,0x5e75a2a2a5a0082b,0xceb2beb2cb90df2b,0xb8b008b2b8b2b1c9,0xb90df2b3e71ea002,0xc9b1dcb01c8b2b2c,0x2c2c1c9b1e71ea01,0xb02c01e7a0a01dcb,0x1101e61e71ea1e74,0x66b663e3b1e71e10,0xb01e7a0a03bbe66b,0x9b1e71e3b1e73b03,0x7a22a07bf1b01b99,0x9f1b2c2cb9fb9f1e,0xe61df9bd51df90b,0x2c2cb9f9b1e7a22a,0xb02c01e7a220b9f9,0xc01e41e72a2a1e74,0x9fc9f1e71e5038f1,0xdf0e40c9f1c2c2cc,0xc9f41e7471e50f61,0xc0581df2e73e51e4,0xdf3e7c9f75e54b02,0xa4e739e7481df681,0xb38b38b31e7581df,0x3a3a30e79b0b30b9,0xbcb8b0b4b5b35b4b,0xb5b5b4b4b1ea1e00,0xb5b4b0b1ea3e04b8,0x2b0e31ea5e04b4b5,0xb82b60b6b2b6b8b6,0x2b27b52b88b72b78,0x2b3372b78b3358b2,0xb8b8beb2beb5bd9f,0xb8b2b0bab2b8b8b2,0x2b7b7b2b8b04f2b8,0x9f2b332b8b338b7b,0x1df4c0b8b8b2b5bd,0x4c7b7b0b4cfb0be5,0x4c5b5bfb0b30b0b3,0x8b8b3ab7b7babd9f,0x7b7b3d9f5b5bd9f3,0x95b35b37b5b5bab3,0xe2821b2e21e1b1e,0xb1b5b5b0c1b3aa38,0xb26262e2991f1e91,0xc93aa36b26b2626,0x527252a2e2995b5b,0x30c5b5b0c31ea372,0x231e2a2330e2321e,0xb20c2335225240f3,0xe31b33a3a322eb2e,0x24e340f1e30e70b5,0x3e31e8b1e0b5b6e3,0xab0b0b3e5ba7b1ea,0x5b0ea7baa3e30e0b,0xb0ea7baa3302e33e,0x775b2ea3e30e71e5,0xb7b31e73770ae77b,0x9b7b37b7b37b1b31,0xb35b7b3a232a30e7,0xc8b6c0bcb8b0bfc5,0x8b5b5bfc6c1ea8b6,0xacb91f0babcb0b6c,0xeaabcb5b5bfc0b1e,0x14111eafc5b5bfc1,0x42e131131e81e50e,0xb0a0df3aa31e81e5,0x85e582e50a0df5b5,0xe5a3a31e80a0df2e,0x8b02b646b46b4640,0xa335e508bd5f2b8b,0xa1f2b20f38b37a7a,0xb5e48b8beb2beb5b,0xb1b8bf2b8b1bb2f2,0xf2b31b33ea335e58,0xe48b1b5b2b5b5ba1,0xe4fb434431e54fb1,0xf5b5ba1f3aa31e51,0x81df1e4a3a35e5a1,0xea31e58b881df8b7,0xb5ba1fa1fd31df30,0x54171df1e4a1f8b5,0x1e51e4a1f434431e,0xe5a1f5b5ba1f3aa3,0x56550e643e6a3a35,0x1131e51e13b6e60e,0x1e3b3aa31e53e3b3,0xfc3f1e43b33b35e5,0x8b8babf9bf8b8bd1,0x88ba81df981df1e5,0xd3aa388bd5fb81df,0x6f5e49d8b5b5b9d9,0x6b4641e544371df8,0x436b46c81df646b4,0x1ea338e51e49d434,0xe59d9d1e5b9d9d33,0xb5b9d9d337a7a33d,0x1e4a3a39d9deb5be,0xbe81df8bd81df1e5,0xd8b5b5b9d9d3aa38,0x4434f81df1e41e59,0x9d3aa39e51e49d43,0x8080e0a3a39d5b5b,0xb06b6b0060091df0,0x334e503e566006,0xb0eb0e040f303707,0xbbf08b0e01e44b0e,0xb5b4b4b3aa31e500,0xdf0404040e04b8b5,0x4b431e431e500471,0x332e599f500e51e4,0xe05b0e030300aa00,0xaa3a4b34b6e54b0,0x1df40440191df08b,0xf30aa30e599f5529,0x1e51e44b05b0281d,0x8b5b5b96f96f3aa3,0x496f431e431e596f,0xaa3a96f396f6e51e,0xdf8b5b491df391df,0xdf1e4691df45b591,0x31e55b891df5b791,0x8bcbf8be1f1e43aa,0x4571df1e43aa31e5,0xe53aa31e534431e5,0x1b6b2b6b962b0e71,0xa01bab2b1b1b02b6,0xb775750e75a30e25,0xb1b1beb2beb2cab2,0x2a1b2b1b2b1b2b92,0xb2c5a0df2b3e7a1e,0xa91c9bab99b1b1b2,0xb92c2c1c9b1e7a22,0xc2c5a0df1e7a22aa,0x1e72a2a3e75a0df2,0x3e3b1e71222e11e6,0x42243bde6991df66,0xb23b1e7471e3b1e7,0x80e01b999b1e723,0xe7a22a1e080a91df,0x604b1b2c2c4b4b1,0xa3e06b060606b06b,0xb92c2c4b4b1e7a22,0x50e75030e2500e74,0x4b0eb0eb0e07757,0xa2a1e71e03e701e2,0xab81b81babab1e72,0xb96b966ab9bb91df,0xe25a0e769b6b6ba,0xcabab775750e75a3,0x999ba6fabeb2ceb2,0xa22a1b64f1b61f1b,0xf1b2c2ca6fa6f1e7,0x22a991f9bab99ba6,0xab92c2c91f9b1e7a,0xf2c2ca6f3e7a1e2a,0xe51e72a2a3e7a7a6,0x67b46b46b6b44640,0x507b7b2b1c7b02b6,0xeb2c7b2b71b6e75e,0xb1b2b1e4fc7beb2b,0xcfc2b1b4e73e51b2,0x1e541c1e46c1b2b2,0xc1e71e51e4fc41e7,0xe71e572e5fc2c2cf,0xb87b6c7b1e6c1e41,0x2cfc6c1e71e580e7,0x44771df1e46c6c2c,0x41e71e56b4646b46,0xc2cfc3e76e51e4fc,0xb2cfc7b5e75e5fc2,0x1e572e57b7beb2ce,0x806c080e01e41e7,0x2c2c4b4b1e71e51e,0x60606b06b0604b4b,0xb41e7471e53e06b0,0xb0e0706e78e51e44,0x2e04e73e54b0eb0e,0x1e77b75e5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 228 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w4,w0,w8,w3,w27,w55,w183],[w17,w0,w8,w3,w27,w55,w183],[w11,w0,w8,w3,w27,w55,w183],[w0,w8,w3,w18,w27,w55,w183],[w12,w0,w8,w3,w27,w55,w183],[w21,w0,w8,w3,w27,w55,w183],[w49,w0,w8,w3,w27,w55,w183],[w0,w8,w3,w27,w35,w55,w183],[w47,w0,w8,w3,w27,w55,w183],[w36,w0,w8,w3,w27,w55,w183],[w154,w0,w8,w3,w27,w55,w183],[w0,w8,w3,w27,w55,w69,w183],[w155,w0,w8,w3,w27,w55,w183],[w115,w0,w8,w3,w27,w55,w183],[w0,w25,w8,w3,w27,w55,w183],[w0,w3,w6,w27,w55,w183],[w7,w0,w8,w3,w27,w55,w183],[w7,w0,w3,w27,w55,w183],[w0,w50,w8,w3,w27,w55,w183],[w51,w0,w8,w3,w27,w55,w183],[w0,w336,w8,w3,w27,w55,w183],[w341,w0,w8,w3,w27,w55,w183],[w0,w8,w28,w3,w27,w55,w183],[w0,w8,w3,w27,w88,w55,w183],[w176,w0,w8,w3,w27,w55,w183],[w121,w0,w8,w3,w27,w55,w183],[w0,w8,w177,w3,w27,w55,w183],[w0,w8,w3,w27,w55,w116,w183],[w178,w0,w8,w3,w27,w55,w183],[w65,w0,w8,w3,w27,w55,w183],[w0,w8,w3,w150,w27,w55,w183],[w0,w8,w3,w27,w55,w151,w183],[w152,w0,w8,w3,w27,w55,w183],[w153,w0,w8,w3,w27,w55,w183]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 228) (nx := stop_x_8) (decHints stop_P 2924 [0xe662f0e66b61e6b,0xe650e660f65650f,0x6eb6eb0e6c1f0e67,0x18181818163e6b3b,0xe6b3b83b83b3b818,0x2e6b66b6b62e6b61,0xb9b0b4dbdb41e6b6,0xe3b0b49b41e3b0b9,0xe6dd0e66b61e6b5,0x70e650e670f656bd,0xb6eb6eb0e631f0e6,0x1e83bae82e6b66b3,0xb65e6b66b6b61e6b,0xb41b1b41e6b66b6,0x1b41b41e3b0b9b9b,0xffd604d41fcd5e3b,0x6f6e4f16b06b6ba3,0x90f072fd6f500e8c,0x2f707a0f51f0582f,0xbeb0eb4b00f0a2f9,0xfcdb3f0e818100f4,0x8d1f8c3f8b2f8841,0xf84b800f00f8e1f,0x1fd1061f1c2ffd00,0xd14b00f1fd1fd1fd,0xf1f071f0b0f000ff,0xd3f81f4b04b0d2f0,0xf4b4b00f15f05f,0xb3f3e800f4b4b00f,0xe1f6f111e832fde8,0x2fae16b8686b8680,0xb17f1b1b07f84d83,0xe8581e32f8b1c1c8,0xe878784af85827f0,0x1b8b88eb8eb832f0,0x8b1b32f1b32f1b6c,0x6100f41fcd1c8b1c,0x37f0e8616b0d6b0d,0x25fe3f47f6af5af5,0xf78af77afe2f35f5,0xdeb4deb0e4d9af57,0xf1e841fcd81814d4,0x82e0df8baf8f3faa,0xd14d84d84d4d8dcf,0xd10d10d45f167f0,0x4d0d10d4d10d10d1,0xf65f55fecf87f77f,0xf95f1e4d97f75f04,0x61e85e4db7f14fa7,0x8c7f6886b86b6b88,0x50e83f0df85800f8,0xb1e84f0df87870e8,0xe8d7fd8f88eb8ebe,0xf101e8d8f6e8aaf7,0xf01b0d8fae1011e7,0x8b4b04b08b01c0da,0xb1b4b1bd8f1b6c1b,0xb0e5d0f551c8b4b8,0xe58f0df0e5656b56,0xb0e5a0e573e5eaf0,0x8b2f8181a4f5eb5e,0xa4f8a8a2e5858f3f,0x4f1441a4f83c8a4f,0x414a4f141411e542,0x4f3c3ca4f1ea1e54,0x855e81ea1e5a2e5a,0x8e9f88a1e82e5885,0x6852250e1f7f111e,0x25e9f6e16b8686b8,0xaa7bfaf2e8b5f852,0xd0f8e9f0c0ce9f7b,0x8780bf8252525258,0xb88eb8eb8e9f0e87,0x6b34f4620e5a7ba7,0x21bf6001df16b26b,0x4bfe3f244f2bf90f,0xf728fa54f20e808f,0xbf6bf5bf7b72801d,0xf0ceb2eb0cd0f27,0x8558baf8c3f8181d,0xfd0f80ea87b5858,0x8f138f41d0f80c8d,0x14d0f14141522544,0xf7baa7b5225d0f4,0xf25258f5d0f0c0cd,0x5855a7ba7b2525d5,0x58bf6556b56b6b1e,0x573e5abf0e59bf0e,0xf55eb5ebeb1e5a0e,0x2e8582e55e8bbf09,0x11e50e14111e809f,0x3c3c09f1ea1e546e,0xb630e71ea5e509f,0x511df16b36b6bcbf,0x3711df1c51f364f6,0xdf7b53811df1ce2f,0xe0f30e85a54f3911,0x8181e0f5beb3eb5b,0x787b8a82e0df8d1f,0x85b8e0fe0f880e78,0x1ab68f1e5fab1e0f,0xb15be0f13773a17b,0xf3773a7b7bae0fa,0xa5ba3773e0f5b5be,0x3e7878a9e873737b,0xc11df111e866f878,0x676b778f762e74e1,0x71ea66f2e16b76b7,0x66febf2e7e11df2e,0xbf752e7a766f2c2c,0x1ea121df7a750e7f,0xeb77eb70cf66f6e7,0x6b76b767e0f1e7eb,0x571cf0e774f0e767,0xf7eb7eb3e750e7a7,0x8a8dcf8e1f818143,0x843f43f782e780ea,0x2cf188fcb143f82c,0x12c43f11e7a1a1cb,0x2c43f1e71ea43fcb,0x684e71ea1e743f2c,0xe8f5f0e8686b86b8,0x8850e84cf8583cf0,0x8f9f8eb8eb0e8e0f,0x111e8f9f8780e7be,0xf9f2e137734e198f,0xb5bf9f3773a1b1ba,0xba306f775cf3f9f5,0x661680e673731ba5,0xb3e3b5e101101e6b,0xcf6560e6b10f6b66,0x67cf0e670e650e66,0xb61e6b3b6eb6eb0e,0xb0408cf01e6b68e6,0xb49b43b03b00b09,0xe7f67ff6fc2f5e3b,0xfe5f438ff7f41e6b,0xb1fb1f98f88fc11d,0xb10f6bb1fb1f2d2d,0xf03f26f416f9cf46,0xbb1f2d2db1facfa8,0x631df41e6bb1f8e6,0xb1fb1f42d4731df4,0xb10e680e6b1f2d2d,0xe6831df6561e6b66,0xe6931df0e670e650,0x2e6b66b3b6eb6eb0,0x65e6b66b3e3b9e16,0xb60e6b60e6b60e6b,0xdf46b6b60e6b60e6,0xb9b9b0b4b31dfa31,0x65e3b0b49b41e3b0,0xdf6c31df60e6b161,0x6f31df6e31df6d31,0xf161f10f3b63b10f,0xf168f148f124f145,0xf13b3b10f10f12c,0x241df141df041df1,0xf541df441df341df,0x3b3b10f741df641d,0x1df941df841df10f,0xf3b3b10fb41dfa4,0x580e510f3b3b10f1,0xe11e51e162e6b551,0x1df0e56b56b3e3b1,0xe50e6bd41df0e5c4,0xb5eb5eb0e5a0e570,0x60e6b52e6b61e6b3,0xb1ea1e51e6b62e6b,0xe680e61e3b5e51e3,0xb40e640e66b56b10,0xeb0e640e670e60e6,0x1e11e6b66b3b6eb6,0x61e6b3e3b1e15225,0xb66b6b66e6b56b6b,0xe3b7baa7b52251e6,0xe61e3b252525251,0x35e11e6b66b66168,0xf0e66b66b3e3b377,0xf656f41df0e6e41d,0xb0e60e6b50e6051d,0x6b6b61e6b3b6eb6e,0x41e6b60e6b65e6b6,0x1df77151df347b7b,0xe3b3477431e3b325,0x66b10e680e673731,0x1df0e6351df0e66b,0x51e6551dfa665645,0xb6eb0e60e6b651df,0xb1e75e162e6b3b6e,0xb6b62e6b61e6b3e3,0x74aa41e6b63e6b66,0xe7471e3b1e7751df,0x580e51e41e71e3b1,0x5077f07f055851df,0xf3c3cb4fb4f1ea1e,0x5656b56b0e5b4fb4,0x41df0e406b5951df,0x551e4b4f2e41e500,0xeb0e5a0e573e5f0f,0x2e5a51df5b4f5eb5,0xb4f6e54b03c0a0a0,0x7f1bb0f1b44db1ea,0x82b51df1b52251b8,0x1f1baa7b81be3f2,0x48cf01f1b0c1b01f,0x254141dfa31df9cf,0xa47b6b4626b26952,0xdf501f40c401f8c4,0x1ea7b2e576f25a51,0xf0f201f0c0c01f7b,0x51df252d51df576f,0x7a72f51df7b2525e,0xceb201f0c061df2,0x90f2a7ba7b01f2eb,0xf462161df1b8281b,0x61df96b26b6b261d,0x1f76f20e5461df63,0x61df7661dfa59f20,0xf961df861df7b727,0xceb2eb0cf0f2a61d,0xecf1b01b44dbf0f0,0xff0f1baa7b52250,0xf16f40f0f1b0c1bf,0x7b52250241dfb31d,0x5f0f40c4f0f8c4a4,0xaa05b61df576f25,0xf525254b00c07ba,0xe5a7ba7bf0f252f,0xb56b0e5c61df0e58,0xa0e573e501f55656,0xf1e453f5eb5eb0e5,0xea1e5daf55f17f71,0x3f53f3c3c53f53f1,0x2e41e54341df1e45,0xa5b61df2e51e453f,0xa2e553f3c3c53f1e,0xf30bab8b0b1ea1e5,0xb083d61df8b88b51,0xf3773a7b7ba065f8,0x6311f8b5b5b11f11,0xdf60b6be61df6b0b,0x6fab06b3071dff61,0x3a7b7ba0441df0b2,0xf0b3751df77151df,0x530e711fab5b5b11,0x6f35a59f3171df7b,0xbeb3eb5b11f321f8,0x7371df7a07b011f5,0x37734b05b086f30e,0x11f73711f37ba5ba,0x4f1cf1f9bcbcb9b,0x2e7471df2e71ea1c,0x63f1c2c2c63f63f8,0xcb541df9b03fcb9b,0xb6b7676b762e71ea,0x3ea63fcb2c2c63f9,0x63f721f3e7371df7,0xe752e7a763f2c2c,0xb7eb763f5e72ea75,0x767571df0e782e7e,0x671df6776b76b6b7,0x7771dfa775711f77,0xeb7eb3e7871df51e,0xf1c09bcbcb9bc4f7,0xcc4fc4f1e71ea075,0x9ba8fcb0c4f1c2c2,0x7251df71ea0641df,0xc4fcb2c2cc4f9b1e,0x7971df2e7aa0aa0,0x7c4f71ea1e74b02c,0x1df8b8388be2f31e,0xe760b6b36b0b63a7,0x61df3b71df7b530,0xb5b21f311f86f35a,0xbab8b0b21f5beb3e,0x7b7ba8b97f8bd2f0,0xb5b5b21f21f3773a,0x1df0bacfab0b21f8,0xb3773a7b7baab74,0xb7ba21fab5b5b21f,0xf7971df0e786f3a7,0xf7799f321f5b5b21,0x473737ba5ba3d71d,0x80e58b95f8b81f1e,0x1df5f71df5e71df5,0xcf37a73558f3e508,0x42f8b5b5b42f42f5,0xb56b0e54841df1e4,0x54556b5181df5656,0x51e442f43477430e,0xdf5381df5281df0e,0x51df1e5581df5481,0xb42f99f37a730e5d,0xbeb1e5a2e542f5b5,0x55681df42f55eb5e,0xba73742f342f6e57,0x51ba7f1bd3f1b449,0xf82e7781df2e7522,0x9b73f1b2c2c73f73,0x254941df9b631df4,0x76b7881df762e752,0x42c473f9b6b76b76,0x7981df2e7522573f,0x3f2c2c73fa81df2e,0x525257a0e7557557,0x77eb7eb773f2e70e,0xb0e5b81df0e580e5,0xe5c81df0e5656b56,0x5eb0e572e5d81df0,0x4f6c05f1e483f5eb,0xf83f06f2e71e56c1,0xdf1e483f6c2c2c83,0x83f41e7471e54a41,0x3fd71df2e71e51e4,0x71e573e583f2c2c8,0xaa838a54f31e783f,0xaa59f36a6b36b463,0xf30e50e7aa061df3,0x1b440baaeb3eba52,0x5f22a51bb7f1b15f,0x5b5b52f52f37735d,0xf0b731df40b52f1b,0x3a52a60df254b41d,0x552f45b452f0b377,0x52f3773a52e51df2,0xa5755775552f5b5b,0x737352f252]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 34 = stop_d_9.length := by decide +kernel
def stop_d_10 : List (List Nat) := [[w0,w8,w3,w27,w55,w183]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 34) (nx := stop_x_9) (decHints stop_P 50 [0xc1f60f50f6b6b62f,0xf41fcd31f70fbddd,0xf3eebd6fc6fe4fa3,0xf6b51f82f90f6b72,0x3f6ba2f6b92f6ba0,0xd1fc3fb2f3eeb6bb,0xb71fb0f61fc2fe1f,0xbd3f81fd2ff1f1ee,0x5ee]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 0xffa1a7a5ff0f0f0f
def wit : Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [10, 3]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [12, 11]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 33) (p2 := 41) (p3 := 43) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128517__k13

theorem PEqualNP.Outside.V_meta_128517__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18420188282312658703 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18420188282312658703 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128517__k13.upper, PEqualNP.Outside.V_meta_128517__k13.lower⟩
