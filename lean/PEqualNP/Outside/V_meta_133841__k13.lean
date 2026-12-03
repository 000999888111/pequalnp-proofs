import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_133841__k13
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
def rowEq (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (rowOf vs 0 r) src then Nat.lor (rowOf vs 0 r) (Nat.pow 2 dst) else rowOf vs 0 r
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
    | c :: rest => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb c then some hs else
      match rest with
      | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some ((bif Nat.blt h n0 then h else c) :: hs') else none
      | [] => none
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
    | cons c rest =>
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb c
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hbr
        cases rest with
        | nil => simp at hbr
        | cons h hs'' =>
          cases hi2 : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
          · simp [hi2] at hbr
          · exact hint_sound ht hn ho4 nk sub hi2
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
def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)
-- Generic checker text adapted from derroeder's V_meta_127832__k14 and foudress's V_meta_128115__k14 (Apache-2.0); every row-specific word, state, hint, cut and gate is regenerated.
def Ja : Nat := 0xcccccccccccccccc
def Jb : Nat := 0xf0f0f0f0f0f0f0f0
def Jc : Nat := 0xffffffff00000000
def Jd : Nat := 0xff00ff00ff00ff00
def Je : Nat := 0xffff0000ffff0000
def Jf : Nat := 0xaaaaaaaaaaaaaaaa
def Jg : Nat := 0x8888888888888888
def Jh : Nat := 4278255360
def Ji : Nat := 0xffffffffffff0000
def Jj : Nat := 4294901760
def Jk : Nat := 0x3030303030303030
def Jl : Nat := 3435973836
def Jm : Nat := 0xcccccccccccc0000
def Jn : Nat := 0xc0c0c0c0c0c0c0c0
def Jo : Nat := 0xcccc0000cccc0000
def Jp : Nat := 0xffffffffff00ff00
def Jq : Nat := 0xffffffffcccccccc
def Jr : Nat := 0xf0f0f0f0c0c0c0c0
def Js : Nat := 0x8a8a8a8a8a8a8a8a
def Jt : Nat := 0xaaaaaaaa88888888
def Ju : Nat := 0x0000ff000000ff00
def Jv : Nat := 0x3333000033330000
def Jw : Nat := 0x0000cccc0000cccc
def Jx : Nat := 0xcc00cc00cc00cc00
def Jy : Nat := 0xcccccccc00cc00cc
def Jz : Nat := 0xcccccccc00000000
def JA : Nat := 0x3333333333330000
def JB : Nat := 0xf000f000f000f000
def JC : Nat := 0xff000000ff000000
def JD : Nat := 0xffffffff88888888
def JE : Nat := 0xcccccccc0000cccc
def JF : Nat := 0xffffffffcc00cc00
def JG : Nat := 0xf0f0f0f000000000
def JH : Nat := 0x3300330033003300
def JI : Nat := 0xffffffffcccc0000
def JJ : Nat := 0xffffccccffffcccc
def JK : Nat := 4042322160
def JL : Nat := 0x8888aaaa8888aaaa
def JM : Nat := 0x33ff000033ff0000
def JN : Nat := 0xccccccccffccffcc
def JO : Nat := 0xffffcc00ffffcc00
def JP : Nat := 0x30303030f030f030
def JQ : Nat := 0x30303030f0f0f0f0
def JR : Nat := 0xffffff00ffffff00
def JS : Nat := 0x88aa88aa88aa88aa
def JT : Nat := 0xccccccccffffcccc
def JU : Nat := 0x00cc00cc00cc00cc
def JV : Nat := 0x8080808080808080
def JW : Nat := 0xcc00ff00cc00ff00
def JX : Nat := 0xf0f0f0f0c000c000
def JY : Nat := 0x00f000f000f000f0
def JZ : Nat := 0xf0f00000f0f00000
def J0 : Nat := 0xffffffffc0c0c0c0
def J1 : Nat := 0xfffffffff000f000
def J2 : Nat := 0x7070707070707070
def J3 : Nat := 0x88888888aa88aa88
def J4 : Nat := 0xffff0000ffffff00
def J5 : Nat := 0x00aa00aa00aa00aa
def J6 : Nat := 0x3333333300000000
def J7 : Nat := 0x7777777700000000
def J8 : Nat := 0xaaaa8888aaaa8888
def J9 : Nat := 0xf0f0f000f0f0f000
def Ka : Nat := 0xf0f0f0f080808080
def Kb : Nat := 0xffffffff33330000
def Kc : Nat := 0x0000f0f00000f0f0
def Kd : Nat := 0xcfcfcfcfcfcf0000
def Ke : Nat := 0xf0f0f0f00000f0f0
def Kf : Nat := 0xffffffff0000cccc
def Kg : Nat := 0x0a0a0a0a0a0a0a0a
def Kh : Nat := 0x7777000077770000
def Ki : Nat := 0x88888888aaaa8888
def Kj : Nat := 0xaaaaaaaa88008800
def Kk : Nat := 0x0ccc0ccc0ccc0ccc
def Kl : Nat := 0x7700770077007700
def Km : Nat := 0x88888888aaaaaaaa
def Kn : Nat := 0xcfcf0000cfcf0000
def Ko : Nat := 0xff00ff000000ff00
def Kp : Nat := 2290649224
def Kq : Nat := 0x888888888888aaaa
def Kr : Nat := 0xcc00cc00cc00ff00
def Ks : Nat := 0xcc00cc00ffffcc00
def Kt : Nat := 0xcccc0c0ccccc0c0c
def Ku : Nat := 0xffffffffffffcc00
def Kv : Nat := 872349696
def Kw : Nat := 4294954188
def Kx : Nat := 0x303030303030f0f0
def Ky : Nat := 0x3030f0f03030f0f0
def Kz : Nat := 0x7777777777770000
def KA : Nat := 0xaaaaaaaa80808080
def KB : Nat := 0xcccc0000ffcc0000
def KC : Nat := 0xccccfcfcccccfcfc
def KD : Nat := 0xfcfcfcfccccccccc
def KE : Nat := 0xff00ff0000000000
def KF : Nat := 0x0000cccc0000ffcc
def KG : Nat := 0x0f000f00ff00ff00
def KH : Nat := 0x0f0f0000ffff0000
def KI : Nat := 0x0f0f0f0f0c000c00
def KJ : Nat := 0x33003300ff00ff00
def KK : Nat := 0x33330000ff33ff00
def KL : Nat := 0x33330000ffff0000
def KM : Nat := 0xc0c0f0f0c0c0f0f0
def KN : Nat := 0xccfcccfcccfcccfc
def KO : Nat := 0xf0f0f0f000f000f0
def KP : Nat := 0xf0f0f0f0f0f00000
def KQ : Nat := 0xffff000000000000
def KR : Nat := 0xffff8888ffff8888
def KS : Nat := 0xffffffff0000ff00
def KT : Nat := 3435921408
def KU : Nat := 4294953984
def KV : Nat := 0x0000888800008888
def KW : Nat := 0x00ff000000ff0000
def KX : Nat := 0x0c0c0c0ccccc0c0c
def KY : Nat := 0x30303030ffff3030
def KZ : Nat := 0x30f030f030f030f0
def K0 : Nat := 0x33333333cccccccc
def K1 : Nat := 0x8800880088008800
def K2 : Nat := 0x8800ff008800ff00
def K3 : Nat := 0x8888000088880000
def K4 : Nat := 0xaaaa0000aaaa0000
def K5 : Nat := 0xaaaaaaaaa000a000
def K6 : Nat := 0xcccc0000ffccff00
def K7 : Nat := 0xcccccccc0000ffcc
def K8 : Nat := 0xcf00cf00cf00cf00
def K9 : Nat := 0xf0f03030f0f03030
def Qa : Nat := 0xf0f0f0f030303030
def Qb : Nat := 0xff30ff30ff30ff30
def Qc : Nat := 0xffccff00ffccff00
def Qd : Nat := 0xffccffccffccffcc
def Qe : Nat := 0xffff0000cccc0000
def Qf : Nat := 0xffffffff30303030
def Qg : Nat := 0xffffffff33003300
def Qh : Nat := 0xffffffffcc00ff00
def Qi : Nat := 52428
def Qj : Nat := 3233857728
def Qk : Nat := 4294967040
def Ql : Nat := 0x0000ffff0000cccc
def Qm : Nat := 0x00ff000033ff0000
def Qn : Nat := 0x0c0c0c0ccccccccc
def Qo : Nat := 0x0c0ccccc0c0ccccc
def Qp : Nat := 0x0f0f0f0f0c0c0c0c
def Qq : Nat := 0x0f0f0f0f3fff0c00
def Qr : Nat := 0x2222aaaa2222aaaa
def Qs : Nat := 0x444444444ccc4ccc
def Qt : Nat := 0x77770000ff77ff00
def Qu : Nat := 0x7f7f7f7f7f7f0000
def Qv : Nat := 0x8888a8a88888a8a8
def Qw : Nat := 0xa888a888a888a888
def Qx : Nat := 0xaa00aa00aa00aa00
def Qy : Nat := 0xaaaaaa00aaaaaa00
def Qz : Nat := 0xc0c0c0c0c0c00000
def QA : Nat := 0xc0f0c0f0c0f0c0f0
def QB : Nat := 0xcc00cc00ff00ff00
def QC : Nat := 0xcccc0000ffff0000
def QD : Nat := 0xf0c0f000f0c0f000
def QE : Nat := 0xf0f0c0c0f0f0c0c0
def QF : Nat := 0xfcccfcccfcccfccc
def QG : Nat := 0xff00ff00cc00cc00
def QH : Nat := 0xff550000ff550000
def QI : Nat := 0xfff0fff0fff0fff0
def QJ : Nat := 0xffffff00ffffcc00
def QK : Nat := 0xffffffff80808080
def QL : Nat := 0x0000aaaa0000aaaa
def QN : Nat := 0x0000cccccccccccc
def QO : Nat := 0x0000ff00ff00ff00
def QP : Nat := 0x0000ffcc0000ffcc
def QQ : Nat := 0x0000ffff00000000
def QR : Nat := 0x002200aa002200aa
def QS : Nat := 0x00c0f0f000c0f0f0
def QT : Nat := 0x00cc00cccccccccc
def QU : Nat := 0x00f0f0f000f0f0f0
def QV : Nat := 0x00ff0000ffff0000
def QW : Nat := 0x0c0c0c0c0c0c0c0c
def QX : Nat := 0x0f000f000f000f00
def QY : Nat := 0x0f00ff000f00ff00
def QZ : Nat := 0x222222aa222222aa
def Q0 : Nat := 0x30303030ff30ff30
def Q1 : Nat := 0x33003300ffff3300
def Q2 : Nat := 0x3333cccc3333cccc
def Q3 : Nat := 0x33ff33ff33ff0000
def Q4 : Nat := 0x3f3f3f3f3f3f0000
def Q5 : Nat := 0x5050505050505050
def Q6 : Nat := 0x70707070f070f070
def Q7 : Nat := 0x880088008800ff00
def Q8 : Nat := 0x88008800ff00ff00
def Q9 : Nat := 0x8888888800000000
def Va : Nat := 0x8888888800008888
def Vb : Nat := 0x8888888800880088
def Vc : Nat := 0x88888888ff88ff88
def Vd : Nat := 0x88888888ffff8888
def Ve : Nat := 0xa8a88888a8a88888
def Vf : Nat := 0xaaa0aaa0aaa0aaa0
def Vg : Nat := 0xc0c0c0c0ffc0ffc0
def Vh : Nat := 0xc0c0c0c0ffffc0c0
def Vi : Nat := 0xcc44cc44cc44cc44
def Vj : Nat := 0xcccc0000cccccc00
def Vk : Nat := 0xcccc0000cccccccc
def Vl : Nat := 0xcccc00cccccc00cc
def Vm : Nat := 0xcccccc00cccccc00
def Vn : Nat := 0xccccccccffcc0000
def Vo : Nat := 0xccccff00ccccff00
def Vp : Nat := 0xccccffccccccffcc
def Vq : Nat := 0xccccffffcc00ff00
def Vr : Nat := 0xeeeeeeeeeeeeeeee
def Vs : Nat := 0xf000f000fffff000
def Vt : Nat := 0xf0f000f0f0f000f0
def Vu : Nat := 0xf0faf0faf0faf0fa
def Vv : Nat := 0xfcfcccccfcfccccc
def Vw : Nat := 0xfcfcfcfcccccfcfc
def Vx : Nat := 0xfcfcfcfcf0fcf0fc
def Vy : Nat := 0xff000000ff00ff00
def Vz : Nat := 0xff330000ff330000
def VA : Nat := 0xffcc0000ffcc0000
def VB : Nat := 0xffccccccffcccccc
def VC : Nat := 0xffccff00cccc0000
def VD : Nat := 0xffff000000ff0000
def VE : Nat := 0xffff000033330000
def VF : Nat := 0xffff0000ffffcccc
def VG : Nat := 0xffff00aaffff00aa
def VH : Nat := 0xffff00ccffff00cc
def VI : Nat := 0xffff3030ffff3030
def VJ : Nat := 0xffff3333ffff0000
def VK : Nat := 0xffffccccffff0000
def VL : Nat := 0xfffff0f0ffff0000
def VM : Nat := 0xffffff00ffff0000
def VN : Nat := 0xffffffff00008888
def VO : Nat := 0xffffffff0000f0f0
def VP : Nat := 0xffffffff33ff0000
def VQ : Nat := 0xffffffffc0c0f0f0
def VR : Nat := 0xffffffffcfcf0000
def VS : Nat := 0xfffffffff0f00000

def s0_T : Nat := 0x1818181818181818
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [8,16]
def s0_QM : List Nat := [1,2,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 (ofL [65]) (ofL [4095]) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,6,2,3,4,5,7,8,9,10,11,12,13,14,15]]
def s0_d_2 : List (List Nat) := [[Kg,Q5,Ja],[QW,Jk,Jf],[0x2a2a2a2a2a2a2a2a,Ja,Jb],[0x3232323232323232,Jf,Jb],[0x4c4c4c4c4c4c4c4c,Jf,Jb],[0x5454545454545454,Ja,Jb],[Jg,Vr,Jb],[0xa8a8a8a8a8a8a8a8,Ja,Jb],[Jf,0xb0b0b0b0b0b0b0b0,Ja],[Jf,0xc8c8c8c8c8c8c8c8,Jb],[Jf,Ja,0xd0d0d0d0d0d0d0d0],[Jf,Ja,0xf2f2f2f2f2f2f2f2],[Jf,Ja,0xf4f4f4f4f4f4f4f4],[Jf,0xecececececececec,Jb],[Ja,0xeaeaeaeaeaeaeaea,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 15 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[Kg,Jf,Ja,Jb],[QW,Jf,Ja,Jb],[0x2222222222222222,Jf,Ja,Jb],[Jk,Jf,Ja,Jb],[0x4444444444444444,Jf,Ja,Jb],[Q5,Jf,Ja,Jb],[Jg,Jf,Ja,Jb],[0xa0a0a0a0a0a0a0a0,Jf,Ja,Jb],[Jf,Jn,Ja,Jb],[Jf,Ja,Vr,Jb],[Jf,Ja,Jb,0xfafafafafafafafa],[Jf,Ja,Jb,0xfcfcfcfcfcfcfcfc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 15) (nx := s0_x_2) (decHints s0_P 19 [0x52b2081b1a0b104b,1732846395]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 12 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[Jf,Ja,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 12) (nx := s0_x_3) (decHints s0_P 13 [0x0410b860a753921b]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
def s0_x_4 := toC16 s0_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_4 : 1 = s0_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 0x6666666666666666
def s1_R : List Nat := [0,1]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4]
def s1_QM : List Nat := [1,8]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 2 2 4 (ofL [5]) (ofL [15]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[Jf,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_2 : 1 = s1_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 0x02dc02dc02dc02dc
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (13107,5,[0,3,2],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (2570,3,[1,3],false) := mkSlice (w := 1) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(13107,5,[0,3,2],false),(2570,3,[1,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨s2_s_0,s2_s_1,by simp⟩
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(2,1,2)]),(0,[(1,1,2)]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(1,1,2),(0,3,0)]),(0,[(2,0,1),(1,3,2)])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,4,6,7,9],[0,1,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,16,64,128,512]
def s2_QM : List Nat := [1,2,32,256,1024,2048,4096,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 8 8 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,8,10,2,4,5,1,3,9,11,12,6,7,13,14]]
def s2_d_4 : List (List Nat) := [[J5,Qx,Ja,Jb,Jd],[J5,Jf,Ja,Vu,Jd],[QX,Jf,Ja,Jd,QI],[Vf,Ja,Jb,Jd],[Vf,Ja,Jb,Jd,QI],[Jf,Ja,Vu,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 5 [28314369]) s2_cfg (LevelN_nil true s2_T 3) rfl rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_4 : 6 = s2_d_4.length := rfl
def s2_d_5 : List (List Nat) := [[J5,Jf,Ja,Jb,Jd],[QX,Jf,Ja,Jb,Jd],[Qx,Jf,Ja,Jb,Jd],[Jf,Ja,Jb,Jd,QI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 6) (nx := s2_x_4) (decHints s2_P 35 [0x23051052b805013b,0xa074104041203030,139385]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_x_5 := toC16 s2_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_5 : 4 = s2_d_5.length := rfl
def s2_d_6 : List (List Nat) := [[Jf,Ja,Jb,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_6 : LevelN true s2_T 6 s2_d_6 := levelStep_fast (nl := 4) (nx := s2_x_5) (decHints s2_P 9 [36782022762]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_x_6 := toC16 s2_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_6 : 1 = s2_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 7 := lowSearch s2_B s2_l_6 (by decide +kernel)

def s3_T : Nat := 0x18b818b818b818b8
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (65280,5,[0,1,2],false) := mkSlice (w := 8) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(65280,5,[0,1,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_s_0,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,16,32,128,2048,4096]
def s3_QM : List Nat := [1,2,4,64,256,512,1024,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1]]
def s3_d_5 : List (List Nat) := [[Jf,Ja,Jb,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [1]) s3_cfg (LevelN_nil true s3_T 4) rfl rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_5 : 1 = s3_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 0xaef4aef4aef4aef4
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (52428,5,[2,3,0],true) := mkSlice (w := 2) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(52428,5,[2,3,0],true)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_s_0,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,4,5,6,7,9,10,11,13,15],[0,1,3,8,12,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,16,32,64,128,512,1024,2048,8192,32768]
def s4_QM : List Nat := [1,2,8,256,4096,16384]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 63 10 6 64 (ofL [18300341342965825]) (ofL [1152921504606846975]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1]]
def s4_d_5 : List (List Nat) := [[Jf,Ja,Jb,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [1]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_5 : 1 = s4_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 0xacacacacacacacac
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32,128]
def s5_QM : List Nat := [1,2,16,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[Jf,Ja,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_2 : 1 = s5_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 0x02ca02ca02ca02ca
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (255,3,[1,0,2],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (43690,3,[3,2,1],true) := mkSlice (w := 1) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(255,3,[1,0,2],false),(43690,3,[3,2,1],true)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_s_0,s6_s_1,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,64,128,512]
def s6_QM : List Nat := [1,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 2 2 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3,4]]
def s6_d_3 : List (List Nat) := [[JU,Jf,Ja,Jb],[Kg,Ja,Jb,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 2 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[Jf,Ja,Jb,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 2) (nx := s6_x_3) (decHints s6_P 5 [131860]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 1 = s6_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 0x2e2e2e2e2e2e2e2e
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32]
def s7_QM : List Nat := [1,16,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_2 : List (List Nat) := [[Jf,Ja,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_2 : 1 = s7_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 0x002ef044002ef044
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,8,12),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (4042322160,7,[0,3,1,4],false) := mkSlice (w := 4) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (16711935,6,[4,0,1,2],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (3435973836,6,[4,0,3,2],true) := mkSlice (w := 2) s8_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (1431655765,5,[1,2,3,4],false) := mkSlice (w := 0) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SliceProp true s8_R s8_T (15728880,5,[0,4,1],false) := mkSlice (w := 4) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_5 : SliceProp true s8_R s8_T (2290649224,5,[2,3,4],false) := mkSlice (w := 3) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_6 : SliceProp true s8_R s8_T (21845,3,[2,1,3],false) := mkSlice (w := 0) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_7 : SliceProp true s8_R s8_T (52428,3,[0,3,2],true) := mkSlice (w := 2) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_8 : SliceProp true s8_R s8_T (983055,3,[4,1,0],false) := mkSlice (w := 0) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_9 : SliceProp true s8_R s8_T (13369548,3,[2,0,4],true) := mkSlice (w := 2) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_10 : SliceProp true s8_R s8_T (16711680,3,[0,1,2],false) := mkSlice (w := 16) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_11 : SliceProp true s8_R s8_T (1145324612,3,[4,3,2],true) := mkSlice (w := 2) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_12 : SliceProp true s8_R s8_T (538976288,3,[3,4],false) := mkSlice (w := 5) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(4042322160,7,[0,3,1,4],false),(16711935,6,[4,0,1,2],false),(3435973836,6,[4,0,3,2],true),(1431655765,5,[1,2,3,4],false),(15728880,5,[0,4,1],false),(2290649224,5,[2,3,4],false),(21845,3,[2,1,3],false),(52428,3,[0,3,2],true),(983055,3,[4,1,0],false),(13369548,3,[2,0,4],true),(16711680,3,[0,1,2],false),(1145324612,3,[4,3,2],true),(538976288,3,[3,4],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_s_0,s8_s_1,s8_s_2,s8_s_3,s8_s_4,s8_s_5,s8_s_6,s8_s_7,s8_s_8,s8_s_9,s8_s_10,s8_s_11,s8_s_12,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(12,[]),(4,[]),(10,[]),(5,[]),(3,[]),(6,[]),(8,[]),(5,[(1,1,2)]),(5,[(1,1,2),(0,3,0)]),(1,[(2,0,1)]),(9,[]),(1,[(0,0,1)]),(0,[(0,0,3)]),(0,[(2,0,3)]),(0,[]),(5,[(3,1,2)]),(1,[(0,0,2)]),(2,[(2,1,2),(1,4,0)]),(0,[(2,0,3),(1,4,1)]),(11,[]),(0,[(0,0,3),(1,4,1)]),(0,[(1,1,3),(0,4,0)]),(7,[]),(1,[(0,0,2),(3,4,1)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,6,12,13,14,15,17,18,19,21],[0,1,3,4,5,7,8,9,10,11,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,64,4096,8192,16384,32768,131072,262144,524288,2097152]
def s8_QM : List Nat := [1,2,8,16,32,128,256,512,1024,2048,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 24 24 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,2,3,1,4,5,7,8,10,15,6,9,24,33,25,11],[26,27,35,16,22,28,30,34,36,37,14,17,19,29,31,32],[41,12,13,38,39,40,42,43,18,20,21,23,44,45,46,47],[48,49,50]]
def s8_d_4 : List (List Nat) := [[QR,Ja,QD,Jd,Je],[QZ,Ja,J9,Jd,Je],[Qr,Ja,J9,Jd,Je],[Jf,0xc4c4c444c4c4c444,J9,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [27]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 4 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[QR,Ja,Jb,Jd,Qc,Je],[J5,0x00aaccee00aaccee,Ja,Jb,Jd,Je],[QS,JU,Jf,Jd,Je],[QS,Jf,Ja,Jd,Je],[JU,0xaaaa0088aaaa0088,Jb,Jd,Je],[0x00ccaaee00ccaaee,Jf,Jb,Jd,Je],[0x0a0a0aaa0a0a0aaa,Jf,Ja,J9,Jd,Je],[0x0c0c0ccc0c0c0ccc,Jf,Ja,J9,Jd,Je],[QZ,Ja,Jb,Jd,Je,JR],[Qr,Ja,Jb,Jd,Je,JR],[K4,Jf,Ja,J9,Jd,Je],[Qy,Jf,Ja,J9,Jd,Je],[Jf,Jo,Ja,J9,Jd,Je],[Jf,Vm,Ja,J9,Jd,Je],[Jf,Ja,QD,Jd,Qc,Je],[Jf,Ja,QD,Jd,Je],[Jf,Jb,Jd,0xffccff44ffccff44,Je],[Vi,Ja,Jb,Jd,QH,Je],[Ja,0xccee00aaccee00aa,Jb,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 4) (nx := s8_x_4) (decHints s8_P 28 [0x03b6b785a01b60ab,0x1c0a0a01b3b5b75b,786880]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 19 = s8_d_5.length := rfl
def s8_d_6 : List (List Nat) := [[QL,JU,Jf,Jb,Jd,Je],[Jw,J5,Ja,Jb,Jd,Je],[J5,Vi,Ja,Jb,Jd,Je],[J5,Jo,Ja,Jb,Jd,Je],[J5,Ja,Jb,Jd,QH,Je],[J5,Ja,Jb,Jd,Je,VG],[JU,K4,Jf,Jb,Jd,Je],[JU,Jf,Jb,Jd,Vz,Je],[JU,Jf,Jb,Jd,Je,VH],[KW,Jf,Ja,Jb,Je,JR],[Qr,Ja,Jb,Jd,Je],[K4,Jf,Ja,Jb,Jd,Je,JR],[Qy,Jf,Ja,Jb,Jd,Je,JR],[Jf,Jo,Ja,Jb,Jd,Je,JR],[Jf,0xcccc4444cccc4444,Jb,Jd,Je],[Jf,Vm,Ja,Jb,Jd,Je,JR],[Jf,Ja,J9,Jd,Je],[Jf,Ja,J9,Jd,Je,JR],[Jf,Ja,Jb,Jd,0xff00ffaaff00ffaa,Je],[Jf,Ja,Jb,Jd,0xff00ffccff00ffcc,Je],[Jf,Ja,Jb,Jd,Vz,Je],[Jf,Ja,Jb,Jd,QH,Je],[Jf,Ja,Jb,Jd,0xffaaff00ffaaff00,Je],[Jf,Ja,Jb,Jd,Qc,Je],[Jf,Ja,Jb,Jd,Je,VG],[Jf,Ja,Jb,Jd,Je,VH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 19) (nx := s8_x_5) (decHints s8_P 221 [0x043b0101012c01cc,0x0510205c401c1021,0xb5c5028b054bc502,0x0c40b0a050200b50,0x4b01201015101514,0x0105b808180164b6,0xb0d02401310ab108,0x2b6fc7b10cb10b52,0xeb04c61ac04db028,0xb33c7a71cb3bb7a7,0x49137eb1717b371d,0x19b19091dc201919,0x5350b9b6b8010850,0xb14b4650b0a09b0b,0xb0641b08b035ec64,0x014510c359c8c018,0x0101018041010151]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_x_6 := toC16 s8_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_6 : 26 = s8_d_6.length := rfl
def s8_d_7 : List (List Nat) := [[QL,Jf,Ja,Jb,Jd,Je],[Jw,Jf,Ja,Jb,Jd,Je],[J5,Jf,Ja,Jb,Jd,Je],[J5,Ja,Jb,Jd,Je],[JU,Jf,Ja,Jb,Jd,Je],[JU,Jf,Jb,Jd,Je],[KW,Jf,Ja,Jb,Jd,Je],[K4,Jf,Ja,Jb,Jd,Je],[Jf,Jo,Ja,Jb,Jd,Je],[Jf,Ja,Jb,Jd,Je,JR],[Jf,Jb,Jd,Qd,Je],[Ja,Jb,Jd,0xffaaffaaffaaffaa,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7 : LevelN true s8_T 7 s8_d_7 := levelStep_fast (nl := 26) (nx := s8_x_6) (decHints s8_P 165 [0x423bc47c8c04247d,0x0203b23cc017c1b2,0x4242322d5d403231,0x3ab2c4235b243232,0x2031d6d03033b26b,0x0bb33c4c02032020,0x2b3019054194531b,0x3d46c242b39b3539,0x257b4b6cbb242423,0xeb8b020234d6bcb0,0xb364164db617b365,0xbac5c3601609c61e,0x23232323232322b2]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_x_7 := toC16 s8_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_7 : 12 = s8_d_7.length := rfl
def s8_d_8 : List (List Nat) := [[Jf,Ja,Jb,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_8 : LevelN true s8_T 8 s8_d_8 := levelStep_fast (nl := 12) (nx := s8_x_7) (decHints s8_P 22 [0xb3c6b5b7b23fb2db,0xb3b4c2cabcb23fb1,12266303]) s8_cfg s8_l_7 s8_n_7 rfl (by decide +kernel)
def s8_x_8 := toC16 s8_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_8 : 1 = s8_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 9 := lowSearch s8_B s8_l_8 (by decide +kernel)

def s9_T : Nat := 0x02dcfedc02dcfedc
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) s9_B s2_B s2_L (by decide +kernel)
def s9_Z : List SliceD := [(4294901760,7,[0,1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_s_0,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,4,6,7,9,10,11,12,13,14,15,18,19,20,22,23,25],[0,1,5,8,16,17,21,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,16,64,128,512,1024,2048,4096,8192,16384,32768,262144,524288,1048576,4194304,8388608,33554432]
def s9_QM : List Nat := [1,2,32,256,65536,131072,2097152,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1]]
def s9_d_7 : List (List Nat) := [[Jf,Ja,Jb,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_7 : LevelN true s9_T 7 s9_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [1]) s9_cfg (LevelN_nil true s9_T 6) rfl rfl (by decide +kernel)
def s9_x_7 := toC16 s9_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_7 : 1 = s9_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 8 := lowSearch s9_B s9_l_7 (by decide +kernel)

def s10_T : Nat := 0x18f818f818f818f8
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (65280,5,[0,1,2],false) := mkSlice (w := 8) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(65280,5,[0,1,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_s_0,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4,5,6,7,11,12],[0,1,2,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,16,32,64,128,2048,4096]
def s10_QM : List Nat := [1,2,4,256,512,1024,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1]]
def s10_d_5 : List (List Nat) := [[Jf,Ja,Jb,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [1]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 1 = s10_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 0x88b088b088b088b0
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s11_B s7_B s7_L (by decide +kernel)
def s11_Z : List SliceD := [(43690,3,[1,2,3],false),(61680,3,[3,1,0],true)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨s11_s_0,s11_s_1,by simp⟩
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [16,32,128,2048,32768]
def s11_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 2 2 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3,4]]
def s11_d_3 : List (List Nat) := [[JY,Jf,Ja,Jd],[Jg,Ja,Jb,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_3 : 2 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[Jf,Ja,Jb,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 2) (nx := s11_x_3) (decHints s11_P 5 [131380]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 1 = s11_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 0x88fa88fa88fa88fa
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s12_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[Jf,Ja,Jb,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_3 : 1 = s12_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 0x88b8bb3088b8bb30
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,0,4),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (4042322160,6,[3,4,1,0],true) := mkSlice (w := 4) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (252645135,5,[0,1,3,4],false) := mkSlice (w := 0) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (2694881440,5,[3,4,1],true) := mkSlice (w := 5) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (65535,4,[3,0,2,1],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (11141290,3,[4,2,1],false) := mkSlice (w := 1) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (16711680,3,[0,2,1],false) := mkSlice (w := 16) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (168430090,3,[1,3,4],false) := mkSlice (w := 1) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SliceProp true s13_R s13_T (251662080,3,[4,1,0],true) := mkSlice (w := 8) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_9 : SliceProp true s13_R s13_T (286331153,3,[2,3,4],false) := mkSlice (w := 0) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_10 : SliceProp true s13_R s13_T (4026593280,3,[4,1,0],true) := mkSlice (w := 12) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_11 : SliceProp true s13_R s13_T (4042260480,3,[3,1,0],true) := mkSlice (w := 20) s13_B s7_B s7_L (by decide +kernel)
def s13_Z : List SliceD := [(2863311530,6,[1,2,3,4],false),(4042322160,6,[3,4,1,0],true),(252645135,5,[0,1,3,4],false),(2694881440,5,[3,4,1],true),(65535,4,[3,0,2,1],false),(11141290,3,[4,2,1],false),(16711680,3,[0,2,1],false),(168430090,3,[1,3,4],false),(251662080,3,[4,1,0],true),(286331153,3,[2,3,4],false),(4026593280,3,[4,1,0],true),(4042260480,3,[3,1,0],true)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨s13_s_0,s13_s_1,s13_s_2,s13_s_3,s13_s_4,s13_s_5,s13_s_6,s13_s_7,s13_s_8,s13_s_9,s13_s_10,s13_s_11,by simp⟩
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(3,[]),(9,[]),(8,[]),(2,[]),(4,[]),(2,[(0,0,1)]),(5,[]),(2,[(2,2,3)]),(10,[]),(11,[]),(0,[(2,1,2),(1,4,0)]),(1,[(2,1,2)]),(0,[(1,0,3)]),(0,[(3,0,3)]),(0,[(1,0,2)]),(0,[(3,0,1),(3,0,3)]),(7,[]),(0,[(3,2,3)]),(0,[(1,2,3)]),(1,[(0,0,1)]),(0,[(2,1,2),(1,2,3)]),(1,[(2,1,2),(3,4,3)]),(1,[(0,1,2)]),(1,[(2,0,2)]),(0,[(1,0,2),(2,4,3)]),(0,[(1,0,2),(0,4,3)]),(0,[(3,0,1),(1,4,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[4,5,8,9,11,12,13,15,19,20,21,23,27,31],[0,1,2,3,6,7,10,14,16,17,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [16,32,256,512,2048,4096,8192,32768,524288,1048576,2097152,8388608,134217728,2147483648]
def s13_QM : List Nat := [1,2,4,8,64,128,1024,16384,65536,131072,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 28 28 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,2,3,1,4,5,6,28,7,29,8,9,34,36,37,30],[32,33,35,39,42,12,31,38,40,41,43,44,47,10,13,14],[15,24,45,46,49,51,52,53,16,17,18,19,20,48,50,54],[55,57,58,11,21,22,23,25,26,27,56,59,60,61,62,63],[64,65,66,67,68,69,70,71]]
def s13_d_3 : List (List Nat) := [[JY,Jf,Ja,Vo]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_3 : 1 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[Ju,JY,Jg,Ja,Je],[Ju,JY,Jf,Jo,Ja],[Ju,Jf,Ja,KN,Je],[0x0000ff880000ff88,Jg,Ja,Jb,Jd],[QP,Jg,Ja,Jb,Jd],[JY,Jv,Jf,Ja,JR],[JY,Jg,Ja,Je,JR],[JY,JL,Ja,Jd,Je],[Jk,JH,Jg,Jd,Je],[Jk,Jg,Jd,Je,JJ],[0x3030ff303030ff30,Jf,Ja,Jd,Je],[JH,Jf,Ja,Qb,Je],[0x7777770077777700,Ja,Jb,Jd,Je],[Jg,0x88f888f888f888f8,Ja,Jd,Je],[Jg,Ja,KN,Jd,Je],[Jg,Ja,Jb,Jd,0xff880000ff880000],[Jg,Ja,Jb,Jd,VA],[Jg,Ja,Jd,Qb,Je],[Jg,Ja,Jd,0xff70ff70ff70ff70,Je],[Jg,Jb,Jd,VB,Je],[0x88a888a888a888a8,Ja,KN,Jd,Je],[Jf,Ja,Vo,Jb,Jd],[Jf,Ja,0xccfc00f0ccfc00f0,Jd,Je],[Jf,Ja,KN,Je,JR],[Jf,Ja,JC,Qb,Je],[Jf,Ja,Jd,0xff303030ff303030,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 9 [0x00000a73ecdc3779]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 26 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[Ju,JY,Jf,Ja,Je],[Ju,Jk,Jf,Ja,Jd,Je],[Ju,Jg,Ja,Jb,Jd,Je],[Ju,Jf,Jo,Ja,Jb,Jd],[Ju,Jf,Ja,Jb,Qd,Je],[QP,Jf,Ja,Jb,Jd],[JY,Jv,Jf,Ja,Jd,Je],[JY,Jg,Ja,Jd,Je],[JY,Jf,Jo,Ja,Jd,Je],[JY,Jf,Ja,Je,JR],[KW,Jg,Ja,Jb,Jd,Je],[Jk,JH,Jf,Ja,Jd,Je],[Jk,Jv,Jf,Ja,Jd,Je],[Jk,Jg,Ja,Jd,Je],[Jk,Jf,Ja,JC,Jd,Je],[Jk,Jf,Ja,Jd,Je,JJ],[JH,Jg,Ja,Jb,Jd,Je],[0x3300ff003300ff00,Jf,Ja,Jb,Je],[Jv,Jg,Ja,Jb,Jd,Je],[Jv,Jf,Ja,Jb,Jd,JR],[0x3333330033333300,Jf,Ja,Jb,Jd,Je],[JM,Jf,Ja,Jb,Jd],[J2,Jg,Ja,Jd,Je],[Kl,Jg,Ja,Jb,Jd,Je],[Kh,Jg,Ja,Jb,Jd,Je],[Jg,Ja,Jb,JC,Jd,Je],[Jg,Ja,Jb,Jd,0xff88ff88ff88ff88,Je],[Jg,Ja,Jb,Jd,Qd,Je],[Jg,Ja,Jb,Jd,Je,KR],[Jg,Ja,Jb,Jd,Je,JJ],[Jg,Ja,Jb,Jd,Je,JR],[JL,Ja,Jb,Jd,Je],[JS,Ja,Jb,Jd,Je],[0xaa88aa88aa88aa88,Ja,Jb,Jd,Je],[J8,Ja,Jb,Jd,Je],[Qy,Ja,Jb,Jd,Je],[Jf,Ja,Vp,Jb,Jd,Je],[Jf,Ja,KN,Jd,Je],[Jf,Ja,Jb,Jd,VA],[Jf,Ja,Jb,Jd,VB,Je],[Jf,Ja,Jb,Jd,JO],[Jf,Ja,Jb,Qc,Je],[Jf,Ja,Jd,Qb,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 26) (nx := s13_x_4) (decHints s13_P 148 [0x3acb0987a4b0a04d,0x20bcd5b05a929c76,0x71b39b6eb6b027b3,0x36b09d1b2ac9023d,0x167c3dc132b18bec,0x35c313bbc2cc3b2b,0x12136b19c3c102b6,0xfb636311c6368c30,0xdb13b4c5b0c638bb,0x18010121017bad1b,0xd0c4bac22d8d9b23,0x2101012311c520bd,0x000bc238b2ed7c21]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 43 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[Jw,Jf,Ja,Jb,Jd,Je],[Ju,Jf,Ja,Jb,Jd,Je],[JU,Jf,Ja,Jb,Jd,Je],[JY,Jf,Ja,Jd,Je],[KW,Jf,Ja,Jb,Jd,Je],[Jk,Jf,Ja,Jd,Je],[JH,Jf,Ja,Jb,Jd,Je],[Jv,Jf,Ja,Jb,Jd,Je],[Jg,Ja,Jb,Jd,Je],[Jf,Jx,Ja,Jb,Jd,Je],[Jf,Jo,Ja,Jb,Jd,Je],[Jf,Ja,Jb,JC,Jd,Je],[Jf,Ja,Jb,Jd,Qd,Je],[Jf,Ja,Jb,Jd,Je,JJ],[Jf,Ja,Jb,Jd,Je,JR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 43) (nx := s13_x_5) (decHints s13_P 221 [0x0150f80104031c0f,0xabb05b92c84b0403,0x360f421502413170,0xfc73b1b2b0207b34,0x05020bfccb020201,0xfb18b21eb3b0f434,0x6c0b10f830929bdb,0x54c0108b6c80c040,0xb4c8c1020ab000f1,0x3d351c1bab015dba,0xc5d1eb3bcfdac4d1,0xcb4b7dcc7b38c6d0,0x4131019c90f04031,0x2bbd5157c01a0f21,0x0580f19b1d8ccbb5,0xb5c20f25c5d0401d,0x0f55b242326c2120,0x3c30f03c6d26b027,0x0d7d02c0ab01fb2c,0x2d211c020b0d40f0,59]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_6 : 15 = s13_d_6.length := rfl
def s13_d_7 : List (List Nat) := [[Jf,Ja,Jb,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := levelStep_fast (nl := 15) (nx := s13_x_6) (decHints s13_P 17 [0xb1b4bdb3b6b2b3fb,0x05b99b8bbb7b7ebc]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_x_7 := toC16 s13_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_7 : 1 = s13_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 8 := lowSearch s13_B s13_l_7 (by decide +kernel)

def s14_T : Nat := 0x02cafaca02cafaca
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,4,12),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (2863311530,5,[4,3,2,1],true) := mkSlice (w := 1) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (4294901760,5,[0,1,2,3],false) := mkSlice (w := 16) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (255,3,[1,0,2],false) := mkSlice (w := 0) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (855651072,3,[0,2,4],false) := mkSlice (w := 8) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (1347440720,3,[1,3,4],false) := mkSlice (w := 4) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (2863267840,3,[3,2,1],true) := mkSlice (w := 17) s14_B s5_B s5_L (by decide +kernel)
def s14_Z : List SliceD := [(2863311530,5,[4,3,2,1],true),(4294901760,5,[0,1,2,3],false),(255,3,[1,0,2],false),(855651072,3,[0,2,4],false),(1347440720,3,[1,3,4],false),(2863267840,3,[3,2,1],true)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_s_0,s14_s_1,s14_s_2,s14_s_3,s14_s_4,s14_s_5,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(3,[]),(2,[]),(4,[]),(0,[(0,0,1)]),(1,[]),(0,[(2,2,3)]),(1,[(2,0,2)]),(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,6,7,9,11,12,13,14,15,17,19,22,23,25],[0,2,4,5,8,10,16,18,20,21,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,64,128,512,2048,4096,8192,16384,32768,131072,524288,4194304,8388608,33554432]
def s14_QM : List Nat := [1,4,16,32,256,1024,65536,262144,1048576,2097152,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 9 9 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[1,0,3,9,2,10,4,5,6,7,8,11,12]]
def s14_d_4 : List (List Nat) := [[Kg,Ja,Jb,JC,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_4 : 1 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[Kg,Ja,Jb,Jd,Je],[Jk,Jf,Ja,Jb,Jd,Je],[Jf,Ja,Jb,JC,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 1) (nx := s14_x_4) (decHints s14_P 13 [0x0001040368219315]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 3 = s14_d_5.length := rfl
def s14_d_6 : List (List Nat) := [[Jf,Ja,Jb,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 3) (nx := s14_x_5) (decHints s14_P 13 [0x00b7204105203a1b]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_x_6 := toC16 s14_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_6 : 1 = s14_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := lowSearch s14_B s14_l_6 (by decide +kernel)

def s15_T : Nat := 0xeac8eac8eac8eac8
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s15_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[Jf,Ja,Jb,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_3 : 1 = s15_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 0x0ac0fac00ac0fac0
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (65535,4,[2,3,0,1],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (855651072,3,[0,2,4],false) := mkSlice (w := 8) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (1347440720,3,[1,3,4],false) := mkSlice (w := 4) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (2290614272,3,[2,3],false) := mkSlice (w := 19) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceD := [(65535,4,[2,3,0,1],false),(855651072,3,[0,2,4],false),(1347440720,3,[1,3,4],false),(2290614272,3,[2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨s16_s_0,s16_s_1,s16_s_2,s16_s_3,by simp⟩
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(1,[]),(2,[]),(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[6,7,9,11,12,13,14,15,22,23,25,27],[0,1,2,3,4,5,8,10,16,17,18,19,20,21,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [64,128,512,2048,4096,8192,16384,32768,4194304,8388608,33554432,134217728]
def s16_QM : List Nat := [1,2,4,8,16,32,256,1024,65536,131072,262144,524288,1048576,2097152,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 4 4 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2,4,5,7,3,6,8,9,10,11]]
def s16_d_3 : List (List Nat) := [[JU,QY,Jf,Jb],[QU,Kg,Ja,Jd],[0x0ace0ace0ace0ace,Jb,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_3 : 3 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[JU,Kg,Jb,Jd,Je],[JU,Jf,JZ,Jb,Jd],[QU,Jf,Ja,Jb,Jd],[Kg,Ja,Jb,JC,Jd],[QY,Jf,Ja,Jb,Jd],[Jf,0xf030f030f030f030,Jb,Jd,Je],[Ja,Jb,0xf500f500f500f500,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 3) (nx := s16_x_3) (decHints s16_P 6 [3425141]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 7 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[JU,Jf,Jb,Jd,Je],[Kg,Ja,Jb,Jd,Je],[Qx,Ja,Jb,Jd,Je],[Jf,Jn,Jb,Jd,Je],[Jf,Ja,JB,Jb,Jd,Je],[Jf,Ja,JZ,Jb,Jd],[Jf,Ja,Jb,JC,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 7) (nx := s16_x_4) (decHints s16_P 48 [0x5230a2104130910b,0x1020121021212020,0x7610150864020206,0]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 7 = s16_d_5.length := rfl
def s16_d_6 : List (List Nat) := [[Jf,Ja,Jb,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 7) (nx := s16_x_5) (decHints s16_P 12 [0x000a90218357400b]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_x_6 := toC16 s16_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_6 : 1 = s16_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 0x00aaacac00aaacac
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,17,25),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (168430090,3,[1,4,3],false) := mkSlice (w := 1) s17_B s7_B s7_L (by decide +kernel)
def s17_Z : List SliceD := [(65280,3,[0,1,2],false),(168430090,3,[1,4,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨s17_s_0,s17_s_1,by simp⟩
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,5,7,10,11,13,15,17,19,21,23],[0,1,4,6,8,9,12,14,16,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,32,128,1024,2048,8192,32768,131072,524288,2097152,8388608]
def s17_QM : List Nat := [1,2,16,64,256,512,4096,16384,65536,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 2 2 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,2]]
def s17_d_5 : List (List Nat) := [[Jf,Ja,Jb,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 3 [18]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_5 : 1 = s17_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 0xeaeaefe0eaeaefe0
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (21845,3,[1,3,2],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (202116108,3,[0,3,4],false) := mkSlice (w := 2) s18_B s5_B s5_L (by decide +kernel)
def s18_Z : List SliceD := [(21845,3,[1,3,2],false),(202116108,3,[0,3,4],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨s18_s_0,s18_s_1,by simp⟩
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[5,6,7,8,9,10,11,13,14,15,17,19,21,22,23,25,27,29,30,31],[0,1,2,3,4,12,16,18,20,24,26,28])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [32,64,128,256,512,1024,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s18_QM : List Nat := [1,2,4,8,16,4096,65536,262144,1048576,16777216,67108864,268435456]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 2 2 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[1,0,2]]
def s18_d_5 : List (List Nat) := [[Jf,Ja,Jb,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 4 [258]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_n_5 : 1 = s18_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 0x002effee002effee
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,18,22),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (16711680,3,[0,1,2],false) := mkSlice (w := 16) s19_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (808464432,3,[0,3,4],false) := mkSlice (w := 4) s19_B s7_B s7_L (by decide +kernel)
def s19_Z : List SliceD := [(16711680,3,[0,1,2],false),(808464432,3,[0,3,4],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨s19_s_0,s19_s_1,by simp⟩
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,5,6,7,8,9,10,11,12,13,14,15,17,18,19,21],[0,4,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152]
def s19_QM : List Nat := [1,16,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 2 2 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1,2]]
def s19_d_5 : List (List Nat) := [[Jf,Ja,Jb,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 5 [4114]) s19_cfg (LevelN_nil true s19_T 4) rfl rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_5 : 1 = s19_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def stop_T : Nat := 0x747474744ccc7f00
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,0,8),(4,2,18),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12297829382473034410,9,[4,3,2,5,1],false) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (17361641481138401520,8,[4,5,3,1,0],false) := mkSlice (w := 4) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18374966859414961920,8,[0,1,4,5,2],true) := mkSlice (w := 8) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (281470681808895,7,[3,2,5,1,0],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (71777214294589695,7,[2,4,1,5,0],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (11574427654092267680,7,[4,5,3,1],false) := mkSlice (w := 5) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (1085102592571150095,6,[1,3,4,0,5],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (6148914691236517205,6,[1,2,5,3,4],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (14757395258967641292,6,[4,3,2,5,0],false) := mkSlice (w := 2) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (2863311530,6,[1,4,3,2],false) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (4042322160,6,[1,4,3,0],false) := mkSlice (w := 4) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (18374686483949813760,6,[2,5,1,0],false) := mkSlice (w := 24) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (187647121205930,5,[3,2,5,1],false) := mkSlice (w := 1) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (280375465148160,5,[0,1,5,2],true) := mkSlice (w := 8) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (2694881440,5,[1,4,3],false) := mkSlice (w := 5) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (12249790989299875840,5,[2,5,1],false) := mkSlice (w := 25) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (23925738098196565,4,[1,5,2,4],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (1080880403494997760,4,[5,0,4,1],true) := mkSlice (w := 8) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (84215045,3,[1,3,4],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (168430090,3,[1,3,4],false) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (1347440720,3,[1,3,4],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (2290649224,3,[4,3,2],false) := mkSlice (w := 3) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (2852170240,3,[2,4,1],true) := mkSlice (w := 9) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (3233857728,3,[4,3,0],false) := mkSlice (w := 6) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (4026593280,3,[0,4,1],true) := mkSlice (w := 12) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (1095216660480,3,[2,1,0],false) := mkSlice (w := 32) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (5519032976645,3,[1,3,5],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (13245679143948,3,[3,5,0],false) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (18764712120593,3,[2,3,5],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (186916976765440,3,[1,5,2],true) := mkSlice (w := 9) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (280375465082880,3,[2,1,0],false) := mkSlice (w := 40) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (3377751260921868,3,[4,5,0],false) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (54044020174749888,3,[4,5,0],false) := mkSlice (w := 6) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (1224997790627664128,3,[4,5,2],true) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (18374686479671623680,3,[2,1,0],false) := mkSlice (w := 56) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (45035996284190720,3,[1,5],false) := mkSlice (w := 21) stop_B s1_B s1_L (by decide +kernel)
def stop_Z : List SliceD := [(12297829382473034410,9,[4,3,2,5,1],false),(17361641481138401520,8,[4,5,3,1,0],false),(18374966859414961920,8,[0,1,4,5,2],true),(281470681808895,7,[3,2,5,1,0],false),(71777214294589695,7,[2,4,1,5,0],false),(11574427654092267680,7,[4,5,3,1],false),(1085102592571150095,6,[1,3,4,0,5],false),(6148914691236517205,6,[1,2,5,3,4],false),(14757395258967641292,6,[4,3,2,5,0],false),(2863311530,6,[1,4,3,2],false),(4042322160,6,[1,4,3,0],false),(18374686483949813760,6,[2,5,1,0],false),(187647121205930,5,[3,2,5,1],false),(280375465148160,5,[0,1,5,2],true),(2694881440,5,[1,4,3],false),(12249790989299875840,5,[2,5,1],false),(23925738098196565,4,[1,5,2,4],false),(1080880403494997760,4,[5,0,4,1],true),(84215045,3,[1,3,4],false),(168430090,3,[1,3,4],false),(1347440720,3,[1,3,4],false),(2290649224,3,[4,3,2],false),(2852170240,3,[2,4,1],true),(3233857728,3,[4,3,0],false),(4026593280,3,[0,4,1],true),(1095216660480,3,[2,1,0],false),(5519032976645,3,[1,3,5],false),(13245679143948,3,[3,5,0],false),(18764712120593,3,[2,3,5],false),(186916976765440,3,[1,5,2],true),(280375465082880,3,[2,1,0],false),(3377751260921868,3,[4,5,0],false),(54044020174749888,3,[4,5,0],false),(1224997790627664128,3,[4,5,2],true),(18374686479671623680,3,[2,1,0],false),(45035996284190720,3,[1,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,stop_s_1,stop_s_2,stop_s_3,stop_s_4,stop_s_5,stop_s_6,stop_s_7,stop_s_8,stop_s_9,stop_s_10,stop_s_11,stop_s_12,stop_s_13,stop_s_14,stop_s_15,stop_s_16,stop_s_17,stop_s_18,stop_s_19,stop_s_20,stop_s_21,stop_s_22,stop_s_23,stop_s_24,stop_s_25,stop_s_26,stop_s_27,stop_s_28,stop_s_29,stop_s_30,stop_s_31,stop_s_32,stop_s_33,stop_s_34,stop_s_35,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(35,[]),(14,[]),(27,[]),(21,[]),(15,[]),(25,[]),(28,[]),(31,[]),(18,[]),(13,[]),(8,[]),(33,[]),(3,[]),(6,[]),(3,[(0,3,4)]),(23,[]),(5,[]),(4,[]),(4,[(0,2,4)]),(10,[(0,0,1)]),(3,[(2,0,2)]),(24,[]),(7,[]),(34,[]),(4,[(2,1,3)]),(2,[(0,0,1)]),(10,[(2,0,1)]),(9,[(3,1,2)]),(2,[]),(13,[(0,0,1)]),(10,[(0,0,2)]),(10,[(0,0,3),(0,0,1)]),(3,[(2,0,2),(0,3,4)]),(2,[(3,1,4)]),(2,[(2,2,3)]),(12,[]),(2,[(2,1,3)]),(2,[(1,1,3)]),(2,[(3,1,4),(3,5,0)]),(2,[(2,2,3),(0,0,1)]),(2,[(1,1,3),(0,5,4)]),(2,[(0,1,4)]),(5,[(2,0,3)]),(4,[(2,1,3),(0,2,4)]),(1,[(0,0,3)]),(4,[(2,0,2)]),(0,[(1,3,4),(0,5,2)]),(9,[(0,1,2)]),(2,[(1,1,3),(0,5,0)]),(9,[(0,0,2),(1,4,1)]),(0,[(3,3,4)]),(0,[(1,3,4)]),(2,[(0,1,3)]),(0,[(2,1,3)]),(9,[(0,0,2),(3,4,1)]),(0,[(2,0,3)]),(16,[]),(2,[(0,0,1),(1,1,3)]),(4,[(2,1,3),(3,5,2)]),(15,[(1,1,2)]),(0,[(0,0,4)]),(2,[(0,1,3),(3,5,4)]),(11,[(2,0,2)]),(4,[(0,1,2)]),(1,[(0,3,4),(0,0,3)]),(2,[(0,0,1),(1,5,3)]),(0,[]),(22,[]),(2,[(3,1,3)]),(2,[(2,2,3),(1,5,1)]),(0,[(2,0,4)]),(0,[(1,0,3)]),(0,[(0,0,4),(1,5,3)]),(0,[(0,1,4),(1,5,3)]),(10,[(0,2,3),(3,4,0)]),(2,[(0,3,4)]),(4,[(0,0,3)]),(2,[(3,1,2)]),(17,[]),(0,[(2,1,3),(0,0,4)]),(0,[(0,1,4)]),(2,[(3,3,4)]),(2,[(3,1,3),(3,5,0)]),(4,[(0,3,4)]),(11,[(2,0,2),(3,4,3)]),(0,[(2,1,3),(3,5,4)]),(0,[(2,1,4)]),(0,[(0,1,4),(3,5,0)]),(20,[]),(2,[(2,1,4)]),(11,[(0,1,2)]),(11,[(2,1,2)]),(1,[(3,2,3)]),(2,[(2,2,3),(3,1,4)]),(19,[]),(0,[(2,1,3),(1,5,4)]),(0,[(2,0,3),(3,5,4)]),(0,[(2,0,4),(3,5,1)]),(0,[(2,0,3),(1,5,4)]),(2,[(0,0,1),(3,5,3)]),(0,[(0,1,4),(1,5,3),(0,2,6)]),(2,[(2,2,3),(1,3,4)]),(4,[(0,2,3)]),(2,[(2,2,3),(3,1,4),(3,6,0)]),(2,[(0,1,4),(1,5,3)]),(0,[(2,0,3),(3,5,1)]),(9,[(0,0,2)]),(2,[(3,1,4),(0,0,1)]),(2,[(3,1,2),(0,0,1)]),(0,[(1,1,3)]),(0,[(0,0,4),(1,3,4)]),(0,[(2,1,3),(2,0,4)]),(0,[(2,0,3),(2,1,4)]),(2,[(0,0,1),(1,5,3),(0,4,6)]),(2,[(0,0,1),(3,5,2)]),(32,[]),(0,[(2,1,3),(2,0,3),(3,6,4)]),(2,[(1,3,4)]),(2,[(1,3,4),(0,5,0)]),(0,[(3,3,4),(1,0,3),(0,6,4)]),(0,[(1,0,3),(0,5,4),(1,3,4),(0,7,2)]),(30,[]),(2,[(3,1,2),(1,5,3)]),(4,[(2,0,2),(3,5,3)]),(2,[(2,2,3),(0,1,4)]),(2,[(0,1,4),(3,5,3)]),(11,[(0,0,2)]),(4,[(2,1,3),(2,0,2)]),(0,[(2,1,3),(1,5,4),(0,6,0)]),(0,[(2,1,3),(3,5,4),(3,6,2)]),(2,[(3,3,4),(0,0,1)]),(2,[(0,0,1),(2,2,3),(1,6,1)]),(2,[(0,0,1),(1,1,3),(0,6,4)]),(2,[(0,0,1),(3,1,2),(1,6,3)]),(0,[(2,0,4),(1,5,3)]),(0,[(2,0,3),(0,1,4)]),(2,[(0,0,1),(2,2,3),(1,6,5)]),(4,[(0,2,4),(3,5,3)]),(26,[]),(2,[(0,0,1),(3,5,4)]),(0,[(0,1,4),(1,5,3),(2,0,6)]),(29,[]),(0,[(2,0,3),(3,5,4),(3,5,1)]),(0,[(1,0,3),(2,0,3),(3,6,4)]),(0,[(2,0,3),(3,5,4),(1,1,3)]),(2,[(2,2,3),(1,5,1),(0,0,6)]),(4,[(0,3,4),(3,5,2)]),(2,[(1,1,4),(0,5,0)]),(0,[(3,3,4),(3,0,1)]),(11,[(2,1,2),(3,4,3)]),(0,[(2,1,3),(0,0,4),(1,6,3)]),(2,[(0,3,4),(1,5,1)]),(0,[(0,1,4),(1,3,4)]),(2,[(1,1,3),(2,5,4)]),(2,[(3,0,1),(1,1,3),(0,6,4)]),(2,[(3,1,4),(1,3,4)]),(2,[(3,1,4),(1,3,4),(3,5,6)]),(0,[(2,2,4),(0,0,4),(1,1,3)]),(0,[(2,2,4),(0,0,4),(1,6,3)]),(2,[(3,1,4),(3,1,2)]),(2,[(1,1,4)]),(2,[(2,2,3),(0,1,4),(1,5,6)]),(0,[(0,2,4),(0,0,4),(1,6,3)]),(0,[(2,2,4),(0,0,4)]),(0,[(0,2,4),(0,0,4)]),(2,[(0,0,1),(0,3,4)]),(2,[(0,0,1),(0,3,4),(1,6,1)]),(2,[(0,0,1),(1,3,4)]),(0,[(0,1,2),(3,5,4)]),(0,[(2,3,4),(0,0,4)]),(2,[(3,1,3),(0,0,1)]),(0,[(2,1,3),(2,0,4),(1,5,6)]),(0,[(2,0,4),(3,5,1),(1,6,3)]),(0,[(3,0,4),(2,3,4)]),(0,[(0,0,4),(3,5,2)]),(0,[(2,1,4),(1,5,3)]),(0,[(2,0,3),(0,1,4),(1,5,6)]),(2,[(0,0,1),(3,5,2),(1,6,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[8,9,10,11,12,13,14,18,19,22,23,26,27,30,34,36,37,38,42,44,45,46,50,52,53,54,58,60,61,62],[0,1,2,3,4,5,6,7,15,16,17,20,21,24,25,28,29,31,32,33,35,39,40,41,43,47,48,49,51,55,56,57,59,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [256,512,1024,2048,4096,8192,16384,262144,524288,4194304,8388608,67108864,134217728,1073741824,17179869184,68719476736,137438953472,274877906944,4398046511104,17592186044416,35184372088832,70368744177664,1125899906842624,4503599627370496,9007199254740992,18014398509481984,288230376151711744,1152921504606846976,2305843009213693952,4611686018427387904]
def stop_QM : List Nat := [1,2,4,8,16,32,64,128,32768,65536,131072,1048576,2097152,16777216,33554432,268435456,536870912,2147483648,4294967296,8589934592,34359738368,549755813888,1099511627776,2199023255552,8796093022208,140737488355328,281474976710656,562949953421312,2251799813685248,36028797018963968,72057594037927936,144115188075855872,576460752303423488,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 178 178 17179869183 30 34 17179869184 (ofL [17179869185,4398046511360,1125899906908160,288230376168488960,4294967296,1099511627840,281474976727040,72057594042122240,1073741824,274877906960,70368744181760,18014398510530560,268435456,68719476740,17592186045440,4503599627632640,67108864]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,3,2,4,5,6,7,8,9,10,15,11,12,19,13],[23,14,18,21,17,22,59,24,26,20,138,16,29,115,30,27],[25,56,31,42,28,32,90,36,34,88,94,33,62,43,91,37],[39,45,126,35,38,40,67,44,47,52,41,49,54,48,84,58],[65,102,46,57,197,106,178,68,182,188,191,194,64,69,179,186],[187,195,196,200,63,111,121,189,190,192,193,201,280,345,387,51],[61,76,185,198,199,202,208,243,244,270,274,276,286,311,321,369],[382,413,457,50,53,55,75,78,180,205,210,215,216,221,226,227],[229,234,238,249,263,265,273,285,287,290,317,319,338,385,393,417],[430,454,70,107,139,181,183,184,203,204,207,214,218,220,222,224],[228,230,231,237,250,252,256,260,261,264,267,271,272,275,279,284],[288,309,313,314,337,344,374,388,390,401,402,406,407,408,412,414],[415,420,427,440,489,77,83,99,104,113,132,209,211,213,219,223],[225,232,235,236,239,240,248,257,258,262,266,268,278,283,289,294],[295,296,297,300,302,306,312,316,320,322,323,324,328,329,330,331],[332,334,335,336,341,361,362,365,367,368,372,373,375,379,383,386],[391,392,394,395,396,398,403,405,409,410,416]]
def stop_d_4 : List (List Nat) := [[Qq,Jg,Ja,Jd,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 1 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[Kv,KI,Jg,Ja,Jd,Jc],[Jj,Qs,Ja,Jb,Jd,J1],[Qq,Jf,Ja,JX,Jd,Jc],[Qq,Jf,Ja,Jd,Jc],[JP,Jg,Ja,Je,J4,Jc],[0x33333333ffffcc00,Jf,Ja,Jb,Jd,JF],[0x5555555577ff4400,Kj,Ja,Jb,Jd,Jc],[Q6,Jg,Ja,Je,J4,Jc],[Kz,JV,Jm,Jb,Jd,Jc],[Qu,Jg,Jm,Jb,Jd,Jc],[Q7,Jg,Jm,Jb,Jc],[K2,Jg,Jm,Jb,Jc],[Jg,Kr,Jm,Jb,Jc],[Jg,JW,Jm,Jb,Jc],[Jg,Jm,Ka,Jd,Je,Jc],[Jg,Jm,Ka,Jd,Jc,Ji],[Jg,Jm,Jr,Jd,Je,Jc],[Jg,Jm,Jr,Jd,Jc,Ji],[Jg,Ja,JX,Jd,Jc,Ku],[Jf,Jz,Ja,JX,Jd,Ku]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 1) (nx := stop_x_4) (decHints stop_P 13 [0x05bb0f05b8b0f31f,11596290]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 20 = stop_d_5.length := rfl
def stop_d_6 : List (List Nat) := [[859032780,Jf,Ja,Jb,Jd,Jc],[Kv,KI,Jf,Ja,Jd,Jc],[Kv,Jg,Ja,Jb,Jd,Jc,JF],[Kv,Kj,Ja,Jb,Jd,Jc],[Kv,Jf,Ja,JX,Jd,Jc],[Kp,Jg,Jm,Jb,Jd,Jc,Ji],[KT,Jg,Jm,Jb,Jd,Jc,Ji],[Jl,Jh,JP,Jf,Ja,Je,Jc],[Jl,Jh,Jg,Jy,Jb,Je,Jc],[Jl,Jh,Jf,Ja,Jr,Je],[Jl,Jg,Jm,Jb,Jd,Jc,Ji],[Jl,Jf,Ja,Jr,Jd,Ji],[Jh,Jj,Qk,Jg,Ja,Jb,Jc],[Jh,Jj,Jw,Jg,Ja,Jb,Jc],[Jh,Jj,JP,Jf,Ja,Je,Jc],[Jh,Jj,JP,Jf,Ja,Jc],[Jh,Jj,Jg,JE,Ja,Jb,Jc],[Jh,Jj,Jg,Jy,Ja,Jb,Jc],[Jh,Jj,Jg,Ja,Jb,Jd,JD],[Jh,Jj,Jg,Ja,Jb,Je,JD],[Jh,Jj,Jg,Ja,Jb,J4,Jc],[Jh,Jj,Jg,Ja,Jb,JD],[Jh,Jj,Jg,Ja,Jb,Ji],[Jh,Jj,J3,Ja,Jb,Je,Jc],[Jh,Jj,J3,Ja,Jb,Jc],[Jh,Jj,Ki,Ja,Jb,Jd,Jc],[Jh,Jj,Ki,Ja,Jb,Jc],[Jh,Jj,J8,Ja,Jb,Jc],[Jh,Jj,Jf,K7,Ja,Jb,Jc],[Jh,Jj,Jf,Ja,0xccccccccffff00cc,Jb,Jc],[Jh,Qk,Jf,Ja,JT,Jb,Jc],[Jh,KF,Jg,Ja,Jb,Jc],[Jh,KF,J3,Ja,Jb,Jc],[Jh,JP,Jg,Ja,Je,Jc],[Jh,JP,Jf,Jo,Ja,Je,Jc],[Jh,JP,Jf,Ja,Jc,Ji],[Jh,JA,Jg,Jb,Je,Jc],[Jh,JA,Jg,Jb,Jc,Ji],[Jh,Q2,Jf,Ja,Jb,Jc],[Jh,Q6,Jg,Ja,Je,Jc],[Jh,Kh,Jg,Ja,Jb,J4,Jc],[Jh,Qt,Jg,Ja,Jb,Je,Jc],[Jh,Jg,Jo,Jy,Jb,Je,Jc],[Jh,Jg,Jo,Ja,Jb,Jc,Ji],[Jh,Jg,Jo,JN,Jb,Je,Jc],[Jh,Jg,Vj,Ja,Jb,Je,Jc],[Jh,Jg,KB,Ja,Jb,Jc],[Jh,Jg,K6,Ja,Jb,Je,Jc],[Jh,Jg,Kt,Jb,Je,Jc],[Jh,Jg,JE,Ja,Jb,Je,Jc],[Jh,Jg,Jy,Ja,Jb,Jc,Ji],[Jh,Jg,Jm,Ja,Jb,Je,Jc],[Jh,Jg,Jm,Ja,Jb,Jc,Ji],[Jh,Jg,Jm,Jb,Je,Jc],[Jh,Jg,Jm,Jb,Jc,Ji],[Jh,Jg,Ja,Ka,Je,Jc],[Jh,Jg,Ja,Jr,Je,Jc],[Jh,Jg,Ja,Jb,Je,Jc,Kf],[Jh,Jg,Ja,Jb,Je,Jc,JI],[Jh,Jg,Ja,Jb,Je,VN],[Jh,Jg,KC,Jb,Je,Jc],[Jh,Kq,Ja,Jb,Je,Jc],[Jh,Kq,Ja,Jb,Jc,Ji],[Jh,J3,Jo,Ja,Jb,Je,Jc],[Jh,J3,KB,Ja,Jb,Je,Jc],[Jh,J3,KB,Ja,Jb,Jc],[Jh,J3,Ja,Jb,Jc,Ji],[Jh,Ki,Ja,Jb,Je,Jc],[Jh,Qv,Ja,Jb,Je,Jc],[Jh,0x8888aaaa888888aa,Ja,Jb,Je,Jc],[Jh,JL,Ja,Jb,Jc,Ji],[Jh,Js,Jo,Ja,Jb,Je,Jc],[Jh,Js,Ja,Kn,Jb,Je,Jc],[Jh,0x8a8a8a8aaa8aaa8a,Ja,Jb,Je,Jc],[Jh,Jt,Ja,Jr,Je,Jc],[Jh,Jf,K7,Ja,Jb,Je,Jc],[Jh,Jf,K7,Ja,Jb,Jc],[Jh,Jf,Ja,Vn,Jb,Jc],[Jj,Ju,Js,Ja,Jb,Jd,Jc],[Jj,KX,Jg,Jb,Jd,Jc],[Jj,Jk,Jf,Ja,Jd,J1],[Jj,JP,Jf,Ja,Jd,Jc],[Jj,JA,Jg,Jb,Jd,Jc],[Jj,Kl,Va,Ja,Jb,Jd,Jc],[Jj,0x77007700ffff7700,Jg,Ja,Jb,Jd,Jc],[Jj,Jg,Kt,Jb,Jd,Jc],[Jj,Jg,JE,Ja,Jb,Jc,Jp],[Jj,Jg,Jm,Jb,Jd,Jc],[Jj,Jg,Ja,Ka,Jd,Jc],[Jj,Jg,Ja,Jr,Jd,Jc],[Jj,Jg,Ja,Jb,Jd,Jc,JF],[Jj,Jg,Ja,Jb,Jd,QK],[Jj,Jg,Ja,Jb,Jd,JD,Ji],[Jj,Jg,Ja,Jb,Jd,J1],[Jj,Jg,KC,Jb,Jd,Jc],[Jj,Jg,Jb,Vw,Jd,Jc],[Jj,Kq,Ja,Jb,Jd,Jc],[Jj,J3,Ja,Jb,Jd,Jc],[Jj,Ki,Ja,Jb,Jc,Jp],[Jj,Qv,Ja,Jb,Jd,Jc],[Jj,Js,Ja,K8,Jb,Jd,Jc],[Jj,Js,Ja,Jb,Ko,Jd,Jc],[Jj,Js,Ja,Jb,Jd,Ji],[Jj,0x8a8a8a8aaaaa8a8a,Ja,Jb,Jd,Jc],[Jj,Qw,Ja,Jb,Jd,Jc],[Jj,0xa8a8a8a88888a8a8,Ja,Jb,Jd,Jc],[Jj,Kj,Ja,Jb,Jd,Jc],[Jj,Jt,Ja,Jr,Jd,Jc],[Jj,Jt,Ja,Jb,Jd,Ji],[Jj,K5,Ja,Jb,Jd,J1],[Jj,Jf,Ja,Ke,Jd,J1],[Jj,Jf,Ja,JX,Jd,Jc],[Jj,Jf,Ja,Jr,Jd,Ji],[Jj,Jf,Ja,Jb,0xfcf0fcf0cc00fcf0,Jd,Jc],[4294936576,Jg,Ja,Jb,Jd,Jc],[KU,Jk,Jf,Ja,Jb,Jd,Jc],[KU,Jg,Ja,Jb,Jd,Jc],[KU,Jf,Ja,0xf0f0f0f0000030f0,Jb,Jd,Jc],[Kw,Jf,Ja,Jb,Jd,JI],[0x000033330000cccc,K0,Jf,Ja,Jb,Jd,Je],[Jw,K2,Jg,Ja,Jb,Jc],[Jw,Jf,Ja,Jb,Jc,Qh],[KF,Jf,Jy,Ja,Jb,Jc],[Ju,KY,Jf,Ja,Jb,Jd,Jc],[Ju,Jg,Ja,Jb,Jd,Jc,JI],[Qm,Jt,Ja,Jb,Jd,Jc],[Qm,Jf,Ja,Jr,Jd,Jc],[KX,Jg,Jb,Jd,Je,Jc],[Kk,Jk,Jf,Ja,Jd,Jc,Ji],[Kk,Jg,Ja,Jb,Jd,Jc,Ji],[KG,JL,Ja,Jb,Je,Jc],[KH,JS,Ja,Jb,Jd,Jc],[0x0f0f0c00ffffcc00,Jf,Ja,Jb,Jd,Jc],[KI,Jg,Ja,Jd,Je,Jc,JF],[KI,Kj,Ja,Jd,Je,Jc],[Jk,Jg,Jm,Jb,Jd,Je,Jc],[Jk,Jg,Jm,Jb,Jd,Jc,Ji],[Jk,Js,Jm,Jb,Jd,Je,Jc],[Jk,Js,Jm,Jb,Jd,Jc,Ji],[Jk,KA,Ja,Jd,Je,Jc],[Jk,K5,Ja,Jd,Je,Jc],[Jk,Jf,Jn,Jm,Jd,Jc,Ji],[Jk,Jf,Ks,Ja,Jb,Jd,Jc],[Jk,Jf,Ja,Je,J0,Jp],[Kx,Jg,Jm,Jb,Jd,Je,Jc],[Kx,Jg,Jm,Jb,Jd,Jc,Ji],[Kx,Jf,Jn,Jm,Jd,Jc,Ji],[0x30303030c0c0c0c0,K0,Jf,Ja,Jd,Je],[JP,Jg,Ja,Jd,Je,Jc],[JP,Jf,Ja,Jd,Jc,Ji],[JP,Jf,Ja,Je,J4,Jc],[JQ,JM,Jf,Ja,Jd,Jc],[JQ,JL,Ja,Jd,Je,Jc],[JQ,JS,Ja,Jd,Je,Jc],[JQ,J8,Ja,Jd,Je,Jc],[JQ,Jf,JW,Ja,Je,Jc],[JQ,Jf,Ja,Jd,JO,Jc],[KY,Jf,Ja,Jb,Ko,Jd,Jc],[0x30f030f0000030f0,Jf,Ks,Ja,Jb,Jd,Jc],[KJ,JL,Ja,Jb,Je,Jc],[Jv,Jg,Jm,Jb,Jd,Jc],[KK,Jg,Ja,Jb,Je,Jc],[KK,Jf,Ja,Jb,Jc,Ji],[KL,JS,Ja,Jb,Jd,Jc],[0x33330000ffffcc00,Jf,Ja,Jb,Jd,Jc],[JA,JV,Jg,Jb,Jd,Jc,Ji],[JA,Jg,Kr,Jb,Jc,Ji],[JA,Jg,Jm,Jb,Jd,Jc],[JA,Js,Jb,Jd,Jc,Ji],[JA,Jt,Jb,Jd,Jc,Ji],[JA,Jf,Jr,Jd,Jc,Ji],[0x33333333ff33ff00,Jf,Ja,Jb,Jc,Ji],[JM,J7,Jg,Ja,Jb,Jd,Jc],[JM,Jg,Ja,Jb,Jd,Jc,JD],[JM,Km,Ja,Jb,Jd,Jc],[JM,Js,Ja,Jb,Jd,Jc],[JM,Jt,Ja,Jb,Jd,Jc],[JM,Jf,Ja,Jr,Jd,Jc],[Q3,Jg,Ja,Jb,Jd,Jc],[0x3f330f00ff33ff00,Jf,Ja,Jb,Je,Jc],[Qs,Ja,Jb,Jd,Je,Jc],[Qs,Ja,Jb,Jd,Je,Jc,J1],[J2,Jg,Jm,Jb,Jd,Je,Jc],[J2,Jg,Jm,Jb,Jd,Jc,Ji],[Kh,Jg,Jm,Jb,Jd,Jc],[Qt,Jg,Ja,Jb,Jd,Je,Jc],[Qt,Jg,Ja,Jb,Je,Jc],[J7,Jg,Ja,Jb,Jd,JO,Jc],[0x7777777770007000,Ja,Jb,Jd,Je,Jc],[Kz,JV,Ja,Jb,Jd,Je,Jc],[Kz,JV,Ja,Jb,Jd,Jc,Ji],[Kz,Jg,Jm,Jb,Jd,Jc],[0x77ff77ff77ff0000,Jg,Ja,Jb,Jd,Jc],[Qu,Jg,Ja,Jb,Jd,Je,Jc],[Qu,Jg,Ja,Jb,Jd,Jc,Ji],[JV,Jg,Jm,Jb,Jd,Jc,Ji],[JV,Jg,KD,Jd,Je,Jc],[Q7,Jg,Ja,Jb,Jc,Ji],[Q8,Jg,Jo,Ja,Jb,Je,Jc],[0x88008800ffff8800,Jg,Ja,Jb,Jd,Jc],[K2,Jg,Ja,Jb,Jc,Ji],[Vb,Jg,Ja,Jb,Je,J4,Jc],[Jg,0x8888ffff8800ff00,Ja,Jb,Je,Jc],[Jg,Qz,Jm,Jb,Jd,Jc,Ji],[Jg,Jn,Jm,Jb,Jd,Jc,Ji],[Jg,Kr,Ja,Jb,Jc,Ji],[Jg,Ks,Ja,Jb,Jd,Jc],[Jg,JW,Ja,Jb,Jc,Ji],[Jg,K6,Ja,Jb,Jd,Je,Jc],[Jg,JE,Ja,Jb,Ko,Jd,Jc],[Jg,JE,Ja,Jb,Jd,Jc,Ji],[Jg,Jy,Ja,Jb,Jd,Jc,Ji],[Jg,Jy,Ja,Jb,Je,J4,Jc],[Jg,Jm,Jb,Jd,Je,Jc,JD],[Jg,Jm,Jb,Jd,Je,Jc,JI],[Jg,Jm,Jb,Jd,Je,Jc,Jq],[Jg,Jm,Jb,Jd,Jc,JD,Ji],[Jg,Jm,Jb,Jd,Jc,JI,Ji],[Jg,Jm,Jb,Jd,Jc,Jq,Ji],[Jg,Ja,Vq,Jb,Je,Jc],[Jg,Ja,Kd,Jb,Jd,Je,Jc],[Jg,Ja,Kd,Jb,Jd,Jc,Ji],[Jg,Ja,0xf0f0f0f080008000,Jd,Je,Jc],[Jg,Ja,Ka,Jd,Je,Jc,Ji],[Jg,Ja,Ka,Jd,Jc,Ji],[Jg,Ja,Ka,Je,Jc,Jp],[Jg,Ja,JX,Jd,Je,Jc],[Jg,Ja,JX,Jd,Je,Jc,JF],[Jg,Ja,Jr,Jd,Je,Jc,Ji],[Jg,Ja,Jr,Jd,Jc,Ji],[Jg,Ja,Jr,Je,Jc,Jp],[Jg,Ja,Jb,Jd,VC,Je,Jc],[Jg,Ja,Jb,Jd,Je,0xffff7777cccc0000,Jc],[Jg,Ja,Jb,Jd,Je,0xffff7777cccc4444,Jc],[Jg,Ja,Jb,Jd,JO,Jc,JD],[Jg,Ja,Jb,Jd,Jc,VP],[Jg,Ja,Jb,Jd,Jc,0xffffffff77ff0000],[Jg,Ja,Jb,Jd,Jc,JF,Ji],[Jg,Ja,Jb,Jd,Jc,JF,Ku],[Jg,Ja,Jb,Jd,Jc,JI,Ji],[Jg,Ja,Jb,Je,Jc,0xffffffff8800ff00],[Jg,Ja,Jb,Je,Jc,Qh],[Jg,Ja,Jb,Je,Jc,JI,Jp],[Jg,Ja,Jb,Je,QK,Jp],[Jg,Ja,Jb,Je,J0,Jp],[Jg,JB,KD,Jd,Je,Jc],[Jg,Ka,KD,Jd,Je,Jc],[Kq,Kr,Ja,Jb,Jc,Ji],[J3,Ja,Jb,Jd,Jc,Ji],[Ki,Ja,Jb,Jd,Jc,Ji],[Ki,Ja,Jb,Je,Jc,Jp],[Km,Ja,Jb,Jd,JO,Jc],[0x8a00ff008a00ff00,Js,Ja,Jb,Je,Jc],[Js,Jo,Ja,Jb,Jd,Jc,Ji],[Js,Jm,Ja,Jb,Jd,Jc,Ji],[Js,Jm,Jb,Jd,Je,Jc],[Js,Jm,Jb,Jd,Jc,Ji],[Js,Ja,Kn,Jb,Jd,Jc,Ji],[Js,Ja,Kn,Jb,Je,Jc,Jp],[Js,Ja,Kd,Jb,Jd,Je,Jc],[Js,Ja,Kd,Jb,Jd,Jc,Ji],[Js,Ja,Jb,Jd,Je,Jc,KS],[Js,Ja,Jb,Jd,Je,Jc,JF],[Js,Ja,Jb,Jd,Je,Jc,JI],[Js,Ja,Jb,Jd,Je,Jc,VR],[Js,Ja,Jb,Jd,JO,Jc],[0x8a8a8a8a8a8aaaaa,Ja,Jb,Jd,Jc,Ji],[Qw,Ja,Jb,Jd,Jc,Ji],[Ve,Ja,Jb,Je,Jc,Jp],[0xaa00ff008800ff00,Jt,Ja,Jb,Je,Jc],[KA,Ja,Jr,Jd,Je,Jc],[KA,Ja,Jb,Je,J0,Jp],[Kj,Ja,JX,Jd,Je,Jc],[Kj,Ja,Jb,Jd,Jc,Ji],[Kj,Ja,Jb,Jd,Jc,Ku],[Jt,Jm,Ja,Jb,Jd,Jc,Ji],[Jt,Jm,Jb,Jd,Je,Jc],[Jt,Jm,Jb,Jd,Jc,Ji],[Jt,Ja,Jr,Jd,Jc,Ji],[Jt,Ja,Jr,Je,Jc,Jp],[Jt,Ja,Jb,Jd,JO,Jc],[Jt,Ja,Jb,Jd,QJ,Jc],[Jf,Jn,Ja,Kd,Jd,Je,Jc],[Jf,Jn,Ja,Kd,Jd,Jc,Ji],[Jf,Kr,Jm,Ja,Jb,Jc],[Jf,Ks,Ja,Ke,Jb,Jd,Jc],[Jf,JW,Jm,Ja,Jb,Jc],[Jf,JW,Ja,Jb,Jc,Kf],[Jf,Jz,Ja,JX,Jd,Je,JF],[Jf,Jz,Ja,Jb,Jd,JF,Ku],[Jf,K7,Ja,Jb,Jd,Jc],[Jf,Jm,Ja,Jr,Jd,Je,Jc],[Jf,Jm,Ja,Jr,Jd,Jc,Ji],[Jf,Jm,Jr,Jd,Je,Jc],[Jf,Jm,Jr,Jd,Jc,Ji],[Jf,Ja,Vn,Jb,Jd,Jc],[Jf,Ja,0xcf0fcc00ffffcc00,Jb,Jd,Jc],[Jf,Ja,0xcfcfcfcf0000cf00,Jb,Jd,Je,Jc],[Jf,Ja,0xcfcfcfcfc000c000,Jd,Je,Jc],[Jf,Ja,0xf000ff00c000ff00,Jr,Je,Jc],[Jf,Ja,JX,Jd,Jc,Ji],[Jf,Ja,JX,Jd,Jc,Ku],[Jf,Ja,Jr,Jd,JO,Jc],[Jf,Ja,Jr,Jd,QJ,Jc],[Jf,Ja,Jr,Je,J0,Jp],[Jf,Ja,Jb,Jd,0xffff00003333cccc,Jc],[Jf,Ja,Jb,Jd,Jc,0xffffffff3333cccc],[Jf,Ja,Jb,Jd,Kf,Kb],[Jf,Ja,Jb,Je,VQ,Jp],[Jf,Ja,Jb,Jc,Qh,Ji],[Jf,Ja,0xfcfcfcfc0ccc0ccc,Jd,Je,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 20) (nx := stop_x_5) (decHints stop_P 762 [0x5b0f05a5f056382f,0x6501c2db0f310f60,0x45232751bd253505,0x0df8b0f70df8b08b,0x5d8208281bd808f7,0xc1c208b021028082,0xbd0f78b24259242a,0xb270bd808b78b801,0x7801b72f7542020b,0x2021b0287c427020,0xc021721707c2047c,0x2027020202080ac7,0x240f272025420270,0x2bb3bd83fc838320,0x3160138237c60683,0x31380303681612d1,0x1590df23230b3832,0x2323236231c0b81c,0x838131ffbbb25606,0x06080531383583fc,0xb5b0925203722d46,0xb085350501c35b78,0x0f0101ec35630f2b,0x161815eca40dfecb,0x0fc860bfc81b0b60,0xffb10f38b7bdd0f3,0x0f060b300f627210,0xd1f02405630f292f,0x30f242d1f02bb302,0x71c028b50b525230,0x0501bfb071b10f30,0xf6a40df620430535,0x90dfa40df1b8a40d,0x6042c1f06231f1b2,0x241f02e0f02041f8,0x351f041304043020,0xf0202017141f51f0,0x02c1f021c28042e0,0x0200b2270df4272f,0x22d380df463d1f02,0xf7d0f803acf0f020,0xf1f2001f206060e1,0xf2c60df2061f6260,0x3e1f283fc202c60d,0xf8e8f13f1f2128fc,0x371f870fc83871e8,0xb8f8f1361f0b201f,0xdf06079a0df0f8f0,0x0f301b0df02d0580,0x064071f00f43408a,0xb1c01c21c021c032,0xec1b811c401c21c0,0x27131781b0b1b11b,0xc21b32590df02320,0x030f27c1b20200f6,0x630f0fc630f02036,0x2721b0232601b130,0xb58458a90df851b1,0xc1b0b055b8dc5f0b,0x1f25050515152527,0x00b020f0f20b020d,0xf01f290fb5f90f03,0xb31870df61f2870d,0x53b870df50b3b253,0xc8b70df00f62650b,0x538b70dfc90df83f,0x90f05b071f585fc8,0x0b57575a5fd3f05b,0x50b50b5250b52518,2227]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 311 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[Qi,Jf,Ja,Qa,Jb,Jd,Je,Jc],[Qi,Jf,Ja,Jb,Jd,VE,Jc],[214699212,Jf,Ja,Jb,Jd,Je,Jc],[Kv,Jf,Ja,Jb,Jd,Jc,JF],[1886417008,Jg,Ja,Jb,Jd,Je,Jc],[Kp,Jh,Jg,Ja,Jb,Je,Jc],[Kp,Jj,Jg,Ja,Jb,Jd,Jc],[Kp,Jg,Ja,Jb,Jd,Je,Jc,Ji],[Kp,Jg,Ja,Jb,Jd,Jc,Ji],[Kp,Jg,Ja,Jb,Je,Jc,Jp],[Qj,Jg,Ja,Jb,Jd,Je,Jc],[3422617344,Jf,Ja,Jb,Je,Jc,Kb],[KT,Jf,Jm,Ja,Jb,Jd,Jc,Ji],[KT,Jf,Ja,Jb,Jd,VF,Jc],[3435924492,Jf,Ja,Jb,Jd,Je,Jc],[Jl,Jh,Jg,Ja,Jb,Jd,Je,Jc],[Jl,Jh,Jg,Ja,Jb,Je,Jc],[Jl,Jh,Jf,Jy,Ja,Jb,Je,Jc],[Jl,Jh,Jf,Jy,Jb,Je,Jc],[Jl,Jh,Jf,Ja,Jb,Je,Jq],[Jl,Jh,Jf,JN,Jb,Je,Jc],[Jl,Jj,Jg,Ja,Jb,Jd,Jc],[Jl,Jj,Jf,JE,Jb,Jd,Jc],[Jl,Jj,Jf,Ja,Jb,Jd,Jq],[Jl,Jj,Jf,Ja,Jb,Jd,Ji],[Jl,Jj,Jf,JT,Jb,Jd,Jc],[Jl,Kc,Jg,Ja,Jb,Jd,Je,Jc],[Jl,Ju,Jg,Ja,Jb,Jd,Je,Jc],[Jl,0x0000ff00cc00ff00,Jf,Ja,Jb,Je,Jc],[Jl,Jk,Jf,Ja,JB,Jd,Je,Jc],[Jl,Ky,Jf,Ja,Jb,Jd,Je,Jc],[Jl,KZ,Jf,Ja,Jb,Jd,Je,Jc],[Jl,JA,Jf,Jb,Jd,Je,Jc],[Jl,JA,Jf,Jb,Jd,Jc,Ji],[Jl,K0,Jf,Ja,Jb,Jd,Je],[Jl,JM,Jf,Ja,Jb,Jd,Jc],[Jl,J7,Jg,Ja,Jb,Jd,Je],[Jl,Jg,Ja,JB,Jb,Jd,Je,Jc],[Jl,Jg,Ja,Jb,Jd,Je,Jc,Ji],[Jl,Jg,Ja,Jb,Jd,Je,JD],[Jl,Jg,Ja,Jb,Jd,Jc,Ji],[Jl,Jg,Ja,Jb,Je,Jc,Jp],[Jl,JL,Ja,Jb,Jd,Je,Jc],[Jl,JS,Ja,Jb,Jd,Je,Jc],[Jl,Js,Ja,Jb,Jd,Je,Jc],[Jl,J8,Ja,Jb,Jd,Je,Jc],[Jl,Jt,Ja,Jb,Jd,Je,Jc],[Jl,Jf,JW,Ja,Jb,Je,Jc],[Jl,Jf,JE,Jb,Jd,Je,Jc],[Jl,Jf,Jy,Jb,Jd,Je,Jc],[Jl,Jf,Jm,Ja,Jb,Jd,Jc,Ji],[Jl,Jf,Jm,Jb,Jd,Je,Jc],[Jl,Jf,Jm,Jb,Jd,Jc,Ji],[Jl,Jf,Ja,K9,Jb,Jd,Je,Jc],[Jl,Jf,Ja,0xf0f0f0f03030f0f0,Jb,Jd,Je,Jc],[Jl,Jf,Ja,0xf0f0f0f030f030f0,Jb,Jd,Je,Jc],[Jl,Jf,Ja,Jr,Jd,Je,Jc],[Jl,Jf,Ja,0xf0f0f0f0f0f03030,Jb,Jd,Je,Jc],[Jl,Jf,Ja,Jb,Jd,0xffff000033ff0000,Jc],[Jl,Jf,Ja,Jb,Jd,Je,Kf],[Jl,Jf,Ja,Jb,Jd,Je,J0],[Jl,Jf,Ja,Jb,Jd,Je,JF],[Jl,Jf,Ja,Jb,Jd,Je,JI],[Jl,Jf,Ja,Jb,Jd,0xffff0000ffffcc00,Jc],[Jl,Jf,Ja,Jb,Jd,JO,Jc],[Jl,Jf,Ja,Jb,Jd,Jq,Ji],[Jl,Jf,Ja,Jb,Je,Jq,Jp],[Jl,Jf,JN,Jb,Jd,Je,Jc],[Jl,Jf,JT,Jb,Jd,Je,Jc],[3435986172,Jf,Ja,Jb,Jd,Je,Jc],[3435986892,Jf,Ja,Jb,Jd,Je,Jc],[JK,Jk,Jg,Ja,Jd,Je,Jc],[JK,JM,Jf,Ja,Jb,Jd,Jc],[JK,J2,Jg,Ja,Jd,Je,Jc],[JK,JL,Ja,Jb,Jd,Je,Jc],[JK,JS,Ja,Jb,Jd,Je,Jc],[JK,J8,Ja,Jb,Jd,Je,Jc],[JK,Jf,JW,Ja,Jb,Je,Jc],[JK,Jf,Ja,Jb,Jd,Je,Kb],[JK,Jf,Ja,Jb,Jd,JO,Jc],[4241292492,Jf,Ja,Jb,Jd,Je,Jc],[4244425932,Jf,Ja,Jb,Jd,Je,Jc],[Jh,Jj,Qk,Jf,Ja,Jb,Jc],[Jh,Jj,Jw,Jf,Ja,Jb,Jc],[Jh,Jj,Jg,Ja,Jb,Jd,Je,Jc],[Jh,Jj,Jg,Ja,Jb,Jd,Jc],[Jh,Jj,Jg,Ja,Jb,Je,Jc],[Jh,Jj,Jg,Ja,Jb,Jc],[Jh,Jj,Jf,JE,Ja,Jb,Jd,Jc],[Jh,Jj,Jf,JE,Ja,Jb,Jc],[Jh,Jj,Jf,Jy,Ja,Jb,Je,Jc],[Jh,Jj,Jf,Jy,Ja,Jb,Jc],[Jh,Jj,Jf,Ja,JN,Jb,Je,Jc],[Jh,Jj,Jf,Ja,JN,Jb,Jc],[Jh,Jj,Jf,Ja,JT,Jb,Jd,Jc],[Jh,Jj,Jf,Ja,JT,Jb,Jc],[Jh,Jj,Jf,Ja,Jb,J4,Jc],[Jh,Jj,Jf,Ja,Jb,JJ,Jc],[Jh,Jj,Jf,Ja,Jb,Ji],[Jh,Kw,Jf,Ja,Jb,Je,Jc],[Jh,KV,Jg,Ja,Jb,Je,Jc],[Jh,Jw,Jv,Jf,Ja,Jb,Jc],[Jh,Jw,Jg,Ja,Jb,Je,Jc],[Jh,KF,Jf,Ja,JN,Jb,Jc],[Jh,KF,Jf,Ja,Jb,Jc],[Jh,Kc,Jg,Ja,Jb,Je,Jc],[Jh,0x3030303000300030,Jf,Ja,Jb,Je,Jc],[Jh,Jk,Jg,Ja,Jb,Je,Jc],[Jh,Jk,Js,Ja,Jb,Je,Jc],[Jh,Jk,Jf,Jn,Ja,Je,Jc],[Jh,Jk,Jf,Jo,Ja,Jb,Je,Jc],[Jh,Jk,Jf,Ja,Kn,Jb,Je,Jc],[Jh,JP,Jf,Jy,Ja,Je,Jc],[Jh,JP,Jf,Ja,Jb,Je,Jc],[Jh,JP,Jf,Ja,Je,Jc],[Jh,Q0,Jf,Ja,Jb,Je,Jc],[Jh,Ky,Jf,Ja,Jb,Je,Jc],[Jh,Jv,Jg,Ja,Jb,Je,Jc],[Jh,Jv,Jf,Ja,Jb,J4,Jc],[Jh,Jv,Jf,Ja,Jb,Jc,Ji],[Jh,0x3333000033333300,Jf,Ja,Jb,Je,Jc],[Jh,KK,Jf,Ja,Jb,Je,Jc],[Jh,JA,Jf,Ja,Jb,Je,Jc],[Jh,JA,Jf,Ja,Jb,Jc,Ji],[Jh,J2,Jg,Ja,Jb,Je,Jc],[Jh,Kh,Jg,Ja,Jb,Jd,Je,Jc],[Jh,Kh,Jg,Ja,Jb,Je,Jc],[Jh,JV,Jg,Ja,Jb,Je,Jc],[Jh,K3,Jg,Ja,Jb,Je,Jc],[Jh,Vb,Jg,Ja,Jb,Je,Jc],[Jh,Jg,Vc,Ja,Jb,Je,Jc],[Jh,Jg,Jn,Ja,Jb,Je,Jc],[Jh,Jg,Jo,Ja,Jb,Jd,Je,Jc],[Jh,Jg,Jo,Ja,Jb,Je,Jc],[Jh,Jg,Jy,Ja,Jb,Je,Jc],[Jh,Jg,Ja,JN,Jb,Je,Jc],[Jh,Jg,Ja,JZ,Jb,Je,Jc],[Jh,Jg,Ja,KO,Jb,Je,Jc],[Jh,Jg,Ja,Jb,Jd,Je,Jc,JD],[Jh,Jg,Ja,Jb,Jd,Jc,Ji],[Jh,Jg,Ja,Jb,VD,Je,Jc],[Jh,Jg,Ja,Jb,Je,J4,Jc],[Jh,Jg,Ja,Jb,Je,KR,Jc],[Jh,Jg,Ja,Jb,Je,JJ,Jc],[Jh,Jg,Ja,Jb,Je,Jc,JD],[Jh,Jg,Ja,Jb,Je,Jc,Jq],[Jh,Jg,Ja,Jb,Je,Jc,Ji],[Jh,Jg,Ja,Jb,Jc,Ji],[Jh,J3,Ja,JN,Jb,Je,Jc],[Jh,J3,Ja,Jb,Je,Jc],[Jh,JL,Ja,Jb,Jd,Je,Jc],[Jh,JL,Ja,Jb,Je,Jc],[Jh,Js,Ja,Jb,Jd,Je,Jc],[Jh,Js,Ja,Jb,Je,Jc],[Jh,J8,Ja,Jb,Je,Jc],[Jh,Jt,Ja,Jb,Jd,Je,Jc],[Jh,Jt,Ja,Jb,Je,Jc],[Jh,Jt,Ja,Jb,Je,Jc,Jq],[Jh,Jf,0xc0c0c0c000c000c0,Ja,Jb,Je,Jc],[Jh,Jf,Jn,Jo,Ja,Jb,Je,Jc],[Jh,Jf,Jn,Ja,KO,Je,Jc],[Jh,Jf,0xc0c0c0c0f0c0f0c0,Ja,Jb,Je,Jc],[Jh,Jf,Vg,Ja,Jb,Je,Jc],[Jh,Jf,KM,Ja,Jb,Je,Jc],[Jh,Jf,Jo,Jy,Ja,Jb,Je,Jc],[Jh,Jf,Jo,Ja,JN,Jb,Je,Jc],[Jh,Jf,Jo,Ja,Jb,JJ,Jc],[Jh,Jf,Jo,Ja,Jb,Jc,Ji],[Jh,Jf,Vj,Ja,Jb,Je,Jc],[Jh,Jf,KB,Ja,JN,Jb,Je,Jc],[Jh,Jf,KB,Ja,JN,Jb,Jc],[Jh,Jf,KB,Ja,Jb,Jc],[Jh,Jf,K6,Ja,Jb,Je,Jc],[Jh,Jf,Kt,Ja,Jb,Je,Jc],[Jh,Jf,JE,Ja,Jb,Jd,Je,Jc],[Jh,Jf,JE,Ja,Jb,Je,Jc],[Jh,Jf,Jy,Ja,Jb,Jc,Ji],[Jh,Jf,Jy,Ja,Vx,Je,Jc],[Jh,Jf,Jy,Jb,Je,Jc,Jq],[Jh,Jf,Jm,Ja,Jb,Je,Jc],[Jh,Jf,Jm,Ja,Jb,Jc,Ji],[Jh,Jf,Ja,JN,Jb,Jc,Ji],[Jh,Jf,Ja,JT,Jb,Je,Jc],[Jh,Jf,Ja,KC,Jb,Je,Jc],[Jh,Jf,Ja,Jr,Jd,Je,Jc],[Jh,Jf,Ja,Jr,Je,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 311) (nx := stop_x_6) (decHints stop_P 1496 [0x021b3e1df563b98f,0xd3f056548b8ab505,0x5bc80dfa5f5c80df,0xb31f50d0f5303565,0x84c6c13770f2595c,0x081262461fb26c20,0x208040162626206b,0xb11b2484c61b5f28,0xeb0b295131371b11,0xf52535c5f2bceb02,0x40405653b6263e1d,0xb41f20ac105c01b2,0x772f1bd41f250b21,0x2551f7178b525ed5,0x525160b26246168b,0x25616951502313db,0x0541c01c62620256,0x3c53bfc61250290b,0xb1525250b25a5326,0x2011b12565306261,0x626206b06b162306,0x6e0f0b206b240121,0x0b1b11b0b1b241b1,0xb0b2161b10b50b25,0xb2520290b52510b5,0x0dfe0f2565ed565d,0xf5653b0623b51577,0xdb53b23b53b0770d,0xf51f50b5163c53b6,0x0b5606565306dbc1,0x6565601b3c6c0b05,0x65706b1f65706569,0x1b11b1c1f5152315,0x00b250b05a68b5a5,0x15303020c7215205,0x00b4700b07ec27ec,0x1f3050b00b300b47,0xb5020250b057070b,0xb25bd0ebb2f48b58,0x0fdb5025bbdd1f08,0x05d2d5d2d4ac434f,0xd5dac41636262d5d,0x125d2d171f25d802,0x284ac82f2d45c05d,0x90f28280144f2ac8,0xf2d81f101f0f2ac1,0x5d161f22d828acd1,0x92f81f101f2ac828,0x8b40f90440f6340f,0x470dfdbeb25298b0,0xb74cb8b08bdb501f,0x28bcb8b0505e1f08,0xd061fbd08b5f5f8b,0x2fdf0df24f1f8b1b,0xf2eb258bcb020500,0xb1a2f20ef0dfec0d,0x040d5f21f63021f0,0xb2eb298b20b2f21f,0x0eb78b050b1e5f2e,0xf25b20dc8b20582f,0x10b481f0eb00b1e3,0x86f80f40df802020,0x0214feb4078ac201,0x02ac2bb179f0ac14,0xf3f291f08af8bf0f,0x0209f0dc48af00b4,0x208b1ac134f74f78,0xac07172eb20bf0df,0x0b1271296f071712,0xbd01b78b796f84f0,0x02c080780bd708b7,0x07180df52f1bf6d8,0x04d0df19f180df8b,0x1fe1f29f0872f787,0x78b0180df7bd08bf,0xdf780873b7808b2c,0x072f40df7477b351,0x1df57591f7970eb2,0xeb5200bb9f202045,0x057bd527f0df0547,0x0299f0740ed78b75,0x20d51df2020706f2,0x42004f0b00ba9f20,0xb61df0180ec07ec7,0xf39f2270df04ac43,0x21c16fac7b20c61d,0xc8ec1ac071720280,0x2cf6c80208a1f846,0x8ac09d0df816c01b,0xc20726c0c8f26c80,0x1b34cf00b071720a,0x26f36fac59f04747,0xfac807020f40df47,0x72ac24f7cac27c89,0xf717550df7b1bd7f,0x41f26f75c170ac19,0xac0b36f00b61f56f,0x0817810209f0246f,0x50f0750f82102c81,0x0581df208271f820,0xac02084014040401,0x7f2cf0ac05c102c0,0xf02049f720816f4d,0x1f20202ac205c182,0x5c2050f820a1f02a,0x2892f90f19e0df82,0x0202ac164f717178,0x54f2024f20820801,0x081f10106f4276f0,0x6f120804056f2082,0x12781f104f2069f6,0xb2f3f0c2f2f0df0b,0x72080f50df250df7,0x02fd2f080201f0df,0x76c94046c476ca2f,0xb802eb72080a1f40,0x9d09d6c1076cb9fe,0x084f120819d076c1,0x7576ce3f02014017,0x120f576c120f575b,0xa6f715155b5155b5,0x080b0806d7bd0751,0xdf70b4708b12c808,0x00b17fc00b470d70,0x6f54d0df026f78b8,0x4f2eb020501f0df3,0x7549f0523b24f451,0x80dfc2f2702f0df5,0x46f080df991f0b00,0x9f058b0bd0beb4eb,0x3b034f7408b75eb5,0x40f5440f1b3d3b5b,0x470df940f8b08bbc,0x8bdb925db2db544f,0x08b029f8b56f08b2,0x058b58b06d7bd08b,0x3b203b276f54f01b,0x203b23b69f66f040,0x0df00b1d2f28b03b,0x0beb05f0df2702ff,0x206f0df74f202021,0x1ad571ad575b7571,0x155b551f155b564f]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[Jh,Jf,Ja,Jr,Je,Jc,Jq],[Jh,Jf,Ja,Jb,Je,Jc,Kf],[Jh,Jf,Ja,Jb,Je,Jc,Kb],[Jh,Jf,Ja,Jb,Je,Jc,JI],[Jh,Jf,JN,Jb,Je,Jc,Jq],[Jj,Kw,Jf,Ja,Jb,Jd,Jc],[Jj,KV,Jg,Ja,Jb,Jd,Jc],[Jj,Jw,Jg,Ja,Jb,Jd,Jc],[Jj,Kc,Jg,Ja,Jb,Jd,Jc],[Jj,Ju,Jk,Jf,Ja,Jb,Jd,Jc],[Jj,Ju,Jg,Ja,Jb,Jd,Jc],[Jj,Ju,Jf,Jn,Ja,Jb,Jd,Jc],[Jj,KX,Jf,Ja,Jb,Jd,Jc],[Jj,Kk,Jf,Ja,Jb,Jd,Jc],[Jj,0x0f000f00ff000f00,Jf,Ja,Ke,Jb,Jd,Jc],[Jj,0x3030303000003030,Jf,Ja,Jb,Jd,Jc],[Jj,Jk,Jg,Ja,Jb,Jd,Jc],[Jj,Jk,Js,Ja,Jb,Jd,Jc],[Jj,Jk,Jf,Jn,Ja,Jd,Jc],[Jj,Jk,Jf,Jx,Ja,Jb,Jd,Jc],[Jj,Jk,Jf,Ja,K8,Jb,Jd,Jc],[Jj,Jk,Jf,Ja,JB,Jd,Jc],[Jj,Jk,Jf,Ja,Jb,Ko,Jd,Jc],[Jj,Jk,Jf,Ja,Jb,Jd,Ji],[Jj,0x30303030f0f03030,Jf,Ja,Jb,Jd,Jc],[Jj,KY,Jf,Ja,Jb,Jd,Jc],[Jj,KZ,Jf,Ja,Jb,Jd,Jc],[Jj,JH,Jg,Ja,Jb,Jd,Jc],[Jj,Q1,Jf,Ja,Jb,Jd,Jc],[Jj,JA,Jf,Ja,Jb,Jd,Jc],[Jj,J2,Jg,Ja,Jb,Jd,Jc],[Jj,Kl,Jg,Ja,Jb,Jd,Je,Jc],[Jj,Kl,Jg,Ja,Jb,Jd,Jc],[Jj,JV,Jg,Ja,Jb,Jd,Jc],[Jj,K1,Jg,Ja,Jb,Jd,Jc],[Jj,Va,Jg,Ja,Jb,Jd,Jc],[Jj,Jg,Vd,Ja,Jb,Jd,Jc],[Jj,Jg,Jn,Ja,Jb,Jd,Jc],[Jj,Jg,Jx,Ja,Jb,Jd,Jc],[Jj,Jg,JE,Ja,Jb,Jd,Jc],[Jj,Jg,Ja,JT,Jb,Jd,Jc],[Jj,Jg,Ja,JB,Jb,Jd,Jc],[Jj,Jg,Ja,Ke,Jb,Jd,Jc],[Jj,Jg,Ja,Jb,Ko,Jd,Jc],[Jj,Jg,Ja,Jb,Jd,Je,Jc,JD],[Jj,Jg,Ja,Jb,Jd,KR,Jc],[Jj,Jg,Ja,Jb,Jd,JJ,Jc],[Jj,Jg,Ja,Jb,Jd,Jc,JD],[Jj,Jg,Ja,Jb,Jd,Jc,Jq],[Jj,Jg,Ja,Jb,Jd,Jc,Ji],[Jj,Jg,Ja,Jb,Jd,Ji],[Jj,Jg,Ja,Jb,Je,Jc,Jp],[Jj,Jg,Ja,Jb,Jc,Jp],[Jj,Ki,Ja,JT,Jb,Jd,Jc],[Jj,Ki,Ja,Jb,Jd,Jc],[Jj,JS,Ja,Jb,Jd,Je,Jc],[Jj,JS,Ja,Jb,Jd,Jc],[Jj,Js,Ja,Jb,Jd,Je,Jc],[Jj,Js,Ja,Jb,Jd,Jc],[Jj,J8,Ja,Jb,Jd,Jc],[Jj,Jt,Ja,Jb,Jd,Je,Jc],[Jj,Jt,Ja,Jb,Jd,Jc],[Jj,Jt,Ja,Jb,Jd,Jc,Jq],[Jj,Jf,0xc0c0c0c00000c0c0,Ja,Jb,Jd,Jc],[Jj,Jf,Jn,Ja,Ke,Jd,Jc],[Jj,Jf,Jn,Ja,Jb,Ko,Jd,Jc],[Jj,Jf,Jn,Ja,Jb,Jd,Ji],[Jj,Jf,0xc0c0c0c0f0f0c0c0,Ja,Jb,Jd,Jc],[Jj,Jf,Vh,Ja,Jb,Jd,Jc],[Jj,Jf,QA,Ja,Jb,Jd,Jc],[Jj,Jf,Jx,Ja,Ke,Jb,Jd,Jc],[Jj,Jf,Ks,Ja,Jb,Jd,Jc],[Jj,Jf,Kt,Ja,Jb,Jd,Jc],[Jj,Jf,JE,Ja,Jb,Jc,Jp],[Jj,Jf,JE,Jb,Jd,Jc,Jq],[Jj,Jf,Jy,Ja,Jb,Jd,Jc],[Jj,Jf,Jm,Ja,Jb,Jd,Jc],[Jj,Jf,Ja,JN,Jb,Jd,Jc],[Jj,Jf,Ja,JT,Jb,Jc,Jp],[Jj,Jf,Ja,KC,Jb,Jd,Jc],[Jj,Jf,Ja,JB,Ke,Jd,Jc],[Jj,Jf,Ja,Vs,Jb,Jd,Jc],[Jj,Jf,Ja,K9,Jb,Jd,Jc],[Jj,Jf,Ja,QE,Jb,Jd,Jc],[Jj,Jf,Ja,Jr,Jd,Je,Jc],[Jj,Jf,Ja,Jr,Jd,Jc],[Jj,Jf,Ja,Jr,Jd,Jc,Jq],[Jj,Jf,Ja,Jb,QF,Jd,Jc],[Jj,Jf,Ja,Jb,Vw,Jd,Jc],[Jj,Jf,Ja,Jb,Jd,Je,J1],[Jj,Jf,Ja,Jb,Jd,Jc,Kf],[Jj,Jf,Ja,Jb,Jd,Jc,Qg],[Jj,Jf,Ja,Jb,Jd,Jc,JF],[Jj,Jf,Ja,Jb,Jd,Jq,Ji],[Jj,Jf,Ja,Jb,Jd,J1],[Jj,Jf,JT,Jb,Jd,Jc,Jq],[4294936712,Jg,Ja,Jb,Jd,Je,Jc],[KU,Jf,Ja,Jb,Jd,Jc],[Kw,Jg,Ja,Jb,Jd,Je,Jc],[Kw,Jf,Jo,Ja,Jb,Jd,Jc],[KV,Jg,Ja,Jb,Jd,Je,Jc,Jq],[Jw,JQ,Jf,Ja,Jd,Je,Jc],[Jw,Kh,Jg,Ja,Jb,Jd,Jc],[Jw,J7,Jg,Ja,Jb,Jd,Je,Jc],[Jw,Jg,Ja,Jb,Jd,Je,Jc,JD],[Jw,Km,Ja,Jb,Jd,Je,Jc],[Jw,Js,Ja,Jb,Jd,Je,Jc],[Jw,Jt,Ja,Jb,Jd,Je,Jc],[Jw,Jf,JW,Ja,Jb,Jc],[Jw,Jf,Ja,Jr,Jd,Je,Jc],[Jw,Jf,Ja,Jb,Jd,Jc,Kb],[QN,Jg,Ja,Jb,Jd,Je,Jc],[Kc,Jt,Ja,Jb,Jd,Je,Jc],[0x0000f0f0ccccfcfc,Jf,Ja,Jb,Jd,Je,Jc],[Ju,JQ,Jf,Ja,Jd,Je,Jc],[Ju,J7,Jg,Ja,Jb,Jd,Je,Jc],[Ju,Jg,Jo,Ja,Jb,Jd,Jc],[Ju,Jg,Jz,Ja,Jb,Jd,Je,Jc],[Ju,Jg,Ja,Jb,Jd,Je,Jc,JD],[Ju,Km,Ja,Jb,Jd,Je,Jc],[Ju,Js,Ja,Jb,Jd,Je,Jc],[Ju,Jt,Ja,Jb,Jd,Je,Jc],[Ju,Jf,JE,Ja,Jb,Jd,Jc],[Ju,Jf,Ja,Jr,Jd,Je,Jc],[Ju,Jf,Ja,Jb,Jd,Jc,JI],[QO,Jg,Ja,Jb,Je,Jc],[Ql,Jt,Ja,Jb,Jd,Je,Jc],[Ql,Jf,Ja,Jr,Jd,Je,Jc],[QT,Jg,Ja,Jb,Jd,Je,Jc],[Qm,Jf,Ja,Jb,Jd,Jc,Jq],[QV,Jg,Ja,Jb,Jd,Jc],[KX,Jf,Ja,Jb,Jd,Je,Jc],[Qn,Jg,Ja,Jb,Jd,Je,Jc],[Qn,Jg,Jb,Jd,Je,Jc],[Qo,Jg,Ja,Jb,Jd,Je,Jc],[Qo,Jf,Ja,Jb,Je,Jc,Jp],[Kk,Jk,Jf,Ja,Jd,Je,Jc],[Kk,Jg,Ja,Jb,Jd,Je,Jc],[Kk,Jf,Ja,JG,Jd,Je,Jc],[Kk,Jf,Ja,Jb,Jd,Jc,Ji],[0x0f000f003f003f00,Jf,Ja,Jr,Jd,Je,Jc],[KG,Jv,Jf,Ja,Jb,Je,Jc],[KG,Jg,Ja,Jb,Je,Jc],[KG,Jf,Jo,Ja,Jb,Je,Jc],[0x0f0f00003f3f0000,Jf,Ja,Jr,Jd,Je,Jc],[KH,JH,Jf,Ja,Jb,Jd,Jc],[KH,Jg,Ja,Jb,Jd,Jc],[KH,Jf,Jx,Ja,Jb,Jd,Jc],[0x0f0f0c0cffffcccc,Jf,Ja,Jb,Jd,Je,Jc],[0x0f0f0f0f08080808,Jg,Ja,Jd,Je,Jc,JD],[KI,Jf,Ja,Jd,Je,Jc,JF],[Qp,Jt,Ja,Jd,Je,Jc],[Qp,Jf,Ja,Jd,Qe,Je,Jc],[0x0fff0fff0ccc0ccc,Jf,Ja,Jb,Jd,Je,Jc],[0x3030303030300000,Jf,Ja,Jb,Jd,Jc,Ji],[Jk,JA,Jf,Jb,Jd,Jc,Ji],[Jk,JM,Jf,Ja,Jb,Jd,Jc],[Jk,JV,Jg,Ja,Jd,Je,Jc],[Jk,Jg,Ja,JB,Jd,Je,Jc],[Jk,Jg,Ja,Jb,Jd,Je,Jc,Ji]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 311) (nx := stop_x_6) (decHints stop_P 1452 [0xf51f5071a6f2598f,0x451503beb5db2079,0x0df89f502eb0b2eb,0xb3beb3b03b53b269,0x88d0240b425128be,0xf0f4143431428084,0xd21df1494f17f383,0xf70dfb6fd80df095,0x1c13136362431b1c,0x363b30b2d42d64c4,0x308b33bc9f63b340,0x11df810b398b68b4,0x322d43130b320439,0x31321af760df3131,0xf068b603daf0b312,0xf6fc84343031341a,0x37f057bfd9f1f70d,0x0630312ffb030409,0xb7bf3db3fc804383,0x03db3db3db043fbd,0x524263438cb633c3,0x43f2f24313535380,0xec30b03c6f293cb3,0x431b21b01313ec43,0x2fb120d6f2e9f303,0xcd01df132d431324,0x85d8466b971df68e,0xf88d82d488d86846,0x4fb2fb26880df6d6,0x66b081df60b43132,0x62d5d2d20af63160,0xf634313463c7f32f,0xb8d0b3380df01fe6,0x3807f12d38032460,0x1c182d4c9fb4f381,0x1c3631c621c6032f,0x1342822d1c2d5d31,0x4fb261b423e2f90f,0x82e2f82438d0b342,0x382892f71f1f9f82,0x8282432d1f6f3131,0x2461e2f641c7f26b,0x41c6f43a4f461631,0xb28434fb16b481f1,0x41c1241c48411b21,0x11c41e6f21c821c1,0x90df35d15d15d15d,0xd78f6b21c60b1231,0xf0b1c321c6321c88,0x530e5fd5f03f190d,0x04070df043fb0546,0x1b3fbcb5d802cb32,0x01b6f760df3fb130,0x137f760df3fb12f1,0x60df612760df612f,0x3f4802434146b137,0x3f51613f55b6516e,0xf315135b5155b511,0x9613db043fc351c4,0xc3037d3030b98252,0xfb0b31a0df30b43f,0xc1df800b13030b43,0xfc1df063321df09f,0x523b494f34353065,0xdb9e6f090df9db92,0x06db3db529eb9db9,0x8b28bcb301df8b16,0x03b9643ba4f6063b,0x127f24d1df3433b3,0x3f23d29258b10bcb,0xf239290b90b21f10,0x431832431511df17,0xcb0438b3035357f5,0x0b0603db8030838b,0x4f531e4f535b3531,0x25155b325b5f6f1e,0x1a11df2353b51c4f,0xb39312afb4f238b3,0xf1355b3054b32400,0x2534302505cb560d,0xa0f0afcb0512cb0b,0x3af53c562a0f47f5,0xf3131031cb3ccb3c,0x1bb951e4f353bb13,0x1cb0cb560df57f13,0xf1358cbd9fd4f07f,0x121bfb212531560d,0x64af45af06424fb4,0x00f000f564521df0,0x424261240b2cb405,0xe60df6af2642b0f6,0x31b308da0dfb91df,0x2a21df0246db73db,0xdf36031604da0df3,0x1b30306db73db590,0xd1df0905b1b5b360,0x35b3180bb21df0a1,0x24e1df5e1df5b25b,0x35b3813201b1305b,0x74c1b74c725b0b08,0xdf6b01c01c4c374c,0xb71c2c60df1c2980,0x06201c7471b09af1,0x74c4078201b6b047,0x076c4c374c6b4c1b,0xb6f09d79d017b1df,0xf9340f9575b7576c,0x1540f940f5601b40,0xfbb9bb92575b7578,0x326b17b5b51b959a,0xb1535315b2053161,0x0f21df3635100b01,0x6b50031df310f303,0x31df63b3761727b1,0x1b137137201b13b1,0x38d103061371b316,0x0db981bdb01b301b,0x6aaf71b368b4b636,0xb32c363761636743,0x8e1df8b83331df71,0x31df08b48b08b307,0x0b815308b08baaf3,0xffb01c0561df50b5,0x5132fb17b523431d,0xd1df5ad3fb0350fb,0x616b52067f2150bd,0x75709ad1df51721c,0x2820270f12701709,0xc0b0baf5023fad08,0xf5053c051990df53,0x5b315a25b55b5131,0xcb1df20535030653,0x51df21d21d202048,0xdffb020200b057da,0x0df32c3010f57161,0x38761785f02710f9,0x0377facf036b0208]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[Jk,Jg,Ja,Jb,Jd,Jc,Ji],[Jk,Jg,Ja,Jb,Je,Jc,Jp],[Jk,Js,Ja,Jb,Jd,Je,Jc,Ji],[Jk,Js,Ja,Jb,Jd,Jc,Ji],[Jk,Js,Ja,Jb,Je,Jc,Jp],[Jk,Jf,Jn,Ja,Jd,Je,Jc,Ji],[Jk,Jf,Jn,Ja,Jd,Jc,Ji],[Jk,Jf,Jn,Ja,Je,Jc,Jp],[Jk,Jf,Jo,Ja,Jb,Jd,Jc,Ji],[Jk,Jf,Jo,Ja,Jb,Je,Jc,Jp],[Jk,Jf,Jm,Ja,Jb,Jd,Je,Jc],[Jk,Jf,Jm,Ja,Jb,Jd,Jc,Ji],[Jk,Jf,Jm,Jb,Jd,Je,Jc],[Jk,Jf,Jm,Jb,Jd,Jc,Ji],[Jk,Jf,Ja,Kn,Jb,Jd,Jc,Ji],[Jk,Jf,Ja,Kn,Jb,Je,Jc,Jp],[Jk,Jf,Ja,Kd,Jb,Jd,Je,Jc],[Jk,Jf,Ja,Kd,Jb,Jd,Jc,Ji],[Jk,Jf,Ja,JB,Jd,Jc,Ji],[Jk,Jf,Ja,Jb,Jd,Je,Jc,KS],[Jk,Jf,Ja,Jb,Jd,Je,Jc,JF],[Jk,Jf,Ja,Jb,Jd,Je,Jc,JI],[Jk,Jf,Ja,Jb,Jd,Je,Jc,VR],[Jk,Jf,Ja,Jb,Jd,JO,Jc],[Jk,Jf,Ja,Jd,Je,Jc,J0],[Jk,Jf,Ja,Jd,Je,Jc,J1],[Kx,Jf,Jm,Ja,Jb,Jd,Je,Jc],[Kx,Jf,Jm,Ja,Jb,Jd,Jc,Ji],[Kx,Jf,Ja,Jb,Jd,Jc,Ji],[JP,Jf,Jy,Ja,Jd,Je,Jc],[JP,Jf,Ja,Jd,Je,Jc],[JQ,JH,Jf,Ja,Jd,Je,Jc],[JQ,Jv,Jf,Ja,Jd,Je,Jc],[JQ,Jg,Ja,Jd,Je,Jc],[JQ,Jf,Jx,Ja,Jd,Je,Jc],[JQ,Jf,Jo,Ja,Jd,Je,Jc],[JQ,Jf,Ja,JC,Jd,Je,Jc],[JQ,Jf,Ja,Jd,Je,JJ,Jc],[Q0,Jf,Ja,Jb,Jd,Je,Jc],[KY,Jf,Ja,Jb,Jd,Je,Jc],[Ky,Jg,Ja,Jb,Jd,Je,Jc],[Ky,Jf,Ja,Jb,Jd,Jc,Ji],[Ky,Jf,Ja,Jb,Je,Jc,Jp],[KZ,Jg,Ja,Jb,Jd,Je,Jc],[JH,KL,Jf,Ja,Jb,Jd,Jc],[JH,Jg,Ja,Jb,Jd,Jc,Ji],[KJ,Jv,Jf,Ja,Jb,Je,Jc],[KJ,Jg,Ja,Jb,Je,Jc],[KJ,Jf,Jo,Ja,Jb,Je,Jc],[Q1,Jf,Ja,Jb,Jd,Je,Jc],[Jv,Jg,Jz,Jb,Jd,Je,Jc],[Jv,Jg,Ja,Jb,Jd,Jc,Ji],[Jv,Jg,Ja,Jb,Je,Jc,Jp],[Jv,Jf,Jm,Ja,Jb,Jd,Jc],[Jv,Jf,Ja,Jb,Jd,Jc,Kf],[KK,Jf,Ja,Jb,Jd,Je,Jc],[KK,Jf,Ja,Jb,Je,Jc],[KL,Jg,Ja,Jb,Jd,Jc],[KL,Jf,Jx,Ja,Jb,Jd,Jc],[0x33330000ffffcccc,Jf,Ja,Jb,Jd,Je,Jc],[J6,JM,Jf,Ja,Jb,Jd,Jc],[J6,Jg,Jo,Jb,Jd,Je,Jc],[J6,Jf,Ja,Jb,Jd,JO,Jc],[JA,Jg,Ja,Jb,Jd,Jc,Ji],[JA,Jg,Jb,Jd,Je,Jc],[JA,Jg,Jb,Jd,Jc,Ji],[JA,Kq,Ja,Jb,Jd,Jc,Ji],[JA,Jf,Jn,Jb,Jd,Je,Jc],[JA,Jf,Jn,Jb,Jd,Jc,Ji],[JA,Jf,Kr,Ja,Jb,Jc,Ji],[JA,Jf,Jm,Ja,Jb,Jd,Jc],[JA,Jf,Jb,Jd,Jc,Jq,Ji],[K0,Jf,Ja,Jb,Jd,Je],[Q2,Jf,Ja,Jb,Jd,Jc],[0x3333ffff0000cccc,Jf,Ja,Jb,Jd,Je,Jc],[JM,Jg,Ja,Jb,Jd,Jc],[JM,Jf,Jn,Ja,Jb,Jd,Jc],[JM,Jf,Jz,Ja,Jb,Jd,Jc],[JM,Jf,Ja,JG,Jb,Jd,Jc],[JM,Jf,Ja,Jb,Jd,Jc,Jq],[Q3,Jf,Ja,Jb,Jd,Jc],[Q4,Jf,Ja,Jb,Jd,Je,Jc],[Q4,Jf,Ja,Jb,Jd,Jc,Ji],[0x5050505070707070,Jt,Ja,Jb,Jd,Je,Jc],[0x5500550077007700,Jt,Ja,Jb,Jd,Je,Jc],[0x5555000077770000,Jt,Ja,Jb,Jd,Je,Jc],[J2,Jg,Jn,Ja,Jd,Je,Jc],[J2,Jg,Ja,JB,Jd,Je,Jc],[J2,Jg,Ja,Jb,Jd,Je,Jc,Ji],[J2,Jg,Ja,Jb,Jd,Jc,Ji],[J2,Jg,Ja,Jb,Je,Jc,Jp],[0x70707070f0f0f0f0,Jg,Ja,Jd,Je,Jc],[0x7070f0f07070f0f0,Jg,Ja,Jb,Jd,Je,Jc],[0x70f070f070f070f0,Jg,Ja,Jb,Jd,Je,Jc],[0x7500750075007500,Js,Ja,Jb,Jd,Je,Jc],[0x7575000075750000,Js,Ja,Jb,Jd,Je,Jc],[Kl,J7,Ja,Jb,Jd,Je,Jc],[Kl,Q9,Ja,Jb,Jd,Je,Jc],[Kl,Jg,Ja,Jb,Jd,Jc,Ji],[0x77007700ff00ff00,Jg,Ja,Jb,Je,Jc],[Kh,Jg,Ja,Jb,Jd,Jc,Ji],[Kh,Jg,Ja,Jb,Je,Jc,Jp],[0x77770000ffff0000,Jg,Ja,Jb,Jd,Jc],[J7,K1,Ja,Jb,Jd,Je,Jc],[J7,Jg,Jx,Ja,Jb,Jd,Je,Jc],[J7,Jg,Jo,Ja,Jb,Jd,Je,Jc],[J7,Jg,Ja,Jb,JC,Jd,Je,Jc],[Kz,Jg,Ja,Jb,Jd,Je,Jc],[Kz,Jg,Ja,Jb,Jd,Jc,Ji],[0x77ff000077ff0000,Jg,Ja,Jb,Jd,Jc],[JV,Jg,Ja,JG,Jd,Je,Jc],[JV,Jg,Ja,Jb,Jd,Je,Jc,Ji],[JV,Jg,Ja,Jb,Jd,Jc,Ji],[JV,Jg,Ja,Jb,Je,Jc,Jp],[0x8080f0f08080f0f0,Jg,Ja,Jb,Jd,Je,Jc],[0x80f080f080f080f0,Jg,Ja,Jb,Jd,Je,Jc],[K1,Jg,Ja,Jb,Jd,Jc,Ji],[Q8,Jg,Ja,Jb,Je,Jc],[K2,Jg,Ja,Jb,Je,Jc],[K3,Jg,Ja,Jb,Jd,Jc,Ji],[K3,Jg,Ja,Jb,Je,Jc,Jp],[0x88880000ffff0000,Jg,Ja,Jb,Jd,Jc],[0x8888888888880000,Jg,Ja,Jb,Jd,Jc,Ji],[Jg,Vc,Ja,Jb,Jd,Je,Jc],[Jg,Vd,Ja,Jb,Jd,Je,Jc],[Jg,0x8888f8f88888f8f8,Ja,Jb,Jd,Je,Jc],[Jg,0x8888ff888888ff88,Ja,Jb,Jd,Je,Jc],[Jg,0x8888ffff88888888,Ja,Jb,Jd,Je,Jc],[Jg,Jn,Ja,JG,Jd,Je,Jc],[Jg,Jn,Ja,Jb,Jd,Je,Jc,Ji],[Jg,Jn,Ja,Jb,Jd,Jc,Ji],[Jg,Jn,Ja,Jb,Je,Jc,Jp],[Jg,KM,Ja,Jb,Jd,Je,Jc],[Jg,QA,Ja,Jb,Jd,Je,Jc],[Jg,Jx,Ja,Jb,Jd,Je,Jc,JD],[Jg,Jx,Ja,Jb,Jd,Jc,Ji],[Jg,QB,Ja,Jb,Je,Jc],[Jg,JW,Ja,Jb,Je,Jc],[Jg,Jo,Jz,Jb,Jd,Je,Jc],[Jg,Jo,Ja,Jb,KE,Jd,Je,Jc],[Jg,Jo,Ja,Jb,Jd,Je,Jc,JD],[Jg,Jo,Ja,Jb,Jd,KR,Jc],[Jg,Jo,Ja,Jb,Jd,Jc,Ji],[Jg,Jo,Ja,Jb,Je,Jc,Jp],[Jg,Vk,Ja,Jb,Jd,Je,Jc],[Jg,QC,Ja,Jb,Jd,Jc],[Jg,Vl,Ja,Jb,Jd,Je,Jc],[Jg,Kt,Ja,Jb,Jd,Je,Jc],[Jg,Kt,Jb,Jd,Je,Jc],[Jg,Jz,Ja,Jb,Jd,Je,JD],[Jg,JE,Ja,Jb,Jd,Je,Jc],[Jg,Jy,Ja,Jb,Jd,Je,Jc],[Jg,Jm,Ja,Jb,Jd,Je,Jc],[Jg,Jm,Ja,Jb,Jd,Jc,Ji],[Jg,Jm,Jb,Jd,Je,Jc],[Jg,Jm,Jb,Jd,Jc,Ji],[Jg,Ja,JB,JG,Jd,Je,Jc],[Jg,Ja,JB,Jb,Jd,Jc,Ji]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 311) (nx := stop_x_6) (decHints stop_P 1579 [0xb8f81df02048098f,0x85f11c48131887f0,0x033b1df020718281,0x30f803b31df5b1df,0x18caf0b26b1df020,0x819d14b1df30f813,0x24836cc1df307182,0x81b12305f20dc1df,0x1b43fa1df070b33f,0xf02677f060d90df0,0x31df0205f87f0b1d,0x03b1d205061b1dfb,0x3b05f2b1dfcaf03b,0x33b1df03b03b1d20,0x1df0204b1dfd80df,0xdf6b1df02cc1df5b,0x801081d0821d2dc1,0xc507b1df4301aaf0,0xf011d06dbd1df534,0x31d03083c8b3c588,0x90df053b59b1df8d,0x53b5bab1df8d030e,0x0f5706bb1df07030,0x2c521df01d7062c0,0xf808033f1f4f2c21,0x0df63e31dffccd1d,0xaf0d9f1316d16db9,0xb080bf08faf0603e,0x2f66d603b80fc803,0x41df180df4b8b675,0x6d52f6d52f863676,0x130301df3741df03,0xf3bf210b7234bf1b,0xb127321bd41df752,0x1b3c1371b3137161,0xb3c652f3c2bf6bf6,0x52f6fb3b733b71b3,0xb27315bf23dd37dd,0xb072c78b4706d02d,0xb3db3db3db043fb8,0x6b711f8dbd21df3d,0xc803b09083711f38,0xfc893b53b803b80f,0x32c38018091d51b9,0x020453539bf1b138,0x597f0501c0ed2024,0x3b65065161617b26,0xb1b2428c26530930,0xf40b4225f0240b00,0x1df424240b41c215,0xdf021671c4240bd8,0x1df5260b415f20d1,0x90924e1df5e1df1d,0xa0dfeb457bd97975,0xfeb0b02eb7351dfb,0x94911b11b16b451d,0x2bc150b05353c6bb,0x3061df10f0397075,0x0df310f310f36034,0x0f077c77c27c43e6,0x573d000f47da1df0,0x0240b000f757621f,0x34222f4240b423cf,0x6f06f40b024303a0,0x51df22f42a7f40bc,0xbc6f04f40b424207,0x0200b429a1df0240,0xd25200b035b2c342,0x00b9a1df40b00b07,0x2302020a7f2ec1df,0x0b422f2ec1df023b,0x1dfb51df0bbb2020,0x0b321b7541df15c5,0x243671b32ca1a7af,0xb0a4a3b0f64e1df3,0x6b5adb3d30614f40,0x1dff51df6cfb063f,0xbc60df03076367e5,0x0601b0310f57fb07,0xf462bf360610f646,0x0430fb093010f360,0x3030261df363510f,0xdf09050361df310f,0x07d04010f510f461,0x00b00b07d00b00b8,0x21b575b12370b00b,0x280c56fb1df520f3,0x36b08387817ab387,0x0204813861df2ec0,0xec481318abf280ec,0x37ab195f1828195f,0xab086b7ab1371b31,0x0201b83080803ec7,0x2420255f6c39d3fc,0x2402402024282428,0xdf024802161617b4,0x8121c2bbf4282a71,0x21c41c2c71df1c42,0xfc8f0811b11b16b4,0x80dfc8f682fcbda0,0xbf980df604180f89,0xf4ecf9a0dfe51dfc,0x243034301c46871d,0x24242020dbf2847b,0x20ebf2821cf02480,0x048f6b424243f420,0x7b270df82c6367ab,0x36b080b7f2770f31,0x480313dbf6371df0,0xf0cf8ebfecfbf080,0xdf11b1c48131751d,0x708c27181b81b5a1,0x481b83802838c86b,0x7b6048271df48480,0xf7b170871df12081,0xa21df6b72fb02a1d,0x8480a71df6b03032,0x16b481b484848424,0x848480131c6121c6,0x120327b704842080,0x26124fb232fb206c,0x034248cafb2880df,0x27a3241021b246b2,0xb2131360b036b08a,0x1b31853f0b080400,0x27181b16a1df0b48,0xb01b0b786b2c8c20,0x20781f51df38f800,0x4461df04158f0424,0xb1317b20317b6042,0x0b0a3a1df7b2fb07,0xb3611f7c64625f6b,0x368134ac03dcf7c1,0x8024262021b6411f,0x4a4347c245f6b480,0xc4168f1c811b324f,0x02411cac1c47c247,0x6741716b21c616b1,0x3676367647476767,0x63678411f4347436,0x21b294f34f411f7c,0xc7f44f1b34131b36,0xbaa0df61641df716,0x24306581df71b671,0xf15f61b77f7c616b,0x4808024654f47c35,0x487f7c53f26b45f1,0x6f22f424e0f9cf7c,0x6bbf4861df7c6466,0x615f4eaf7c67c5cf,0xfa4f76f47c07c6cf,0xb5f7cf7c4abf7c0c,0xc4faf7cd71df43f4,0x9f47c22f4c5f8cf7,0x71747a1df380a4f6,0x141480331df28130,772]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[Jg,Ja,JZ,Jb,Jd,Jc,Ji],[Jg,Ja,JZ,Jb,Je,Jc,Jp],[Jg,Ja,Vt,Jb,Jd,Je,Jc],[Jg,Ja,K9,Jb,Jd,Je,Jc],[Jg,Ja,0xf0f07070f0f07070,Jb,Jd,Je,Jc],[Jg,Ja,0xf0f08080f0f08080,Jb,Jd,Je,Jc],[Jg,Ja,QE,Jb,Jd,Je,Jc],[Jg,Ja,Ke,Jb,Jd,Je,Jc],[Jg,Ja,KO,Jb,Jd,Je,Jc],[Jg,Ja,Qa,Jb,Jd,Je,Jc],[Jg,Ja,0xf0f0f0f070707070,Jb,Jd,Je,Jc],[Jg,Ja,Ka,Jb,Jd,Je,Jc],[Jg,Ja,Ka,Jd,Je,Jc],[Jg,Ja,Ka,Jd,Je,Jc,JD],[Jg,Ja,Jr,Jb,Jd,Je,Jc],[Jg,Ja,Jr,Jd,Je,Jc],[Jg,Ja,KP,Jb,Jd,Je,Jc],[Jg,Ja,KP,Jb,Jd,Jc,Ji],[Jg,Ja,Jb,0xf888f888f888f888,Jd,Je,Jc],[Jg,Ja,Jb,0xf8f88888f8f88888,Jd,Je,Jc],[Jg,Ja,Jb,0xf8f8f8f888888888,Jd,Je,Jc],[Jg,Ja,Jb,JC,Jd,Je,Jc,JD],[Jg,Ja,Jb,Vy,Je,Jc],[Jg,Ja,Jb,Jd,0xff88ff8888888888,Je,Jc],[Jg,Ja,Jb,Jd,Je,0xffff888888888888,Jc],[Jg,Ja,Jb,Jd,Je,Jc,VN],[Jg,Ja,Jb,Jd,Je,Jc,Kf],[Jg,Ja,Jb,Jd,Je,Jc,VO],[Jg,Ja,Jb,Jd,Je,Jc,KS],[Jg,Ja,Jb,Jd,Je,Jc,Qf],[Jg,Ja,Jb,Jd,Je,Jc,Qg],[Jg,Ja,Jb,Jd,Je,Jc,Kb],[Jg,Ja,Jb,Jd,Je,Jc,0xffffffff70707070],[Jg,Ja,Jb,Jd,Je,Jc,0xffffffff77007700],[Jg,Ja,Jb,Jd,Je,Jc,0xffffffff77770000],[Jg,Ja,Jb,Jd,Je,Jc,QK],[Jg,Ja,Jb,Jd,Je,Jc,0xffffffff88008800],[Jg,Ja,Jb,Jd,Je,Jc,0xffffffff88880000],[Jg,Ja,Jb,Jd,Je,Jc,JD,Ji],[Jg,Ja,Jb,Jd,Je,Jc,J0],[Jg,Ja,Jb,Jd,Je,Jc,JF],[Jg,Ja,Jb,Jd,Je,Jc,JI],[Jg,Ja,Jb,Jd,Je,Jc,Jq,Ji],[Jg,Ja,Jb,Jd,Je,Jc,J1],[Jg,Ja,Jb,Jd,Je,Jc,VS],[Jg,Ja,Jb,Jd,VJ,Jc],[Jg,Ja,Jb,Jd,0xffff7777ffff0000,Jc],[Jg,Ja,Jb,Jd,0xffff8800ffff8800,Jc],[Jg,Ja,Jb,Jd,0xffff8888ffff0000,Jc],[Jg,Ja,Jb,Jd,JO,Jc],[Jg,Ja,Jb,Jd,VK,Jc],[Jg,Ja,Jb,Jd,VL,Jc],[Jg,Ja,Jb,Jd,VM,Jc],[Jg,Ja,Jb,Jd,Jc,JD,Ji],[Jg,Ja,Jb,Jd,Jc,Jq,Ji],[Jg,Ja,Jb,Je,Jc,JD,Jp],[Jg,Ja,Jb,Je,Jc,Jq,Jp],[Jg,Ja,Jb,Jc,Jp,Ji],[Jg,KC,Jb,Jd,Je,Jc],[Jg,Jb,KD,Jd,Je,Jc],[Kq,Ja,Jb,Jd,Je,Jc],[Kq,Ja,Jb,Jd,Jc,Ji],[J3,Ja,Jb,Jd,Je,Jc],[Ki,Ja,Jb,Jd,Je,Jc],[Km,Jx,Ja,Jb,Jd,Je,Jc],[Km,Jo,Ja,Jb,Jd,Je,Jc],[Km,Ja,Jb,JC,Jd,Je,Jc],[Qv,Ja,Jb,Jd,Je,Jc],[0x8888aa888888aa88,Ja,Jb,Jd,Je,Jc],[0x8888aaaa88888888,Ja,Jb,Jd,Je,Jc],[JL,Jn,Ja,Jb,Jd,Je,Jc],[JL,Jx,Ja,Jb,Jd,Je,Jc],[JL,Jz,Ja,Jb,Jd,Je,Jc],[JL,Ja,JB,Jb,Jd,Je,Jc],[JL,Ja,JG,Jb,Jd,Je,Jc],[JL,Ja,Jb,KE,Jd,Je,Jc],[JL,Ja,Jb,Jd,Jc,Ji],[JL,Ja,Jb,Je,Jc,Jp],[JS,Jn,Ja,Jb,Jd,Je,Jc],[JS,Jo,Ja,Jb,Jd,Je,Jc],[JS,Jz,Ja,Jb,Jd,Je,Jc],[JS,Ja,JG,Jb,Jd,Je,Jc],[JS,Ja,Jb,Jd,KQ,Je,Jc],[JS,Ja,Jb,Jd,Jc,Ji],[Js,Jx,Ja,Jb,Jd,Je,Jc],[Js,Jo,Ja,Jb,Jd,Je,Jc],[Js,Ja,K8,Jb,Jd,Je,Jc],[Js,Ja,Kn,Jb,Jd,Je,Jc],[Js,Ja,Jb,JC,Jd,Je,Jc],[Js,Ja,Jb,Jd,Je,VI,Jc],[Js,Ja,Jb,Jd,Je,0xffff8a8affff8a8a,Jc],[Js,Ja,Jb,Jd,Je,Jc,Qf],[Js,Ja,Jb,Jd,Je,Jc,0xffffffff8a8a8a8a],[Js,Ja,Jb,Jd,Je,Jc,Ji],[Js,Ja,Jb,Jd,Jc,Ji],[Js,Ja,Jb,Je,Jc,Jp],[Qw,Ja,Jb,Jd,Je,Jc],[Ve,Ja,Jb,Jd,Je,Jc],[0xa8a8a8a888888888,Ja,Jb,Jd,Je,Jc],[0xaa88aa8888888888,Ja,Jb,Jd,Je,Jc],[0xaaaa888888888888,Ja,Jb,Jd,Je,Jc],[J8,Jn,Ja,Jb,Jd,Je,Jc],[J8,Jz,Ja,Jb,Jd,Je,Jc],[J8,Ja,JG,Jb,Jd,Je,Jc],[KA,Jn,Ja,Jb,Jd,Je,Jc],[KA,Ja,Jb,Jd,Je,Jc],[KA,Ja,Jb,Jd,Je,Jc,J0],[Kj,Ja,Jb,Jd,Je,Jc],[Kj,Ja,Jb,Jd,Je,Jc,JF],[Jt,Jn,Ja,Jb,Jd,Je,Jc],[Jt,Jx,Ja,Jb,Jd,Je,Jc],[Jt,Jo,Ja,Jb,Jd,Je,Jc],[Jt,Ja,JB,Jb,Jd,Je,Jc],[Jt,Ja,JZ,Jb,Jd,Je,Jc],[Jt,Ja,Jr,Jb,Jd,Je,Jc],[Jt,Ja,Jr,Jd,Je,Jc],[Jt,Ja,Jb,JC,Jd,Je,Jc],[Jt,Ja,Jb,QG,Jd,Je,Jc],[Jt,Ja,Jb,Jd,Qe,Je,Jc],[Jt,Ja,Jb,Jd,Je,0xffffaaaaffff8888,Jc],[Jt,Ja,Jb,Jd,Je,Jc,Ji],[Jt,Ja,Jb,Jd,Jc,Jq,Ji],[Jt,Ja,Jb,Jd,Jc,Ji],[Jt,Ja,Jb,Je,Jc,Jq,Jp],[Jt,Ja,Jb,Je,Jc,Jp],[0xaaaaaaaa8a8a8a8a,Ja,Jb,Jd,Je,Jc],[K5,Ja,Jb,Jd,Je,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 311) (nx := stop_x_6) (decHints stop_P 1310 [0x1b21c8010208098f,0x8082c8038018411c,0xec4ecbb7ab084803,0xf7a38080b0680806,0x310180138171131d,0x371fb1837ec18371,0xf3121fb2e8f81371,0x7e8f383723718a1d,0x8f9e0df7bcfe8f13,0x12812f9ff7fe7f3e,0x2c132c18a8a82828,0x32ca1a2fb2f8f813,0xf728ff8f137f8f38,0x1f6f18f08f3f8f64,0x2808181080814178,0x870f2182028206c8,0x1414182031fb04ec,0x20132087b150f1bb,0x486f808616ab0168,0x1379f43136341848,0x1c647b0141486380,0xc3047b31c641c7b2,0x0b2011c47b47b401,0x1b20127b0b230204,0x04242580df0b40b2,0xc2ec0123126b27b2,0x21b20127b21b242e,0x42421b0df0303421,0x1abfc6b126b27b20,0x5a1df81b170f8162,0xf80830d01df83804,0xf1091df8416a0f50,0x83480850f7b87b50,0x6b8048016ab8d06b,0x8e2f0e7f5cf28318,0xdf82ca0b12fc3082,0xf80f62080b80b6a1,0x1dfccf32c80f62a0,0x80f7b80f23f13049,0xcf430af58f280f7b,0x7c101628d0d3f6bf,0x37c016cf47c67c62,0x4089f68f9af6b030,0x5f16b145f45f6b40,0x0306b026b3008f33,0x8636381e61df8ab8,0xf8317b17b7a0df14,0x141316b080803007,0x7ab01bb14141bb14,0x421df47b480ec676,0xf6c470601bb141ab,0xc70702c6767cbf38,0x1bb141414af47b42,0x281bb14141bb1414,0x20e2f8201f7f87cf,0x32420118f9cf0b4c,0x850f1bcf8282045f,0xb80f0b80f1250f82,0x0f2421c180f128f0,0x248c414140b41418,0xf7b7f117f74f48ca,0xa7a1df1a2fb26a0d,0x480aab41376a0df3,0x4240b42bb8f2f99f,0xf80aabaf2fa9f40b,0x7f3aa1df037b250d,0x1b26b86b2caaba02,0xf6b1b5f0df7ca1df,0x61dfda1df67a0f78,0x33b78b3fb3c6a3c0,0xdd590dfdd1b763b7,0x11df6f0df48caab4,0x1aab4947b480aab5,0x5359476c0b0781bb,0x92497f1b43bf88c2,0x431df74325353812,0x984594a1f8270924,0x849b9f40b4240b42,0x4eb940b4240b42bb,0x44bf802525340b06,0x04321b9bf320260f,0x2045cb2043267f02,0x1dfbb1df064cb040,0x1b11f601b0288f16,0xf84f1ba67c9b1df3,0x010c3f0a6ca3fa1d,0xb1df301b361af09d,0x3b1df96f4b1df71a,0x0f3fb3030f030f06,0x01b0b26206130303,0x0808282014b82302,0xdf0620fa1dffc062,0x2f101030f1a031b1,0x30f01208030f0101,0x1df202b1df0b1df2,0x19d230f812f101a5,0x130f19d11b230f1b,0x37b390df80aaba9d,0x2010a11df3db1df0,0x1b31aaba6beb1df0,0x6b1aab1bb1aab137,0xbc0245bf8020b061,0x0806b204321b36b2,0xcf4f1ab10b6f4f2c,0xdf510c1df0b15162,0x5620f806ab4ab1c1,0xb8f20fb8f20f80ec,0x5bbb80f47f3c1df5,0x85655b0940df55b5,0xb8fbaf502c1df580,0x5b78a5f4c1df520f,0x3261dfac1df5760b,0x5176535380525365,0xb55b8a15b7132c8a,0xdfa6f73f5832ca25,0xf576c055b6c4f8c1,0xbfb6536f21dfbc1d,0xf5625b525625b505,0x0b520213f51a5365,0x125855b51518c1df,0x257c1df5c1df25b5,0x251513f1bb1b51df,0xf25b515173f0b20f,0xbb120f11b25b5120,0x1dfab151aaba20f1,0x0df16b8fe31df166,1806183]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[K5,Ja,Jb,Jd,Je,Jc,J1],[Jf,0xc000ff00c000ff00,Jn,Ja,Jb,Je,Jc],[Jf,Qz,Jm,Ja,Jb,Jd,Jc,Ji],[Jf,Qz,Ja,Jb,Jd,Jc,Ji],[Jf,Jn,JW,Ja,Jb,Je,Jc],[Jf,Jn,Jo,Ja,Jb,Jd,Jc,Ji],[Jf,Jn,Jm,Ja,Jb,Jd,Jc,Ji],[Jf,Jn,Jm,Jb,Jd,Je,Jc],[Jf,Jn,Jm,Jb,Jd,Jc,Ji],[Jf,Jn,Ja,KP,Jd,Jc,Ji],[Jf,Jn,Ja,Jb,Jd,Je,Jc,KS],[Jf,Jn,Ja,Jb,Jd,Je,Jc,JF],[Jf,Jn,Ja,Jb,Jd,Je,Jc,JI],[Jf,Jn,Ja,Jb,Jd,JO,Jc],[Jf,Jn,Ja,Jb,Je,J0,Jp],[Jf,0xc0c0c0c0c0c0f0f0,Ja,Jb,Jd,Jc,Ji],[Jf,Vg,Ja,Jb,Jd,Je,Jc],[Jf,Vh,Ja,Jb,Jd,Je,Jc],[Jf,KM,Ja,Jb,Jd,Jc,Ji],[Jf,KM,Ja,Jb,Je,Jc,Jp],[Jf,Jx,QC,Ja,Jb,Jd,Jc],[Jf,Jx,Ja,Jr,Jd,Je,Jc],[Jf,Kr,Ja,Jb,Jc,Ji],[Jf,QB,Jo,Ja,Jb,Je,Jc],[Jf,Ks,Ja,Jb,Jd,Je,Jc],[Jf,Ks,Ja,Jb,Jd,Jc],[Jf,JW,Jz,Ja,Jb,Je,Jc],[Jf,JW,Ja,JG,Jb,Je,Jc],[Jf,JW,Ja,Jb,Jc,Ji],[Jf,Jo,Ja,Jr,Jd,Je,Jc],[Jf,K6,Ja,Jb,Jd,Je,Jc],[Jf,Jz,Ja,Jb,Jd,Je,Kf],[Jf,Jz,Ja,Jb,Jd,Je,JF],[Jf,Jz,Ja,Jb,Jd,Je,JI],[Jf,Jz,Ja,Jb,Jd,JO,Jc],[Jf,0xcccccccc0000c0c0,Ja,Jb,Jd,Je,Jc],[Jf,0xcccccccc0000cc00,Ja,Jb,Jd,Je,Jc],[Jf,JE,Ja,JT,Jb,Jd,Jc],[Jf,JE,Ja,Jb,Ko,Jd,Jc],[Jf,JE,Ja,Jb,Jd,JJ,Jc],[Jf,JE,Ja,Jb,Jd,Jc,Ji],[Jf,JE,Ja,Jb,Je,Jc,Jp],[Jf,JE,Jb,Jd,Je,Jc,Jq],[Jf,Jy,Ja,JN,Jb,Je,Jc],[Jf,Jy,Ja,Jb,Jd,Jc,Ji],[Jf,Jy,Ja,Jb,Je,J4,Jc],[Jf,Jy,Ja,Vx,Jd,Je,Jc],[Jf,Jy,Jb,Jd,Je,Jc,Jq],[Jf,0xccccccccc000c000,Ja,Jb,Jd,Je,Jc],[Jf,0xccccccccc0c00000,Ja,Jb,Jd,Je,Jc],[Jf,Jm,Ja,Jb,Jd,Je,Jc,JI],[Jf,Jm,Ja,Jb,Jd,Je,Jc,Jq],[Jf,Jm,Ja,Jb,Jd,Jc,JI,Ji],[Jf,Jm,Ja,Jb,Jd,Jc,Jq,Ji],[Jf,Jm,Jb,Jd,Je,Jc,Jq],[Jf,Jm,Jb,Jd,Jc,Jq,Ji],[Jf,Ja,JN,Jb,Jd,Jc,Ji],[Jf,Ja,JT,Jb,Jd,Jc,Ji],[Jf,Ja,JT,Jb,Je,Jc,Jp],[Jf,Ja,Vq,Jb,Je,Jc],[Jf,Ja,Kd,Jb,Jd,Je,Jc],[Jf,Ja,Kd,Jb,Jd,Jc,Ji],[Jf,Ja,JB,KD,Jd,Je,Jc],[Jf,Ja,0xf000f000fcccfccc,Jb,Jd,Je,Jc],[Jf,Ja,Vs,Jb,Jd,Je,Jc],[Jf,Ja,JG,Jb,Jd,Je,Kb],[Jf,Ja,JG,Jb,Jd,JO,Jc],[Jf,Ja,JX,Jb,Jd,Je,Jc,JF],[Jf,Ja,JX,Jd,Je,Jc],[Jf,Ja,JX,Jd,Je,Jc,JF],[Jf,Ja,0xf0f0f0f0c0c00000,Jb,Jd,Je,Jc,JI],[Jf,Ja,Jr,JC,Jd,Je,Jc],[Jf,Ja,Jr,QG,Jd,Je,Jc],[Jf,Ja,Jr,Jd,Qe,Je,Jc],[Jf,Ja,Jr,Jd,Je,0xfffff0f0ffffc0c0,Jc],[Jf,Ja,Jr,Jd,Je,Jc,J0],[Jf,Ja,Jr,Jd,Je,Jc,Ji],[Jf,Ja,Jr,Jd,Jc,Jq,Ji],[Jf,Ja,Jr,Jd,Jc,Ji],[Jf,Ja,Jr,Je,Jc,Jq,Jp],[Jf,Ja,Jr,Je,Jc,Jp],[Jf,Ja,Jb,0xf0f0fcfc0000cccc,Jd,Je,Jc],[Jf,Ja,Jb,0xf333f000f333f000,Jd,Je,Jc],[Jf,Ja,Jb,0xf3f0f3f033003300,Jd,Je,Jc],[Jf,Ja,Jb,0xf3f3f0f033330000,Jd,Je,Jc],[Jf,Ja,Jb,0xfcccf000fcccf000,Jd,Je,Jc],[Jf,Ja,Jb,QF,Jd,Jc,Ji],[Jf,Ja,Jb,0xfcf0fcf0cc00cc00,Jd,Je,Jc],[Jf,Ja,Jb,Vv,Je,Jc,Jp],[Jf,Ja,Jb,0xfcfcf0f0cccc0000,Jd,Je,Jc],[Jf,Ja,Jb,Jd,0xff33ff0033330000,Je,Jc],[Jf,Ja,Jb,Jd,VC,Je,Jc],[Jf,Ja,Jb,Jd,Je,0xffff0f0fcccc0c0c,Jc],[Jf,Ja,Jb,Jd,Je,0xffff330033003300,Jc],[Jf,Ja,Jb,Jd,Je,0xffff3333cccc0000,Jc],[Jf,Ja,Jb,Jd,Je,0xffffcc00cc00cc00,Jc],[Jf,Ja,Jb,Jd,Je,0xffffcccc33330000,Jc],[Jf,Ja,Jb,Jd,Je,Jc,0xffffffff0c0ccccc],[Jf,Ja,Jb,Jd,Je,Jc,0xffffffff0ccc0ccc],[Jf,Ja,Jb,Jd,Je,Jc,0xffffffff3030f0f0],[Jf,Ja,Jb,Jd,Je,Jc,VQ],[Jf,Ja,Jb,Jd,Je,Jc,0xffffffffcccc00cc],[Jf,Ja,Jb,Jd,Je,Jc,0xffffffffcccc0c0c],[Jf,Ja,Jb,Jd,Je,Jq,J1],[Jf,Ja,Jb,Jd,JO,Jc,Jq],[Jf,Ja,Jb,Jd,JJ,Jc,JI],[Jf,Ja,Jb,Jd,QJ,Jc,Jq],[Jf,Ja,Jb,Jd,Jc,Qg,Ji],[Jf,Ja,Jb,Jd,Jc,Kb,Ji],[Jf,Ja,Jb,Jd,Jc,VP],[Jf,Ja,Jb,Jd,Jc,JF,Ji],[Jf,Ja,Jb,Jd,Jc,JF,Ku],[Jf,Ja,Jb,Jd,Jc,JI,Ji],[Jf,Ja,Jb,Je,Jc,Kb,Jp],[Jf,Ja,Jb,Je,Jc,Kb,0xffffffffff33ff00],[Jf,Ja,Jb,Je,Jc,Qh],[Jf,Ja,Jb,Je,Jc,JI,Jp],[Jf,Ja,Jb,Je,J0,Jp]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 311) (nx := stop_x_6) (decHints stop_P 1096 [0xf858581761df898f,0xf5670dfb8f51670d,0x0d71df0b00b0fbd4,0x00b470808080800b,0xf080b053f380b00b,0x3b03b63b60600b05,0x3b0b0bf00b0505f0,0xb01080b05208607d,0x55b067d032c534c5,0xb2a0df37d0308b3c,0x00f562c03030db00,0x5b33f8181b601b07,0x00b00b01b0bc3f15,0xd70df0b4710b00b8,0x0b00b2c0312cfb0b,0x907d0bfc00b800b0,0xf600b852916e1df8,0xe1df57815353c921,0xe1df3cf057361df0,0x3505a0cbec1df027,0x0b0df53d65cb063b,0x06cb098bf06081df,0x0500f000f56cbdaf,0x0b0260f4242cb21f,0x92020972920d41df,0x1df027e1df25f00b,0x4cf050b5253fb90d,0x6bc3601bb1f53d59,0xc2d1df2760606a0f,0xb1b3963d1df21b63,0x6bc60fbc6bf76063,0xbbc80600f67651df,0x51bc901b9306db6d,0xdf32f26296bc60f9,0x40f5639040f39e80,0x0df2629240f940f9,0xb3db23bcdb5c7ff8,0xdb1b340fdbbc3bcd,0x53139eb9bc51bdb2,0xb581df028af02702,0x8b08b203d1741df8,0x574eb751bf8bd7f0,0x8b678b064b7bd752,0x01b180606ab658b5,0x3b60608686360f98,0x6bb35f20651626cf,0xcf2305d1df55bdb0,0xc1dfbb9cf65253b8,0x306d1df253bdb315,0xdf53b53d265f5b60,0x3d53b7c1df5bb7d1,0xaa1df28d1df53b25,0xf2029d1df08b10b0,0x3d12023d0b3d2078,0x23d10b91ca1df292,0xb49d81df4793d0b9,0xf0acf940b9092490,0x3b03b1d3b202cc1d,0x23b02dc1df0f81df,0x17a1df3103b03b1d,0x38b350b2138b1713,0x4707275729728bcb,0x05b0800f631df070,0x91df460df3080305,0xad62fad4b3c58374,0xfccf3afed1df562f,0xb460df2c1df5460d,0x55b55b3ad2d1df55,0x0ffd1df5bad62f50,0x575b7535b3833b5d,0x3b35b3031df1e1df,0x0c1df80b5b30b353,0x5108f2e1df50b70f,0x37d1df5d1df5125b,0xf2e4f50b5355b5a5,0x8f1c1f53b5218c1d,0xdf6d1dfc1f155b51,0x5855b5c51df258d1,0x525173f2e4f1510b,0x5ad25b51ad28f151,0xad151ad2e1df155b,0x2c8b3db0db0db303,0x302034320171b545,0x20db1df2538b3272,0x09703c562f707020,0x29290891eb1df23c,0x3b73b73b0453fb30,0x3b02bbdcf5090472,0x5b35931b5b13bb35,0xb259453c063ba5b3,0x030323b5b05b45b0,0x3bfc8508b2c03635,0x1df54b0b08ab80b5,0x353503bb357bb76e,0xf6bbac1df5670515,0x6af5b2500e1df700,0xf7bbbc1df56c7b0f,0x120202501e1df700,0x10f63f0905450b25,0x8f0cb0a70df010f5,0x1bb53c0bb3c1df55,0xcb053c03ced1df50,0xdf5bb4c1df50fcf9,0x0fd1df5000fbb3d1,0xbbb45f90cb5bb0bb,0xb525b29bb3b2bb53,0x0b525b2024512950,0xdfca0df05eb54295,0x0292b21df90b93a1,0xb2bb68f07e1df905,0x1df153b9bb3b9db1,0xb533f1d8f1c1df6a,0xf5d8f2e1df11b0b5,216]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 749 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[Qi,Jl,Jf,Ja,Jb,Jd,Je,Jc],[808464432,Jf,Ja,Jb,Jd,Je,Jc],[Kp,Jg,Ja,Jb,Jd,Je,Jc],[Qj,Jl,Jf,Ja,Jb,Jd,Je,Jc],[Qj,Jf,Ja,Jb,Jd,Je,Jc],[3422604288,Jl,Jf,Ja,Jb,Jd,Je,Jc],[KT,Jl,Jf,Ja,Jb,Jd,Je,Jc],[Jl,Jh,Jf,Ja,Jb,Jd,Je,Jc],[Jl,Jh,Jf,Ja,Jb,Je,Jc],[Jl,Jj,Jf,Ja,Jb,Jd,Je,Jc],[Jl,Jj,Jf,Ja,Jb,Jd,Jc],[Jl,Jw,Jf,Ja,Jb,Jd,Je,Jc],[Jl,Kc,Jf,Ja,Jb,Jd,Je,Jc],[Jl,Ju,Jf,Ja,Jb,Jd,Je,Jc],[Jl,Jk,Jf,Ja,Jb,Jd,Je,Jc],[Jl,JH,Jf,Ja,Jb,Jd,Je,Jc],[Jl,Jv,Jf,Ja,Jb,Jd,Je,Jc],[Jl,J6,Jf,Ja,Jb,Jd,Je],[Jl,Jg,Ja,Jb,Jd,Je,Jc],[Jl,Jf,Jn,Ja,Jb,Jd,Je,Jc],[Jl,Jf,Jx,Ja,Jb,Jd,Je,Jc],[Jl,Jf,Jo,Ja,Jb,Jd,Je,Jc],[Jl,Jf,Ja,JB,Jb,Jd,Je,Jc],[Jl,Jf,Ja,JZ,Jb,Jd,Je,Jc],[Jl,Jf,Ja,Qa,Jb,Jd,Je,Jc],[Jl,Jf,Ja,Jb,JC,Jd,Je,Jc],[Jl,Jf,Ja,Jb,0xff00ff0033003300,Jd,Je,Jc],[Jl,Jf,Ja,Jb,Jd,VE,Je,Jc],[Jl,Jf,Ja,Jb,Jd,Je,VF,Jc],[Jl,Jf,Ja,Jb,Jd,Je,JJ,Jc],[Jl,Jf,Ja,Jb,Jd,Je,Jc,Jq],[Jl,Jf,Ja,Jb,Jd,Je,Jc,Ji],[Jl,Jf,Ja,Jb,Jd,Je,Jq],[Jl,Jf,Ja,Jb,Jd,Jc,Ji],[Jl,Jf,Ja,Jb,Je,Jc,Jp],[JK,Jw,Jf,Ja,Jb,Jd,Je,Jc],[JK,Ju,Jf,Ja,Jb,Jd,Je,Jc],[JK,Jk,Jf,Ja,Jd,Je,Jc],[JK,JH,Jf,Ja,Jb,Jd,Je,Jc],[JK,Jv,Jf,Ja,Jb,Jd,Je,Jc],[JK,Jg,Ja,Jb,Jd,Je,Jc],[JK,Jf,Jx,Ja,Jb,Jd,Je,Jc],[JK,Jf,Jo,Ja,Jb,Jd,Je,Jc],[JK,Jf,Ja,Jb,JC,Jd,Je,Jc],[JK,Jf,Ja,Jb,Jd,Je,JJ,Jc],[Jh,Jj,Jf,Ja,Jb,Jd,Je,Jc],[Jh,Jj,Jf,Ja,Jb,Jd,Jc],[Jh,Jj,Jf,Ja,Jb,Je,Jc],[Jh,Jj,Jf,Ja,Jb,Jc],[Jh,Jw,Jf,Ja,Jb,Je,Jc],[Jh,Kc,Jf,Ja,Jb,Je,Jc],[Jh,Jk,Jf,Ja,Jb,Jd,Je,Jc],[Jh,Jk,Jf,Ja,Jb,Je,Jc],[Jh,Jv,Jf,Ja,Jb,Jd,Je,Jc],[Jh,Jv,Jf,Ja,Jb,Je,Jc],[Jh,Jg,Ja,Jb,Jd,Je,Jc],[Jh,Jg,Ja,Jb,Je,Jc],[Jh,Jf,Jn,Ja,Jb,Jd,Je,Jc],[Jh,Jf,Jn,Ja,Jb,Je,Jc],[Jh,Jf,Jo,Ja,Jb,Jd,Je,Jc],[Jh,Jf,Jo,Ja,Jb,Je,Jc],[Jh,Jf,Jy,Ja,Jb,Je,Jc],[Jh,Jf,Ja,JN,Jb,Je,Jc],[Jh,Jf,Ja,JZ,Jb,Je,Jc],[Jh,Jf,Ja,KO,Jb,Je,Jc],[Jh,Jf,Ja,Jb,Jd,Je,Jc,Jq],[Jh,Jf,Ja,Jb,Jd,Jc,Ji]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 749) (nx := stop_x_7) (decHints stop_P 1497 [0x579f154f695f93df,0x31f501bb0fdb686f,0xa70fa723dfaba156,0xb151a1a1a9a0a0a4,0xb7bab44b2dfab0ca,0x61ab142fab6bab4a,0x1b61fb11b8261b21,0x1bb5f6c51f1b166c,0x74f521c5f41f72f6,0x04b04b44b1654b21,0x151374be0f14b94b,0x0df59e0df144f6cc,0x502cc70699f89f1f,0x6a9f569f134f6056,0x102cc5639f0f533b,0x55f0df251502cc05,0x5155b51f1f5144f6,0x2eb5102cc9c205cc,0xf82f2590f1eb2050,0x5b501f1cc5171f61,0x19201b4291b90f15,0xf6f0df6392454295,0x443f59a2f5165134,0x2f1cb24542cb5192,0x2f1a2f5181fd5f60,0xb95160502f155b59,0x76f1632b201b306d,0xd1df5b05b6186f5b,0x5f5b62625b10e1fd,0xdf0296920615b31e,0x591bcc067054c490,0x1f15625490dfb1f0,0x574c1b6490dfe3fb,0x130300d014b23b5b,0xb10b55b51b0b36f2,0x1b15cc00b2edf5f0,0x0b742df21b50b24f,0xf5cc0b26f2154295,0xb452df4d0df15659,0x183f371b32ca1a61,0x427b63b2df21e0f6,0xa6b246426b67b246,0x06f9d0df261b2161,0x611b04f1a161b216,0x39f1b1e3f1b6e5f1,0x92f16f14f601ff1f,0x161b210b161b4b21,0x2cc7053ccc60b74f,0x29f2f0df509f1650,0x3b05b159651b199f,0xf5b2f1639241b303,0x863df5061b1f61a9,0x625104f54b510d3f,0x29650b51b15f5f12,0x5b0b5156519201b0,0x5b0f232c3f714b21,0x201b30615155b51b,0x55b56305959241b4,0xb8d51b25cc0240b0,0x5cc55b231f692050,0x2920f0f50b0ec0df,0xdf2022b5b0b05b0b,0xf2515b0b6149f983,0xf90fd2f5164f2146,0x2b205022b5102fc2,0x5b5114f2b2060295,0xf51f3f5b254f5615,0x2ca61b1a150b12a2,0xc2f10245420515a3,0x6f1593df505022b5,0x566f56fc2f155b51,0x454295a2f15119f2,0x51cc39f1ccd2f192,0xc151cc1ccd2f155b,0x4b5b130304b0db0c,0xdf9b70931505b35b,0x0c4b1575b7570150,0x784f14b14b16d14b,0x04b3130137c3f313,0x395753df0df0150b,0x6ffb150b8c134b31,0xb6fff0df5150df3a,0xb1ae0fd0f1ab1531,0xf0df1416b1280df7,0x3784f1fb7280df7b,0x4b03c0137280df31,0x796fc9f54b517070,0x3fb533b4b33b9fb5,0x3048130305354b51,0xf00b1304b370535b,0x949163045b31ef0d,0x9f01040061df2c50,0x91ebcbdceb19054e,0xb1df9b1dfcb14dc4,0xceb1f9f17f51cb17,0xc1cbdccb94f10cbd,0xfeb0afe2f049cebd,0xf861dfeb14ebcbf2,0x27febe6f1eb1161d,0xebc6fcb03f101d6f,0xb1dc1d01df07fcb1,0x40a4f03f1f6fb4fe,0xdb37f12f01cbf0eb,0x51dfabf4d6f0db5b,0x32df701eb102af1f,0x3bf6c71014b71a02,0x0d016d702c100d07,0xd7147f20521df701,0x2d4f4bf13f10d016,0xfd4fc4f1eb3af0eb,0x499b342df5917057,0x07975041bf050947,0xdfb21dfeb42eba8f,0xeb7a1feb9beb0442,0x02bfa1feba1f46af,0x1f1e61df9bfeb1eb,0xeb0b0237feb75afa,0xba7bab782df7b7af,0x42b2df7b0c3a2df7,0x06c7b5c7b70746b0,0x5c7b71caf6cf21df,0x7bf1f7170631df7b,0x5c15c7b5c7b1015c,0x1df7b94fe9ff4f01,0xdf1baf77f331df43,0x15ce31df05f7bb31,0xafdafaaf9af131df,0xf67fb5feaf031df1,0xaf5af12f33f23fc4,0x1df0bf2af87f01ff,0x933df0b0a4fe6f54,0xd07fd7104b0174b0,0x0451df701fd0710f,0xf67f1fd015f18bf7,0x7fd4f1eb0b0eb7d4,0x3099b743df501709,0x045040631df42b06,0x51df5094091feb07,0xb651df751df0eb0e,0xeb023ff40df991fe,0x7f97f3bdbf4afeb1,0xeb3b03b53ba7feb5,0xf453df453df9b22f,0x70baf550dfed653d,0xfe4f8b01361df8bf,0xbeb70eb421df321d,0x0651df717ed9c718,0x71f61f461df2c8b7,0x01df0af261df08b0,0xc0f453df453df9bd,0x1df641df77ff50df,0xfebf0b0751df7074,0x51df47f20351df82,0xdf0d51dfebc51dfb,0xc0f12eb2a11df911,0x2f761df00b0129c2,0xb10eb0eb87f107fe,0xfb31df0b3f0eb01e,0xdf7a510115f47f8b,0x1d41df5174d05853,0x024d054d50bbf717,0x01553df163df054d,5369777999]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[Jh,Jf,Ja,Jb,VD,Je,Jc],[Jh,Jf,Ja,Jb,Je,J4,Jc],[Jh,Jf,Ja,Jb,Je,JJ,Jc],[Jh,Jf,Ja,Jb,Je,Jc,Jq],[Jh,Jf,Ja,Jb,Je,Jc,Ji],[Jh,Jf,Ja,Jb,Jc,Ji],[Jj,Jw,Jf,Ja,Jb,Jd,Jc],[Jj,Kc,Jf,Ja,Jb,Jd,Jc],[Jj,Ju,Jf,Ja,Jb,Jd,Jc],[Jj,Jk,Jf,Ja,Jb,Jd,Je,Jc],[Jj,Jk,Jf,Ja,Jb,Jd,Jc],[Jj,JH,Jf,Ja,Jb,Jd,Je,Jc],[Jj,JH,Jf,Ja,Jb,Jd,Jc],[Jj,Jg,Ja,Jb,Jd,Je,Jc],[Jj,Jg,Ja,Jb,Jd,Jc],[Jj,Jf,Jn,Ja,Jb,Jd,Je,Jc],[Jj,Jf,Jn,Ja,Jb,Jd,Jc],[Jj,Jf,Jx,Ja,Jb,Jd,Je,Jc],[Jj,Jf,Jx,Ja,Jb,Jd,Jc],[Jj,Jf,JE,Ja,Jb,Jd,Jc],[Jj,Jf,Ja,JT,Jb,Jd,Jc],[Jj,Jf,Ja,JB,Jb,Jd,Je,Jc],[Jj,Jf,Ja,JB,Jb,Jd,Jc],[Jj,Jf,Ja,Ke,Jb,Jd,Jc],[Jj,Jf,Ja,Jb,Ko,Jd,Jc],[Jj,Jf,Ja,Jb,Jd,Je,Jc,Jq],[Jj,Jf,Ja,Jb,Jd,JJ,Jc],[Jj,Jf,Ja,Jb,Jd,Jc,Jq],[Jj,Jf,Ja,Jb,Jd,Jc,Ji],[Jj,Jf,Ja,Jb,Jd,Ji],[Jj,Jf,Ja,Jb,Je,Jc,Jp],[Jj,Jf,Ja,Jb,Jc,Jp],[Kw,Jf,Ja,Jb,Jd,Je,Jc],[KV,Jg,Ja,Jb,Jd,Je,Jc],[Jw,Jk,Jf,Ja,Jb,Jd,Je,Jc],[Jw,Jv,Jf,Ja,Jb,Jd,Jc],[Jw,J6,Jf,Ja,Jb,Jd,Je,Jc],[Jw,Jg,Ja,Jb,Jd,Je,Jc],[Jw,Jf,Jn,Ja,Jb,Jd,Je,Jc],[Jw,Jf,Jz,Ja,Jb,Jd,Je,Jc],[Jw,Jf,Ja,JG,Jb,Jd,Je,Jc],[Jw,Jf,Ja,Jb,Jd,Je,Jc,Jq],[QN,Jf,Ja,Jb,Jd,Je,Jc],[Kc,Jg,Ja,Jb,Jd,Je,Jc],[Kc,Jf,Ja,Jb,Jd,Je,Jc,Jq],[Ju,Jk,Jf,Ja,Jb,Jd,Je,Jc],[Ju,J6,Jf,Ja,Jb,Jd,Je,Jc],[Ju,Jg,Ja,Jb,Jd,Je,Jc],[Ju,Jf,Jn,Ja,Jb,Jd,Je,Jc],[Ju,Jf,Jo,Ja,Jb,Jd,Jc],[Ju,Jf,Jz,Ja,Jb,Jd,Je,Jc],[Ju,Jf,Ja,JG,Jb,Jd,Je,Jc],[Ju,Jf,Ja,Jb,Jd,Je,Jc,Jq],[QO,Jf,Ja,Jb,Je,Jc],[QQ,Jg,Ja,Jb,Jd,Je,Jc],[Ql,Jf,Ja,Jb,Jd,Je,Jc,Jq],[QT,Jf,Ja,Jb,Jd,Je,Jc],[QV,Jf,Ja,Jb,Jd,Jc],[Qn,Jf,Ja,Jb,Jd,Je,Jc],[Qo,Jf,Ja,Jb,Jd,Je,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 749) (nx := stop_x_7) (decHints stop_P 1458 [0x0ebe31df040f93df,0x05c0108b58beb0eb,0xaf05f0bb653df0eb,0x8b58ba21dfa51df6,0x5bf33f409c01f2f0,0xdf0127f02eba7f01,0x4d5461dfebf71511,0x7bffaf19c5024d05,0xc61df90f155b56bf,0x105eb202eb5b61df,0x17af22f0bf01090f,0x03f103b8af561df0,0xdf104261df761df0,0xf1d21df0661df541,0xdf414942ba342b03,0x643371df4165feb1,0xdf4131d6f4db935b,0x14fbf1414b1dfbb1,0xc1919494946e1df9,0xcb0cf01cfb7f414d,0xcb4054c4cb4c54c4,0x00d31a39332df393,0x43920435a1dffb13,0xd50df3131fb19342,0x81df39332f1010cf,0x4cfd50df32cffb95,0x3f6a1dfd71df32f1,0xcb081dfd50dfcb35,0x50df3cf53fc71df1,0x02bd32df3025f13d,0x03594933a1df0153,0x70dfcb96cfcb4534,0x070dfcb070df4930,0xdf1b1dfcb1cb468f,0xccb35cf070df17c1,0x882df6bcbdc0b02d,0x6b0c2a2df6ba6bab,0x4fb417b6b5c1b2df,0x8f6271dfdcf6b8cf,0x371dfecf6b346312,0x6b1fbf416b143631,0xfe9f58f41b7f6b5d,0x1df6b148f63f6be6,0x1bcf491dff81df09,0x48f63f18f5d6b08f,0xcf7cfd81df1740df,0xfc5fb91df19cf5da,0x15cf5df7fc71dfe7,0xcf5d15dccf92f38f,0x9a33df396a4f94ff,0x360101b04b6164b3,0x316190b4840b9804,0x9355f1011cfc70df,0xa1df178f690b1df3,0x55f1da1dfc70df3c,0x0bc70dfcb353fe7f,0x5013c70df653f1cb,0x9065040602b143df,0x80df05cbdc064594,0xcb9243df3b1dfcb7,0xcbdc2b1df3c6cb2b,0xfcb1cb4f7f780df4,0xbdc3cf0618c1dfd7,0xdf2bcbdc3c03c56c,0x3dff43dfe43dfe43,0xb78f69bcf060df15,0xf3dbcb39cb6c7f3d,0xb1df363963db4665,0xf5b1df9db9381f66,0x43dfe43df2bf6ff9,0x260df263df2b21fe,0x6392a1df45f491df,0xfa1dfd5fbc1df0b9,0x12cb39cb62cf3131,0xdf21f0b93143f243,0x3df3030b4f17fab1,0x931fb5044b502b96,0x1cbdc145c1df1094,0xdf1cb9db1dfcb310,0xdfcbccf10cbdccb1,0x41cb25f1971df3c1,0x3b93b314ac1df1cb,0xf4c1df78f308f12b,0x1df1ca1df2cf871d,0xba71df9cb391392b,0xdf0f43df9cb1df1c,0xb4cf0da1df18f960,0x9cb9cb4c54c9cb9c,0x51cb9cbdc2b4c54c,0x34393bb95353df3a,0x0c1df31318a1df31,0xf2b5439343973f51,0xa1dfecf42bbb053d,0x0b1fb1df42943217,0xbc1df3143f4127f4,0x934393173f56b1df,0x1dfaa1df38f165f3,0xf2c1df02f135b59a,0xf145cb343cb51c1d,0x41153df263df2b02,0x88f4a2f73f14163f,0x48f42b403f14135f,0xdf363df9432f155f,0x1dc1949158f41253,0x5b1dfab1df914149,0x1dc1dc1dcfcf1941,0x44b204b512a124dc,0x1df40bec1df4143f,0xf511df40b0a5a6fc,0xa2df414c30dfab43,0x1b8084ab013c2dfe,0xdf1af480ec0d1df6,0xf6301030a0cd0271,0x3030adb5b30a6d1d,0xdf490552dfa4301d,0xad1dfa8d1df0a242,0xf652df337f40b0a4,0xd1df630db3d3da0d,0xb75b362ba3d03435,0xdf4146bda0df0c4d,0xdf4303014c2dfda2,0x433d1df4d1df62d1,0xf12f403030a6364a,0x304b6164b010371d,0xb03db5b32b1b0610,0xbbcdb61bc2b60601,0x41d1dfdb06843dfd,0xdb1b5b632b1bbc06,0xdb010a73dfdb03b0,0xbdb05b02bdb04303,0xd1df363783df5b3b,0xa5b09d1df3db3bb7,0xbd1df12b0390615b,0x4ab982df41912b1b,0xa2dff92df44e2dfa,0x37840c15c2df46b0,0xfbf2af40c6be5f71,0x31583df3bbabb171,0x097a5b14b31cd1df,0xdf6c701f12df070a,0x702c4c57970474e1,0xc3d9710cf00d706d,0x73e1df4c04cc0f74,0x7574c74c973d04c4,0xdf4a4aba82df44c3,0x16c2dfca2df41e92,0xdf2e1df6c47b7070,0xe1df0e1df47b7fd1,0x47b4070747be3f71,0x333df074b0970b7f,0x2c74c577d9b76701,0xdf49a9a8f91cf0fd,0x1b491f78e1df90e1,0x94c91f4057491f75,0x4cbc8186261bc94c,0xd1df74c04c51e1df,0x71b6794cbc60fede,0x01097174cbc60f4c,0x5762f4c97047074c,0xb795bbabb57bb4c0,0x1df74c7bb5e1df5b,0xf19b5bb954d0507e,0xf1a1abb82df12b98,0x40df0c2df45cc92d,0x953bb141bb141417,0xf3db3bbae1df3bb3,0x920969b15a50be1d,0xf12b10169bce1df1,0x30346430619bee1d,0x1df0f1df19303039,0xdf0901371b31371f,0x0db6362f1df01a83,45347295]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[Kk,Jf,Ja,Jb,Jd,Je,Jc],[KG,Jf,Ja,Jb,Je,Jc],[KH,Jf,Ja,Jb,Jd,Jc],[Qp,Jf,Ja,Jd,Je,Jc,Jq],[Jk,Jg,Ja,Jb,Jd,Je,Jc],[Jk,Js,Ja,Jb,Jd,Je,Jc],[Jk,Jf,Jn,Ja,Jd,Je,Jc],[Jk,Jf,Jx,Ja,Jb,Jd,Je,Jc],[Jk,Jf,Jo,Ja,Jb,Jd,Je,Jc],[Jk,Jf,Ja,K8,Jb,Jd,Je,Jc],[Jk,Jf,Ja,Kn,Jb,Jd,Je,Jc],[Jk,Jf,Ja,JB,Jd,Je,Jc],[Jk,Jf,Ja,Jb,JC,Jd,Je,Jc],[Jk,Jf,Ja,Jb,Jd,Je,VI,Jc],[Jk,Jf,Ja,Jb,Jd,Je,Jc,Qf],[Jk,Jf,Ja,Jb,Jd,Je,Jc,Ji],[Jk,Jf,Ja,Jb,Jd,Jc,Ji],[Jk,Jf,Ja,Jb,Je,Jc,Jp],[JQ,Jf,Ja,Jd,Je,Jc],[Ky,Jf,Ja,Jb,Jd,Je,Jc],[KZ,Jf,Ja,Jb,Jd,Je,Jc],[JH,Jg,Ja,Jb,Jd,Je,Jc],[JH,Jf,Jn,Ja,Jb,Jd,Je,Jc],[JH,Jf,Jo,Ja,Jb,Jd,Je,Jc],[JH,Jf,Jz,Ja,Jb,Jd,Je,Jc],[JH,Jf,Ja,JG,Jb,Jd,Je,Jc],[JH,Jf,Ja,Jb,Jd,KQ,Je,Jc],[JH,Jf,Ja,Jb,Jd,Jc,Ji],[KJ,Jf,Ja,Jb,Je,Jc],[Jv,Jg,Ja,Jb,Jd,Je,Jc],[Jv,Jf,Jn,Ja,Jb,Jd,Je,Jc],[Jv,Jf,Jx,Ja,Jb,Jd,Je,Jc],[Jv,Jf,Jz,Ja,Jb,Jd,Je,Jc],[Jv,Jf,Ja,JB,Jb,Jd,Je,Jc],[Jv,Jf,Ja,JG,Jb,Jd,Je,Jc],[Jv,Jf,Ja,Jb,KE,Jd,Je,Jc],[Jv,Jf,Ja,Jb,Jd,Jc,Ji],[Jv,Jf,Ja,Jb,Je,Jc,Jp],[KL,Jf,Ja,Jb,Jd,Jc],[J6,Jg,Ja,Jb,Jd,Je,Jc],[J6,Jf,Jx,Ja,Jb,Jd,Je,Jc],[J6,Jf,Jo,Ja,Jb,Jd,Je,Jc],[J6,Jf,Ja,Jb,JC,Jd,Je,Jc],[JA,Jf,Ja,Jb,Jd,Je,Jc],[JA,Jf,Ja,Jb,Jd,Jc,Ji],[JM,Jf,Ja,Jb,Jd,Jc],[0x3f003f003f003f00,Jf,Jn,Ja,Jb,Jd,Je,Jc],[0x3f3f00003f3f0000,Jf,Jn,Ja,Jb,Jd,Je,Jc],[J2,Jg,Ja,Jb,Jd,Je,Jc],[Kl,Jg,Ja,Jb,Jd,Je,Jc],[Kh,Jg,Ja,Jb,Jd,Je,Jc],[J7,Jg,Ja,Jb,Jd,Je,Jc],[JV,Jg,Ja,Jb,Jd,Je,Jc],[K1,Jg,Ja,Jb,Jd,Je,Jc],[K3,Jg,Ja,Jb,Jd,Je,Jc],[Q9,Jg,Ja,Jb,Jd,Je,Jc],[Jg,Jn,Ja,Jb,Jd,Je,Jc],[Jg,Jx,Ja,Jb,Jd,Je,Jc],[Jg,Jo,Ja,Jb,Jd,Je,Jc],[Jg,Jz,Ja,Jb,Jd,Je,Jc],[Jg,Ja,JB,Jb,Jd,Je,Jc],[Jg,Ja,JZ,Jb,Jd,Je,Jc],[Jg,Ja,JG,Jb,Jd,Je,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 749) (nx := stop_x_7) (decHints stop_P 1737 [0xc50df08a0dff93df,0xdf8b1693093950df,0xf1df8a0df1d3fb83,0x6369b4f1dfc50df5,0x950df6f1dfc50df3,0x7f1df039b950df9b,0xaf1df19b8b971df3,0xf12b19f1df0bf1df,0x1df1df9ff1dfef1d,0xa3ba1302dfa1a70f,0x02dfa1990dfa0515,0xa7b785fa0ca1a104,0x2df0c17c2dfa6ba4,0xf0ca1a2fb285f790,0x5f13785f384fa02d,0xdf385fc4f7d02df8,0x4b1c71dfc02dfb02,0x3df303df003dfa9d,0x9d70c4ba1503df10,0x9d34b0c4ba1a2fb2,0x9d13f7012df9d137,0xd71dff02dfe02df3,0xb6d4b0ca0c1a44b1,0xf1b1371b3a422df4,0x112df31bd4f7312d,0xf2df070153f212df,0xc703c570ac50df7e,0x802df322df0104b2,0x3cf00d072c1022df,0x0430ff2dffb3a0df,0x300d33a0dffb3b53,0xdf73cd33b31122df,0xf0703412df57f512,0xa3c5700d4b0d003d,0x706d10c3f06d4b70,0xdffb8d3081df00d0,0xfba3b5a0a0930103,0x4bcd31222df300d3,0xb3a12df3afb12df7,0x02df0c14b44b0d14,0x6df5f3134f1df6da,0xf016d0d6d0d522df,0x203dffb025f3e12d,0x2c0fbdd539701d03,0x03dffb0301d01d03,0x030fbdb5b393a0a3,0x8503df2130301d4b,0x14b180b21a55b55b,0xe02df0230200d24b,0xdf02b2112df703df,0xfc12df0a0312ba12,0xdf112dfb02df563d,0x3812df0612df2412,0x1032f10101d11da0,0x0212df803dff02df,0xd12df0602df2101d,0x212dfc02df1663df,0x20912df712df21d0,0x32f10e12df1702df,0x2312df903df012df,0x2df10d19b12df1d9,0xd512df312df10dd0,0xdf10d11d10d10d21,0xb22df52fe22dfd22,0xf1d1df132dff22df,0x1df52f032df1c22d,0x094bcd1dea0df1ed,0xfea0df1c83df4b2b,0xbb2f3837cd4b432d,0x0632df904bcd9cd4,0x1040532df2b1d4af,0x3804b732df04b010,0x1a4d7f00d04b009f,0xc2dfa6b04192df7b,0x0b0a4a201b303018,0xb5cf3932df037b5c,0x1b950df8f2df1b10,0xdf4340b00b01b0b0,0x21a51b5305a939f2,0xb026bc60bccaf2df,0xdf320260f4b22df0,0x31bf2df210b1b832,0x47204b21210c73df,0xf2df210bdf1df020,0x2043029a683df30c,0x93df04df2df045cb,0x4cb04024932df014,0xdf0c32dfb32df19b,0xa5c092dfa1a41a32,0x419c2df6b592df7b,0x2dfa4a8c626b24fb,0x426bc60df30b47e3,0x32df6b45af7042df,0xdf7fd300f2df68cf,0x00b078cfb0b1bd23,0x0401f2df4500b70b,0xf21a5a8f57594705,0x0f2ed0b983df2f2d,0x8ce32df21b343df6,0x2a32df024c22df0b,0xdf03021b2650b924,0xfb5040ab73df33f2,0xf28c5a8f8c759434,0x8c139d73df314f2d,0x2cd443df7b3f34b2,0x49f1df74321a63df,0xf2df0500b78c3092,0x1f0290419383df25,0x02b6f2df42b4294a,0x543df02b4b33df0b,0xf32df42b1593df2b,0x7af40b142df4240b,0x33df9197f2df4919,0xf4463df941a93dfc,0xeb940b42490b042d,0xf9642df542df12b4,0xf7b15c1a42f1832d,0xdf6b17d2df41492d,0xa28232aa0df71d92,0x7137aa0df31942df,0x70a474dae2dfa0f0,0xdf3d7a0fd33df570,0x57573c842df37a42,0x2df639a0df3c7c0f,0x043df034783df3be,0x942df39a0df69a4a,0xfdd033b75353b78b,0x03c0f9dd4dd3ce2d,0xddc0f3533d36973d,0x30a6e2dfaba4dd3d,0xa41a2ba4a49ba44b,0xa0a0f42dfa4c42df,0x2df35f8af40b0f3f,0x0b0602df27e2dfe4,0xf33df152df4833df,0x2df4122b593df212,0xdf0bd42dfb42df25,0xf352df24702df052,0xd21df40b252df419,0xf750df693df2b35f,0x4802df0852df752d,0xdf29fb52df952df0,0x9ba8f96fa52df842,0xd4b06d1b0b01b41b,0xba23df73fd3460b7,0xc0b1b0b4b092c8c0,0x36b37b795f7b3ab0,0xd0fac2df216b3434,0xc121fb295f70cab1,0x362df0c237262df0,0xf95f13795f3bf0df,0x62df395f9af7662d,0x17b5c417cf562df4,0x2df7b6b04f72df7b,0xf201b5cab20701bc,0x1b5c7b7c62dfd62d,0x2df427b5c2702020,0x6b16b75f9cf8cfe6,0x282df7b6b5ce72df,0xb6b24fb41cc2df6b,0x322d1df6b246324a,0x6b270df3238c38c4,0x31dff21df172df42,0xc1a142f1072df6b0,0xdf41182df7b15c10,0x2df81582df6b18d2,0x12828c62df2c8f37,0x72df2c8f472df1ab,0xf672df06f13d1df5,0xb4ab0cab1fd1dfc8,0xc2dfab6bab4ab7ba,0x67902df0c1ab0c1d,0x1371b3a72df0c163,0x31b131df7d72df1b,0x1d81dfc72dfb72df,0xd2df4962df7b17b4,0xc2df7b972df6b7b9,0x767372dfab4ab01e,0xf067b5c7b5c80ec6,0xdf6b16b4acf6082d,0x1fc2df6b7b1b4862,0x6c436361b3ab4ab4,0xaaf6c482df48486b,0xcab83fab382df6b4,0x62df7b15c762df10,0x272df6b1ad2df41f,0x1b6161b1d62dfab1,0x1861b262df0c166c,0x436b37b743477b3a,0x1e0f1d2df816b343,0xb3c82df0c0b37a0c,0xb67f7f82df1b1371,0x1e7fe82dfd82df31,0xdf67b5c7064050df,0xdf7b17b4472df292,0x2df6b7bbd2df4732,0x76a5c712d2df7b75,0x7b5c7b5c2c7070a6,0x30df0f7f6392df06,0xffb992df6b1bfb4c,0xf6b16b4572df892d,0x3d2df6b7b1b4432d,0x92df66ba1b311f61,0x1f311f4942df3636,0x92df0e1df6b11f31,0xb23f631dfb92df47,0x61b1ab10c1a92df6,0x2df10c183f1a2df1,0xdf41b32df7b15cd2,0xdf1b1542df6b1cd2,0xdf1b61ae32df6692,0xc7babcb2df7b11e1,0x7ba7b8fb7b362df0,0x3137a02df0c5f1df,0xd2df7b6b047b404f,0x5c7b5c8a2df0c415,0x6b0ccf39a2df017b,0xb86b0486babdb2df,0xb4163672f1df6ba6,0x40c16d2df6b7b046,0xf6b487f0ba2df401,0x2df1abeb2df1aa2d,0xdf1a1fb25a0df7a7,0x2df1f1df0f1df5e2,0x1af1df7b15c137c8,0xf1ef1df6b1dd2df4,0x0001375a0df38a2d]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[Jg,Ja,Jb,JC,Jd,Je,Jc],[Jg,Ja,Jb,KE,Jd,Je,Jc],[Jg,Ja,Jb,Jd,KQ,Je,Jc],[Jg,Ja,Jb,Jd,Je,KR,Jc],[Jg,Ja,Jb,Jd,Je,JJ,Jc],[Jg,Ja,Jb,Jd,Je,Jc,JD],[Jg,Ja,Jb,Jd,Je,Jc,Jq],[Jg,Ja,Jb,Jd,Je,Jc,Ji],[Jg,Ja,Jb,Jd,Jc,Ji],[Jg,Ja,Jb,Je,Jc,Jp],[Km,Ja,Jb,Jd,Je,Jc],[JL,Ja,Jb,Jd,Je,Jc],[JS,Ja,Jb,Jd,Je,Jc],[Js,Ja,Jb,Jd,Je,Jc],[J8,Ja,Jb,Jd,Je,Jc],[Jt,Ja,Jb,Jd,Je,Jc],[Jt,Ja,Jb,Jd,Je,Jc,Jq],[Jf,Jn,Jx,Ja,Jb,Jd,Je,Jc],[Jf,Jn,Jo,Ja,Jb,Jd,Je,Jc],[Jf,Jn,Ja,JG,Jd,Je,Jc],[Jf,Jn,Ja,Jb,JC,Jd,Je,Jc],[Jf,Jn,Ja,Jb,Jd,Je,0xffffc0c0ffffc0c0,Jc],[Jf,Jn,Ja,Jb,Jd,Je,JJ,Jc],[Jf,Jn,Ja,Jb,Jd,Je,Jc,J0],[Jf,Jn,Ja,Jb,Jd,Je,Jc,Jq],[Jf,Jn,Ja,Jb,Jd,Je,Jc,Ji],[Jf,Jn,Ja,Jb,Jd,Jc,Ji],[Jf,Jn,Ja,Jb,Je,Jc,Jp],[Jf,KM,Ja,Jb,Jd,Je,Jc],[Jf,QA,Ja,Jb,Jd,Je,Jc],[Jf,Jx,Jo,Ja,Jb,Jd,Je,Jc],[Jf,Jx,Jz,Ja,Jb,Jd,Je,Jc],[Jf,Jx,Ja,JG,Jb,Jd,Je,Jc],[Jf,Jx,Ja,Jb,Jd,KQ,Je,Jc],[Jf,Jx,Ja,Jb,Jd,Je,Jc,Jq],[Jf,Jx,Ja,Jb,Jd,Jc,Ji],[Jf,QB,Ja,Jb,Je,Jc],[Jf,JW,Ja,Jb,Je,Jc],[Jf,Jo,Jz,Ja,Jb,Jd,Je,Jc],[Jf,Jo,Ja,JB,Jb,Jd,Je,Jc],[Jf,Jo,Ja,JG,Jb,Jd,Je,Jc],[Jf,Jo,Ja,Jb,KE,Jd,Je,Jc],[Jf,Jo,Ja,Jb,Jd,Je,Jc,Jq],[Jf,Jo,Ja,Jb,Jd,JJ,Jc],[Jf,Jo,Ja,Jb,Jd,Jc,Ji],[Jf,Jo,Ja,Jb,Je,Jc,Jp],[Jf,Vk,Ja,Jb,Jd,Je,Jc],[Jf,QC,Ja,Jb,Jd,Jc],[Jf,Vl,Ja,Jb,Jd,Je,Jc],[Jf,Kt,Ja,Jb,Jd,Je,Jc],[Jf,Jz,Ja,Jb,JC,Jd,Je,Jc],[Jf,Jz,Ja,Jb,Jd,Je,JJ,Jc],[Jf,Jz,Ja,Jb,Jd,Je,Jq],[Jf,JE,Ja,Jb,Jd,Je,Jc],[Jf,Jy,Ja,Jb,Jd,Je,Jc],[Jf,Jm,Ja,Jb,Jd,Je,Jc],[Jf,Jm,Ja,Jb,Jd,Jc,Ji],[Jf,Ja,JN,Jb,Jd,Je,Jc],[Jf,Ja,JT,Jb,Jd,Je,Jc],[Jf,Ja,KC,Jb,Jd,Je,Jc],[Jf,Ja,Vp,Jb,Jd,Je,Jc],[Jf,Ja,0xccccffffcccccccc,Jb,Jd,Je,Jc],[Jf,Ja,JB,JG,Jd,Je,Jc],[Jf,Ja,JB,Jb,Jd,Je,Jc,Jq]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 749) (nx := stop_x_7) (decHints stop_P 1575 [0xdf67b4abfb0f93df,0x6b7b46b3672dffb2,0x1403037b46b36364,0xb1c2df16b47b46b4,0xfce1df7ba12087ba,0xd2df4193f170792d,0xf124614ee1df6b1e,0x6ba134616bab2c2d,0xf6b7b15c141bd1df,0xb4ab4fb014a3f198,0x2a40c992df420626,0xdaf42fb021fa2df4,0x5f4303cc1df41dcf,0x0b2df4a6ba275f47,0xc1df41ecf33f40b1,0xab1ab2828250f81e,0x2df250f292df8181,0xd0df1a2df4d1df89,0xfec818150f8142f9,0x816b2df7b2df5b2d,0xffb2df102df0cd0f,0x1e2df50f12e1df50,0xf7b250f7b8eafcaf,0x28ffd2df0d2df850,0xab486b2426bb91df,0x10d1df23280f7131,0xf8b2dfa132ca1a13,0xf13780f30ca19b2d,0xa7b71faf72e2df80,0x138f0e2df4d2df34,0xb72df1a83f24a6b3,0x072df382df4462df,0x2df4ab472f0d2df1,0xdf4b02df1d82df77,0x4f4d2df1f32dfa92,0xdf4a6a2df4a2df41,0x1ab2df41aa2dfc42,0xf16b48f63f410bf4,0xf4082df562dfc72d,0x2df41ffd2df1e62d,0xdf1e82df872df468,0xf1932df4392dfc02,0xa2df5a2df16f0e2d,0xa2dfd42dfb42df47,0xf3e2df414bb2df19,0x48fa3f63f541dff4,0x482df662dfd72df1,0xc51f1e2df1172df4,0x92dfd02df1f82df5,0x39f2e2df1042df4b,0x2df415c14ba2df5c,0x15c93f5cfcf58f3e,0xdfa250dfae2df10c,0xdfce2df15d1dfbe2,0xcab475f13e1df250,0x8dab8dab8d4ab8d8,0xba41f2dfa8c0f2df,0x43f2df26fa2f2df2,0xf4a6f8c4f2df2b8c,0xb2bf1bf7f2df5f2d,0x0ab04650df6f2df2,0x9f2df9ba8f2df0ab,0xbf2df024faf2dfa0,0xf0cf2df9b5cdf0df,0xab0c68f3a1dfdf2d,0xdf403dfaba62df9d,0xef2df0c1603dfb62,0xfa16d1dfff2dfa9d,0x4e1df9d203df0c36,0xf14bf3bf903df9d1,0xdf5a1df803df703d,0xf4a0f03df40c46a1,0xdf113df049fa013d,0x142f7a1df5bf4ef0,0x2df20fabf52df1ab,0x2f162df123dfab06,0xf813dfa713df1ab4,0xfa17d1df913dfa20,0xb13df120fa13df46,0x1df20fe13dfcd1df,0xd41df623df20f15e,0xdf423df223df16bf,0xb55b713a9a1df8a1,0xc13dfa15b7a1a125,0x3df5302dfa1d13df,0xf520faf13df7bf52,0xfa023dfaa1df323d,0x560470fd646fae1d,0x52df633df04b612c,0x0df601b071433df8,0x3b5391b41ba0cd4a,0xcd1533df31b4b616,0xc6e23df97f1bcd36,0x62f4b70f4bc82df0,0x6137c3f31371a14b,0x07d07d03dd5307d0,0xdf60b07d0b934b06,0x30b030b8c32c1f03,0xdf2c0c213dffc80b,0x14b2c3b4b55b5422,0x0b80b733df81b14b,0xb132c1713df31318,0xdfd82df0631714b0,0x4b0312b0b02b8112,0xdf112dfd52df00b0,0xf7d3033df060be23,0xf10107d14b01f42d,0xd0212dfe82df1055,0x52df0b0c23df8107,0x23df0b7d0212df1e,0xf1052df0b0133dff,0xfdf82df55f10233d,0xdf190b7d98312df1,0x312df1fde93df733,0xd17d1fd11b0b7d1b,0xb2b094b0092df8cf,0x4b0b37a8c1d83df4,0x9bf0c33df908c4b9,0x192df0b33df2bc3f,0x4b9b0b0a04b010fd,0x05940461b1df0fd0,0x60fed6591f51b504,0x952dfb43df623ced,0xe22df3c06943df3c,0x8ba642df601b60f4,0xf3c08ba0f7a0f656,0x63df03c62f10083d,0x1df070473ca52dfb,0x10883df9063c05ff,0xdf5cb3c043c64594,0x890df813df567890,0x7c0fb52df193df57,0x2df45a50e33df73c,0xc52df041793df039,0xdf14cb0403c53c04,0xdf1a0043df19b492,0xfc93df9b592df160,0x3df8d1df2ba0d23d,0xf0df443df059fa34,0x61692df6543df2bf,0x43df3b61b3bbc964,0xdf1b4f22df3bcd6a,0x3b1b5653b91b4c32,0x44b502be73df30fb,0x3fb3fb591f535350,0x3b78b03b9283df31,0x093b43bbf1df0343,0x3df5792df03b73b3,0x40df3b20b1f51948,0x3df363e60df3b94f,0xb3652df53e60df91,0x4a2b5a5cd643df33,0x3df2b552df42bbb3,0xffc1dfa7f40b0a29,0xb4532df2b12ba92d,0xbe23df42b1993df2,0xb0a43b53b4412df3,0x919b92df42b22f43,0x3b1b41d93df632df,0x43b43b51b94512df,0xbb1414c92df19eb9,0xa9d33df12bd92df1,0x3df94b709e92df41,0xb1f702cb1f6471e8,0x2dff92df4949b42c,0x1f6f83df33b4cd0a,0xdf4cd3b6364cd3be,0x32df36064b1dff51,0xbc60fed60fbc60f0,0xdd1b60fbc65639dd,0xf0b021013df2ddbc,0x2df22b2bc024132d,0x1a1a2db2bc0bbc74,0xa371b3a1452dfa1a,0xdb4b392a2df060df,0xb053df2b039064b3,0x53df2b1b3dbbc43d,0xdb9334f6353df360,0xf1bdb6e1df2bdb2b,0x2b161df061df253d,0x03a2df550df153df,0x22df701753df74b6,0x60969beda22df4b9,0x53df769bed717ed9,0xed9bed8bbc744f68,0x07b1df6553df069b,0xf04b66a2df4a2df4,0xdf3b142df44b622d,0xb033df63b962bb53,0x42df4812df612df3,0xb54ff53dfc53df61,0x2df88f561df43b03,0x23dfb23df7a2df5a,0x3b4822df722df3bc,0xb2bd1f993dfd53df,0x33dff23df252df43,0x3b4912df712df3b1,0x66f56f063dfe53df,0x8f661df43b252df4,0xaf50df8e2dfaaba8,0xac0f1a04b5f0dfa0,0xbc0f0b0c0f1a4a2b,0xa09b1df3163df039,0xa9a260df9e2dfaab,0xba1a90a0a4b6f0df,0xb21f30b3d7a4a122,0x1f861df7363df922,0x44e2dfa4263df2b2,0x1248c248c4de2dfa,0xb1dfabf48c7f0dfa,0x4ba49a4ee2df94ab,0xb40bb9f912492ba0,0x14141fe2dfa1a949,0xf6f1df4b8a2df1bb,0x14162fb3f137763d,0x1a13df313162fb3f,0x3a8b03093df13713,0x000514b2c502df70]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[Jf,Ja,JB,Jb,Jd,Jc,Ji],[Jf,Ja,JZ,Jb,Jd,Je,Jc,Jq],[Jf,Ja,JZ,Jb,Jd,Jc,Ji],[Jf,Ja,JZ,Jb,Je,Jc,Jp],[Jf,Ja,Vt,Jb,Jd,Je,Jc],[Jf,Ja,K9,Jb,Jd,Je,Jc],[Jf,Ja,QE,Jb,Jd,Je,Jc],[Jf,Ja,JG,Jb,JC,Jd,Je,Jc],[Jf,Ja,JG,Jb,Jd,Je,JJ,Jc],[Jf,Ja,Ke,Jb,Jd,Je,Jc],[Jf,Ja,KO,Jb,Jd,Je,Jc],[Jf,Ja,Qa,Jb,Jd,Je,Jc],[Jf,Ja,Jr,Jb,Jd,Je,Jc],[Jf,Ja,Jr,Jb,Jd,Je,Jc,Jq],[Jf,Ja,Jr,Jd,Je,Jc],[Jf,Ja,Jr,Jd,Je,Jc,Jq],[Jf,Ja,KP,Jb,Jd,Je,Jc],[Jf,Ja,KP,Jb,Jd,Jc,Ji],[Jf,Ja,Jb,QF,Jd,Je,Jc],[Jf,Ja,Jb,Vv,Jd,Je,Jc],[Jf,Ja,Jb,KD,Jd,Je,Jc],[Jf,Ja,Jb,JC,Jd,Je,Jc,Jq],[Jf,Ja,Jb,Vy,Je,Jc],[Jf,Ja,Jb,QG,Jd,Je,Jc,Jq],[Jf,Ja,Jb,Jd,0xffccffcccccccccc,Je,Jc],[Jf,Ja,Jb,Jd,Qe,Je,Jc,Jq],[Jf,Ja,Jb,Jd,Je,0xffffcccccccccccc,Jc],[Jf,Ja,Jb,Jd,Je,Jc,Kf],[Jf,Ja,Jb,Jd,Je,Jc,VO],[Jf,Ja,Jb,Jd,Je,Jc,KS],[Jf,Ja,Jb,Jd,Je,Jc,Qf],[Jf,Ja,Jb,Jd,Je,Jc,Qg],[Jf,Ja,Jb,Jd,Je,Jc,Kb],[Jf,Ja,Jb,Jd,Je,Jc,J0],[Jf,Ja,Jb,Jd,Je,Jc,JF],[Jf,Ja,Jb,Jd,Je,Jc,JI],[Jf,Ja,Jb,Jd,Je,Jc,Jq,Ji],[Jf,Ja,Jb,Jd,Je,Jc,J1],[Jf,Ja,Jb,Jd,Je,Jc,VS],[Jf,Ja,Jb,Jd,VJ,Jc],[Jf,Ja,Jb,Jd,JO,Jc],[Jf,Ja,Jb,Jd,VK,Jc],[Jf,Ja,Jb,Jd,VL,Jc],[Jf,Ja,Jb,Jd,VM,Jc],[Jf,Ja,Jb,Jd,Jc,Jq,Ji],[Jf,Ja,Jb,Je,Jc,Jq,Jp],[Jf,Ja,Jb,Jc,Jp,Ji]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 749) (nx := stop_x_7) (decHints stop_P 1021 [0xf73df9a2df0f93df,0x414141e12df7f1df,0x53131b13df313010,0x2df1514b30393039,0xf19bb14102b02baa,0x13f1df183df9ba2d,0x9ca2df0943b41914,0x904090103b1f8090,0x76f3804b09da2df0,0xfeb1df044b04b010,0xb0100b0a09010b2d,0x30fbfb1df0404b04,0x3f30970b3f9dd4dd,0x0431113df2dd0ddb,0x04b0002df30132b2,0x4b1b2df12db200b1,0x094b1371fe1df4ba,0x04b2b2df191914b1,0xdf1017b1017b104b,0xb04b44b23714b3b2,0x137c3f314b194b04,0xad4b137a14b8b2df,0x4b1ad4b194b04b07,0x3df31a137ad314b1,0x0b5b7132c0b70fc1,0xb9b2df70f0b3171a,0x643dfaade33df1a4,0xdfad4b64fa19d1df,0xfcf1df373df4b8f1,0xe1dfad073df1473d,0x61dfbbf973dfad17,0xc1df773df573df1b,0xd13dfa70fa1c1df0,0x73df51532ca1a70f,0xf5ada173dfc61df8,0xfa273df2c1df673d,0x04bab2df164fbe1d,0xbb2df1bb1410104b,0x233df602dfc23df0,0xb20a01bb1bb14141,0x0a4b201a0a03dfaa,0x1a0939b0b00a0dfa,0x3df039b0a0dfd9fa,0x03df0a0b3c1df3f7,0xf301df010208c01b,0xfa15e2dfa12b183d,0xf170fa1a4ba1c03d,0xa0a9a790df07763d,0xdf3bb3137790df31,0x50073df3dd3bbe13,0xc2df15bb95bbabb0,0x3df56c15b71bb140,0x50173df73c7050f1,0x1a5a54de1df393df,0x9319b139b1d03dfa,0x8d023df3615b31a0,0x02df273df33b38d3,0x71e03dfa1a5a5054,0x2df412b14a05b12b,0x843dfdb242df434c,0xdb0db93132b386f5,0x65fcbf4db4b304b3,0xdf8145c2df10165f,0x14141a8e1f5a5c43,0x12df0333df6c2df4,0xd43df94c54c499bf,0xb4194b90504c49ba,0xb57c2df101949b49,0x2054502151a25b55,0xfa0dfa0295059214,0x5a205cc9b0b8c2df,0xc04b504b0b0cc12a,0x1df493df59bcc9bc,0xc2df680df095097c,0x5a2ad1df2b2950b9,0xdf0b5b595a12a12a,0xb024b5054bb6fa63,0xdfa93df52ba70df6,0x1f9b5b93df450e61,0x3df593df2ba70dfc,0x413df1d2df12b159,0x55b52c422df313df,0x8f5170f473df74f1,0x8f05d8f05e93df1d,0x40df4b059505951d,0x513df613df2d2df9,0x9b4d022df3c433df,0x3c99f5943df3c505,0xc63df050a0f03c4d,0x4b50d63dfe63df4b,0xd9b4d9b4d1202df0,0x598c1df793df59b4,0x0df0a5f2b5893df4,0xdf3b533df3d2df84,0xf3b293df2b595122,0x4b53df3ba9f5a43d,0x3df3b5b5953bbb15,0x1df2b3b4b53b4bf6,0xb0590dbfd93df58e,0x2b1993df993df2bb,0x5b51223df514d2df,0xf53dfc53df53d512,0xb73f51573df51a53,0x193bb2b5bb2b2bb2,0xf823df923df5d2df,0x8093df15059b522d,0xdf1a8d3f5a5953df,0xf19b19b570df1570,0xf095095ac1df5c1d,0xb010aa53df016d2d,0xf41bb147d2df1012,0x4322df0633dfbd2d,0xf2f0df193dfb43df,0x9b4c9f0b63dfa42d,0xbb141cd2dfdc1df4,0xed2df1bb14dd2df1,0xf323df0e2df1bb14,0x53dfc2f155b5423d,0xdf1352df25063dfe,0xbb02bb05773df673,0x2bb993df573fc2f1,0x3df523df2e2df12b,0x14dd2f155b514d62,0xb9514d973df873df,0xe2df44dd2f1bb92b,280267830291]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 301 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[Jl,Jf,Ja,Jb,Jd,Je,Jc],[JK,Jf,Ja,Jb,Jd,Je,Jc],[Jh,Jf,Ja,Jb,Jd,Je,Jc],[Jh,Jf,Ja,Jb,Je,Jc],[Jj,Jf,Ja,Jb,Jd,Je,Jc],[Jj,Jf,Ja,Jb,Jd,Jc],[Jw,Jf,Ja,Jb,Jd,Je,Jc],[Kc,Jf,Ja,Jb,Jd,Je,Jc],[Ju,Jf,Ja,Jb,Jd,Je,Jc],[QQ,Jf,Ja,Jb,Jd,Je,Jc],[Jk,Jf,Ja,Jb,Jd,Je,Jc],[JH,Jf,Ja,Jb,Jd,Je,Jc],[Jv,Jf,Ja,Jb,Jd,Je,Jc],[J6,Jf,Ja,Jb,Jd,Je,Jc],[Jg,Ja,Jb,Jd,Je,Jc],[Jf,Jn,Ja,Jb,Jd,Je,Jc],[Jf,Jx,Ja,Jb,Jd,Je,Jc],[Jf,Jo,Ja,Jb,Jd,Je,Jc],[Jf,Jz,Ja,Jb,Jd,Je,Jc],[Jf,Ja,JB,Jb,Jd,Je,Jc],[Jf,Ja,JZ,Jb,Jd,Je,Jc],[Jf,Ja,JG,Jb,Jd,Je,Jc],[Jf,Ja,Jb,JC,Jd,Je,Jc],[Jf,Ja,Jb,KE,Jd,Je,Jc],[Jf,Ja,Jb,Jd,KQ,Je,Jc],[Jf,Ja,Jb,Jd,Je,JJ,Jc],[Jf,Ja,Jb,Jd,Je,Jc,Jq],[Jf,Ja,Jb,Jd,Je,Jc,Ji],[Jf,Ja,Jb,Jd,Jc,Ji],[Jf,Ja,Jb,Je,Jc,Jp]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 301) (nx := stop_x_8) (decHints stop_P 1000 [0xfd0fa5f183ffd1df,0x5fcc9bb5fbb1dfa2,0x0f4ec0df2bc5f9be,0xf42ff3fb2f2be3fb,0xc82fe1f190f71f83,0x01fc1ff5f92ff1fc,0x1cc81f61ff3fb2f1,0xc1f0fccd5fd1f02f,0x09f141f72f4d0dfc,0xb31fd0fe0f51f19f,0xf16f1412b1150df9,0x26f14f150df39f04,0xf24f19d0df29f36f,0x1df9b93f106f150d,0xab1df9b0c6a1df9a,0x79f9e0df93f42b04,0x6f086f9b9c9b54f1,0xb1019c9b72fc2f17,0xfd2f019c19c9b9c9,0x99fa9f9b93f46f49,0x0df6f0df9b2f0df1,0x6f189f64f93f9c5f,0xf69f44f7f0df74f6,0x84f56f1f0df41fb9,0xdf2ba3f34f59f96f,0xb1df2b0c5a1dfaa1,0xc6fd9fa3f419b949,0xf2bb6f4e9fef0df1,0x9f51fe2f1bf0df07,0xbdc2b1a6f412b14f,0x9f49f27f41df0df2,0xf2ba3f1f2fb4f2b5,0x1dfdc2b0af1e6fa4,0xa3f740dff2fb4fd0,0x4fff0df1d6f301df,0xf6fe0f17f1c9fdc9,0xb434f46f03fdc1dc,0x41bc1df5b1df4142,0x12f437f02afa11df,0x4f911dfc1f13f47f,0x8fbf0df44f429f0c,0xf0c1cc1df42b45f7,0x6f40c4d1f3af1457,0xdf41fcfca1dfa6f5,0xf421df41dc1df4b1,0xaf4af49be4f0521d,0x9c9b321dff0f7af5,0xdf0df49b406f6af0,0xf65f49c148fda1df,0x41bb14b21df1740d,0x23fd71df631df0c1,0x1df2ba9b87f0d9ba,0x05f12bb31df4a4e3,0xf67f0c131faec1df,0xa137f77fa0dbaf23,0x0df4f04fcaf0ce1f,0x166f54feaf0d1e4f,0xff0dfef0df33fdaf,0x71df650df9b650df,0x2b04d81df9b19b4c,0x1df650df1fc1df9b,0x1bf9c9ba0741df64,0xc14f3bf0f1f2bfa0,0xc9fb6f5bf04bf9b9,0xb12b42cf75f2b75f,0xf2bccf9b2b9c9cf2,0x8c7bf6bf75f10d1d,0xfa97f12f2ba48bfa,0xc351df2b8c415f01,0x1df2ba8f6b9d0df8,0x2b69f76f651df445,0x142fa71df10c19bf,0xd1df41491df9b19c,0x0f22fa7f158f2b17,0x61f1911dfa51dfac,0x0c1321dfc0fb51df,0xc661df161df561df,0x371df761df261df5,0x0cf861df361df1af,0x67f0cabf461dfd3f,0xfb61df641df5cbbf,0xfc61df6bfa11dffb,0x1df0ccbfa7f71fb7,0x5cebf16fdbf57fe6,0x0df971df43f421df,0x1df1cf271df64f9e,0xcb21df301dfd9f87,0x1dffd9b4b23fabf0,0x4b4581df2b4b9bf5,0xd1df5cf12b061df4,0xd25f23f0c1d0f4b1,0xf2afd7f4cf741dff,0x7f32f0c90f6cf17b,0x9f8cffd1521dffdc,0x6fc6f7cf35f189f7,0xf9b19b4bbf050dfd,0xdf2b9b8d1df4541d,0xf025f12d1df9be51,0x1df8bf0acf9b9cba,0x091df22f82ff7ff8,0xf0e7f9b9c9b9c39f,0x1dfc30df94fe9fbc,0xb9b940bf2b12b4b6,0xf77fcd4cf13d1df2,0x08fb91df2b1bf9ac,0xd418fa51df92fecf,0x4af2b26fcd28f2bc,0xf2b74f86f63f4dcf,0xf10c183fc61df138,0xdf41d41df9b19cfa,0x81df1751df2b19d1,0x7f3a1df08f2bfedf,0xfed2a1df68f197f4,0xf2c1df9bcbf0c15a,0xf018f9bcaf0c131d,0x049b481ffa1df115,0x55f0c415d1df9b2b,0xf0b1df019b9c9b9c,0xdf2be61df0cf6ff9,0x12b0400c031df3c1,0xb9b042b402f1b1df,0x1df40140c16d1df2,0x2b1df2b41f0df03b,0x2ff21df4c1dfdbf1,0xf28f3bfb3f091df3,0x9b19c1351dfc4f88,0x1df2b1ad1df41aaf,0xafb3f7b1df55f133,0x42bf4f0c7febf416,0xf5c1df2a1df42b9b,0xb1df0142bb51dfd5,0x12b49b42b41424f7,0xf9bd21df8c1df43f,0xdf4193f1451df0dc,0x271df149af2b1bd1,0x4fac1df2b4bf4e7f,0xa21df2b9b19c141d,0x40c53ffbf414a3f1,0x1df2bb91df4a0d7f,0x88f16b1df4f5fa3a,0xf4107f7f0df436f0,0xf081dfb7f42f511d,0xecfa4df7fa16cf3c,0x1dff3fb2f68f113f,0x1df3af1b1df14dfa,0xb1dffb1dfcb1dfdb,0x1df0c431df131fae,0xfdd1df4d17af4d5c,0xba4d9b7c1dfb9fc2,0x2fcd1df4d1df14d9,0xaf2ba4a2b73f17fe,0xf1cf4f3f83fb2f48,0xdf19bf38f4daf135,0x51df7a1df409f4d1,0xf410c1df412b1dfc,0x40df2bf2fb4f4184,0xbcf33f17cf871df7,0x1df19fcd1df15bf4,0xdf10b1dfd51df48a,0x6fd2fed1df4141c1,0xfd60dff2fa3fb4f9,0x63feaf18cf9c971d,0xd0dfdd1df1651df4,0xdf419c143b1df9c4,0x9c93f9c03f27fed1]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 30 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[Jf,Ja,Jb,Jd,Je,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 30) (nx := stop_x_9) (decHints stop_P 36 [0x0cf1fe1f240dfb2f,0x5f61fc1f9c01fe0f,0xb0fe5f71fd1fc5fd,0x2f72f82f0c90ff0f,0xf02f41f9c81f31f9,0xdfe3fa2fa5fd3ff5,0x000051fb5fd0fec0]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 8391460048551575296
def wit : Circuit := ⟨[⟨.and, [2,5]⟩,⟨.or, [1,6]⟩,⟨.and, [2,3]⟩,⟨.or, [8,5]⟩,⟨.and, [1,9]⟩,⟨.or, [4,5]⟩,⟨.and, [7,11]⟩,⟨.not, [11]⟩,⟨.and, [3,13]⟩,⟨.or, [14,12]⟩,⟨.and, [0,10]⟩,⟨.not, [16]⟩,⟨.and, [17,15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 8) (p1 := 24) (p2 := 26) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_133841__k13

theorem PEqualNP.Outside.V_meta_133841__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8391460048551575296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8391460048551575296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_133841__k13.upper, PEqualNP.Outside.V_meta_133841__k13.lower⟩
