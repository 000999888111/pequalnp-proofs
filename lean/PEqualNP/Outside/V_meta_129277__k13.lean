import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129277__k13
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


def wBank : List (List Nat) := [[0xff000000ff000000,0xfffff0f0fffff0f0,0xf000f000f000f000,0xeeeeeeeeeeeeeeee,0xffffffffcccccccc,0x3333000033330000,0xff00ff00,0xff000000ff0000,0xff00f000ff00f0,0xff00f000ff00f000,0xffffffffff00ff00,0xff000000ff00,0xf000f000f000f00,0xffff0000cccc0000,0xf0f00000f0f0,0xaaaaaaaaaa00aa00],[0xffffffffffff0000,0xf000f000f000f0,0xaa00aa00aa00aa00,0xaaa0aaa0aaa0aaa,0xfff0fff0fff0fff0,0xe0e0e0e0e0e0e0e0,0xaa00aaaaaa00aaaa,0x4444444444444444,0xffffffffff000000,0xa0a0a0a0a0a0a0a,0xe0e0e0e0e0e0e0e,0xaa00aa0aaa00aa0a,0xaa00aa00aa00aa,0xfaaafaaafaaafaaa,0xff00ff00ff000000,0xffffffffcccc0000],[0xf0f0f000f0f0f0,0xffffff00ffffff00,0xfcccfcccfcccfccc,0xff00ff00ff00ff0,0x5500550055005500,0xfff0f0f0fff0f0f0,0xeee0eee0eee0eee,0xccc0ccc0ccc0ccc,0xfcfcfcfcfcfcfcfc,0xf500f500f500f500,0xfafafafafafafafa,0xf0f0f0f0f000f00,0xffff0000,0xaaaaaaaaaaaa0000,0xfff00000fff00000,0xffccccccffcccccc],[0xff0f0000ff0f0000,0xffffffff00ff00f0,0xcccc0000cccc0000,0xfffff0f0ff00f000,0xfaf0faf0faf0faf0,0xff00ffffff000000,0xaaaaaaaaaa000000,0xffff0000ffff00,0xffff0000ff000000,0xf0fff0f0f0fff0f0,0xee00ee00ee00ee,0xf0f00000f0f0000,0xf0f0f0f0f000f000,0xffff0f0fff000f00,0xffff00000000,0xffffffff33330000],[0xff00ff0000000000,0xaaa0aaa0aaa0aaa0,0xffccffccffccffcc,0xffaaffaaffaaffaa,0xf0f03333f0f0,0xffffff00ffccff00,0xffffffffff00f000,0xffffff00ffff0000,0xff00ff00ff0000,0xfffffffff0f0f0f0,0xaaaa0000aaaa0000,0xff00f0f0ff00f0f0,0xff00ffff00ff00,0xffffffff00aa00aa,0xff005500ff005500,0xffffffff00ff0000],[0xee00ee00ee00ee00,0x5050505050505050,0xf000f0f0f000f0f0,0xa0a0a0a0a0a0a0a0,0xfffff0f0,0xaaaa0000aaaa,0x2222222222222222,0xf0faf0faf0faf0fa,0x1f001f001f001f00,0xff00f000,0x5555555555550000,0x5555555555005500,0xf0f0f0f0fffff0f0,0xff00ff00000000,0x3300330033003300,0xeeeeee00eeeeee],[0xfa00fa00fa00fa00,0xaa00aaaaaa000000,0xff003300ff00,0xff0000ffff0000,0xff550000ff550000,0xf5f0f5f0f5f0f5f0,0xf444f444f444f444,0xcccccc00cccccc,0xf100f100f100f100,0xf5550000f5550000,0xaaaaaa00aaaaaa,0x3330333033303330,0x5550555055505550,0x5555000055550000,0xf0f00000f0f00000,0xfffff000ffccf000],[0xccccf0f0ccccf0f0,0xff55f050ff55f050,0xffff000000ff0000,0xaaaaaaaa,0xaaaaaaaa00000000,0x3030303030303030,0xfc00fc00fc00fc00,0xff0e0e0eff0e0e0e,0xffa0ffa0ffa0ffa0,0x5f005f005f005f00,0xffffccccffffcccc,0xcccccccc,0xfff0f000fff0f0,0xffffffffaa00aa00,0xff00ffaaff00ffaa,0x55005500ff00ff00],[0x3333333333330000,0xffff000000000000,0xfcfc0000fcfc0000,0xeecceecceecceecc,0xe00ff000e00ff00,0xa00ff000a00ff00,0xe4e4e4e4e4e4e4e4,0xf0fff000f0fff0,0xc0f0c0f0c0f0c0f0,0xffff00f0ffff00f0,0xf0a0f0a0f0a0f0a0,0xf00ff000f00ff00,0xffff0000ff00,0xaaf0fa00aaf0fa,0x3333303033333030,0xf000f000ff00ff00],[0xfff0fff0f0f0f0f0,0xfffff0f000000000,0xfafaf0f0fafaf0f0,0xffaaffaaff00ff00,0xf0f0f0f00000000,0xffcc0000ffcc0000,0xfcfc0000fcfc,0xfff000f0fff000f0,0xf1f10000f1f10000,0xfeeefeeefeeefeee,0x50f050f050f050f0,0xf050f050f050f050,0xf5f50000f5f50000,0xfff00000fff0000,0xa000a000a000a000,0xf0000000f0000000],[0xa0f0a0f0a0f0a0f0,0xf000ff00f000ff00,0xccc0ccc0ccc0ccc0,0xe000e000e000e000,0x55ff55f544cc0000,0xaaaaaaaa88880000,0xffffff00cccccc00,0xaaaa2222aaaa,0xaaaaaaaaaa00a000,0xffff0f0fffff0f00,0xfffff0f000ff00f0,0xfffff0f0ccccc0c0,0xff00,0xff000000,0xffff0000ffffff00,0xff00ff00ff00],[0xff000000ff00ff00,0xff00ffffff00ff00,0xffffff00ff00ff00,0xfafafafaf0f0f0f0,0xaaffaaaaaaffaaaa,0xfc00fc00fc00fc,0xbbb0bbb0bbb0bbb0,0xf0c0c0c0f0c0c0c,0xf0c0c0c0f0c0c0c0,0xff444444ff444444,0xffff0aaaffff0aaa,0xaaaaaaa0aaaaaaa,0xeae0eae0eae0eae0,0xf5a0f5a0f5a0f5a0,0xfff00000fff0,0xa0a0f0f0a0a0f0f0],[0xaa00ff00aa00ff00,0xf0c0f0c0f0c0f0c0,0xffaa0000ffaa0000,0xf0a0f0a0f0a0f0a,0xff0fff00ff0fff00,0xfff0ff00fff0ff00,0xf3f0f3f0f3f0f3f0,0xcceecceecceeccee,0xcececececececece,0xecececececececec,0xf0003300f000,0xff005500dd005500,0xffff5555cccc4444,0xccccffccccccffcc,0x5555555555000000,0xffff0f0fffff0000],[0xfffff0f0fffff000,0x33330000,0xaaaaaaaa00aa00aa,0xffffffff0000ff00,0x55ff000055ff0000,0xff0fff0fff00ff00,0xcf00cf00cf00cf00,0x2aa02aa02aa02aa,0xdd00dd00dd00dd00,0xf003f000f003f00,0xaa00aa00aa00aa0,0xcc00cc00cc00cc0,0xffcc0cccffcc0ccc,0xaee0aee0aee0aee,0x1b001b001b001b00,0xf5000000f500],[0x5544444455444444,0xffeeeeeeffeeeeee,0x550055005500550,0x5444544454445444,0xaeeeaeeeaeeeaeee,0xdcccdcccdcccdccc,0xafa0afa0afa0afa,0x44ee44ee44ee44ee,0xf1000000f1000000,0x5a5a5a5a5a5a5a5a,0xfa50fa50fa50fa50,0xf5000000f5000000,0xfa0afa0afa0afa0a,0xaaffaa00aaffaa,0xf5f5f0f0f5f5f0f0,0xffaaaaaaffaaaaaa],[0x3000300030003000,0x5000500050005000,0xceeeceeeceeeceee,0xf0c0f0c0f0c0f0c,0xaa0aaa0aaa0aaa0a,0xaafaaafaaafaaafa,0xaf00af00af00af00,0xe0eee0eee0eee0ee,0xff55ff00ff55ff00,0xf010f010f010f010,0xcfcfcccccfcfcccc,0xeeeecccceeeecccc,0xf0ff0000f0ff0000,0xff0aff0aff0aff0a,0xf3f3f0f0f3f3f0f0,0x5555444455554444],[0x3333f0f0,0xff0f0f00cc0000,0xaa00aa0a88000000,0xffffffffaa00aa0a,0xff000f00cc000f00,0x3333f0f03333f0f0,0xffff0000ffccff00,0xf0f00000f00,0xfffff0f0fff0f0f0,0xff55ff55ff550000,0xff00f0,0xf0f0f0f00000f0f0,0xffffffff0000aaaa,0xffffffff0f000f00,0xff00ff000000ff00,0xffffaaaaffff0000],[0xfffff0f0f0f0f0f0,0xff00ffff00000000,0xff0f0f0fff000000,0xffff0f00ffff0f00,0xffffaa00ffffaa00,0xffffffffff005500,0xffff5555ff005500,0xffffffff0a0a0a0a,0xffffffff0f0f0000,0xffffffffaaaa0000,0x8888888888888888,0x2a2a2a2a2a2a2a2a,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xdddd0000dddd0000,0xcccc0000cccc],[0xc0c0c0c0c0c0c0c,0xf2f2f2f2f2f2f2f2,0xcc00ff00cc00ff00,0xc0ccc000c0ccc0,0x330033003300330,0x4ee04ee04ee04ee,0xcec0cec0cec0cec,0xeee0ccc0eee0ccc,0xf1110000f1110000,0xffff0eeeffff0eee,0xfcc0ccc0fcc0ccc,0x5aaa5aaa5aaa5aaa,0xf0ccfcccf0ccfccc,0xff303330ff303330,0xf5a00000f5a00000,0xfaa0faa0faa0faa0],[0xe400e400e400e400,0xc0cccc00c0cccc,0xfafafa00fafafa,0xfcfcfc00fcfcfc,0x444044404440444,0xa0aff0a0a0aff0a,0xa2a0a2a0a2a0a2a,0xc444c444c444c444,0x4f4f44444f4f4444,0x50f000f050f000f0,0x55aa55aa55aa55aa,0x55f500f055f500f0,0x5f000f005f000f00,0x5f550f005f550f00,0x8aaa8aaa8aaa8aaa,0xa000f000a000f000],[0xaaa0fff0aaa0fff0,0xaaeeeeeeaaeeeeee,0xaaf0aaf0aaf0aaf0,0xf0505050f0505050,0xf050f000f050f000,0xf0aaf0aaf0aaf0aa,0xf0fafafaf0fafafa,0xf500f000f500f000,0xf555f000f555f000,0xff303030ff303030,0xff505050ff505050,0xff0a0a0aff0a0a0a,0xcceeeeeecceeeeee,0xe0e0eeeee0e0eeee,0xeccceccceccceccc,0xeee0eee0eee0eee0],[0xff110000ff110000,0xfcccccccfccccccc,0xbaaabaaabaaabaaa,0xfaaaaaaafaaaaaaa,0xfa00fa00fa00fa,0xff30ff30ff30ff30,0xff50ff50ff50ff50,0xfafa0000fafa,0xc0c0f0f0c0c0f0f0,0xaaaa8888aaaa8888,0xaaeeaaeeaaeeaaee,0xf0fcf0fcf0fcf0fc,0xfafa0000fafa0000,0xcc00cc00cc00cc,0xffffaaaaffffaaaa,0xaaffaafa88ff00f0],[0xff00ff0fcc000000,0xff00f0f0cc000000,0xfffff0f0cccc0000,0xff00fff0ff33fff0,0xff000fff000f00,0xff00f0ff00f000,0xcccccccccccc0000,0xffff00,0xff000f00,0x55555050ff55f050,0xaaaafafa00aaf0fa,0xff55f050,0xf000f0f000f00,0xffffffff00aaf0fa,0xf000f0f000f000,0xff000000ffff00],[0xff005500cc0044,0xaaaaaaaaaa00aa0a,0xff00f000fff0f0,0xffffffff00fff0f0,0x5050505050f0f0f0,0x5555555555ff0000,0x55555555ff000000,0xaaaa0a0aaa000a00,0xaaaaa0a0aa00a000,0xffff000000ffff00,0xffffff0000ffff00,0xf0f0f0f0ff00f000,0xfafaf0f0fa00f000,0xff000f0fff000f00,0xffffffffff00f0f0,0xff00fff0ff00f0f0],[0xffffffffff55f050,0xff005500cc004400,0xff005500,0x55550000ff550000,0xaaaaaaaaaaaa00aa,0xf0f0f0f0fff0f0f0,0xfafafafaf0faf0fa,0xfffff0f0f0fff0f0,0xff00ffaa,0xf00000f0f0,0xf00ff00ff00,0xaaaaff00ffaa,0xf0f03030f0f0,0xf0f0fffff0f0,0xf0fa0000f0fa,0xfafa0000f0f0],[0xfff00000f0f0,0xffffffff0000,0x33000033330000,0xf000f000f0f0f0,0xf000f0f00000f0f0,0xf0fff0f0fffff0f0,0xff00f0fffff0f0,0xffffff00ff0000,0xfff0f0f00ff0000,0x3333330033330000,0x33ff00ff33330000,0x3f3f0f0f33330000,0x55555050fffff0f0,0x55ff55ff55ff0000,0xaaaafafa0000f0f0,0xaaffaaaa00ff0000],[0xbbbbaaaa33330000,0xffffffff00aaaaaa,0xff000000ff000f00,0xff000a00ff000a00,0xff000f00ff000000,0xff00aa00ff000000,0xff00ff00aa000000,0xffaaaaaaff000000,0xffff00ffff000000,0xffffff0000ff0000,0xffffffff55ff0000,0xffffffffff550000,0xfff0fff0fff0f0f0,0xff00fff00000f0f0,0xfffff0f00000f0f0,0xfffffff0ff00ff00],[0xfffffff0fffff0f0,0xff33ff0033330000,0xffff00ffcccc00cc,0xfffff0f0fcfcf0f0,0xffffffff33333030,0xff0000,0xf000f00,0xaa00aa00,0xf0f0f0f0fff0fff0,0xfff0fff0,0xffffff00,0xffff0000f0f0,0xff00ff00f000f0,0xffffff00000000,0x3333330033333300,0x5500ff005500ff00],[0x55550000ffff0000,0xf0f00000ffff0000,0xff000000ffff0000,0xff00ff00f000f000,0xff00ff00ffffff00,0xffaaff00ffaaff00,0xffff0000f0f00000,0xffff00aaffff00aa,0xffff00ffffff0000,0xffff0a0affff0a0a,0xffffffffffffff00]]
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
def n0_d2_0 := decStates n0_I wBank 9 1 [3]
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
def n1_d3_0 := decStates n1_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3_0 : LevelN true n1_T 3 n1_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n1_P 2 [0x1e0]) n1_cfg (LevelN_nil true n1_T 2) rfl rfl (by decide +kernel)
def n1_d3 : List (List Nat) := n1_d3_0
theorem n1_l3 : LevelN true n1_T 3 n1_d3 := n1_l3_0
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 4 := lowSearch n1_B n1_l3 (by decide +kernel)

def n2_T : Nat := 0x1e1e1e1e1e1e1e1e
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := [(0x3333333333333333,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by
  simp only [n2_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n2_B n0_B n0_L (by decide +kernel)
def n2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t := mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,4,8,0x10]
def n2_QM : List Nat := [1,0x20,0x40,0x80]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 1 1 15 4 4 16 0x1111 0xffff n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_P : List (List Nat) := [[0]]
def n2_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n2_d3_0 := decStates n2_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_0 : LevelN true n2_T 3 n2_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n2_P 2 [0x2e0]) n2_cfg (LevelN_nil true n2_T 2) rfl rfl (by decide +kernel)
def n2_d3 : List (List Nat) := n2_d3_0
theorem n2_l3 : LevelN true n2_T 3 n2_d3 := n2_l3_0
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 := lowSearch n2_B n2_l3 (by decide +kernel)

def n3_T : Nat := 0x2828282828282828
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n3_B n0_B n0_L (by decide +kernel)
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t := mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [8,0x20]
def n3_QM : List Nat := [1,2,4,0x10,0x40,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 1 1 63 2 6 64 0x41 0xfff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_P : List (List Nat) := [[0]]
def n3_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n3_d3_0 := decStates n3_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n3_P 2 [0x1e0]) n3_cfg (LevelN_nil true n3_T 2) rfl rfl (by decide +kernel)
def n3_d3 : List (List Nat) := n3_d3_0
theorem n3_l3 : LevelN true n3_T 3 n3_d3 := n3_l3_0
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 4 := lowSearch n3_B n3_l3 (by decide +kernel)

def n4_T : Nat := 0x2c2c2c2c2c2c2c2c
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by
  simp only [n4_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n4_B n0_B n0_L (by decide +kernel)
def n4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t := mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [4,8,0x20]
def n4_QM : List Nat := [1,2,0x10,0x40,0x80]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 1 1 31 3 5 32 0x421 0x7fff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_P : List (List Nat) := [[0]]
def n4_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n4_d3_0 := decStates n4_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3_0 : LevelN true n4_T 3 n4_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n4_P 2 [0x1e0]) n4_cfg (LevelN_nil true n4_T 2) rfl rfl (by decide +kernel)
def n4_d3 : List (List Nat) := n4_d3_0
theorem n4_l3 : LevelN true n4_T 3 n4_d3 := n4_l3_0
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 4 := lowSearch n4_B n4_l3 (by decide +kernel)

def n5_T : Nat := 0x2e2e2e2e2e2e2e2e
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := []
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by simp [n5_Z]
def n5_C : List (Nat × List (Nat × Nat × Nat)) := []
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t := mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,4,8,0x20]
def n5_QM : List Nat := [1,0x10,0x40,0x80]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 0 0 15 4 4 16 0x1111 0xffff n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_P : List (List Nat) := [[0]]
def n5_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n5_d2_0 := decStates n5_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l2_0 : LevelN true n5_T 2 n5_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n5_P 0 []) n5_cfg (LevelN_nil true n5_T 1) rfl rfl (by decide +kernel)
def n5_d2 : List (List Nat) := n5_d2_0
theorem n5_l2 : LevelN true n5_T 2 n5_d2 := n5_l2_0
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 3 := lowSearch n5_B n5_l2 (by decide +kernel)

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
def n6_d3_0 := decStates n6_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n6_P 2 [0x2e0]) n6_cfg (LevelN_nil true n6_T 2) rfl rfl (by decide +kernel)
def n6_d3 : List (List Nat) := n6_d3_0
theorem n6_l3 : LevelN true n6_T 3 n6_d3 := n6_l3_0
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 := lowSearch n6_B n6_l3 (by decide +kernel)

def n7_T : Nat := 0x6e6e6e6e6e6e6e6e
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n7_B n0_B n0_L (by decide +kernel)
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t := mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,4,8,0x20,0x40]
def n7_QM : List Nat := [1,0x10,0x80]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 1 1 7 5 3 8 0x1249 0x7fff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_P : List (List Nat) := [[0]]
def n7_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n7_d3_0 := decStates n7_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3_0 : LevelN true n7_T 3 n7_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n7_P 2 [0x1e0]) n7_cfg (LevelN_nil true n7_T 2) rfl rfl (by decide +kernel)
def n7_d3 : List (List Nat) := n7_d3_0
theorem n7_l3 : LevelN true n7_T 3 n7_d3 := n7_l3_0
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 := lowSearch n7_B n7_l3 (by decide +kernel)

def n8_T : Nat := 0xacacacacacacacac
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t := mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [4,8,0x20,0x80]
def n8_QM : List Nat := [1,2,0x10,0x40]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 15 4 4 16 0x1111 0xffff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_P : List (List Nat) := [[0]]
def n8_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n8_d2_0 := decStates n8_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l2_0 : LevelN true n8_T 2 n8_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n8_P 0 []) n8_cfg (LevelN_nil true n8_T 1) rfl rfl (by decide +kernel)
def n8_d2 : List (List Nat) := n8_d2_0
theorem n8_l2 : LevelN true n8_T 2 n8_d2 := n8_l2_0
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 3 := lowSearch n8_B n8_l2 (by decide +kernel)

def n9_T : Nat := 0x2e002e002e002e
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t := mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,4,8,0x20]
def n9_QM : List Nat := [1,0x10,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_P : List (List Nat) := [[0]]
def n9_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n9_d3_0 := decStates n9_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3_0 : LevelN true n9_T 3 n9_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n9_P 0 []) n9_cfg (LevelN_nil true n9_T 2) rfl rfl (by decide +kernel)
def n9_d3 : List (List Nat) := n9_d3_0
theorem n9_l3 : LevelN true n9_T 3 n9_d3 := n9_l3_0
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 4 := lowSearch n9_B n9_l3 (by decide +kernel)

def n11_T : Nat := 0x2cc02cc02cc02cc
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by
  simp only [n11_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n11_B n4_B n4_L (by decide +kernel)
def n11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[]],[2,3,6,7,9],[0,1,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t := mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [4,8,0x40,0x80,0x200]
def n11_QM : List Nat := [1,2,0x10,0x20,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 1 1 2047 5 11 2048 0x100200400801 0x7fffffffffffff n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_P : List (List Nat) := [[0]]
def n11_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n11_d4_0 := decStates n11_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l4_0 : LevelN true n11_T 4 n11_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n11_P 2 [0xae0]) n11_cfg (LevelN_nil true n11_T 3) rfl rfl (by decide +kernel)
def n11_d4 : List (List Nat) := n11_d4_0
theorem n11_l4 : LevelN true n11_T 4 n11_d4 := n11_l4_0
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 5 := lowSearch n11_B n11_l4 (by decide +kernel)

def n12_T : Nat := 0x2ee02ee02ee02ee
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t := mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200]
def n12_QM : List Nat := [1,0x10,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_P : List (List Nat) := [[0]]
def n12_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n12_d3_0 := decStates n12_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_0 : LevelN true n12_T 3 n12_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n12_P 0 []) n12_cfg (LevelN_nil true n12_T 2) rfl rfl (by decide +kernel)
def n12_d3 : List (List Nat) := n12_d3_0
theorem n12_l3 : LevelN true n12_T 3 n12_d3 := n12_l3_0
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 4 := lowSearch n12_B n12_l3 (by decide +kernel)

def n14_T : Nat := 0x7a807a807a807a8
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := [(0x3333333333333333,4,[0,3,2],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xf0f0f0f0f0f0f0f,4,[3,0,1],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n14_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 2) n14_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n14_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 1) n14_B n2_B n2_L (by decide +kernel)
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[3,5,7,8,9,10],[0,1,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t := mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [8,0x20,0x80,0x100,0x200,0x400]
def n14_QM : List Nat := [1,2,4,0x10,0x40,0x800,0x1000,0x2000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_P : List (List Nat) := [[0,2,3,1]]
def n14_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n14_d5_0 := decStates n14_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l5_0 : LevelN true n14_T 5 n14_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n14_P 15 [0xe03001e21e1031e0,0x1e14]) n14_cfg (LevelN_nil true n14_T 4) rfl rfl (by decide +kernel)
def n14_d5 : List (List Nat) := n14_d5_0
theorem n14_l5 : LevelN true n14_T 5 n14_d5 := n14_l5_0
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 6 := lowSearch n14_B n14_l5 (by decide +kernel)

def n15_T : Nat := 0x8b808b808b808b8
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false),(0xff00ff00ff00ff,3,[0,2,1],false)]
set_option maxHeartbeats 0 in
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 1) n15_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n15_B n8_B n8_L (by decide +kernel)
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t := mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [8,0x10,0x20,0x80,0x800]
def n15_QM : List Nat := [1,2,4,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_P : List (List Nat) := [[3,0,1,2]]
def n15_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n15_d3_0 := decStates n15_I wBank 9 2 [0x2343c1117]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3_0 : LevelN true n15_T 3 n15_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n15_P 0 []) n15_cfg (LevelN_nil true n15_T 2) rfl rfl (by decide +kernel)
def n15_d3 : List (List Nat) := n15_d3_0
theorem n15_l3 : LevelN true n15_T 3 n15_d3 := n15_l3_0
def n15_x3 := toC16 n15_d3
set_option maxHeartbeats 0 in
theorem n15_len3 : 2 = n15_d3.length := by decide +kernel
def n15_d4_0 := decStates n15_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4_0 : LevelN true n15_T 4 n15_d4_0 := levelStep_fast (nl := 2) (nx := n15_x3) (decHints n15_P 4 [0x3210]) n15_cfg n15_l3 n15_len3 rfl (by decide +kernel)
def n15_d4 : List (List Nat) := n15_d4_0
theorem n15_l4 : LevelN true n15_T 4 n15_d4 := n15_l4_0
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 5 := lowSearch n15_B n15_l4 (by decide +kernel)

def n16_T : Nat := 0xae00ae00ae00ae0
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0x2222222222222222,3,[2,3],false)]
set_option maxHeartbeats 0 in
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 0) n16_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 2) n16_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 1) n16_B n0_B n0_L (by decide +kernel)
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[]],[5,6,7,9,11],[0,1,2,3,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t := mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [0x20,0x40,0x80,0x200,0x800]
def n16_QM : List Nat := [1,2,4,8,0x10,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_P : List (List Nat) := [[0,2,1,3,4,5,6]]
def n16_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n16_d3_0 := decStates n16_I wBank 9 3 [0x208f04c78181123]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3_0 : LevelN true n16_T 3 n16_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n16_P 0 []) n16_cfg (LevelN_nil true n16_T 2) rfl rfl (by decide +kernel)
def n16_d3 : List (List Nat) := n16_d3_0
theorem n16_l3 : LevelN true n16_T 3 n16_d3 := n16_l3_0
def n16_x3 := toC16 n16_d3
set_option maxHeartbeats 0 in
theorem n16_len3 : 3 = n16_d3.length := by decide +kernel
def n16_d4_0 := decStates n16_I wBank 9 4 [0x20f8087c183e111f,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4_0 : LevelN true n16_T 4 n16_d4_0 := levelStep_fast (nl := 3) (nx := n16_x3) (decHints n16_P 14 [0x20150241302320]) n16_cfg n16_l3 n16_len3 rfl (by decide +kernel)
def n16_d4 : List (List Nat) := n16_d4_0
theorem n16_l4 : LevelN true n16_T 4 n16_d4 := n16_l4_0
def n16_x4 := toC16 n16_d4
set_option maxHeartbeats 0 in
theorem n16_len4 : 4 = n16_d4.length := by decide +kernel
def n16_d5_0 := decStates n16_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l5_0 : LevelN true n16_T 5 n16_d5_0 := levelStep_fast (nl := 4) (nx := n16_x4) (decHints n16_P 21 [0x20022e05e1000200,0x4365000]) n16_cfg n16_l4 n16_len4 rfl (by decide +kernel)
def n16_d5 : List (List Nat) := n16_d5_0
theorem n16_l5 : LevelN true n16_T 5 n16_d5 := n16_l5_0
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 6 := lowSearch n16_B n16_l5 (by decide +kernel)

def n17_T : Nat := 0xaee0aee0aee0aee
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[]],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t := mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200,0x800]
def n17_QM : List Nat := [1,0x10,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_P : List (List Nat) := [[0]]
def n17_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n17_d3_0 := decStates n17_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n17_P 0 []) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_d3 : List (List Nat) := n17_d3_0
theorem n17_l3 : LevelN true n17_T 3 n17_d3 := n17_l3_0
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 4 := lowSearch n17_B n17_l3 (by decide +kernel)

def n19_T : Nat := 0x1afa1afa1afa1afa
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n19_B n1_B n1_L (by decide +kernel)
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t := mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x200,0x800,0x1000]
def n19_QM : List Nat := [1,4,0x100,0x400,0x2000,0x4000,0x8000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_P : List (List Nat) := [[0]]
def n19_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n19_d4_0 := decStates n19_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4_0 : LevelN true n19_T 4 n19_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n19_P 2 [0x5e0]) n19_cfg (LevelN_nil true n19_T 3) rfl rfl (by decide +kernel)
def n19_d4 : List (List Nat) := n19_d4_0
theorem n19_l4 : LevelN true n19_T 4 n19_d4 := n19_l4_0
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 5 := lowSearch n19_B n19_l4 (by decide +kernel)

def n20_T : Nat := 0x1efe1efe1efe1efe
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n20_B n2_B n2_L (by decide +kernel)
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[],[0]],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t := mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000]
def n20_QM : List Nat := [1,0x100,0x2000,0x4000,0x8000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_P : List (List Nat) := [[0]]
def n20_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n20_d4_0 := decStates n20_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l4_0 : LevelN true n20_T 4 n20_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n20_P 2 [0x4e0]) n20_cfg (LevelN_nil true n20_T 3) rfl rfl (by decide +kernel)
def n20_d4 : List (List Nat) := n20_d4_0
theorem n20_l4 : LevelN true n20_T 4 n20_d4 := n20_l4_0
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 5 := lowSearch n20_B n20_l4 (by decide +kernel)

def n21_T : Nat := 0x28a828a828a828a8
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,7,15)]
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n21_B n3_B n3_L (by decide +kernel)
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[],[1]],[3,5,7,11,13],[0,1,2,4,6,8,9,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t := mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [8,0x20,0x80,0x800,0x2000]
def n21_QM : List Nat := [1,2,4,0x10,0x40,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 1 1 2047 5 11 2048 0x100200400801 0x7fffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_P : List (List Nat) := [[0]]
def n21_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n21_d4_0 := decStates n21_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4_0 : LevelN true n21_T 4 n21_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n21_P 2 [0x7e0]) n21_cfg (LevelN_nil true n21_T 3) rfl rfl (by decide +kernel)
def n21_d4 : List (List Nat) := n21_d4_0
theorem n21_l4 : LevelN true n21_T 4 n21_d4 := n21_l4_0
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 5 := lowSearch n21_B n21_l4 (by decide +kernel)

def n22_T : Nat := 0x28ec28ec28ec28ec
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xaa00aa00aa00aa00,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 1) n22_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 4) n22_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 8) n22_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 9) n22_B n0_B n0_L (by decide +kernel)
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[]],[2,3,5,6,7,11,13],[0,1,4,8,9,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t := mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [4,8,0x20,0x40,0x80,0x800,0x2000]
def n22_QM : List Nat := [1,2,0x10,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_P : List (List Nat) := [[0,2,1,5,4,3,6]]
def n22_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n22_d3_0 := decStates n22_I wBank 9 2 [0x1ac2f1b1e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l3_0 : LevelN true n22_T 3 n22_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n22_P 0 []) n22_cfg (LevelN_nil true n22_T 2) rfl rfl (by decide +kernel)
def n22_d3 : List (List Nat) := n22_d3_0
theorem n22_l3 : LevelN true n22_T 3 n22_d3 := n22_l3_0
def n22_x3 := toC16 n22_d3
set_option maxHeartbeats 0 in
theorem n22_len3 : 2 = n22_d3.length := by decide +kernel
def n22_d4_0 := decStates n22_I wBank 9 3 [0x4745e383e751f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4_0 : LevelN true n22_T 4 n22_d4_0 := levelStep_fast (nl := 2) (nx := n22_x3) (decHints n22_P 8 [0x11554031]) n22_cfg n22_l3 n22_len3 rfl (by decide +kernel)
def n22_d4 : List (List Nat) := n22_d4_0
theorem n22_l4 : LevelN true n22_T 4 n22_d4 := n22_l4_0
def n22_x4 := toC16 n22_d4
set_option maxHeartbeats 0 in
theorem n22_len4 : 3 = n22_d4.length := by decide +kernel
def n22_d5_0 := decStates n22_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l5_0 : LevelN true n22_T 5 n22_d5_0 := levelStep_fast (nl := 3) (nx := n22_x4) (decHints n22_P 13 [0x2122e1614223be0]) n22_cfg n22_l4 n22_len4 rfl (by decide +kernel)
def n22_d5 : List (List Nat) := n22_d5_0
theorem n22_l5 : LevelN true n22_T 5 n22_d5 := n22_l5_0
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 6 := lowSearch n22_B n22_l5 (by decide +kernel)

def n23_T : Nat := 0x2ce02ce02ce02ce0
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[2,1,3],false),(0x4444444444444444,3,[2,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n23_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 1) n23_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 2) n23_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 8) n23_B n4_B n4_L (by decide +kernel)
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t := mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [0x20,0x40,0x80,0x400,0x800,0x2000]
def n23_QM : List Nat := [1,2,4,8,0x10,0x100,0x200,0x1000,0x4000,0x8000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_P : List (List Nat) := [[0,2,3,1]]
def n23_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n23_d5_0 := decStates n23_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_0 : LevelN true n23_T 5 n23_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n23_P 12 [0x1e27e11e035e0300]) n23_cfg (LevelN_nil true n23_T 4) rfl rfl (by decide +kernel)
def n23_d5 : List (List Nat) := n23_d5_0
theorem n23_l5 : LevelN true n23_T 5 n23_d5 := n23_l5_0
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 6 := lowSearch n23_B n23_l5 (by decide +kernel)

def n24_T : Nat := 0x2cec2cec2cec2cec
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n24_B n4_B n4_L (by decide +kernel)
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t := mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [4,8,0x20,0x40,0x80,0x400,0x800,0x2000]
def n24_QM : List Nat := [1,2,0x10,0x100,0x200,0x1000,0x4000,0x8000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_P : List (List Nat) := [[0]]
def n24_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n24_d4_0 := decStates n24_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4_0 : LevelN true n24_T 4 n24_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n24_P 2 [0x5e0]) n24_cfg (LevelN_nil true n24_T 3) rfl rfl (by decide +kernel)
def n24_d4 : List (List Nat) := n24_d4_0
theorem n24_l4 : LevelN true n24_T 4 n24_d4 := n24_l4_0
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 5 := lowSearch n24_B n24_l4 (by decide +kernel)

def n25_T : Nat := 0x2eee2eee2eee2eee
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n25_B n5_B n5_L (by decide +kernel)
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[],[2]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t := mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200,0x400,0x800,0x2000]
def n25_QM : List Nat := [1,0x10,0x100,0x1000,0x4000,0x8000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_P : List (List Nat) := [[0]]
def n25_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n25_d3_0 := decStates n25_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n25_P 1 [0]) n25_cfg (LevelN_nil true n25_T 2) rfl rfl (by decide +kernel)
def n25_d3 : List (List Nat) := n25_d3_0
theorem n25_l3 : LevelN true n25_T 3 n25_d3 := n25_l3_0
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 4 := lowSearch n25_B n25_l3 (by decide +kernel)

def n27_T : Nat := 0x88ba88ba88ba88ba
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := []
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by simp [n27_Z]
def n27_C : List (Nat × List (Nat × Nat × Nat)) := []
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t := mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [2,8,0x10,0x20,0x80,0x800,0x8000]
def n27_QM : List Nat := [1,4,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_P : List (List Nat) := [[0]]
def n27_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n27_d3_0 := decStates n27_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_0 : LevelN true n27_T 3 n27_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n27_P 0 []) n27_cfg (LevelN_nil true n27_T 2) rfl rfl (by decide +kernel)
def n27_d3 : List (List Nat) := n27_d3_0
theorem n27_l3 : LevelN true n27_T 3 n27_d3 := n27_l3_0
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 4 := lowSearch n27_B n27_l3 (by decide +kernel)

def n28_T : Nat := 0xa8eca8eca8eca8ec
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := []
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by simp [n28_Z]
def n28_C : List (Nat × List (Nat × Nat × Nat)) := []
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t := mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [4,8,0x20,0x40,0x80,0x800,0x2000,0x8000]
def n28_QM : List Nat := [1,2,0x10,0x100,0x200,0x400,0x1000,0x4000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_P : List (List Nat) := [[0]]
def n28_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n28_d3_0 := decStates n28_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3_0 : LevelN true n28_T 3 n28_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n28_P 0 []) n28_cfg (LevelN_nil true n28_T 2) rfl rfl (by decide +kernel)
def n28_d3 : List (List Nat) := n28_d3_0
theorem n28_l3 : LevelN true n28_T 3 n28_d3 := n28_l3_0
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 4 := lowSearch n28_B n28_l3 (by decide +kernel)

def n29_T : Nat := 0xeac8eac8eac8eac8
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := []
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by simp [n29_Z]
def n29_C : List (Nat × List (Nat × Nat × Nat)) := []
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[],[0,2]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t := mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [8,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n29_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x400,0x1000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_P : List (List Nat) := [[0]]
def n29_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n29_d3_0 := decStates n29_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_0 : LevelN true n29_T 3 n29_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n29_P 0 []) n29_cfg (LevelN_nil true n29_T 2) rfl rfl (by decide +kernel)
def n29_d3 : List (List Nat) := n29_d3_0
theorem n29_l3 : LevelN true n29_T 3 n29_d3 := n29_l3_0
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 4 := lowSearch n29_B n29_l3 (by decide +kernel)

def n30_T : Nat := 0xeaeceaeceaeceaec
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n30_B n8_B n8_L (by decide +kernel)
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[]],[2,3,5,6,7,9,11,13,14,15],[0,1,4,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t := mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [4,8,0x20,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n30_QM : List Nat := [1,2,0x10,0x100,0x400,0x1000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_P : List (List Nat) := [[0]]
def n30_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n30_d4_0 := decStates n30_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4_0 : LevelN true n30_T 4 n30_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n30_P 2 [0]) n30_cfg (LevelN_nil true n30_T 3) rfl rfl (by decide +kernel)
def n30_d4 : List (List Nat) := n30_d4_0
theorem n30_l4 : LevelN true n30_T 4 n30_d4 := n30_l4_0
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 5 := lowSearch n30_B n30_l4 (by decide +kernel)

def n32_T : Nat := 0x2eccc0002eccc0
def n32_R : List Nat := [0,1,2,3,4]
def n32_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,2,6),(3,2,10),(4,1,17)]
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0xff00ff00ff00ff,6,[0,1,4,2],false),(0xf0f0f0f0f0f0f0f,6,[1,0,4,3],false),(0x4444444444444444,4,[2,3,4],false),(0x8888888888888888,4,[2,3,4],false),(0xffff0000ffff0000,4,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0x44004400440044,3,[2,4],false),(0xf000f000f000f0,4,[0,1,4],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4],false),(0x55005500550055,4,[1,2,4],false),(0x505050505050505,4,[1,3,4],false)]
set_option maxHeartbeats 0 in
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 1) n32_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n16_B n16_L (by decide +kernel)
  · exact mkSlice (w := 2) n32_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 3) n32_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 16) n32_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 4) n32_B n11_B n11_L (by decide +kernel)
  · exact mkSlice (w := 2) n32_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 4) n32_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 5) n32_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n3_B n3_L (by decide +kernel)
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[]],[6,7,10,11,14,15,17,18,19,21],[0,1,2,3,4,5,8,9,12,13,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t := mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [0x40,0x80,0x400,0x800,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000]
def n32_QM : List Nat := [1,2,4,8,0x10,0x20,0x100,0x200,0x1000,0x2000,0x10000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 12 12 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_P : List (List Nat) := [[3,0,10,1,2,6,7,11,4,5,8,12,9,14,15,13],[16]]
def n32_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n32_d5_0 := decStates n32_I wBank 9 1 [0x23c3e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5_0 : LevelN true n32_T 5 n32_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n32_P 10 [0x1e200221e011]) n32_cfg (LevelN_nil true n32_T 4) rfl rfl (by decide +kernel)
def n32_d5 : List (List Nat) := n32_d5_0
theorem n32_l5 : LevelN true n32_T 5 n32_d5 := n32_l5_0
def n32_x5 := toC16 n32_d5
set_option maxHeartbeats 0 in
theorem n32_len5 : 1 = n32_d5.length := by decide +kernel
def n32_d6_0 := decStates n32_I wBank 9 5 [0xf8ac3e900ee3e3f,0xc87e4a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_0 : LevelN true n32_T 6 n32_d6_0 := levelStep_fast (nl := 1) (nx := n32_x5) (decHints n32_P 124 [0x6345540900011180,0x9600082e081e039,0x5444000500696600,0xe01b5e0a5e04e5a5,0xb5e025e01111ea5,0x29e01e21e73e2be0,0x21e73e2de0111000,0x2e0800100018101e,0x93e036634554098,0x1e6]) n32_cfg n32_l5 n32_len5 rfl (by decide +kernel)
def n32_d6 : List (List Nat) := n32_d6_0
theorem n32_l6 : LevelN true n32_T 6 n32_d6 := n32_l6_0
def n32_x6 := toC16 n32_d6
set_option maxHeartbeats 0 in
theorem n32_len6 : 5 = n32_d6.length := by decide +kernel
def n32_d7_0 := decStates n32_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_0 : LevelN true n32_T 7 n32_d7_0 := levelStep_fast (nl := 5) (nx := n32_x6) (decHints n32_P 27 [0x1e13b1136e12b1e1,0x300b05b1e344b1e4,0x1e31e43e]) n32_cfg n32_l6 n32_len6 rfl (by decide +kernel)
def n32_d7 : List (List Nat) := n32_d7_0
theorem n32_l7 : LevelN true n32_T 7 n32_d7 := n32_l7_0
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 8 := lowSearch n32_B n32_l7 (by decide +kernel)

def n33_T : Nat := 0x2effee002effee
def n33_R : List Nat := [0,1,2,3,4]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,18,22),(3,0,8),(4,6,22)]
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
def n33_Z : List SliceD := [(0x303030303030303,3,[0,3,4],false),(0xff00ff00ff00ff,4,[0,1,2,4],false),(0xffff0000ffff0000,4,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 0) n33_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n33_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 16) n33_B n9_B n9_L (by decide +kernel)
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[[]],[1,2,3,5,6,7,8,9,10,11,12,13,14,15,17,18,19,21],[0,4,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t := mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000]
def n33_QM : List Nat := [1,0x10,0x10000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 3 3 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_P : List (List Nat) := [[0,1,2]]
def n33_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n33_d5_0 := decStates n33_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5_0 : LevelN true n33_T 5 n33_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n33_P 12 [0x200101001100]) n33_cfg (LevelN_nil true n33_T 4) rfl rfl (by decide +kernel)
def n33_d5 : List (List Nat) := n33_d5_0
theorem n33_l5 : LevelN true n33_T 5 n33_d5 := n33_l5_0
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 6 := lowSearch n33_B n33_l5 (by decide +kernel)

def n34_T : Nat := 0x2a8eeec02a8eeec
def n34_R : List Nat := [0,1,2,3,4]
def n34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,2,18)]
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := [(0x3333333333333333,5,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0x2222222222222222,4,[2,3,4],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0x3333000033330000,4,[0,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0xf000f000f000f00,3,[0,1,4],false),(0xf0f00000f0f0000,4,[0,1,3],false),(0x2222000022220000,3,[2,3],false),(0xa0a0a0a0a0a0a0a,4,[1,3,4],false)]
set_option maxHeartbeats 0 in
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n34_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 1) n34_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 1) n34_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 0) n34_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 17) n34_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 16) n34_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 4) n34_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 8) n34_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 8) n34_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 16) n34_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 17) n34_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 1) n34_B n7_B n7_L (by decide +kernel)
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(3,[(0,1,3)]),(11,[])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[[]],[2,3,5,6,7,9,10,11,13,14,15,19,21,23,25],[0,1,4,8,12,16,17,18,20,22,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t := mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [4,8,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x80000,0x200000,0x800000,0x2000000]
def n34_QM : List Nat := [1,2,0x10,0x100,0x1000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 13 13 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_P : List (List Nat) := [[4,2,1,0,5,3,7,6,12,10,13,8,16,14,9,17],[18,15,19,11,22,21,20]]
def n34_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n34_d4_0 := decStates n34_I wBank 9 1 [0x2096a4b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4_0 : LevelN true n34_T 4 n34_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n34_P 0 []) n34_cfg (LevelN_nil true n34_T 3) rfl rfl (by decide +kernel)
def n34_d4 : List (List Nat) := n34_d4_0
theorem n34_l4 : LevelN true n34_T 4 n34_d4 := n34_l4_0
def n34_x4 := toC16 n34_d4
set_option maxHeartbeats 0 in
theorem n34_len4 : 1 = n34_d4.length := by decide +kernel
def n34_d5_0 := decStates n34_I wBank 9 7 [0x16cc81c238483856,0x16d2a2f320bc50b5,0x284112c5076]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l5_0 : LevelN true n34_T 5 n34_d5_0 := levelStep_fast (nl := 1) (nx := n34_x4) (decHints n34_P 54 [0x60b69061e16022,0x96991e090a990090,0x79497446999000b6,0xa7447448b99]) n34_cfg n34_l4 n34_len4 rfl (by decide +kernel)
def n34_d5 : List (List Nat) := n34_d5_0
theorem n34_l5 : LevelN true n34_T 5 n34_d5 := n34_l5_0
def n34_x5 := toC16 n34_d5
set_option maxHeartbeats 0 in
theorem n34_len5 : 7 = n34_d5.length := by decide +kernel
def n34_d6_0 := decStates n34_I wBank 9 10 [0xec0e3f0e0dc383f,0x486e121f9787e19,0x503b210fc003f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l6_0 : LevelN true n34_T 6 n34_d6_0 := levelStep_fast (nl := 7) (nx := n34_x5) (decHints n34_P 235 [0x62e0225775311326,0x3e1222a6222121b0,0x1e81e12a21e01e8,0xe07e18e211e22b2e,0x600577534430222,0x125200060b61e42e,0x5e1be21e087873e,0x43357753612211e,0x326443363331e140,0x62e21e0225775311,0xe12a21e01e83e12a,0x4e07e1be21e01e81,0x501e4343441e0202,0xe161e06003b3b757,0x3375756362e32122,0x33133400404b4644,0x5b33343e3533de13,0x5e47b476b7]) n34_cfg n34_l5 n34_len5 rfl (by decide +kernel)
def n34_d6 : List (List Nat) := n34_d6_0
theorem n34_l6 : LevelN true n34_T 6 n34_d6 := n34_l6_0
def n34_x6 := toC16 n34_d6
set_option maxHeartbeats 0 in
theorem n34_len6 : 10 = n34_d6.length := by decide +kernel
def n34_d7_0 := decStates n34_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7_0 : LevelN true n34_T 7 n34_d7_0 := levelStep_fast (nl := 10) (nx := n34_x6) (decHints n34_P 40 [0x27b5b21b52553123,0x35539b53202022ba,0xbb5e543034b3ab,0x6b]) n34_cfg n34_l6 n34_len6 rfl (by decide +kernel)
def n34_d7 : List (List Nat) := n34_d7_0
theorem n34_l7 : LevelN true n34_T 7 n34_d7 := n34_l7_0
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 8 := lowSearch n34_B n34_l7 (by decide +kernel)

def n35_T : Nat := 0x2ccfedc02ccfedc
def n35_R : List Nat := [0,1,2,3,4]
def n35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9),(4,4,20)]
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
def n35_Z : List SliceD := [(0x3333333333333333,5,[3,0,2,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0xa0a0a0a0a0a0a0a,4,[1,3,4],false),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0xf0f00000f0f0000,4,[0,1,3],false),(0x3300330033003300,3,[0,2,4],false),(0x5555555555555555,4,[1,2,3,4],false),(0x333300003333,3,[3,2,0],false),(0xf000f000f000f00,3,[0,1,4],false),(0xa0a0a0a0a0a0a0a0,3,[1,3,4],false)]
set_option maxHeartbeats 0 in
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n35_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 1) n35_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n24_B n24_L (by decide +kernel)
  · exact mkSlice (w := 1) n35_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 17) n35_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 16) n35_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 8) n35_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 8) n35_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 5) n35_B n5_B n5_L (by decide +kernel)
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(0,[(2,2,3)]),(0,[(0,0,1)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[]],[2,3,4,6,7,9,10,11,12,13,14,15,18,19,22,23,25],[0,1,5,8,16,17,20,21,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t := mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [4,8,0x10,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x2000000]
def n35_QM : List Nat := [1,2,0x20,0x100,0x10000,0x20000,0x100000,0x200000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 13 13 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_P : List (List Nat) := [[0,4,1,6,2,3,5,8,7,10,13,14,17,16,18,12],[15,9,11,27,25,21,20,22,23,24,31,19,26,28,29,30]]
def n35_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n35_d3_0 := decStates n35_I wBank 9 1 [0x35d2c4a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3_0 : LevelN true n35_T 3 n35_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n35_P 0 []) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_d3 : List (List Nat) := n35_d3_0
theorem n35_l3 : LevelN true n35_T 3 n35_d3 := n35_l3_0
def n35_x3 := toC16 n35_d3
set_option maxHeartbeats 0 in
theorem n35_len3 : 1 = n35_d3.length := by decide +kernel
def n35_d4_0 := decStates n35_I wBank 9 6 [0x1085096349d92c4b,0x1c450832c8a1ae5a,0x1085082349085076]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4_0 : LevelN true n35_T 4 n35_d4_0 := levelStep_fast (nl := 1) (nx := n35_x3) (decHints n35_P 4 [0xa66a]) n35_cfg n35_l3 n35_len3 rfl (by decide +kernel)
def n35_d4 : List (List Nat) := n35_d4_0
theorem n35_l4 : LevelN true n35_T 4 n35_d4 := n35_l4_0
def n35_x4 := toC16 n35_d4
set_option maxHeartbeats 0 in
theorem n35_len4 : 6 = n35_d4.length := by decide +kernel
def n35_d5_0 := decStates n35_I wBank 9 19 [0x178ac0c2f0a12c4b,0x48b7212b179b056,0x4887e411f0587c28,0xbcec3f418fdb03f,0x15c762e179905e82,0x20896283b16c723b,0x210a0b228]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l5_0 : LevelN true n35_T 5 n35_d5_0 := levelStep_fast (nl := 6) (nx := n35_x4) (decHints n35_P 77 [0xb9a7b0b66997b976,0xb080538333834b02,0x6767776977048222,0x45b53e38562e381,0xb6673b66991e7a1b,0x37000b3b4431]) n35_cfg n35_l4 n35_len4 rfl (by decide +kernel)
def n35_d5 : List (List Nat) := n35_d5_0
theorem n35_l5 : LevelN true n35_T 5 n35_d5 := n35_l5_0
def n35_x5 := toC16 n35_d5
set_option maxHeartbeats 0 in
theorem n35_len5 : 19 = n35_d5.length := by decide +kernel
def n35_d6_0 := decStates n35_I wBank 9 15 [0xfc183f038fc383f,0x1787e751d9587c56,0xfc503f090fc0a3f,0xa076141f9087e00,0x63e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l6_0 : LevelN true n35_T 6 n35_d6_0 := levelStep_fast (nl := 19) (nx := n35_x5) (decHints n35_P 424 [0x244558b584083028,0x222852829b182e12,0x303b132221e13353,0x1131144662c63403,0x522511133363113,0x50b561164443096b,0x5540200464434494,0x50020201e1ab8384,0x200021212828252,0xe071185b838582b5,0xe4311775150b535b,0x5e05e53e05e40401,0x70049340382281e6,0x11221370032e0311,0x14e0bb33746640,0x122455408cb02817,0xb51b12282225821e,0x2525455400114b4,0x494340006b40441e,0x1161eb69933db646,0x7070671e12121716,0x1e13111664647177,0x32e0fb6b02828003,0x3531173700943430,0x4303043252520c35,0x611611c634434344,0x56575351b59593e0,0x79333c4e0fb00400,0xbe020036677a664c,0x1e15e5be2]) n35_cfg n35_l5 n35_len5 rfl (by decide +kernel)
def n35_d6 : List (List Nat) := n35_d6_0
theorem n35_l6 : LevelN true n35_T 6 n35_d6 := n35_l6_0
def n35_x6 := toC16 n35_d6
set_option maxHeartbeats 0 in
theorem n35_len6 : 15 = n35_d6.length := by decide +kernel
def n35_d7_0 := decStates n35_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_0 : LevelN true n35_T 7 n35_d7_0 := levelStep_fast (nl := 15) (nx := n35_x6) (decHints n35_P 44 [0x2ab252401b2b8b20,0x3b401ccb021212a,0x5b49b4bb0100c0eb,0xb11db6414]) n35_cfg n35_l6 n35_len6 rfl (by decide +kernel)
def n35_d7 : List (List Nat) := n35_d7_0
theorem n35_l7 : LevelN true n35_T 7 n35_d7 := n35_l7_0
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 8 := lowSearch n35_B n35_l7 (by decide +kernel)

def n37_T : Nat := 0xae0fbe00ae0fbe0
def n37_R : List Nat := [0,1,2,3,4]
def n37_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,8,24)]
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
def n37_Z : List SliceD := [(0x3333333333333333,6,[0,3,2,4],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0x555500005555,3,[2,3,1],false),(0x5555555555555555,5,[2,1,3,4],false),(0x2222000022220000,3,[2,3],false),(0x2222222222222222,4,[2,3,4],false),(0xcccc0000cccc0000,4,[0,2,3],false),(0xffff0000ffff,5,[2,3,0,1],false),(0xcc00cc00cc00cc00,3,[0,2,4],false),(0x3030303030303030,3,[0,3,4],false),(0x5050505050505050,3,[1,3,4],false),(0x8888000088880000,3,[2,3],false)]
set_option maxHeartbeats 0 in
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n37_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 16) n37_B n16_B n16_L (by decide +kernel)
  · exact mkSlice (w := 0) n37_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 0) n37_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 17) n37_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 1) n37_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 18) n37_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n37_B n30_B n30_L (by decide +kernel)
  · exact mkSlice (w := 10) n37_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 4) n37_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 4) n37_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 19) n37_B n0_B n0_L (by decide +kernel)
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(1,[(0,2,3)]),(1,[(3,2,3)]),(9,[]),(0,[(0,1,3)]),(10,[]),(0,[(0,1,2)]),(3,[(2,2,3)]),(1,[(2,2,3),(3,2,3)]),(1,[(2,2,3)]),(1,[(1,2,3)]),(11,[]),(0,[(3,1,2)]),(3,[(0,0,1)]),(0,[(0,1,2),(2,0,4)]),(1,[(0,2,3),(2,0,4)]),(0,[(3,1,2),(2,3,4)]),(1,[(1,2,3),(0,0,4)])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[]],[5,6,7,8,9,11,12,13,14,15,21,22,23,25,27],[0,1,2,3,4,10,16,17,18,19,20,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t := mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [0x20,0x40,0x80,0x100,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def n37_QM : List Nat := [1,2,4,8,0x10,0x400,0x10000,0x20000,0x40000,0x80000,0x100000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 26 26 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_P : List (List Nat) := [[5,6,4,3,2,11,8,0,1,13,7,19,14,15,12,9],[10,20,22,17,21,18,27,37,116,26,29,32,28,33,38,39],[79,105,35,30,31,34,60,78,89,42,41,36,40,43,101,53],[23,87,120,122,121,158,46,51,177,179,54,108,69,77,75,84],[140,85,143,118,178,176,184,157,47,44,45,50,48,49,93,125],[52,59,57,55,180,67,68,139,70,155,96,76,82,80,153,86],[95,103,106,99,115,24,165,100,183,61,138,149,126,128,56,71],[72,166,170,174,81,74,83,148,102,113,117,119,130,129,131,94],[133,134,135,156,172,159,161,304,377,371,16,92,127,160,58,109],[164,167,88,91,90,145,98,104,144,107,64,62,136,137,141,171],[175,162,150,152,169,97,124,123,181,154,63,200,239,248,146,151],[168,66,142,114,112,111,65,147,173,110,132,209,210,236,237,402],[386,182,198,194,197,193,192,185,186,190,202,205,223,222,226,227],[235,240,242,243,244,73,163,247,208,187,228,245,306,224,405,195],[196,188,189,191,201,199,229,225,212,211,292,217,221,220,218,219],[232,231,230,270,249,246,266,259,268,277,278,238,25,297,388,414],[370,305,207,419,395,203,355,241,345,255,346]]
def n37_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n37_d2_0 := decStates n37_I wBank 9 1 [0x1a0981660]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l2_0 : LevelN true n37_T 2 n37_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n37_P 0 []) n37_cfg (LevelN_nil true n37_T 1) rfl rfl (by decide +kernel)
def n37_d2 : List (List Nat) := n37_d2_0
theorem n37_l2 : LevelN true n37_T 2 n37_d2 := n37_l2_0
def n37_x2 := toC16 n37_d2
set_option maxHeartbeats 0 in
theorem n37_len2 : 1 = n37_d2.length := by decide +kernel
def n37_d3_0 := decStates n37_I wBank 9 17 [0xc1680090981664,0x1c034841d1846802,0xbdb220308a4343a,0xc32681384d0a64,0x370264c6db68b077,0x1a04c8422869ba58,0x160ca262c0010c1a,0x12400036f1906826,0x52500a9c0ee15]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3_0 : LevelN true n37_T 3 n37_d3_0 := levelStep_fast (nl := 1) (nx := n37_x2) (decHints n37_P 2 [0xeeb]) n37_cfg n37_l2 n37_len2 rfl (by decide +kernel)
def n37_d3 : List (List Nat) := n37_d3_0
theorem n37_l3 : LevelN true n37_T 3 n37_d3 := n37_l3_0
def n37_x3 := toC16 n37_d3
set_option maxHeartbeats 0 in
theorem n37_len3 : 17 = n37_d3.length := by decide +kernel
def n37_d4_0 := decStates n37_I wBank 9 156 [0x4416811480dbe6c,0x1b04e13059b02e0c,0x18c4c0b26888260b,0x210460b2388c180b,0x10416660100c240b,0x816635b02c9a02,0xc166c3302c9a34,0x48c9a340182cd829,0x25cce4d4399c9a87,0x6874710d0647478,0xe8aa980d0e8d268,0x17cd229018e8e868,0x1a400242f9b0001a,0x545f360002a5f,0x9c26113c2142247,0x2dc4069178304069,0x84069700809a2f,0x809a2f5c080d22f,0x5d0e4d708809ab9,0x158c1252e08e4855,0x214cc237116846e2,0x6510024291c0413,0x1a84c192e000061a,0x1402a193c0002a19,0x368b400018543288,0x4cd8691384cd823,0x1e17427099b00027,0x1684c132e0504e13,0x4cb8e3099704613,0x394265c4404cb4e4,0x88d21336198265c,0x88265c00088266c,0x264265c5d088266c,0x17044bb2e09d765c,0x36cb2037317006dd,0x1a44e4d1189cb223,0x210d21a4212e4c3d,0x68b20342134061a,0x3a0344b73868b026,0x2a1a349dc344b,0xc34697400c3469,0xc347843068b077,0x17048262e49c7a29,0x989a15131642426,0x1344c3d000989b28,0x98b81d131725226,0x194000312031082a,0x3a0c33000440c,0x2544d17801b265,0x11c00232385c4659,0x8caa891191c6023,0x74465a0e88cac22,0x2a583180dbc5c,0x1402a5838800b047,0x160ca0001854b081,0x3a49c970b9340003,0xbc00b626cac7c00,0x1dc064d34054b277,0x134012c26b70044d,0x9a22349340066,0xa42a5a5e054b52d,0x1383a69270d1145a,0x180ac005e9397b2e,0x19a5e3e003a89c78,0x138601d27050001d,0x1e0f000151985c1d,0xa406153c00d7815,0xe605c1a00c2a78,0x686361410c5c,0xa406503a00d785c,0x80678328080678,0xcd8297580cd834,0x1b00065019b00029,0x1b1d8032e000c003,0xc05403360006803,0x132662e074cc5c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4_0 : LevelN true n37_T 4 n37_d4_0 := levelStep_fast (nl := 17) (nx := n37_x3) (decHints n37_P 84 [0xb7c2bbbbebbb2eb4,0x444211fb11c5102f,0xc2c2ec0ccb9c248c,0xc2692991c2c7cac9,0xfb7c2cb55fc0c62f,0x1d18c110d1eb4c3c,0xd2ec5ac2fc0c1090,0x22bbb4c3cec5cb1]) n37_cfg n37_l3 n37_len3 rfl (by decide +kernel)
def n37_d4 : List (List Nat) := n37_d4_0
theorem n37_l4 : LevelN true n37_T 4 n37_d4 := n37_l4_0
def n37_x4 := toC16 n37_d4
set_option maxHeartbeats 0 in
theorem n37_len4 : 156 = n37_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n37_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 156) (nx := n37_x4) hs n37_cfg n37_l4 n37_len4 rfl
def n37_d5_0 := decStates n37_I wBank 9 192 [0x8380b338a5be4f,0x441667060441663,0x2cce170882cda0c,0x1b80619059b02411,0x1b4260b27008260b,0x5c180b368084e0b,0x30166d010301667,0x2cda020b82cda03,0x2c9e9a0593c2817,0x2cd8020902cce79,0x2cce41059380612,0x2c9e9b0593c2802,0xd0164f1482c9e57,0x8166d0100c166d,0x2f89c1d0102cdc22,0xa8386e30070bc41,0x1a8dc00121a8dc00,0x3b45e007693c002a,0x44ce6d18046626d,0x19cda000619cda00,0x1782800339b40002,0x17406191d1f0323a,0x17c9e1a1d164343a,0x17c9a000197cda00,0xc32113e17c7a00,0x4c225e0104c227a,0x3022790109c2279,0x44ce0206044e617,0x19c600c0899c000c,0x15d16112ba241811,0x1b40417089e44611,0xc02e11368002e11,0x1e422574485c226d,0x13d80112bafc225b,0x44f4ee0896d3811,0x44f81d089783a02,0x16c000c101ac5403,0x1740017101b41820,0x16c0002101ac2e20,0x809eef1013c0420,0xc406d128809e2f,0xbc404d01880ba00,0x4c89e87178010e4f,0xa687c004cc9e00,0xc34193c2145e1d,0x54325a00144326e,0x228325e0000c326e,0x54327c21800326e,0x64f8030a864f003,0x1b004030c9f00650,0x4d8bd35178000619,0x9c267c1384cbac1,0x3c0265e1384cb802,0x1f0bc132f1d4265e,0x175e2132f0082e13,0x1b80537099f04413,0x413371a40413,0x2e8041337008265e,0x74265e0a008267a,0x178001327088265e,0x1f004f2099f08413,0x8804133e0080613,0xfc04bb2f088265c,0x2784e5d4e89cbae6,0x42736a7c4e5d,0x84e7c0a0084e79,0x68b60309068f01d,0x1a0345b000689e02,0x164001a25a60344b,0x1b404030d1e42a1a,0x1a0061a3c800061a,0xc34694c00c3469,0x17406262e8987e00,0x8c185b130f40426,0x5c186d001781867,0x30f80012030ce00,0x30b6a00616c0624,0x818670a830b688,0x1867000309e00,0x309e4200030ce43,0x254184f610309e30,0x54187912800186b,0x30ea0001830da03,0x30da22061744402,0x30ec2f061745e00,0x22cba1d061783a02,0xd165d0122cae17,0x1b400b727801864f,0x15c00f3278bc00b7,0x8c7e021196c0423,0x893a5d118ec4637,0xfc2a582d8753a5e,0x160ba030a960f258,0x209acb803]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5_0 : LevelN true n37_T 5 n37_d5_0 := n37_g5 (decHints n37_P 745 [0x69c66f4f222beb44,0xb4222b6bbe2f0cbb,0xb1cfb2e23c2b2222,0x8bb1c212b2b442b2,0xc2f2f2b22cb622b6,0x22b4222c0d2422b7,0x2b2b4462c3e22b4c,0xb3c48262b0cac6ac,0x8c12c2b220d2b4c2,0x55942b2b20b2fb0b,0x680b62c0f0b200b5,0x7fec222b2b222882,0x37bfc2403f24223,0xdb22dd0f42305f2,0x61e063d12d01bd6,0x6f0f1e0f602d610,0x11f01f11121e1600,0x121f4224cd112211,0x1e14212442417711,0x1f4d745d4d34231f,0x23f423f15f13fbb4,0x1f4240441f2f715f,0x4ffded2dd25f2045,0x44771f48461ff4ff,0x1e430bc442822bc4,0xd71f33fbc443b211,0x61dfc681281f35ff,0x91f1220b66e2f688,0x51fa1f2b2b447b,0x55055545f500f05,0x7f50005c1f2b1f2d,0x22d1f020b009b554,0x5072be1f0b0d1f2,0x3f059b255f9b09b0,0xf65f63f3253f2004,0x57f410f0dd243f73,0xe4b1f53f83f44422,0x27db0b03e242b221,0xbcc4d6d07b93ff1f,0x4d20f7b7ba3f02f7,0x12f912f6d01c30f,0x1b07bb3f50f7b40f,0xf7b40f022fdcc3f1,0xf42f267fa3f60f32,0xf02f75f27b6d030,0xe47bdc32f200b5c2,0xcdc0ccdc0b5d42b6,0x60f75f40fdc7b0bc,0x48395f85f30fb42f,0xa5f195f017b0b31f,0x557b0b52f20f30f2,0x66000d3f09929909,0xf01902477f101902,0x5f62f51511151162,0x121212162fc5f21b,0x91e170f92e051,0x243d09016c660905,0x99070f6cb1f24d5f,0x111955172fe0f3d0,0x82f72ff0f1299215,0x61272fe5f16c2b1f,0xb480373116111f12,0xf03de3f7b410737,0xf3f3d677b7cc6cc8,0x6a7f97f10f04f87f,0xd5307d429c8c92f6,0xd24909b89d8d8057,0x7418d041fd419d17,0x914f81f43b214103,0x70352f65c34f524f,0x5906f5f5f90c13f1,0x6641f6644fb7fa9f,0x909b64f054f1005,0x559526f00316f74f,0x66]) (by decide +kernel)
def n37_d5_1 := decStates n37_I wBank 9 192 [0x134006b26808d65d,0x5cda2e359745c6b,0x17428020b9e40002,0x5cdaa10b974a417,0x13428000b9b44a00,0x5c9ac40b9746017,0x82e7c6285cba2e,0x1ba703d01b9cb81d,0x1786051278002451,0x9345b9c8fc5251,0x1b804e32e801344f,0x50042439800a624,0xc0484f0a0004867,0x1f136242f0b8484f,0x624360080624,0x138046c2f001c04d,0x1b0bc2e36138006c,0x3a47d3b1fce87c2e,0x1e48e023c95e783f,0x17a7a3f001e49e00,0x278bc224f174053e,0x1b8c0532f4fc7e1d,0x16c28bf2d8005453,0x48bc005013c04a0,0x228245e0a848b415,0x54247801854247c,0x48d80201848f803,0x3d09e026015c0003,0x8825e51104b889,0xfc5c4127000824e,0x13e843f005049b40,0x3d89e027217460f5,0x13c04882dad87a00,0x288ba2e511340088,0x16d463f0aa8cb62e,0x5496000a93c0415,0x13cd20227bdc7e00,0x8ce000113d3802,0x89e300113c2800,0x254044f610089e64,0x15df0022b8b8044f,0x8b6c50115cf002,0xd0045b32808b6c6,0x94045b12800046b,0x5107e00a193df23f,0xfc008a27801364f,0x1824f002e09f45,0xfc014627800ae4f,0xa5d64f003189e68,0x5207e001493e8e3f,0xfc006027800ca4f,0xc0544f000d09eec,0x13e940027d24004f,0x52c5e780011d2e00,0x31c9a02639752e2f,0x9905d005309a00,0x17404f22e801904d,0x28cf2027297404fa,0x54ba03519740615,0xc2a7928054b250,0x54d20001854da02,0xdee5da68f40003,0x13404c92e80a9c5d,0x20c9a024197400c9,0x1b404fb2ed3c7a00,0x17404032e8000403,0xcbaa101974a403,0x260064d3400cbaf9,0x94000336800064d,0x136a003268c0064d,0x8ba224f9745c03,0x88046da8808ba66,0x88047511008ba00,0x46d4c808ba14,0x1706d17808ba2f,0x1340022269987a2f,0x2e47ae1001357200,0x17852032f00aa45e,0x8dd53011783a9f,0x8ec1d01178001d,0x178281d011e8281d,0x139d43e5e8f88629,0x140e978001d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5_1 : LevelN true n37_T 5 n37_d5_1 := n37_g5 (decHints n37_P 862 [0x19511103f1290b15,0x24413041f422c7f1,0x2fa2f46e2f2436f2,0x91f151245141244a,0x6d3f900077553330,0x99c0f24550026020,0x41e6e1f22f071b78,0x226a7f046f039966,0xd62221f22242256f,0x4424224222411227,0x522262206091133f,0xe488702c1f826229,0x850f00b06d7b1303,0xc1f0b284fad0b713,0x9b035540740066f,0xd26026009b00576f,0xf99bb2f396f686fa,0x62006090009b9bb9,0xf642c97f094f302,0x214001e244662249,0xe4ac563ad6656596,0x222832b4542b4663,0xf066322412224424,0x7c36f555005db093,0x37019b022592712f,0x64f621d1f2009b73,0xf612212126d1f221,0x1fc3f332f0371154,0x2142a1f50b32a1ff,0x2a2f6425f13f6a4f,0x64b4f21420640263,0xd394f0046f193005,0x2710421243473440,0x218407321425b214,0x3f407132b84d7f8b,0xf8b412256f338448,0xd490f710dd2212a0,0x464466f448ec621e,0x866f2f6881e42b44,0x11416440b2101308,0x1013011416440b21,0x142db030b1141112,0x7e3f9b071b3f0145,0x43f0199043f00db3,0x74f6961e060006,0x242e3f09b01e1611,0x61253f26c26f653f,0x111601f116f616c2,0xb9037141e1245577,0x440b21a6f0307130,0x1212150301141116,0x669696695557791,0xdb03092f142e7f13,0xb70f930db3041430,0xe124425515140bdd,0x14111244212c2f41,0x2114466644ed6441,0x41e51e1411124421,0xf91f285f0b11966,0xb9d242f0b7140b74,0x440bdbdc024f76d0,0xb14514271fb6f11,0xfd6f035fc6f6244,0x11219d621cbc7f04,0x4223b1e261f42122,0x2200141e1bc41224,0x7b47f70130242424,0x8d420b3000b5d00b,0xe6f00334f14f300b,0x4f20b222c0f2e1f2,0x4fa4f0ad0b0228da,0x2b]) (by decide +kernel)
def n37_d5_2 := decStates n37_I wBank 9 12 [0x170f02a2f10c685e,0x1f03a02019f00686,0x17052032e0a80403,0xcb86001970ca03,0x8f8001500cd834,0x1321d011f0441d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5_2 : LevelN true n37_T 5 n37_d5_2 := n37_g5 (decHints n37_P 104 [0x3366fad84fad86f,0xf5000f7f63f707,0x380f0257f02065f,0x63f45f55f531f04f,0xf335500d0f73f05f,0x1e050003c83febd7,0xe0256f553325546f,0x2a0f00553300f6f2,0x594f33596f5b2f1e,0x24cd2e24c90f0054,0x80fdc06d222a0f]) (by decide +kernel)
def n37_d5 : List (List Nat) := (n37_d5_0 ++ (n37_d5_1 ++ n37_d5_2))
theorem n37_l5 : LevelN true n37_T 5 n37_d5 := (LevelN_append n37_l5_0 (LevelN_append n37_l5_1 n37_l5_2))
def n37_x5 := toC16 n37_d5
set_option maxHeartbeats 0 in
theorem n37_len5 : 396 = n37_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n37_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 396) (nx := n37_x5) hs n37_cfg n37_l5 n37_len5 rfl
def n37_d6_0 := decStates n37_I wBank 9 192 [0x13c220b27870164f,0x2c9a0c0593c320b,0x48164f2982c9e17,0x134280b27808164f,0x70bc145f13c060b,0x384f01070be24,0x134006a278a8385e,0xc745d1d0fc0067,0x15c18112f864225f,0x44be0c0896c1811,0x144225f0b844ba3b,0x17cda112f890225f,0x44be120897ca611,0x3d4225f25044bef4,0x17c04112d808225f,0x449e2a0897cdc11,0xc0224f00044be00,0x449e111f8c0225f,0xc225d0a044ae89,0x5507e201f800404f,0x1cba0c0397d6a3f,0xc0e5d0101cbe17,0x13c04192f944325e,0x64bc030c9780019,0x8265f01864b843,0x9cba131f008265e,0x68ba1a1d8687e02,0x178185f01868b203,0x17c2e0c2e814185f,0x30be6d0617c480c,0x8185701030be03,0x13df80c2f9b8185f,0x30be000617c000c,0x16c183f21030be43,0x22c7e0306174280c,0x5c765d798fd863f,0x17c063b2e808765f,0x1589e022b17c049d,0x8ea5f013c0be00,0x13c045e2f800ea4f,0x1ac7a1435974005e,0x17404172e8080a5f,0x5cba000b934dc17,0x9e25f0a05cba00,0x13c04512f848a25e,0x14c485e4d0fc0051,0x17c002427808485f,0x1b0bc03121702824,0x17c046d2f9b07c14,0x93c5f3c8fc286d,0x178005327808a65f,0x17d403f5f8fc5453,0x48bc000913c0412,0xc245c21848bc03,0x1047c1420979803f,0x2207ef61f808945f,0x547ed61f851445d,0x8065f280fc2a3b,0x17c049f2f800064f,0x8be1d0117cdc02,0xa0045f11008be2a,0x17c00022f800044f,0x8be420117c8602,0x16c28022b8087e14,0xfd423f290fc2802,0x1b8bec11fa287e9b,0x3187e391f95c7e14,0xfd382f328fc523f,0xa89e341f9807eee,0xbc0028279d87e00,0x10c004f778009e00,0x13c8400278bc004f,0xbe140013c4a00,0x3107e3017bf47e14,0xfcc82fab0feaa3f,0xf8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_0 : LevelN true n37_T 6 n37_d6_0 := n37_g6 (decHints n37_P 4403 [0x1112b222b42bc2b2,0x2e2d0f2b11f2b222,0xe7f68b6bb2e22b2b,0x4b621122b222b68b,0x81c6fb6669c8c666,0x22b41e282813f2b2,0x1f2b62b2e21112b2,0x222b1e22b220c222,0x222bb0f0e5ba85b8,0xd3c4bcb6621122b,0x122121211c6fb6cb,0xde21113b22212122,0x2b4228280d8c1d4c,0xc2b62b2e21112b22,0x28282222b22b1e2e,0xb2221112b222b41e,0x22e0f1e2fc2b01f2,0xb89c2d2222b2222b,0x2b4ccdc4f0e4ba84,0x2bb2d2ac2c2b24d2,0x5bcb66127c2151f1,0x6dcf6ab6abcb66bd,0x622622b2f0f62b1d,0x6665b666bd161212,0x220c1e2121d4fbe1,0x63c66cd9e11e2e0f,0x25255fd5959a5ab6,0x3561e56515151255,0x3c9f3330b03ecf0,0x1df1bfcf26330933,0x4bb0630331df4b44,0xf43b241b51df1424,0xf442e2241df4741d,0xb032266446224433,0xe303791df0393330,0xdf14244233f081f1,0xf4841df43b241c51,0x435f44842822041d,0x1df1e24471f44224,0x2a0e3b23b223b2e1,0x424242424243b23b,0x6f06fb7ff5f4aa42,0x333173677703222f,0x881100f31df55670,0x1000667f000a168,0x36777031e160111e,0x2e100671df996063,0xe06a1f000c71df16,0x1e1611e0610fb1f4,0xf05f8b6b6420386f,0x22f55ce9f5bd9fa3,0xf12f55c08f540ffb,0x8f56f6f4f5595593,0x4f666cc665c66551,0x76b6b76b6484b1cf,0x175f4551b60f3003,0xf6b6b66f9f46d12,0x3003308c42fcc556,0xf060af20399928f2,0xf695f31f4806001d,0xdc66b64230300385,0x9c66b64203f11df,0x322366b64811df63,0x56021df23066b648,0x656b602f52f1af4b,0xf44f60f2e671b65c,0x848846665c20f630,0x1df2151df03b3f64,0x4f621124224f1f35,0x42f666dcf651df6c,0x4ab68b622f6606f6,0x46021df48b6b6488,0x66d688b6661af2e6,0x68b4866693f66e2f,0x551b6711730036b6,0xe65566b6a4688864,0x64b62112811df221,0xe612f6675f6a8b66,0x636e596675651,0x16499e4f66006336,0xff1f66bb71df4611,0x124224666992e6a3,0x2f72f8668a6c4421,0xaa00fac5fa62f448,0x38baa6f3d4a6c4,0x888b486584471173,0x8ba8b44c2fe5fa4a,0x38ba4a8b4b5fd3fa,0x22001b3367007300,0x31e26553e0a26888,0x81e11b7767117300,0x4b1655116b1a1688,0xaf55430037227b0f,0xb121422113b24112,0x334000232142c4f5,0x1411471df4941001,0x3111411244212d4f,0x3338f30333101df0,0x1bd51df2db093300,0xb6ff21df4b151df,0x41e51df1424400b3,0x444851df444223b2,0x41f80f4d41df464a,0xe42247d44db22444,0xf303037733373221,0xb050005001e3e81d,0xf3f5020200b00,0x33af30333280f67f,0x3004f1e033691df0,0x33c91df330027d3,0x8d9d3e3f91df2e3,0x2020a1f0c6f092f5,0x1f452545a3f5b6f0,0x4b01bf51df40c224,0xf70f364fc3fe21df,0xf26fc7f23f16f74,0xd5f7bf2f36f048f7,0x4f14f24f7b76f03f,0x945d5d49902f30f3,0x2fe32cc1f930f77f,0xf7b37f7bf7f997b0,0x902f950f47b5d454,0x4ac5d5da5f445d94,0xb1b158f1b1b121df,0x4f24f23f0ad0e6f1,0x2f22e1f556b20f01,0x737c84f520fc0f53,0xdf56500703331737,0x119e0a1588811941,0xe01b4f1e156525f0,0x9f2e166f56500013,0x51e155f14e01de0b,0xdf96900093770733,0x4e0871df192e1771,0xf1e0b2f9009092f5,0x165f1e196963fb1,0x57f9690b2f2e092f,0xf9e0a4f1e096f2e1,0x11772e173f12e010,0x57481521a0fd6f57,0x541151b555300375,0x3003300dddcc5559,0x5601df090fed91f5,0x21df005711703480,0x6588f978f6568f5d,0x595571b5cbd2f5c5,0x885ab55c5a8f998f,0x4884662112422455,0xfc8fddb8fc4fd2f,0xe8fa0fd8ff6f4af9,0x55b5b622f6d2fa6f,0xbb5f555af4884488,0x5b6afc8f441df035,0x30035b7afd8f1b17,0xe5948851b5557117,0x2e59755655bb0f61,0x930050335556656,0x4114e4f999a61df0,0xb8f61e98afed91e5,0x448558711730033c,0x5baaf9af4885b85a,0xa4aa5bb3f07fa5ba,0x335007007300345b,0x32f8f653e028851b,0x811b775117117300,0x57109f6511595118,0x1130037755ae0df5,0x15151125caf5baf5,0x451428b1b061df24,0x61df140001130038,0x51514571df464119,0x4daf814111411245,0x303e4f4b432feaf,0x12121d4f11217130,0x1244212112121212,0x58f701dfd81df112,0x1711b134f0b5faf7,0x111412171f7f0557,0x3b1616141451df12,0xf7171e163b13b111,0x1217154f0fafa31d,0x1521df1a41df1114,0xb113b60b3b121288,0x7559511a0f661113,0x1e5650b59550bf59,0x511512bf1bf56656,0xb9699559ae101011,0x4bf2e15653bf1e10,0x4f1b8471402122e1,0xb7881dff71df1b7e,0x64f305bf030e1b71,0x9f54114556b60f03,0x2727114c29f560f1,0xf46bf41122030322,0xd4f3b224511555aa,0xb2a81df3b23b23b2,0x24243b3b23b3b243,0x482f39f424242424,0x11222dd42f49f29f,0x34e2727c81df427,0x142245c2f541e203,0x7575795421212241,0x505030353321df55,0x451d49f56b1e519f,0x161df48f521517bf,0x3000b74f098bf31b,0x33533093300791df,0xb30993030259f0,0x2551df2422112229,0x9fdb2e2221df2624,0x3371171e32220b25,0x4917f1e348840650,0x305691df30fc69f4,0x79f003603330b033,0x27f8bfb31df30302,0xf221122289f00b30,0x424882f01df2f41d,0x271f2279f229bf22,0xdf2290f99f20b622,0xf99f89f0b0036f11,0xa1df007000702ab,0x6627f02fe0333000,0x359951e29bf2e2ed,0x561e5650b5505050,0x255df0dfef0df566,0x2565bf0df0cfe052,0x1df01e2cf0df2525,0x711df731dfbbf0e4,0xf050d01df5840130,0x1171e3841003d11d,0xbf1e348843305507,0xec401df4501dfdcc,0xf17f01bb61df50f4,0xe6f801df3901dfcb,0x831df03031bc61df,0x1df1424400b30cbf,0x1df63e4223b241d6,0x44401df501df4475,0x21e42279f424dbf2,0x101df0303330b032,0xbf0b01df333b91df,0x6bbf00700738832d,0x1df3e03883201df6,0x730032a2295fd0,0xbf3e028823653007,0x61df2f01df2291f8,0xf17fc31df03031be,0xdf142442d00b30eb,0xf4251df43b241f61,0x444fbf6422288469,0x20b0b4424624459f,0x3303350377333732,0x1df0202060606090,0xf33266000111df01,0xdf00ecf03033a91d,0xe0df330026330211,0xf1e302e32a1df339,0x60a4f90411df311d,0x224969ebf0202060,0x738834e0f22fbf44,0x32b000cf55bbf700,0x85f711df5e038828,0xdf550595922a2a2a,0x561e5650bf1e5911,0xfd1cf55c11df4566,0x45656562e500fe35,0xf451cf54565a11df,0x71df4f0f1cf6b11d,0xe0303013023231b1,0x9288200355370072,0xb6b103032221df9,0x188176571171170b,0x1521df11d6ffaf11,0x5505050911df5959,0x721df566561e5651,0x3035152255621df,0x1881117557111717,0x1e07537073001655,0x731370011df0f3f5,0x2cf000112e010030,0xa21df18816d0df66,0xe01b21df1e168f66,0x17e0111df00f3f7,0x66821df00010015e,0x1e1c21df2e15d0df,0x307313700737300,0x881006552cf00101,0x2cf1717301b1e161,0x11225fa21df046f0,0x12112680f2123b12,0xb21df11212121212,0x14155fb4f11c21df,0xf091df1116161d1f,0xf1b081df4f81df47,0x4b07fd3f8e1fe71d,0x931df48488421424,0x901df5bfd91df07f,0x4cf31b3cf00b070f,0x1bd5f0b586f00b30,0x29f5cf6b7190711b,0xc1f4891df191df24,0x981df181df122a5f,0x6f5f581df13b84f2,0xd31dfb0fd2f48846,0x424b4bd2f666cf3d,0x88458841b681df21,0x906304bd3fe31df4,0xf57137f04b431df6,0x11df9991df4b531d,0xd9f3bf1b56bf0dfa,0x4f4b631dfbd6cf56,0x70350f3048f031be,0x845566171b7158f1,0x1df594bc4f566548,0x6555381df5595939,0x9f61e508f5ec0df5,0x66689f677f491df1,0xe618f67cf5566c0f,0x71703032af471df3,0x446648845881b441,0x40303caf571df4ba,0xb84a556881b17174,0x344ba4a4ba554884,0x717c9f33392e391e,0xdf6948845001b331,0x4f3000300d0f241,0xb070211df004f000,0x8825331b2e070710,0xb031b12341df662,0x711170b0b0315f30,0x71b2e11b11b1111b,0x241641df66188157,0x53317175e3845b12,0xf741df58845001b6,0x6555171703035911,0x515ba58845881b54,0xe171571115030359,0x7657115a31df1151,0xf31a41df18818a15,0x338f333f91dfe81d,0x1717333af2e33af3,0xa4b41df33550601b,0x21fd41df488eb8,0x30530005000a1df,0xf00150707070091e,0x58a253653255b31d,0xe500fe32f41df588,0xdf52540b50b545a2,0x87fa4aa4505f5f21,0x50007070083831e0,0x5565c41df552531f,0x1a1df002a385833,0x81f300030b01df0,0x70710b07081f00,0xdf288200553631b0,0x2e32a1df531e2051,0x317173a91df53e35,0x8840650545c31df3,0x228cf2201f251df5,0x1233f235f2e2dbf2,0x1df2a7f242420b12,0x1b03031b12226205,0x671b161116711171,0x143b116188111557,0x1412613b2e13b121,0x1d4f12111616197f,0x22424242424243b2,0xa4121213b2a12121,0x222888b0f66c4f4a,0xcf21224222422424,0x22422462f413b229,0x1e2627d222482824,0x2341dfc8f6121226,0x1424bc261f22f8f2,0x14113b13b21143b1,0xfc5fa11161613b3b,0x8181211acf11541d,0xb13b1211460b3b12,0x1641dfd8f61e1613,0xa71df122121109f1,0xa1212aa24244439f,0xba44e8fd31df46c4,0x99f649f668686caa,0xcf0df6242b11df64,0xbf61213b6266b7f6,0x5f6ab6b0f6666cf4,0xb8b12562466e7f64,0x1b5517175e34884a,0x448868a466633060,0xdf4f9fa2f4b71df6,0x1e40af46428f4351,0xa2fa642e6a2f6a2f,0x844aa4e9f661af4a,0x17030344baf648a6,0x64646558681b5517,0x50303535148868a4,0x552e171571115510,0x18818a1516115757,0x7000309300099000,0x6005353991907070,0x9200fe328828a292,0x9331df4262626262,0x31e02826844a9496,0xf6731df070700838,0x336222600565141d,0x38828]) (by decide +kernel)
def n37_d6_1 := decStates n37_I wBank 9 31 [0xbd2a2f610bcf03f,0x505c5f0a0b89e2e,0xf4283f628fc4a3f,0x54bafa1eb207ac7,0x175923d01854b203,0x175f63d418f40650,0xc9a6e019740403,0x50065d0000cba00,0x887a2201174063d,0x8bc2f1e8bc004d,0x54032e0747c1d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_1 : LevelN true n37_T 6 n37_d6_1 := n37_g6 (decHints n37_P 899 [0x763e361e3b91df33,0x63350506831df171,0x48868a4646751df4,0x66431df00020afe0,0x3b2e1282282e26af,0x1df00fe124242424,0x5181182e17af6653,0x495547bf54d71df6,0x656562e51e4abf46,0x845a54565631df45,0x955c11df545948a6,0x1e5621df55df0df5,0x85ab56661e5652bf,0x581bf721dfef0df4,0xf1717030354595ab,0xba68585541e5e31d,0x3036bf65858a45a,0x4458586931df1717,0x535958868a464646,0x6515171757050303,0x358858a4566561e5,0xe30b5e30b3373373,0x1969fcf3e1001e11,0x7337331e1b51df2e,0x65d51df8e10009e3,0x1103e1e51df2e15,0x61dfde124242554,0x70731e1a2e1a1565,0x1df08d9d4e0739d3,0xd0df66bcf0009031,0x61df0b2f90001e18,0xe18af66661df1004,0xf2e08d1e01761df1,0x261df0b2f6e0411d,0x561df01e17d0df66,0x331e1861df1015e0,0x1e30b5e30b337337,0x69c61df5e1000111,0x73631e1d61df2e19,0x61e06c6f0007073,0x61df01e100699bcf,0x31e16061e0561df4,0x1e1003e19e373373,0xf61df2e1969e61df,0x7e19e37337331e1,0x1e1a2e1969171df0,0xc3f30d91df031b1b,0xcf27febfb6f4cf03,0x83fd7f94f03cf0b,0x4114996663f661df,0x3020312cd5cf9669,0x3e10101212442034,0x3b21441e149af464,0x2424241f48cf243b,0xf761df9bf242fbf4,0xcf14173f65f1861d,0x1df41616153f43f9,0x11b8f665cf472fa7,0x1211224030342121,0x941e10a9f4101011,0x543e141141144e5f,0x969609030393691e,0x61e96909090071df,0x741191d71df49669,0xfbe01e305e303377,0xdf1e1d4f2e1969e4,0xf16f0b4a1df0b801,0xb66ccf3cf0b76f03,0x1e71df88fa8f71b1,0xdfa8f66381dfeaf1,0x110111e0b51f181,0x8f6658f5e10b660b,0x40b41e1981dfae18,0xb19cf140b462e40b,0xdf400faaa4af0df0,0xf11781df4af66581,0x461160e3b111cc0d,0x1e10110112424242,0xe1a2e15af66681df,0xb4a1df0b07e1a6,0x44fe3f5a1df0b0ad,0x78f98f370f50f52f,0xf391dfdaf22f81df,0xd191df98f44f491d,0x2f991df48f04fe04,0x891df25e01e278f5,0x3336e070074e01e2,0x1df052525f1f54cf,0x1e28cf25e01a]) (by decide +kernel)
def n37_d6 : List (List Nat) := (n37_d6_0 ++ n37_d6_1)
theorem n37_l6 : LevelN true n37_T 6 n37_d6 := (LevelN_append n37_l6_0 n37_l6_1)
def n37_x6 := toC16 n37_d6
set_option maxHeartbeats 0 in
theorem n37_len6 : 223 = n37_d6.length := by decide +kernel
def n37_d7_0 := decStates n37_I wBank 9 29 [0xfc223f0e0fc162f,0xec7e0c1f8647e07,0xfcbc3f3a8fcac3f,0x907e511f85c7a05,0xfc243f298fcda3f,0x1b87e021f80c7e4a,0xfc002f140fc543f,0x507e421f90c7e00,0x63d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_0 : LevelN true n37_T 7 n37_d7_0 := levelStep_fast (nl := 223) (nx := n37_x6) (decHints n37_P 1835 [0x9c8c217c12acfbe8,0x1212122eb20c21c2,0x3371e3fbbbac2c12,0x38af333771e349f1,0x383881e3033e9f33,0xb6e31d5e38d0dfa3,0x2020606060901e3c,0xeb224c442249693c,0x676333f06035f364,0xf668fbc61f76161,0xf8688b1f8ba639f1,0x6d1f66bdafab7f67,0xfcdf0f06ffd01f6b,0x4d8b8b71f51f6681,0x1f66b66b2e66b66b,0xf11fd0fbd10f6bc6,0x6f6ff5f21f8b8be2,0x172340202346bb8b,0xc8faa4b8faa4721e,0x2f21cc12acf8a1e8,0x12121e8242424240,0x830f6620f1e81212,0xf9f13371e32e8a2e,0x33eaf333033771e3,0xafa3383881e388f3,0x35c7e340f12f3335,0xb05005004e3b3f3,0x45f0f522f20200b0,0x93541c2293f4525,0xf5751515753905,0x5ba568fc2f82f39f,0x5945fb5f5ad3f858,0xb9f1f96c9955952f,0x531f572f2e5a6f95,0xf5c2f82f44f55b,0x5f55b53d11fd0fbd,0x23530ffb5b5b62fc,0x511baf1a17534050,0xa55d0dfaa588877a,0x3f5192f158a8d8fa,0x15151e824242554e,0x8521f587f1e81515,0xccf731e71e8a3e8a,0x333033303330333,0x3777377703838333,0x9f3f9e71e305e303,0x11e032e180f2e196,0x116d0df1111e7173,0x717711818111b2f1,0x1010600b0500b77,0x7d77717715e71777,0x11e032e19d2e1565,0xb9f111a8f1117173,0x7717711818111777,0x1010600b00b00b7,0xf668d4e7177712e7,0x11e032e1c6f2e131,0x2111211121117873,0x2020277712e72111,0x13f77788e71e8020,0x771e8a2e8a844f66,0x3030303039e7ccf,0x3f52f01f34f15f03,0x8c2224f14fe3f222,0x33372e071e002f,0x800066f0007d0df0,0x3300330030032080,0xae0303003054f35c,0x1e274f2e29cd964f,0x4af00072e071e0,0x32080800033386f0,0x3026f3000336f000,0xae0303cb33003300,0xf2e2f1f51f50ff2f,0x72e0708881e2c1,0xbf00047f00098f0,0x3003003838ad000,0xe85e02e838030303,0xe8a8a6f4da5fd5f1,0x35bf13371e31e8a2,0x3333bf333033771e,0x6f5e3a383833337f,0xb009001e326f6e37,0xd9c3f20200b00b00,0x349c2203f442249f,0x771e3ae0df13371e,0x303316f333aaf333,0xc0fe1f333a383833,0x905e384f3354f6e3,0x32f20200b00b00b0,0xc22e6f44224981f9,0x1e359f1337388840,0x3323332333233377,0x101033e8be383823,0x8971f9b4f1e81010,0x34e731e71e8a2e,0x3030030e1f3012f3,0x1777177717773770,0x3f00177717771777,0xf00095fdc1e065f6,0x808010002d00057,0x173f2e1b5f6696f0,0xf1bf3f28f96f1b1e,0xc9fabf0d7f3c7f15,0xc3f0f7f6d42f360f,0x3ced32f64f22f83f,0x71bd5f4b4bb4ff2f,0x75f71b89f79f156f,0x1b7d1ba0f1b104f7,0x13f1b4b1b8d1b91f,0x5fc2f82fa1fbc61f,0x6fadb84b84ba46fe,0xf82fbc61fb0fd2fd,0xd90f87f4b4b94fc2,0x138f1220f2c4b4bd,0x24240234023423f2,0x11721172a2e82424,0x4888a2e812121212,0x4f8a8e7faa4cafaa,0x8a8a3e83de2fe8f9,0xf33000327f00031e,0x301d30032e03376,0xf3337e0700073e03,0x78f05252506f583,0x20080802000a9f00,0x5097771771e207f,0x101090900310031,0xa0f7e717717713e7,0x1a3f1119af2e1565,0x3b1e1f8f1118182e,0x3f24f3b80f0cf73f,0xcc0dfa74f93f07f0,0x3bc1f4c09fe6fafc,0x9fec0df3b9d3bf8f,0xc6f3b7cf3baec3b9,0xf6f08fdda43fd9fa,0x14f2117f1288862f,0x2424023402342424,0xfa11721212a2e8a8,0x83b81212117a720a,0xfa453fa2afaa4a2e,0x2e8a8c5ff5f18f90,0x3003003a6e8a1e8a,0xe03384f330b3f300,0xd3e0700077e03032,0x2a7f2e06af06c66e,0xf2001e209f23331e,0x777177008800804b,0x100310600b00b00b,0x7716e71770101003,0x172f6691f7771771,0x17771e197f2e17af,0x18811812bf4e17cf,0x9955934f5969f651,0x50525fa4f3950f96,0xa5f9ab970f77f093,0x7515755f756562e5,0xfd6f656541fb6f15,0x5f500f510f6b0fd2,0xfa1f65ab5e8f00fe,0x9f6acab608f18f10,0x880dab851bfa29f1,0x3040f327f03777a5,0x7bf030336f030c0f,0x9e0df005f85f06bf,0xf69f28f01010e0f0,0x17f92f1138f45fd1,0xcc7c110cf]) n37_cfg n37_l6 n37_len6 rfl (by decide +kernel)
def n37_d7 : List (List Nat) := n37_d7_0
theorem n37_l7 : LevelN true n37_T 7 n37_d7 := n37_l7_0
def n37_x7 := toC16 n37_d7
set_option maxHeartbeats 0 in
theorem n37_len7 : 29 = n37_d7.length := by decide +kernel
def n37_d8_0 := decStates n37_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l8_0 : LevelN true n37_T 8 n37_d8_0 := levelStep_fast (nl := 29) (nx := n37_x7) (decHints n37_P 44 [0xd0ffccb72cfde0f7,0x882d4cbbcdec3c8c,0x7c751f7ac711f71d,0xbd9c1c4df0f0d787,0xfbeb8821f01f0c88]) n37_cfg n37_l7 n37_len7 rfl (by decide +kernel)
def n37_d8 : List (List Nat) := n37_d8_0
theorem n37_l8 : LevelN true n37_T 8 n37_d8 := n37_l8_0
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 9 := lowSearch n37_B n37_l8 (by decide +kernel)

def n40_T : Nat := 0xeeeafcf8eeeafcf8
def n40_R : List Nat := [0,1,2,3,4]
def n40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10),(4,1,17)]
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
def n40_Z : List SliceD := [(0x5555555555555555,4,[1,2,3,4],false),(0x33003300330033,3,[0,2,4],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xff00ff00ff00ff,5,[0,2,1,4],false),(0x3300330033003300,3,[0,2,4],false)]
set_option maxHeartbeats 0 in
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n40_B n28_B n28_L (by decide +kernel)
  · exact mkSlice (w := 0) n40_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 0) n40_B n29_B n29_L (by decide +kernel)
  · exact mkSlice (w := 0) n40_B n30_B n30_L (by decide +kernel)
  · exact mkSlice (w := 8) n40_B n8_B n8_L (by decide +kernel)
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[[]],[3,4,5,6,7,10,11,12,13,14,15,17,19,21,22,23,25,26,27,29,30,31],[0,1,2,8,9,16,18,20,24,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t := mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [8,0x10,0x20,0x40,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n40_QM : List Nat := [1,2,4,0x100,0x200,0x10000,0x40000,0x100000,0x1000000,0x10000000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 5 5 1023 22 10 1024 0x40100401004010040100401004010040100401004010040100401 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_P : List (List Nat) := [[1,4,0,2,3,10,9,12,16,17,8,7,21,18,5,13],[20,15,14,6,11,19]]
def n40_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n40_d4_0 := decStates n40_I wBank 9 17 [0x5600a4b618deae2f,0x134500526bf80a4b,0x10cda56360dcf405,0x5649c7a7f939fe3e,0x5705f5b1bd686e7a,0xc9a010a14dfc3b,0x7a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4_0 : LevelN true n40_T 4 n40_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n40_P 2 [0x11]) n40_cfg (LevelN_nil true n40_T 3) rfl rfl (by decide +kernel)
def n40_d4 : List (List Nat) := n40_d4_0
theorem n40_l4 : LevelN true n40_T 4 n40_d4 := n40_l4_0
def n40_x4 := toC16 n40_d4
set_option maxHeartbeats 0 in
theorem n40_len4 : 17 = n40_d4.length := by decide +kernel
def n40_d5_0 := decStates n40_I wBank 9 14 [0xfc0a2f1d8feba37,0xa87e031f9b47e05,0xfcf43faf0fc503f,0x506e431b9e85e01]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l5_0 : LevelN true n40_T 5 n40_d5_0 := levelStep_fast (nl := 17) (nx := n40_x4) (decHints n40_P 83 [0x1010ba052e090008,0xb175013ab0100060,0x4b210163b2b01101,0x7b6b0101b5b105,0x1100720221100150,0x5b001100319b18b1,3]) n40_cfg n40_l4 n40_len4 rfl (by decide +kernel)
def n40_d5 : List (List Nat) := n40_d5_0
theorem n40_l5 : LevelN true n40_T 5 n40_d5 := n40_l5_0
def n40_x5 := toC16 n40_d5
set_option maxHeartbeats 0 in
theorem n40_len5 : 14 = n40_d5.length := by decide +kernel
def n40_d6_0 := decStates n40_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_0 : LevelN true n40_T 6 n40_d6_0 := levelStep_fast (nl := 14) (nx := n40_x5) (decHints n40_P 48 [0x2402942329b20252,0x3b00403070624b,0xb34032b400ba087b,0x40408b36]) n40_cfg n40_l5 n40_len5 rfl (by decide +kernel)
def n40_d6 : List (List Nat) := n40_d6_0
theorem n40_l6 : LevelN true n40_T 6 n40_d6 := n40_l6_0
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 7 := lowSearch n40_B n40_l6 (by decide +kernel)

def n41_T : Nat := 0x55ff550577ccf000
def n41_R : List Nat := [0,1,2,3,4,5]
def n41_E : List (Nat × Nat × Nat) := [(0,26,27),(1,16,18),(2,8,12),(3,4,12),(4,2,18),(5,0,32)]
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
def n41_Z : List SliceD := [(0x3333333333333333,9,[4,2,3,5,0],false),(0xf0f0f0f0f0f0f0f,8,[4,5,1,3,0],false),(0xaaaaaaaaaaaaaaaa,8,[2,4,1,5,3],false),(0xf0f0000,4,[1,3,0],false),(0xaaaaaaaa,6,[2,4,3,1],false),(0x88888888,4,[2,4,3],false),(0xcccccccccccccccc,8,[2,4,5,3,0],false),(0xa0a0a0a0a0a0a0a0,6,[4,1,5,3],false),(0xf0f00000,4,[1,3,0],false),(0xa0a0000,3,[1,3],false),(0x303000003030000,4,[3,5,0],false),(0x333300003333,5,[3,2,5,0],false),(0xcccc0000cccc,5,[3,2,5,0],false),(0xcc00cc00,3,[2,4,0],false),(0xaa00aa00,3,[2,4,1],false),(0x111100001111,3,[3,5,2],false),(0x330000003300,3,[2,5,0],false),(0xf000f000f000f,4,[4,5,1,0],false),(0x5555555555555555,7,[3,4,5,1,2],false),(0x444400004444,3,[3,5,2],false),(0xc0c0c0c0,4,[3,4,0],false),(0xff00ff00ff00ff00,6,[2,4,1,5,0],false),(0xcccccccc00000000,4,[0,3,2,4],true),(0x8080808080808080,4,[4,5,3],false),(0x303030303030303,6,[4,5,3,0],false),(0xcc000000cc00,3,[2,5,0],false),(0x55005500550055,4,[4,5,1,2],false),(0xa0a00000a0a00000,4,[5,1,3],false),(0x2222222222222222,6,[4,2,3,5],false),(0xa0a00000,3,[1,3],false),(0xf000f000f000f00,4,[4,5,1,0],false),(0xc0c0c0c000000000,3,[4,3,0],false),(0x3030303000000000,3,[4,3,0],false),(0x2020202020202020,4,[4,3,5],false),(0xc0c0c0c0c0c0c0c,4,[4,5,3,0],false),(0x1111111111111111,5,[3,5,4,2],false),(0x55555555,4,[3,4,1,2],false)]
set_option maxHeartbeats 0 in
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n41_B n37_B n37_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n34_B n34_L (by decide +kernel)
  · exact mkSlice (w := 1) n41_B n32_B n32_L (by decide +kernel)
  · exact mkSlice (w := 16) n41_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 1) n41_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 3) n41_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 2) n41_B n35_B n35_L (by decide +kernel)
  · exact mkSlice (w := 5) n41_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 20) n41_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 17) n41_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 16) n41_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 2) n41_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 10) n41_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 9) n41_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 8) n41_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n28_B n28_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n40_B n40_L (by decide +kernel)
  · exact mkSlice (w := 2) n41_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 6) n41_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 8) n41_B n33_B n33_L (by decide +kernel)
  · exact mkSlice (w := 34) n41_B n27_B n27_L (by decide +kernel)
  · exact mkSlice (w := 7) n41_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 10) n41_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n28_B n28_L (by decide +kernel)
  · exact mkSlice (w := 21) n41_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 1) n41_B n16_B n16_L (by decide +kernel)
  · exact mkSlice (w := 21) n41_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 8) n41_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 38) n41_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 36) n41_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 5) n41_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 2) n41_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n30_B n30_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n29_B n29_L (by decide +kernel)
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(0,[(3,0,3)]),(7,[]),(0,[(1,0,3)]),(8,[]),(9,[]),(10,[]),(6,[(3,1,2)]),(11,[]),(12,[]),(13,[]),(0,[(2,0,2),(1,0,3)]),(14,[]),(15,[]),(16,[]),(17,[]),(0,[(3,0,3),(0,0,2)]),(18,[(2,1,3)]),(0,[(1,0,3),(2,0,2),(2,5,6)]),(19,[]),(6,[(2,0,1)]),(0,[(3,0,1)]),(20,[]),(18,[(3,1,4)]),(6,[(1,0,1)]),(0,[(1,0,1)]),(0,[(3,0,3),(1,0,1)]),(18,[(1,1,4)]),(0,[(3,0,3),(1,2,5),(1,0,1)]),(1,[(0,0,3)]),(6,[(1,1,2)]),(2,[(2,1,2)]),(1,[(2,0,2)]),(0,[(3,0,3),(2,2,5)]),(0,[(1,2,3),(3,0,1)]),(0,[(2,2,3),(3,0,1)]),(21,[]),(18,[]),(0,[(3,0,3),(1,2,5)]),(0,[(2,0,3)]),(22,[]),(6,[(3,2,3)]),(1,[(3,1,3)]),(23,[]),(6,[(1,2,3)]),(1,[(1,1,3)]),(0,[(1,2,3),(0,4,5),(3,0,1)]),(6,[(1,2,3),(0,4,5)]),(1,[(1,1,3),(0,4,5)]),(1,[(1,1,2)]),(0,[(3,2,4),(3,0,1)]),(6,[(3,3,4)]),(1,[(3,3,4)]),(6,[(3,3,4),(1,2,5)]),(0,[(0,2,4),(3,0,1)]),(6,[(0,3,4)]),(1,[(0,3,4)]),(0,[(2,0,2),(1,3,5)]),(0,[(0,0,2),(1,3,5)]),(24,[]),(0,[(2,0,3),(1,1,5)]),(0,[(1,0,3),(3,2,5)]),(0,[(1,0,3),(0,2,5)]),(25,[]),(26,[]),(6,[(1,1,2),(0,3,5)]),(0,[(1,0,3),(0,2,5),(2,0,2)]),(1,[(2,0,3)]),(27,[]),(6,[(1,1,3),(1,1,2),(0,3,6)]),(0,[(1,0,3),(0,2,5),(0,3,4)]),(28,[(0,2,3)]),(28,[(3,2,3)]),(12,[(2,2,3)]),(2,[(2,1,4)]),(6,[(1,1,3),(1,1,2)]),(2,[(0,1,4)]),(2,[(2,0,1)]),(0,[(1,0,3),(0,3,4)]),(6,[(1,1,2),(3,4,5)]),(28,[]),(6,[(1,1,2),(0,4,5)]),(0,[(1,0,3),(0,4,5)]),(29,[]),(18,[(1,1,2)]),(0,[(0,0,3)]),(0,[(0,0,3),(2,2,5)]),(0,[(0,0,3),(1,2,5)]),(0,[(0,0,3),(1,2,5),(1,0,1)]),(0,[(1,0,1),(0,0,3)]),(0,[(0,0,3),(1,1,5)]),(0,[(1,2,3)]),(0,[(2,2,3),(3,2,3)]),(0,[(3,2,3)]),(0,[(1,2,3),(0,2,3),(2,5,6)]),(0,[(1,2,3),(1,0,1)]),(0,[(2,2,3)]),(30,[]),(31,[]),(0,[(2,2,3),(1,2,3)]),(32,[]),(0,[(2,2,3),(2,0,2)]),(0,[(2,2,3),(2,0,2),(1,0,1)]),(0,[(2,0,2),(2,4,5),(2,2,3)]),(0,[(2,2,3),(0,0,2)]),(0,[(2,2,3),(1,0,1)]),(6,[(3,2,3),(2,0,1)]),(0,[(0,0,3),(2,2,3)]),(0,[(1,2,3),(3,0,3),(2,5,6)]),(0,[(2,2,3),(3,2,4)]),(0,[(2,2,3),(0,2,4)]),(0,[(2,2,3),(2,0,5)]),(0,[(2,2,3),(2,4,5)]),(0,[(1,2,3),(3,0,5)]),(0,[(1,2,3),(1,0,1),(0,5,6)]),(0,[(1,2,3),(0,0,5)]),(18,[(1,0,2)]),(0,[(0,2,3),(1,2,3)]),(33,[]),(0,[(1,2,3),(3,1,5)]),(0,[(1,2,3),(0,1,5)]),(0,[(1,2,3),(0,4,5),(1,0,1)]),(0,[(1,2,3),(3,0,1),(2,5,6)]),(18,[(1,1,4),(0,0,5)]),(0,[(1,2,3),(3,4,5)]),(0,[(1,2,3),(0,4,5)]),(0,[(0,2,4),(1,2,3)]),(0,[(0,2,3)]),(1,[(2,0,3),(2,4,5)]),(0,[(0,2,3),(2,0,5)]),(0,[(0,2,3),(1,0,5)]),(24,[(0,1,2)]),(0,[(0,2,3),(1,1,5)]),(0,[(1,0,2)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(2,0,2),(3,0,2)]),(0,[(1,0,2),(0,0,2),(2,5,6)]),(1,[(2,0,3),(0,0,3)]),(0,[(2,0,2),(1,0,1)]),(0,[(2,0,2),(1,0,1),(3,2,6)]),(11,[(0,0,1)]),(0,[(2,0,2),(1,0,1),(0,2,6)]),(18,[(1,2,3)]),(0,[(2,0,2),(1,1,5)]),(0,[(2,0,2),(2,4,5)]),(0,[(3,0,2)]),(6,[(3,1,3)]),(6,[(1,1,3)]),(0,[(3,0,2),(0,0,3)]),(0,[(0,0,2),(1,0,2)]),(0,[(1,0,1),(1,0,2)]),(0,[(0,0,2),(1,3,5),(0,3,4)]),(0,[(0,0,2),(1,1,5)]),(0,[(3,1,3)]),(0,[(3,1,3),(2,2,5)]),(0,[(3,1,3),(1,2,5)]),(0,[(1,1,3)]),(0,[(2,0,1)]),(0,[(3,2,4),(1,0,1)]),(0,[(0,2,4),(1,0,1)]),(2,[(2,0,1),(2,4,5)]),(0,[(3,0,1),(3,2,4),(1,5,6)]),(0,[(1,0,1),(3,2,5)]),(0,[(1,0,1),(0,0,3),(3,2,5)]),(18,[(1,1,4),(3,0,5)]),(0,[(1,0,1),(0,2,5)]),(0,[(1,0,1),(0,0,3),(0,2,5)]),(34,[]),(0,[(1,0,1),(3,2,4),(2,5,6)]),(6,[(0,0,3),(1,1,5)]),(0,[(3,1,2)]),(0,[(1,1,2)]),(35,[]),(6,[(3,1,4)]),(6,[(3,1,4),(2,3,5)]),(0,[(3,3,4)]),(0,[(0,3,4)]),(0,[(0,3,4),(2,2,5)]),(0,[(0,3,4),(1,2,5)]),(0,[(0,3,4),(1,1,5)]),(0,[(3,0,4)]),(0,[(3,0,4),(2,2,5)]),(0,[(3,0,4),(1,2,5)]),(0,[(0,0,4)]),(0,[(0,0,4),(1,1,5)]),(0,[(3,2,4)]),(0,[(3,2,4),(1,3,5)]),(0,[(3,2,4),(1,1,5)]),(0,[(0,2,4)]),(0,[(0,2,4),(1,3,5)]),(36,[]),(0,[(3,1,4)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[]],[12,13,14,15,18,19,22,23,24,25,26,28,29,30,32,34,40,42,44,46,48,49,50,51,52,53,54,55,56,58,60,62],[0,1,2,3,4,5,6,7,8,9,10,11,16,17,20,21,27,31,33,35,36,37,38,39,41,43,45,47,57,59,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t := mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x100000000,0x400000000,0x10000000000,0x40000000000,0x100000000000,0x400000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x400000000000000,0x1000000000000000,0x4000000000000000]
def n41_QM : List Nat := [1,2,4,8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x10000,0x20000,0x100000,0x200000,0x8000000,0x80000000,0x200000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x20000000000,0x80000000000,0x200000000000,0x800000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 199 199 4294967295 32 32 4294967296 0x100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_P : List (List Nat) := [[3,11,10,14,5,16,12,20,1,2,49,6,4,19,0,38],[8,15,37,46,104,23,42,18,69,30,21,43,28,41,74,89],[31,60,35,25,40,73,27,70,52,36,103,29,51,26,56,147],[50,33,134,48,61,53,57,55,54,149,102,86,47,199,71,124],[208,65,111,13,83,200,207,214,209,179,80,62,210,221,227,82],[201,127,220,17,273,122,202,216,211,217,218,248,234,235,236,242],[120,268,58,205,212,213,215,224,223,225,233,251,144,285,294,286],[139,152,206,257,226,239,240,247,106,59,327,374,87,384,387,68],[219,254,249,222,258,229,232,237,241,252,245,269,289,412,386,266],[101,262,288,67,319,414,169,172,174,204,203,243,253,228,238,246],[256,325,330,304,309,423,259,339,264,265,267,345,346,291,272,279],[280,297,410,302,310,312,392,316,394,350,370,364,373,363,88,90],[181,413,63,64,9,230,231,255,377,378,383,299,300,361,165,166],[356,365,307,308,417,281,261,263,338,347,271,292,274,276,277,275],[293,290,282,295,296,301,306,305,366,311,372,315,320,324,331,332],[351,352,357,369,368,362,367,371,393,402,411,354,385,355,388,298],[391,396,420,180,7,244,250,318,389,390,381]]
def n41_d3_0 := decStates xRoots6 wBank 9 4 [0x2504200a404400d0,0x200152c04c80f92d,0x7c135f3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3_0 : LevelN true n41_T 3 n41_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n41_P 0 []) n41_cfg (LevelN_nil true n41_T 2) rfl rfl (by decide +kernel)
def n41_d3 : List (List Nat) := n41_d3_0
theorem n41_l3 : LevelN true n41_T 3 n41_d3 := n41_l3_0
def n41_x3 := toC16 n41_d3
set_option maxHeartbeats 0 in
theorem n41_len3 : 4 = n41_d3.length := by decide +kernel
def n41_d4_0 := decStates xRoots6 wBank 9 21 [0x443043e1b0440110,0x286f04910e10f820,0xa90108807d48083,0x8807e04083503e0,0x54a084403e018102,0x3243e4b041821f04,0x1f00a90d80f80602,0x2d4a8407c6a61330,0x28614c363303e012,0x760049a21f37824c,0x2021f009bc128087,0xd84c90f9140209,0x5e6487ec44b3243e,0x1f009]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4_0 : LevelN true n41_T 4 n41_d4_0 := levelStep_fast (nl := 4) (nx := n41_x3) (decHints n41_P 25 [0x1f20f19b777120f1,0x51f51f1a0f719b1b,0x717701a0f]) n41_cfg n41_l3 n41_len3 rfl (by decide +kernel)
def n41_d4 : List (List Nat) := n41_d4_0
theorem n41_l4 : LevelN true n41_T 4 n41_d4 := n41_l4_0
def n41_x4 := toC16 n41_d4
set_option maxHeartbeats 0 in
theorem n41_len4 : 21 = n41_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n41_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 21) (nx := n41_x4) hs n41_cfg n41_l4 n41_len4 rfl
def n41_d5_0 := decStates xRoots6 wBank 9 48 [0x82a2241b04164f2,0x61b04151121886c,0x4b28e5228054e74c,0x10083412ca4841a0,0x4c4443a4020d651d,0x221d20d04110e100,0x6106824887480608,0x6c6443a41a09221,0x1221924500910e90,0xe506824c47287c0,0x3412624841a1e31,0x6426c3e0f4619801,0x20f20dc141078132,0x21c036083c08c1b0,0x21b042401f0d820d,0x3e010d821100083,0x19020e104aa01079,0x1068834120838496,0x44020d042021f048,0x7078acd8265949b1,0x43c5a43037052e03,0xd9d0700d9700406,0x6c0f804366c0041a,0x56cc613b06a32309,0x643020041a9850c1,0x63c079b018020846,0x32cb5008341e7407,0x9394de0d049ca45,0x4506878e522834]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_0 : LevelN true n41_T 5 n41_d5_0 := n41_g5 (decHints n41_P 214 [0x11e07770777022b1,0xf7300a0f071101e7,0xd51f1e074d114dd5,0x1000377d5f004d4,0x70009ba0f070019b,0xe172e140f78b8b11,0x1114c11b1fe5f174,0x17172e1717171777,0x20f11711f5f82f71,0x71e100b0f02e6711,0x1070077000707700,0x73fc0f700070071e,0x771079b9b71e01,0xf8b8b119b077070,0x1711771e14711174,0x71e171d0f2b71e17,0xb92f11fcb11f11f1,0xa2f0217171e18b8,0xb40df]) (by decide +kernel)
def n41_d5_1 := decStates xRoots6 wBank 9 12 [0x106c10e90c2988d,0x3412908041acb3a4,0x28041a09484026f0,0x2712a43e01259924,0x34e900c181a7483,0xd324660d2a4026f,0x3100834c926804]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_1 : LevelN true n41_T 5 n41_d5_1 := n41_g5 (decHints n41_P 57 [0xf7b2f51f7130192f,0x1f031e01d1f017c1,0x10f1fb0f070050fe,0x4fd5f7009b12e71e,0xe077171107771e05,0x77071]) (by decide +kernel)
def n41_d5 : List (List Nat) := (n41_d5_0 ++ n41_d5_1)
theorem n41_l5 : LevelN true n41_T 5 n41_d5 := (LevelN_append n41_l5_0 n41_l5_1)
def n41_x5 := toC16 n41_d5
set_option maxHeartbeats 0 in
theorem n41_len5 : 60 = n41_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n41_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 60) (nx := n41_x5) hs n41_cfg n41_l5 n41_len5 rfl
def n41_d6_0 := decStates xRoots6 wBank 9 48 [0x1b041ecf41bd9caf,0x6cf10086c107b4c0,0x403c567b3e012083,0xf3d9f0010d9ecf,0x20b2798f6d05d8f,0x82c966082c97609,0x380c7d0581c063e8,0x32648d031760f0,0x20904018f30086c1,0x1300c6d8c8980637,0x2b031b27c0317601,0x6c0c7d5a40c5d810,0x62ec0216031f4010,0x40c4d9c40c5dda80,0x18ed1e818bb1e,0x565d8041a063a41a,0x21e41b04150fa38d,0x318820a86d86c105,0x41f072e862082a1a,0x8354e749154e5e,0x7037071564c07136,0x581c7503c0a0e3,0x60e3e03036071f41,0x1d20426838d90203,0x7680488548041a44,0x200d311da0106988,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_0 : LevelN true n41_T 6 n41_d6_0 := n41_g6 (decHints n41_P 258 [0x1176e15111511cc1,0x71e10600662e171,0x1554e173e155577e,0xb1e0109b10011151,0xb10020f3e020f109,0x700221e500551e09,0x6001e18b20007db7,0x71e01071e039b64f,0xf10009b0070df00,0x1f1a0f5e120f1112,0x1100a0f14e05e15,0x34b1f2b406f7e11e,0x1010011174f772b1,0x3113b1f2e1312b01,0x161f71be0f1f0131,0xe18c4e16b138e171,0x1db1e172e1dbdb1,0x2f7782f1e166110,0x73f92f31002e11e0,0xb0f070011f0d0f3,0x1fd5f1e15e0a2f03,0x1e12e03050fd5fd,0x4c0f0d5f02205fe,0xb2f]) (by decide +kernel)
def n41_d6_1 := decStates xRoots6 wBank 9 48 [0xd1f1920106988e9,0x309b1903d1876004,0x52e4020d0e1d24cb,0x11a5cdb51a5d8151,0x1b880ab265b89b02,0x3036101f43610174,0x39dc10021680e860,0x6081840e770d4c20,0x45a073b83036039d,0x3a18011681cea1a,0x12701ceb080105a,0x780e868043c073ac,0x4b817b6f1bc20040,0x4109806c0a083d19,0x240a083c4021b02,0x1b04260320d820f4,0x64090d820f2008c8,0x5821321880436084,0x206c107a40c021,0x1079010021b0426,0x3c8020f041e4010b,0x919020f100dc410,0x2410798c412083cc,0x6041764b04166460,0x48c082cc66082cc8,0x6a9c010589c0105c,0x809041e20418820,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_1 : LevelN true n41_T 6 n41_d6_1 := n41_g6 (decHints n41_P 436 [0x70082f37337112b,0x37c1f337372b09b7,0x5e11e037e03373f,0x171151034e01e31e,0x1117221e011e1f17,0x7016f17000113773,0x11771117001183f1,0x17111700661717,0x2b3e02073e1db1db,0xdfcb00021cb8c5e1,0x1f40df10cbf40,0x8c18c8c18c1000cb,0x13e0101102b002b1,0xc110200e8c00028c,0x1840df02cb8e0118,0xe151515116b400cc,0x1663e121f1717176,0x77114e06663e071e,0x775e184f17151717,0xf1754f1717711717,0xf71f117db77ee1c2,0x1151f20f1a0fdb20,0xb1db1156e1551515,0x174e1d2fa2e1aa1d,0x667ce17ae17ae171,0x26f0606662e0700,0x1009bdb011e073e,0x174e0719b1e2f00,0xb0014e071e093f06,0x71f17e072e07109,0xe19b4e019b15e09b,0x61e17e01e612f172,0xe01e621f2e17e01e,0x500025104fe01e15,0xdb1e1662e0200155,0xa4e01aaa000db2e0,0x600031f]) (by decide +kernel)
def n41_d6_2 := decStates xRoots6 wBank 9 48 [0xd041c20106820e9,0x7604188041088804,0x426c0a4c2743d722,0x4f859824f85d8049,0x28dcadb99f0bb04,0x56251b956181b95e,0x72b59a372b402372,0x4f807814567c0106,0x101e2b3e0640f15,0x1b029f038190ace9,0x14f81e03c0a7c004,0x52e4e2052e4020f0,0x51c7c0cc0a5c8f40,0x3a1f433471720107,0x6c0c0119c6e0606d,0x687a5b2e870322d9,0x602078b46e0ccb65,0x48bb0c5d89fba8f,0xd091d233091763d,0x6cfa008c8367c004,0x7010021b3e062010,0x4101a984ee1a984b,0x40a4163a91e162d,0x101a858ee04858b6,0x19e162b8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_2 : LevelN true n41_T 6 n41_d6_2 := n41_g6 (decHints n41_P 373 [0x737730022f172e1,0x2e71e11e094f070,0xf2e10007074e031f,0xa4f00031f01e7d2,0xdf000b0f6e01e100,0x1c000dbdb16e0aa0,0x9b000a4f1c2e010e,0x8f00040221e06600,0xd1e0114d00084e0a,0x6602660004d9e04,0x560157e0226b1cc0,0x8b75511775575115,0x55758b1e51177b8f,0x171771e275707275,0x17172e15155e112f,0x74b4b4e17663e1dc,0x3e06607007000660,0xe066004e17114b4b,0xdf8b1118c14b4b3,0x18b111cb2e18b1e9,0x1174417118b8b441,0x5e179e174e171171,0x40dfcbae020c40df,0xf2f0cb000e40dfd,0x32b2b311172b3e10,0x12b1171101101001,0x1e12b12b112b2b1e,0x1132f17b4f1711e7,0xa4e1aa111db3e171,0xfcb8cc4f972e122f,0xc3e16b135e136fa3,0xe136bcb2e13c2e13,0x1e152]) (by decide +kernel)
def n41_d6_3 := decStates xRoots6 wBank 9 48 [0x104858fa23858ae,0x402c5d00412163c8,0x31eddcbb1f858bc4,0x30211b1dc33bc17,0xc0106c6e0946c5d,0x209541f4095416c,0x683cbb0082550790,0x32079f033079763,0x3cb61c0c81e760f,0x9079f45c0797409,0x3cba008241e79004,0x1079743d07974250,0x2100f2e8660f2e95,0x20f01e7c3401e5d,0x383f079780d07978,0x20041e7c040080f3,0x6323a4703c191d20,0x1eef437de46f0092,0x24dbbe8f77c1eef6,0x12ed54092ec8c910,0x4b32324412698cc1,0x259763304966aa04,0x17f1ec7a4026efc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_3 : LevelN true n41_T 6 n41_d6_3 := n41_g6 (decHints n41_P 239 [0xe173e1180df175e1,0x9b2b2b12bb3f300f,0xb8c9b112b4c19b2b,0xb3f9b8b8c9b118b8,0x2b8b118b2b8b2b8c,0xdf1e2f2e19b2e19b,0x15172e1e2f3e1180,0x78b747771e1d4f17,0xdf17ae19b2e19b1e,0xb79b772e173e1180,0x777e1777db771119,0x19b79b772e19b79b,0x142f111754e155ae,0x14145e1dc1744171,0x4118b152e18b8b44,0xb4e19b9b11dc1dc4,0x7570772e142f9,0xe4f0602e6010007,0x887e093f072e033e,0x9b00817e0881e200,0x9b3e0119b6e01e1,0xe074e012b9e0112e,0xb]) (by decide +kernel)
def n41_d6_4 := decStates xRoots6 wBank 9 34 [0x2b548e0abc01c4bb,0x1620938172d01c1,0x1812f54c002b4127,0x341256835965eb3,0x5d06878ad06824a5,0x40083533430040f1,0x583034bd024249d0,0x48a01069da4d0693,0xc034ad081141a76,0x30041099a041893a,0x8341274834b8548,0x20d049c2ab049720,0x10e25caac125880,0x4500834e906894a9,0x107a5c828020d3a4,0x426804d9020ccb90,0x1062013640]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_4 : LevelN true n41_T 6 n41_d6_4 := n41_g6 (decHints n41_P 479 [0xe1074e071e01112b,0x65e05e100fe05e65,0x3f06b000202fe01e,0xe0f06f474f46b00c,0x21e021e02201e102,0xf4d00d5f0b0df2e0,0xda0df1e04dc0ff4,0x2e023e05e1000200,0xe04df5facf4d6e02,0x21e0221e0da0df3,0xf00b2f46f004400,0xe016b1a3f3002103,0x810df06b0336b54,0xb0051e1db18c1db0,0xb270df64f11db17d,0x44171183f1117000,0xdff4f2020071077,0x150df46f00b0dfe5,0x3008b1e0218b1004,0xb1e0551e01530440,0xc3f50031b3f153b3,0x1e32e039e05e13e0,0xf300105e100033e0,0xf03f4d2e07382fc8,0xf1e031f070004dc1,0xe01e1000da0df0d0,0xa1e01ea3e0ebeb1,0xcf4d1e012e05e100,0x11f3e031f04de5fb,0xe01e16e0da0df000,0xe0a2e01ea5e01e11,0x16fa11100111a11b,0x13131e2171a7111,0x2201e3000222022,0xb2023200220231e2,0xf37331712bb1f372,0x50df37392f333703,0x70070c8f33e50dfe,0x71e02e142f7109b,0x56f707673070700,0x11c74e0db01db73e,0x56f1c2e01c1c1e0,0x83f9b1002e19b700,0x1c1c1e011c661e1,0x661e094f1c2e]) (by decide +kernel)
def n41_d6 : List (List Nat) := ((n41_d6_0 ++ n41_d6_1) ++ (n41_d6_2 ++ (n41_d6_3 ++ n41_d6_4)))
theorem n41_l6 : LevelN true n41_T 6 n41_d6 := (LevelN_append (LevelN_append n41_l6_0 n41_l6_1) (LevelN_append n41_l6_2 (LevelN_append n41_l6_3 n41_l6_4)))
def n41_x6 := toC16 n41_d6
set_option maxHeartbeats 0 in
theorem n41_len6 : 226 = n41_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n41_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 226) (nx := n41_x6) hs n41_cfg n41_l6 n41_len6 rfl
def n41_d7_0 := decStates xRoots6 wBank 9 48 [0x73392b0af03ab0af,0x64030a2ec0208851,0x64f971a25cc2da25,0x2b4af572b4af0c1c,0x7f04964b7c10fe21,0x49e60104964fb2c8,0x47d804b25d804125,0x40e0e031f61c0701,0x7018f92e8380c6d,0xc7db481c063ec0a,0x6c140e031f672070,0x407018f9050380c6,0x40c7d80438063ec0,0x31f6080316e0103,0x5d008200c7980410,0x4ba0636c0a5d031,0x3260189f24018b70,0x42405031fa2b0317,0x2818dd000140c7e,0xc7c8040a063e414,0x31f7830317e01470,0x47d8580c5f004240,0x17c0f0317c016901,0x62df08062f85a06,0x240c5b938]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_0 : LevelN true n41_T 7 n41_d7_0 := n41_g7 (decHints n41_P 737 [0xe02510052e005f50,0xe12e021e0d8f5057,0x71e06776b11df172,0x19e07007710715f0,0x80006ebeb66d172e,0x32e1ae0752f0708,0x600301e3240df03,0x3032e112fe01e12e,0x3025f0301e360f0,0x12b2b114fe01e12e,0x2b3e1992b9199311,0x33e08bd8f08b0002,0x1032e03e8f030002,0x80083b0b0b3b199,0xaa61e14e08b09900,0x22e0209b7e020206,0xb0b3b1991009b3e0,0x8800080020283b0,0xff8f6e022e0208b,0xe06aa61e1b0f09b5,0xf3e01009b35f09b3,0x61e13e09b0d0f0b0,0x9b09b0880006ebeb,0x3e0d0f050f5e0100,0x11f1e1f030092f1,0x4b0078e032f0fb,0xf0073e01e136634b,0x71e02c1e070f70,0xf009b030084f12b1,0x7db84e07db1d1fe2,0xe01e7c2f7fc7779b,0xbcaa60db3e01e13,0xf00db01070df013e,0x12c2e0070df070d,0x60dffb21f1030d2f,0xe021e065561e100c,0x1f1050fae0251053,0x6aa61e10070c0f7,0x2f1071e0d0f09b1e,0x52e009f05ae0c0fa,0x2e019f0c1f000402,0x4455441b8e059e07,0xf002e50070002205,0x118b0022fbc1f5b2,0x1e200252002002e5,0x7b422025022f1f25,0x8b0233e08b57b07b,0x55775575553b2e0,0x1c077e01e136630,0x66eb1e072e02c01c,0x1c0009b7e01e1eb,0x402319042e09b3e,0x31152b09b2b10101,0x5531131113c51355,0xf11555d60df5cb15,0x12b115511111f21,0x8b5154454452b54f,0x5d3f58b555117441,0x461e14554d1f9b55,0x8b5e0208b7e064,0x208b7e068b8b61e1,0xe0fb6e011008b5e0,0x20206aa61e100fb5,0x9b3e022e0209bce0,0]) (by decide +kernel)
def n41_d7_1 := decStates xRoots6 wBank 9 48 [0x3f32018bf0f018b7,0x313f0c0313e38031,0x20627e1a0627da60,0x1f80c5b8600c4f9f,0x3b2e018bbc2818bb,0x3176390317657031,0x63ef0c062ed240,0x1e60104818fb0080,0x7d8940c5d8041206,0x3787031760139018,0x20000c7e82802063,0x23f0317a0d0317a0,0x100c6e924080637,0x63e42004031ba0a,0x3c585f6207f02004,0x5068b0ad268b09f0,0x166082a1763f1613,0xa2ec8f892ac1054,0x1caa7582a0e5d807,0x3c58fe0d5397a010,0x55e0e2ec0e0b071d,0xe038f9020f81c6c,0x1c75810380e3e40a,0x10038]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_1 : LevelN true n41_T 7 n41_d7_1 := n41_g7 (decHints n41_P 1028 [0x22e08b52e03b1e0,0x2314040008b051e,0xe0118b02d3f32e04,0x3b005054e057e054,0x52005222005056e0,0x52e252224c23b00,0x3b4052b442b552b0,0x58bfb9b8bd3f58b,0x33553008b8b2b2b4,0x9b8bd3f8b8b3b005,0x53e0110058b55fb,0xa32b112b0054e015,0x2e2720021e0223a,0x77e06aa61e102700,0x7e22e5112b0077e0,0x12b2252003e25525,0x2002002200655651,0x61e1025000202e25,0x4e272002001e26aa,0x7e22e5112b027000,0x2e02252003e25525,0xf09bf8f4e09be1f3,0x9bde06aa61e19bc0,0xc0f3e01009b35f0,0x6aa62b112b3e09b0,0x3e272002002200,0x112bfbd3f031e027,0x5220020020035535,0xb2e784e0250202e2,0x232e0779b70079b9,0xf63e0144193f08b0,0xe0308b3170df591d,0xf1e031f000201072,0xc0170df040070093,0x440b057e01e43e02,0x1142e0440050000b,0xc02000201c63e020,0x1c1c0021e020211,0x553b00551e024e02,0x1f5225db9b1b5445,0x14415500570055f,0xb051e064466b058e,0x8b52e01b040018b6,0xc02c1e08b005008b,0xbeb609b7e01e1002,0xc009b00011c015ce,0x1c4e031f1c2e01c1,0x80083b0b0b3b1991,0xc711717054e055e0,0xd11129f1e1ad414d,0x1411456e1441517d,0x5445111e3f41411,0x5f5e0100552e1010,0x5e00b00b3e032e02,0x34e027e041414141,0xb03fe033e01e,0x1e41e041411e00b,0xf4e0404664301fe,0x1e15e0d0f50f1e05,0x2e1000b8f2e0a4f,0x2fe0d0f00fe0a6a6,0x4f3e06aa6a8f2e10,0x1cfe013e01e1000b,0xe106fe01e65e05e1,0x52f70ffe06ebeb61,0x76761e02e1f2f71,0x36000103075e070,0x2b030031e11e045f,0xdf772b0220135e01,0xb01100b000b44e81,0x122f111311144312,0xe1e0f134413312f1,0x80083b0b0b3b1994,0xe038e0152e0992e0,0x3e031003000c4f32,0x7e063361e14e0808,0xb11e01e1318fe011,0x6b1c1c6b1e01e16,0x114b14be4f714b3e,0x1e1736631139f7,0xb101117111701101,0x1e1db2e101064fd,0xadb001142f1db010,0x3073e1db111dbdba,0x31e0a3f13115e0,0xfb1e06b060]) (by decide +kernel)
def n41_d7_2 := decStates xRoots6 wBank 9 48 [0x7924038bb31838ab,0x280a0e3e42405071,0x22d838fa3f838bb0,0x1c7c828240e3ec1,0x71f616071740409,0x1c7d03c1c5d0281e,0x71d62d071740a078,0x45dac01c5d884000,0x1760a20038db2703,0xe2ecfc0e2ec3c0e,0x481c5da4c1c5dac4,0x327838bb26838bb5,0x15618071767d0717,0xe2e41a0e2e48e0e,0x38d9050101c7c8fc,0x51ec1b8c2e420040,0x2cedc78f78e1ef1,0x768040e0b3ac0a07,0x807059dacd0382c,0x735016578dc16578,0x4af0782cbe0b02cb,0x3117a0d0595a7205,0x2af2ec0aaf2f41a,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_2 : LevelN true n41_T 7 n41_d7_2 := n41_g7 (decHints n41_P 1032 [0xe01e31e05e115fe0,0xfe01e61e14e08087,0x2e14b14b49f2b100,0x2e171116c2b16363,0xe17110110312b000,0x4b04b04b0055f702,0xf7163630007ccf70,0x80875e07002e136,0xe0117e06aa61e18e,0xe1dc711166f77e15,0x176f175e17111e71,0x1e1db4e101012b,0x1db118caa8c01101,0x12b17d16c3e18c2e,0x137d17d1713316b3,0xd131131172b1e31e,0x36b3133113e312b0,0x3f11111f71311313,0x1dd1171159f1131a,0xfc171dc71dddc12b,0xb7dcdc71e161fdd1,0xe712b0d171171172,0x7d4fdc136f711dc2,0xb2e1d1f7171171dc,0x9f7fc17dd7179b7d,0x111713e7db771116,0x4fe01007d1f1717,0x309fe01e65e05e1,0x808000300c4f037e,0x804fe01e63e14e0,0x709fe01e63e12e08,0x32f700072e017dcf,0x4e0808ecffb081e0,0xfb5e0fb8e01e61e1,0x37111710008083e0,0x8080806fe01e61e1,0x2e10d711100fcf70,0x7100080806fe01e6,0xfe076761e1dc7111,0x3636003e1080806,0x101e18183e100fe,0x17a6a61142f1db11,0x83e0710101e1010,0x636006b03001e108,0xd3e18181e139e073,0xfb1a6a62e1010dc0,0x83e02b101010101,0x3002e10db3f11008,0xe0fb0303636006b0,0x1e65e05e10afe038,0x1e0eb000eb310fe0,0x36e0301e35e05e1,0xe01e111fe0bc0300,0xe06be01e65e01e15,0x4fdb11db5a1dfdb7,0x8e0dbdb0db002e1d,0xe103fe0a6abcdb07,0xb8e01e16b11e0101,0xbc0bc6e06b3e02e6,0x5e15e0eb1e02ce0,0x300036e0301e35e,0xe12e08080afe060f,0x2e11dfe036365e05,0x1dfe01e65e01e10d,0xe01e65e01e10d2e1,0x16600306086f309f,0xf301100660200023,0x311e030360001079,0x306089f55e0300,0x11e03096f53e0251,0x306015550500025,0x80df60089f600101,0x1132e1317e032e0f,0x7172e13311001331,0x6e132e133116b311,0x4117471e135e1333,0x1141172e1dc714ad,0xe8f303000155e14,0xe0a90df003ce021e,0x37734e027e05e17,0x7442b000b90df3e,0x700b0b33733022,0xf3372b0170df700b,0xe372e37333c3f3f4,0x6f333c50dfc50df1,0xb47b7b40b440b334,0x440004027e04b004,0x11be063361e13e0,0xbe]) (by decide +kernel)
def n41_d7_3 := decStates xRoots6 wBank 9 48 [0x7c4e8587c5f6407b,0x617c04008f8d9068,0x263c915b9117c1e8,0x60385f8040a1c3e,0x5d1f870bd06870bd,0x10021c3e420040e1,0x30c1a8bf101a8bb0,0x64cbb468f6253517,0x202ec4200101d61e,0x1ced008200e79860,0x384100073b420050,0x4102d01cee3f81cb,0x580e771242c073f,0x2d039dc2d0397c10,0x480e75a3c0e5b840,0x72fc9200039de102,0x40e5b8240e5f9380,0xf01cbf8701caf04,0x201e039de1e0395e,0xd40e778d40e578,0x70f0395ecf0395e1,0x2bda6072bc8e072b,0x3b080e40e758600e,0xb3039]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_3 : LevelN true n41_T 7 n41_d7_3 := n41_g7 (decHints n41_P 1092 [0xe01e65e05e103fe0,0x116b3112b1cb106f,0x16b133e15152e133,0x141414e03b3be05e,0x1e002f4e027e0414,0x1300fe042e0301e3,0x1c7e01e11c15e01e,0x4718e002f1c2e01e,0x1dd11dc714ad4117,0x41141174511f2f11,0xfe01154e174f1771,0x65e041411e01e404,0x2003e40403fe0464,0xe01e40afe01e4000,0x111001e173663d,0x17170110d31df170,0x41008b024e17113d,0x12227017db92b0,0x7031700011377344,0x1714470011691df1,0xd174417771103f11,0x4400122250453e13,0x144451e404401001,0x2224c01db4414141,0x1db44db100144001,0x44db491df1db0001,0x3d4411db153e1db1,0x111001e1db113d1,0x1a6f1db099f1db00,0x1a111dbaebeba001,0x13821872e103fa5e,0x110100101106336,0xb019008b4e12b1e1,0x2027106336336b12,0xc2b02b9b030033c2,0x3c13c34c1e33c2b3,0x17dbdb72b112b113,0xfc16f1701017fc71,0xdf1710d2b12b171,0x7118a0df2e75e17a,0x18a0df764fdb1e4f,0x20002e192f717117,0xfb8e01e61e11e02,0x56f033e02000fb5e,0x94f11008082e0300,0x36006b03002e183f,0x2e10038e0fb03036,0x11df07071e6a9f17,0x601077000711e0f,0x2e0231669e0290df,0x52e0630600660203,0x30600052e0251000,0x2ab15112e052e06,0xb2e021cb8e052e05,0xcb3e0b6f06010c,0xf1334e133c113c40,0xcbb9f551df31e1c6,0xe133551153336b53,0x20206446ab12b41,0x5e01011022e02b3e,0x2b9f12e02b00d6f,0x6f060111020c9f2e,0xd9f1511000cc5e0e,0x14e056e050020200,0x600032e02c6f131,0xab1000800053e06b,0x802cc10345f0902,0xe104d313f02490df,0x20201e6451df14d2,0xdf0601022e04d3e0,0xd0013f3e022e0490,0x4e0e8f0302312e04,0x840df0002cc11e03,0x1e50003fbf6f025,0x55331e0fbfb552e,0x25840df62fcbcc0,0x1df351e033663300,0x330500336b53cb40,0xc9f1b9f002551df1,0x651df15113536bcb,0x51e028e051e0202,0x50002ab15112e,0x15444112e057e015,0x3e020206446751df,0x50002514e05ae05,0x33001e3003055e05,0x336b53cb65f2b530,0x22233e01e3055500,0x4112225201e26b23,0xe020205445ab1544,0x2e055e0152e053]) (by decide +kernel)
def n41_d7_4 := decStates xRoots6 wBank 9 48 [0x9039e6010481cfb,0x40e75a400e5d804,0x4039da3f0397a100,0x4ee080100e668400,0x2ac0a632b420b403,0x4655e54c655e50c6,0x2820b502820bd009,0x2083c40205041f20,0x20fa0d820b60081,0x5b80436083c8021b,0x20f318820b700020,0x2cc12082ec02000,0xf318804107d8241,0x2802083cc620104,0x7902020b502020bd,0x1002083c40801041,0x5e814905ee587b0,0x120be2d120be4012,0x1241761e2417e2d,0x40084837408482f4,0x3d804f85d9305f0,0x1bc6e3f8006e579f,0xcb8fe371dc6e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_4 : LevelN true n41_T 7 n41_d7_4 := n41_g7 (decHints n41_P 1454 [0x3490df7c08851df1,0x7f14d2e113f704d0,0xe07c04d04d001e60,0xd3e0490df0610011,0x111e013f00070004,0x2000544517f15444,0x314e058e051e020,0x61e0d6f010300030,0xe0f6f1e0306006b0,0x2020e9f13444114,0xe031e046642e033e,0x352e025160600034,0x6e01501100555000,0xb16b131e06005055,0xb30006b026b206b6,0x220391df0e6b5356,0x16b1516b6b1518c0,0x200200b6f100e6f,0xb50062f1e51e0202,0x44111313330081f6,0x11153e16b134e13,0x1e401fe03b003b00,0x1e47e01e4000200,0x7e01e11e01e113fe,0xe11e01e115fe01e3,0x5e117fe01e37e01,0xb660b08fe01e35e,0x2024bab150e7b11,0x6022e04b4b0004b0,0x69e023e01e10002e,0xe18e0200f9f2e11e,0x1e611fe061e02001,0xb4b000a31df172e1,0x27f0602e62e0704,0x68e091f071e01e10,0xe091f2e037f2e11e,0xfe00af0600601e12,0x7d155ba11e51110d,0x1aa1755715517115,0xf717511cbcb17117,0xf547f51f9f5111a,0xd15b1117d15b111a,0x5b77117111e75e17,0x4e71175b17e41df1,0x12af5b771177dbdb,0xa4f5b5b71a2f7117,0x5b2af5b7112e7111,0x5b71177aa7173af1,0x1ba0df611df15b11,0xa115b737f7114af7,0xb7d1151f757fa15b,0x20711a8f15b3e15,0x23e01e61e100051e,0x2512e050013f5e02,0xaf05001e10005000,0x58e0223e05656005,0x1e61e10700070071,0x13f3e0ac07073e0,0x15b3e0800715b170,0x5f1e07db77767617,0x170c0f70700750f7,0x67762af5b115b15b,0x723f0071e07000,0x10100115b15b1a16,0xf600c11df6a6a601,0x1e070b1f633fa091,0xe0d0fb0f6af43f07,0x723fdb070e41df12,0x3f3af150f0b8f2e0,0x1c1e01e100070002,0xb4f9e0a6a60067f0,0x771700d0f9b2e0,0x63e02e17af716e07,0x1172e015f76e0767,0x57e02020ed15444,0x51e150b0b51e077f,0x162e01e59e023e01,0x5af6e020047f2e,0xcfe01e1a19e01e50,0x3e0f41df1db2e160,0xa1e08a1df0db00db,0xdb1e01a1e1aebeb,0x8afa2e01ea4e033f,0x33f2e057f2e164e0,0x19e01ea00067f000,0x1fe09afa8e01e1a,0x5e12e0800801fe06,0x660b08fe01e1c5e0,0xe04b004b17b7b10b,0x10b660b8e0666027,0x691199e066be0144,0x614119e011be0644,0xdb5be01102be0644,0x10afe01e61e11e02,0xb50006b058e0144,0x44163e055e01550b,0xb44db2e06b053e01,0x1e0db57e01db0dbd,0x41b0085f0db1e0db,0xbcf22c8f0544554,0xb02201e450070055,0x4545022040014541,0x202009f400460df7,0xe15007032f019f00,0x8800381e0801e61,0x6003060010012e03,0x87f0aaf32e06b0,0x3362b112b3e0ac07,0x380803acac70006,0x712b13160fcf21df,0x363636011010011,0x31e030366b30360,0x361cc13336e0e1f7,0x56f30baf32036b36,0xb3b199103caf0002,0x2e035e080083b0b0,0xdf02e61002e12e03,0x79f6e086f0600f80,0xcc6e032e030c4f00,0x330002206556711,0x1cb02201516020f7,0x5056560220011015,0xe020200f80df696f,0x1e19e01e61e10552,0xb0b0b3b199118fe0,0x7e06b06be080083]) (by decide +kernel)
def n41_d7_5 := decStates xRoots6 wBank 9 48 [0x3e07830be0b030be,0x217c0d1d95a0f1d9,0x22b3e40a2b2e42c9,0xacbe078acbb0501,0x159760f159740f,0x64082b2e4702b2ec,0x25ee607f05010567,0x1fa0a2d814fc3f81,0x8480a7c8282405,0x140f029fa1602978,0x503c0a7e03c0a5e0,0x28f0297a2d029780,0xa7682878053e,0x4e0297ab00297a21,0x7412052d412052f4,0x50f014bd051000a6,0x17ab10297a7e0297,0x52f526052f5aa05,0x3c0a5e9340a5eac8,0x50c014bd3e814bd2,0x1725c02972470295,0x52e472052e4ae05,0x2cc0a5ca48]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_5 : LevelN true n41_T 7 n41_d7_5 := n41_g7 (decHints n41_P 1544 [0x131155355311cb2b,0x3c3ccb3c13c4c131,0x2b553c3c51514c4c,0x711711557447141b,0xe9b4ccb9b48b8b4,0x471717554c9b5151,0x11411151761f1114,0xb3e020eb4e05e14,0x4e027e05e1ae00b0,0x2b1cb100033e01e3,0x1bb51e133116b511,0x111651df111d9f51,0x6e26223e154e13,0x1e5a115022021e02,0x2002151a01e202a2,0x252e022020020220,0xf54c1e522254b1e0,0x202000502a515197,0x4c9b4c9b024c2520,0x7007102a75575511,0x4c55cb755708b8b0,0x1e4c58b8b574c4c7,0x459b557447141b2b,0xb9bfc48b8b471171,0x5fc0e9b4c5757cb9,0xb58b8b574c9b79b5,0xc559b7557fc9bcb9,0x8b57f2f9bdaf4c7f,0x4c74c55cb755758b,0x5eaf72e58b8b574c,0x75f5f5a7f5597f57,0xe01d722578b3e575,0xe2575713c1700021,0x7225002022025001,0x4c1720b7f021e01d,0x3e2931df2757571,0x5e202202572520,0x151a1e2022021e02,0x2a151aa02202002,0x2001e50f1f222020,0x52e0a22022022200,0x502a5151a7f54c5,0x1f52520202e20055,0x3b0b0b3b19911e5f,0xe080085e08800028,0x4024440b40b1e022,0x4b004b47b7b4000,0x2e43e0447b007b3e,0x4544a55e1ab54e41,0x63a17b2b4541e144,0x1e17116c1a1aa163,0xe171101101001100,0x9f315e3133311e38,0x31152b12bab1133e,0x113c15112bab1311,0x2e155131132e1313,0xb42b42b44c14547b,0xdcdc75454ad14ad9,0xb12bab14ad4faf44,0x5142bab471174452,0x114136f1c7f119b1,0x5554114455451174,0xf51777b445454557,0x44454597f59b150b,0x2001414551517,0x1e100026e0606464,0x40240b40b10fe0,0x4b004b447b47b40,0x5055e04b004b3e,0x2e10bf5165650,0x2e60255e050022,0x2030086f0300020,0xb47b40001e40b40b,0xb0201fe04b04b447,0x7b17b10001e60b60,0xe07b7b5e04b04b11,0x20003e60b60b026,0x4b2204b1e17b17b1,0xe1ae04b4b8e021e0,0x26e0601e60002001,0x209fe027e01e1000,0x5022e0450444000,0x60b60b020009f500,0x2204b7b17b10001e,0x20055e059e04b04b,0x151000660b60b660,0xb04b0017b17b3511,0xb44022e07b7b7e04,0xbab5444000440b40,0xb04b04b007b47b47,0xb40b0200fe02204,0x7b47bab544400044,0x2204b004b20007b4,0xb40b024b004bbe0,0x47bab54445400044,0xb007bae04b04b47b,0x4440040b40b04027,0x4ee04b04b007b47b,0xe40b40be3f1e4144,0x4524b24b117b47b1,0x2540101147b07b0,0x7b160b60b3030003,0x39e0504b04b007b1,0xab3e40b40b441444,0x24b24b1147b47bab,0x2b4010107b07b8b4,0x60b60b303000302,0x7b17b17bab8b11,0x438e08b03004b04b,0x8e0401e40002001e,0x63e01e110fe01e4,0xe01e18e0306363bc,0x2e2a115ee04b04bb,0xa151aba8e2a21e56,0x2e26113ee2020be2,0x1e201e2023263636,0xe21e02202002151a,0x2002022024b04b01,0x36362e21e12e0220,0x1e1002201e202326,0xb04b02e202202002,0x2e02202002022024,0xe0401e40002001e4,0x10fe01e4ab48]) (by decide +kernel)
def n41_d7_6 := decStates xRoots6 wBank 9 48 [0x9029e20104814f9,0x400a5c8940a5c804,0x200814f988014b94,0x73256828028e3e41,0x16a00bc2d200bc23,0x6c7dcd0fa1e4017a,0x3009fcbb001fcb7c,0x17c1800338fece0f,0x5b2f8785b2e830ce,0x68be05004b67d0e0,0x42bc20042d1b81e2,0x430122ff3a3f841a,0x6848bd05004247d,0x2004091ba3f0917a,0x86cba02004247c8,0x4390b176520b1760,0x2f872162f8a4162e,0x2c5f4442c5f1002c,0x4858be27858be008,0x4390b174100b17c4,0x27c08162f002162e,0x6c5f0606c5f860e8,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_6 : LevelN true n41_T 7 n41_d7_6 := n41_g7 (decHints n41_P 1409 [0x105e100d7f0606e6,0x1f079e0704b4b000,0x600601e61e15e09,0x16e01e13e0b81df,0x63611300fe091f6e,0x1a01e2023262e263,0x22202202002e217,0xb04b020220200200,0xe02005e42e022024,0x5e414fe01e44e041,0x8fe01e46e0200040,0x9c07075e04b004b0,0xe02e1c7f71636300,0x70073e095f77e071,0x11bf9b16eb6eb000,0x41df9b7e09b1e02e,0x40002001e49b3e01,0x410fe01e48e0401e,0xe4be07b01e41e01e,0x4641e0141410fe01,0x10fe01e10002be06,0x41411e06660b60b,0x1e40055e05ce0220,0x3b0003b01e41e0,0x10fe01e42e00b00b,0x3b01e40002001e4,0xe42e00b00b003b00,0x1e011510fe02ae01,0xb61e1002b0050002,0x80cfe011be06ebe,0x1c00013e05e12e08,0xf40df2b06fe0a1ca,0xab8b2e148b1cb19b,0xb48b11341df18b11,0x1141418b1cb4e148,0x11e508fe18b14141,0x17474711191916fe,0x514144e1a73e12bf,0x161f72e141141571,0x1df77e171e11e73e,0x464611191973e164,0xbce0221e0f3f0600,0x1e014145e0cb5e0c,0x8fe010450df44414,0x550df44550dfb6f0,0xf6e0550df3e0f3f0,0x1e013312e000f000,0xb1e16b1311ab2e13,0xb3b199191cb111c,0x1001900982283b0b,0xb0307e1cb1110110,0x12b18c92b2b40012,0xb2b34402201713bf,0x4714110110100132,0x114bf1112b1e12b1,0x53e16c12b4410e2b,0x4044010014402204,0x14111e414454412e,0x114402201db4414,0x18c448c6b18c00,0xc3e18c114db14111,0xb116c16c44118c18,0xa011010011001e1d,0x5e1a4e1db11aebeb,0xb72b7aa7a2e14bfa,0xd15b112b71171115,0xf711d41df2e712b6,0xdfa15ba115b7a31d,0x5b5b71171e5f7f41,0x5b7d1171f715b711,0x182186336135e1,0xb2e1313011010011,0xc220633633ee1512,0x302b9b03003102a3,0x3c552b3c2b3c2b1e,0xc134c3352b3c51e3,0x152b12bcb11e3113,0x3133112bcb131131,0x1511336b3133113e,0x5131132e1313117d,0x2b3c2b131c6f1115,0x3334c7e3cb2b11cb,0x3c51e33c5157d7d1,0x1133c7d53c11154c,0x1cb12bcb114c3c13,0x1117f5e13136b151,0x11751df11151e17d,0x1cb12bcb1e151131,0x16b131113136b131,0xb3c4e134e151556e,0x13111331cb112b12,0xe13c171116b13113,0x11451df1cc4e17d1,0x352b115cb3e17d15,0x13c133113e36b533,0x3131333551155115,0x51353e12b3c113c3,0x1ab12b35e13c57e1,0x3116b1311f0f1cb1,0xe1a3f1e16b131131,0xc2b1e35e1511cc32,0xb51e33c552bcb2b3,0x7d7d3336bde352bc,0x354c3c53e33cbb55,0x1131172b5e31e51e,0x3e312b6d16d112b3,0x336b316b3111e311,0x71107f851df31131,0x6e17d31121f71a9f,0xb131131158c14c4c,0x516b6b556b6b18cc,0xc153e16b16b114c1,0x6b111e5155131134,0x103331331336b11,0x41df000fb2e06b2b,0x91992b0012b12b9,0x12b12b2b9300252e,0xc3e2b12b111e2b8c,0x3f2b15bf2b9b12b8,0x12b2b112b2b112b8,0x2b11cc12b8b]) (by decide +kernel)
def n41_d7_7 := decStates xRoots6 wBank 9 48 [0x181b17c18000d8fe,0x28020f3ec780f2ec,0x60003cbe1e03cba0,0x17c010797c380797,0xf2e8200f2f8920f,0x3cbc050041e7d004,0x52f81404079f8040,0x5a5f0785a5f0005,0x20b4bc008b4ba05,0x7f9e1ec2004169b8,0x30023cb7d00fb9f1,0x17e381e1764f2917,0x2fc9a002fe2400,0x3800579f4005fe84,0x78a000af89800af5,0x43021001de470015,0x3fa4c005bb54005b,0x717fa41ff463fe88,0x44e2dc144e2fe2a4,0x2fc8c092ff4a3f82,0x125b918125b82812,0x50]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_7 : LevelN true n41_T 7 n41_d7_7 := n41_g7 (decHints n41_P 1104 [0x12b2b65f94f9b8c1,0x3f9112b2b241df9b,0x8b2b8b8b6bf0e8bd,0xf9b18b1b3f9b8b2b,0xb118bcc8bcc65fe7,0x556152b2b12b10e2,0x1101001100182186,0x17ee151cb2e15170,0xcb19b9b1755717bf,0x75118b8b17117115,0xbf511661df71e51,0x19b151182f5f7f51,0x5151172e1dd18bf1,0x7474717412b72e15,0x7dd7108f79b17db7,0x115478b455117711,0xf77474772b412b75,0x9bf79b17db77761d,0x8b41e54151e7dd71,0xb112b12b9b178b47,0x414dc17111761f1c,0x1dd1e19b17111ad1,0xbb1511861df1cc4e,0xe12b8b119b411411,0xb51444141e154743,0xdf1cb11ab12b4e18,0xc171118f18b11841,0x511cc54e1ad1414d,0x2b72b2b711444141,0x9b16d112b7117117,0x7c7f71161f2e712b,0xf61f11bf61f1161f,0x8fabf7117161f704,0xddc119b717af7112,0x9b2e79b9b7778e1d,0x9b17179b71117177,0xb179bf2f7171bbf7,0x4db11db4451b19b9,0xfad44adad48b8b,0x41d4f104f119b151,0x554511db9b441411,0xad1b4118f1454454,0x455dcdc41ad44cbf,0x59b15f7f51db9b44,0x5758b44554545a7f,0x111024542e5151db,0xb7e0223e04646114,0x46114111022b5e02,0xc5e0ccce0223e046,0x1e02e1ab8b10200c,0x5e08b00225e04646,0x1e61e016e05e18b,0x205fe0d6f05fe,0x450df100013e01e1,0x4f4414f0afe01144,0xe01e10002006be01,0x8fe0101e1450df11,0xe014f8b8b14fe6f0,0xe038f014f6e014f3,0x2b0afe01e10d2e16,0x1919106fe01c2b1c,0xb0b0b3b1e0151595,0x90095e0880020283,0x1e4ab41e01e43e0,0xb0003b01e400029e,0x1109fe00b00b003,0x1e100051e0205be,0x81e03636006b030,0x756561e139e0508,0x852f7081e0771df,0xe050054e0dbf0008,0x48b19bdb0051e024,0xb7109018b19b4010,0xf0fb00022e090119,0x200223e02300005,0x21e01131e0fb4e,0x4646414131e02b0,0xb1cc33e055e0223e,0x222e017113caf026,0x17112e053e022e0,0x9191022e054e021e,0x82081e00b3b0b3b,0xb91910200fe02008,0x8082081e00b3b0b3,0xb3b0b3b9191ee0,0x5e059e080822081e,0x1ab00fb08b01ab5,0x27e011aba1f1fb02,0xb3b0b3b9191fb4e0,0x59e080822081e00,0x8b0200021cc55e,0x9b020021cc1e09b,0x2e1161df9b11002,0x9b00228e02a6a61e,0x1861df9b1029b5e0,0x228e02a6a61e02e,0x9b6e]) (by decide +kernel)
def n41_d7_8 := decStates xRoots6 wBank 9 48 [0x3c5fe987f0c1009f,0x3878af05078bf0c0,0x60a0f16e210f15e4,0x90fe101a95e351f,0x40e457e9c7f848ff,0x43fea07f080e0af0,0x1fd543f82a2c5fc5,0x287f188ffa91fc66,0x7ab1fc8c3fc547fd,0x2ec145c2ec30212b,0x245d93c725d800ae,0x4800fb002ccbb052,0x7989412003cc020,0x44225001d6010480,0x108040075a40005d,0x7601271760158176,0x591802093ed22092,0x691049660a00824f,0x4127991802093c,0x5b258f601259760a,0x1401201]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_8 : LevelN true n41_T 7 n41_d7_8 := n41_g7 (decHints n41_P 1159 [0x8b6e06b08b1cc10,0xb11919100507031e,0x823c281e10b3b0b3,0x1101cb0003e1281,0xb0303002ebf1cc11,0x51e02002db1cc008,0x223e0464641418b,0xfb00023e055e057e,0x1e018b00050005f0,0x1df18b4e05024e02,0xb3b0b3b91919ab05,0xe06b0600810df060,0xf6e031e037e08081,0x391df06001151d,0x30054e0810df06,0x2e00b3b0b3b91910,0x81e057e08082082,0xb9191948f1148f80,0x91df1db110b3b0b3,0x1519090112828114,0xb2b112b110110100,0xb3b0b3b001919a,0x1e055e080822081e,0x21e06b03009009,0x2003034e0300050,0xb00919100030051e,0x5008081e00b3b0b3,0x971001a1f5e072e0,0xe00b3b0b3b009191,0x1e09090cc3e08081,0x9191cc000201a1f4,0x20000b3b0b3b00,0x222e0808be082208,0xb0b3b00022091910,0x8081e02020000b3,0x11e0808be0200822,0x1e00b3b0b3b00919,0x3e052e0508082208,0x77f050091914e05,0x808000b3b0b3b0,0x1919198b1115de05,0x10b3b0b3b116b131,0x1011104041728281,0x1e091919ab8b1310,0xb00808000b3b0b3b,0x9ab8b110028b6e08,0x20b3b0b3b1e09191,0xe08b0020808082e0,0x31191919ab8b18ba,0x8110b3b0b3b116b1,0x1010111404031282,0xfbf05001e7f103,0x2e129f7134e05003,0xb71df700076763e0,0x77712b1775e074e0,0x20022272f76e2575,0xb232212b1555e252,0x1e200203636226,0xab71320202e20025,0x72002276761e22e1,0x202000703e2c71df,0x42b42b12b4141720,0xf0855e057e0223e0,0x1213c13c74d030aa,0x22024d2e01e2a6a6,0x101e11e04d002000,0x87f04d04d5e01e6,0x1e2663c32e074d4e,0x41412322baf231e0,0xe02024e0440f440f,0x35e066110057e051,0x3e100031e079f030,0xe01e63e10afe01e6,0x2e13e045f9e045fa,0x2f024f7e0a6a6010,0xfce075e0e71df005,0x9b043f09b075f10c,0x1abf024fe71df1e0,0x13e05e1024f09b70,0x6fe0a6a600012e0,0x101fe01cf2e034f,0x6a63e02e12cf9b11,0xf8e09b006af043fa,0x9b3e034f9b0001c,0x6a63e02e128f9b11,0x19b3e034f9bbe07a,0x871df02e6100102e,0x82e06b060030600,0x32e0308800308,0xe0f11df07007c07c,0x1712b12b12b13165,0x3636363601101001,0xc7c0366b30360036,0xb3cf038080300077,0x172e0fb7031e030f,0x71e019f72e074e0]) (by decide +kernel)
def n41_d7_9 := decStates xRoots6 wBank 9 48 [0x3b00878bbd6078bb,0xac4bbd68f6013f1,0x4bb00a4cbb388f60,0x1e8f60a129761812,0x24bb548f60a1e976,0x300aa8bbd70f60a5,0xccbb198f6011997,0xa681760a841760a,0x6f5e012ed64012ec,0x25d93c025d934025,0x4bb3e804bb1880,0x4700956460097618,0x6402702e760472ac,0x506800ad05010787,0x40821001da3f0017,0x5a810125e8109c5e,0x78dd02078bd02024,0x11f4087e2f420040,0x48a0d2f47e812776,0x568401a4e8281a5e,0x8034ad00834]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_9 : LevelN true n41_T 7 n41_d7_9 := n41_g7 (decHints n41_P 1395 [0x1e01e2a6a613c13c,0x20202202fb020228,0xe01e61e10022fb00,0x4e0ac04cf3e0f6fa,0x1e137111713e0f6f,0xfb9e05e10afe01e6,0x111cfe01c980df1c,0x220df02e62e16d71,0x1a17ae07c0700fe0,0x76e12b12b117112b,0xdf711fa0df7a7a2e,0xb1fa0df799fa1d31,0xd2f71711711175b5,0xe126f5cf17818171,0x6eb61e161f711173,0xbf9b2b2b20afe0eb,0x226b2322a9b12b15,0x1e0229b232023636,0x72b32020222001e2,0x276761e2a717108f,0x21e027c722e07020,0x17176f1db1772020,0x1101fc1c51df1001,0x7ccf700080df2e70,0xdf75a1dfdb0db7db,0xcf0007fc70070080,0x4e070070c2fe2f7d,0x17169f759f073ffc,0x2e0703e7db7766f7,0xe1c2f7e2f8000707,0xaf7117fe01e69e05,0xe070076763e02e1d,0x81e01d73e0b7f73,0xefe036369e05e17,0x6eb6001e17e08008,0x82e035f0f8f8e0eb,0x1002e14e09b0080,0x1c0052f07eb6eb60,0x34f024f6e0141df0,0x70080800015f0700,0x11713bf11c176e0,0x7011019b1d51df10,0xc71c795f70052f2e,0x7052f76a1df1c01,0x9b72e0734f24f70,0xf09b9b2e08078070,0x7641df7171bbf77b,0x73e070709b2e79b7,0x719bf72b79b1e070,0x7020273731e2a71,0x21e0252f7202022e,0x76763e02e18bf717,0xf73e0dbf73e071e0,0xe50df033e173e052,0x1e108fe036361e0,0xf7be0700eb6eb61e,0x9b1e10101117e052,0x1711eb6eb611a6f1,0x10101110103e1010,0x636006b031e01e17,0x1e01e1302fe07003,0xeb6eb6008a1df01c,0xf9b2e1706fe07000,0x11eb6eb64e101061,0x11101011101019b1,0x2e16d9b1102b1010,0x303636006b031e0,0xb11010301fe09b00,0xeb6eb63e02e16d9,0x1fe09b006af075f0,0xe05e19b2e052f9b0,0xe0800080ffe01e69,0x119fe01e69e05e17,0x1e61e012e012e05e,0x7f8e04b604b1e060,0xaf027f2e0b81df0d,0x2e1f7f511501fe00,0x58e055050022000,0x12b1313022056555,0xdf32200110131317,0x32020020022302a1,0x3030b30b334e0230,0x3f704e3033991df3,0x2200414130333009,0x300046642e037e0,0xb96f06b00021562e,0x6cf500300fbf06,0xfe01ed11414160,0x266e058f0b0b58f,0x2e022001a1e14141,0xe0a0b0ba7e026e02,0xf81dfa0001ea5,0x1a15e01e10002006,0xea5e0202fe02001e,0x4164e0091dfa5e01,0x5ee02200130f0141,0xb30f0006b0ebf00,0xf3e0db500030f0b,0xf41416000191df3,0xee02200f3f010013,0xdb30f4430f6b062f,0x30f0db00062f2e0,0x111510044f030f1e,0xb504fe01514146b5,0xe05e41e062e050b0,0x1e03b6e01e4ae02b,0x1e46e00b00b003b4,0xe01e40afe01e45e0,0xb12f372b1e080f42,0xa1df3791df334742,0x371e373332020333,0x33d50dfd50df373e,0x91df30700b00b30b,0xcbf710170df70338,0x25e07cf000211414,0x9c0704000700072,0xe073e0372e076730,0xe01e3ae02de05e11,0x23e080f080f0036,0x200028e05e1002,0xf791df38e0200020,0x91df0f81df03f4,0x1ae0f50df0002d7e,0xf3ae02de04141414,0x191df2e0346f891d,0x1e041e0ec3e0]) (by decide +kernel)
def n41_d7_10 := decStates xRoots6 wBank 9 32 [0x7aab1f5983eec87d,0x21f97a042797aa61,0x4084d27430042f41,0x4e8122e4e8109e4e,0x109d024649d02460,0x1334200a021ba180,0x4b902170b9080104,0x49172041c972042b,0x127881002093e408,0x6972041297204008,0x20d2a4020d2e7660,0xfc025c805565c80,0xa02004f9da004b9,0x49685d0400801364,0x27ad0be2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_10 : LevelN true n41_T 7 n41_d7_10 := n41_g7 (decHints n41_P 1194 [0x8fe01e11e01e11e0,0x6e00b000b2e01e70,0x1414ed12e03b03b,0xdf08fe014146b13e,0xb2e0e01df8c8cd81,0x2e03b03b6e00b000,0x5e026e01e11e01e1,0xb000b2e01eaae02,0xe01e12e03b03b6e0,0x51e06cf05fe01e11,0x3b8e00b000b2e01e,0xe0154141011003b0,0xb0b0b3b303de0558,0x225e02e4faf54403,0x40b5048e04405000,0x4ed8b118b011040b,0x7e08b8b058e04141,0xb3b3034e0991df8b,0x414541b41410b3b0,0x3f444e3f448b4541,0x142f1a6f119b151e,0x511dbe3f441518b1,0xf018b01554455544,0x3b51e3f44691dfe3,0x11518c02203b544,0x6b1516b6b18b1510,0x202006b06b002020,0x33e50030032020,0xb3353b5033033003,0x2200241414022203,0x20020201444a4002,0xe200220202020020,0x22022002002a44a2,0x1e11e03b2223b20,0x1ea08fe01e1a15e,0x2203b0003b3e0a5e,0x4000411400141410,0x10100202014446b,0x6b2e100120202020,0x140110040016b44,0xb18c02203b1443b1,0x6b18b16b6b10011d,0x20341df18b16bf8c,0x20202006b06b0020,0xb8b6b6b30fbf0320,0x306b33008bebf6b8,0x8b3b8b0030036b03,0x41418f8b118b33b3,0xb008b8b50227e011,0x464e08b0008b1e0d,0xe06b08b009c09c46,0x1e1150df11e01e15,0xdf5e01e506b05fe0,0xa15e01e103fe0150,0xfa5e01ea0afe01e1,0xa151eda1e234e025,0x20203e2a151aa5e2,0x151a1e2abe21e5ee,0xa151aa02202002,0x2e2022021e01e20,0x22002001e5022020,0x21e1002232202202,0x2e21e1a10220200,0x2202002e2022021e,0x220222002001ea0,0xdb3e01a105e1322,0x3f0db4e0aebeba2e,0xe068fa2e01ea1e03,0x16e01e16000a5fa2,0xe033f2e01e1a11e0,0xae0f91dfa8e01ea2,0xe21a1a64e00a1dfa,0x22a1a1aa02202002,0x21ea022020020002,0x2001e2022021e0,0x22202202a1dfa222,0x2e200213131712b3,0x203e200321e30220,0x60df2321e023202,0x21e022eb20022022,0xe0105e1022020202,0xe032e0301e35e012,0xe05c03002d030038,0x3103f14bf1e002fe,0xdf301101001122f1,0xf91df68f3c3f3a1,0xf031f7cf09af8af0,0xdff50df0acf2d06,0x1e01e11e002f03f5,0xdf0a5f01ea9e01e1,0xebce0ebeb8e00a1,0xe6be01e19e01e1ae,0x1e19e01e160bfe01,0x111c609fe01e6be0,0x1c09b1e02e104f9b,0xf9b6e07cf1c4e01c,0x6eb5c9b073e06a1d,0xe01e16b15e01e1eb,0xe06b1c1c6b3e06b8,0x2e05c05c01fe06b6,0x91919fe11e308fe1,0x53e14343116b1311,0x314141e14141]) (by decide +kernel)
def n41_d7 : List (List Nat) := (((n41_d7_0 ++ n41_d7_1) ++ (n41_d7_2 ++ (n41_d7_3 ++ n41_d7_4))) ++ ((n41_d7_5 ++ (n41_d7_6 ++ n41_d7_7)) ++ (n41_d7_8 ++ (n41_d7_9 ++ n41_d7_10))))
theorem n41_l7 : LevelN true n41_T 7 n41_d7 := (LevelN_append (LevelN_append (LevelN_append n41_l7_0 n41_l7_1) (LevelN_append n41_l7_2 (LevelN_append n41_l7_3 n41_l7_4))) (LevelN_append (LevelN_append n41_l7_5 (LevelN_append n41_l7_6 n41_l7_7)) (LevelN_append n41_l7_8 (LevelN_append n41_l7_9 n41_l7_10))))
def n41_x7 := toC16 n41_d7
set_option maxHeartbeats 0 in
theorem n41_len7 : 512 = n41_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n41_g8 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 512) (nx := n41_x7) hs n41_cfg n41_l7 n41_len7 rfl
def n41_d8_0 := decStates xRoots6 wBank 9 48 [0x6a3fab07f032b0bf,0x78b1a25e81b6c5fe,0x4bf071ccbb036dcb,0x3997e053997a0739,0xcad2fc02732ec00,0x62fc58062fd5a3f8,0x40c5f8380c5d9540,0x3818bf0e018bf05,0x7e190317e5d0313e,0x62f476062fc18062,0xc5f8480c5f8140,0x5c018bf69018bf25,0x7e140317e000317f,0x62fd5c062fce4062,0x40c5f8840c5f8040,0x8018bf05018bf24,0x7a01031760a0313e,0x616177b91fc08062,0x4382c2fc7c2c27c1,0x5f814585e81c5857,0x858b0bb090b0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_0 : LevelN true n41_T 8 n41_d8_0 := n41_g8 (decHints n41_P 3248 [0xacf1001b40038b0,0xfb2e02c2c0010f40,0xb8b61e103f1e0c3f,0x55e08ba0f057e068,0xc10090993e08b0,0xb3b000b00b0b003b,0x13e044f0082e0803,0xe01e69e01e11e01e,0x19931335e020f0df,0xb30b33b30cab339,0x8830225b232803b3,0x220131378f2e3000,0x20011010011512b0,0x336b3033003e302,0x30032e0303002020,0xc2424c24284e0550,0xbe4f222002000221,0x522201caa1c4c118,0x24c228b2002008d0,0x3b030028b01e252e,0x3434000200344144,0x1057f03047f030,0x30f5f2e0e5f4e040,0x41411e0ec5e03000,0x2c559448e0309fe0,0xb008b44402202c44,0x2b541b4516f8b8bc,0x4418b9b12b442bab,0xbd3f558b8b2b112b,0x18041b8b4fb9b0e8,0x112d11161000801e,0xe11e01e10d1110d1,0x101011011010102,0x1001007e10010011,0x118c2b8c2b0101,0xe0110100101e1011,0x414ab2b14143312,0x11512b022015160,0x442bab12b9992e10,0x2b0010124c22b02b,0x11001e1011001101,0xb0b2e40b4110102b,0xab44b01e24b07b07,0x7b441e01444ab444,0x1e4014e4024204e,0x10020202e7b0ae7b,0x64e044010012e010,0xb1414331022012b1,0xe10011712b414ab2,0xe142b42b01109191,0x110021104c2b201,0x1401182f12b012b0,0x11eb111610002b00,0xe11e01e16d1116d1,0x1001100be11e01,0x10011a2ba2b01011,0x1100101e1011001e,0xb8e0110011011001,0xf28b02c442ccc448,0xb8b550008d08b256,0x38b8b32b112b64f8,0x7335073f05000220,0x7055fb9b0e8bd3f7,0xb33b3ab391913307,0x225b232803b30b30,0x31388f2e30008830,0x1010011712b02201,0xb3033003e3022001,0x2e03030020200336,0xb2e08b70330b0f03,0x44614413053e0308,0x2c00401073058e06,0x83f1e010f4002c,0x7e014e050008b8d0,0xf08b75f056e0705,0xc7e0644619910005,0x2c2c0010f400100c,0xe0f4ffb00c8f53e0,0x4001cc1b000bcf2,0x8dfb8dfb8000cc5e,0x2c0df1f1e10dfb80,0xf1e03fb00062e2c6,0x10109c21f71f354,0xfb0fb02c2c08d2c,0x12c8d008d0070f8d,0x1010011c0f1fb12c,0x2c0e1f2c003e2c01,0xb2f00fb02c2c84f,0x55e0c1f021f71f0,0xb6b61e1000308b1b,0x104007d9f058e066,0xb2e02c2c0010f400,0xe0111b00003f2e0f,0x55992b4440070055,0xb1e5117441a51544,0x8d05294f25054451,0x5445055002f00544,0xc0fd2f11555370df,0x565112b000455411,0xf05033500022065,0x5b3fcb541b41e532,0x8d052b6f250544,0x55b60df110550fb5,0x5500505b2fc2f005,0x1bfa1df1bb8f5550,0x71e02205445544,0x1e01b401b4040405,0xb02201e41e0bb1b5,0x4545022040014541,0x202026f400260df7,0x2250070c1f0a4f00,0x4619912221211212,0x29b200200822864,0x200212122212420,0x9b03e21fb0420022,0x9b00088088522202,0x8851e286aa64c11,0x2424c24229b20020,0xe4f220200200221c,0x250201e24c21b022,0x2023e0202029b01e,0x73e080086aa61e1,0x20270f0002020202,0xb465650b4007de0,0x4b0ab57b47b4ab8b,0x51e038b0004b01e2,0x210f201e45d22f53,0x9f400e2c545410f0,0x454f2f0220010f4f,0x2f00202004404001,0x50012f2e0e1f03,0xb2b8b2e026f022f5,0x99952b040994995a,0x41aa16c446cab2b5,0x42c551bcb2b112b4,0xcb00fb4402202c4,0x1b1b01b8b16f8bcb,0x70df55cc1b4554fb,0x1fba3f111b1bf2f4,0x153e1318b41bcb41,0x6446ab1cc999113,0x42c0017100100022,0xb8d012401df21014,0x4004011044151f,0x4ab2b594401703e1,0xb4414c5154451b45,0xf25054458b1e5112,0x6f00555408d052b9,0xdf551bcc1e505503,0x4554f1fd4f555670,0x2228d03e5119b,0x254224c252002008,0x200252e253e242,0x62b112b025002202,0xfb5338b022066b6b,0x350532df0535e01b,0x2c42c114cc4fb773,0x60df05f12fe60df4,0x28dfb0e6ffb20e,0x4f8bfb05500fb65f,0x77050051b0fb8b6,0x81e288565565119b,0x254224c2520022e0,0x250004e20501e242,0x535112b022020020,0xf0503353e022035,0x70df45454cb4555a,0xf28d50f6f5205555,0xb505501e50054f45,0xe065561e15505508,0x1053051e073f053,0x10f04002c050040,0x1e17e0505005055e,0x2022028806ebeb6,0x53e011f08b3e088,0x4001022009b852df,0xf04002c01c000220,0x4e08d1e020200010,0x9b0e2f050046f0fb,0xf053e065561e15e0,0x1105a52df052e0b0,0xf04002c05004001,0x17e0500500055e01,0x880020286446144,0x8020220288008b3e,0x37f01c000220028,0x222e08b7e0202200,0x22054455448b8e0,0xf51b58b8b550071e,0x1f1e5d3f1b545442,0xf9b45455960df559,0x52028d5058b8b571,0xb50001b051b05b4f,0x446144105074f578,0x8b08b352df058e06,0x6f0178f053e030,0xc001af08b001b040,0x54e010f04002c02,0x8f0500c3f0fb008b,0xb58b2e58b58b5e0a,0xc2c558b571b1b558,0xb1b9b9bfc75573b9,0x5bbcb7cc1b71b55c,0x60df72e5757bb1b5,0x9b55fc1e522f5759,0xbb9b721ffc62f9b7,0x71b1b55757bb9b55,0xf6dd4f1e16d9b755,0x670feb1ceb1c670,0x2f9b345f1e039b00,0x62f9b582df9b1e0a,0x2f1a3f11c170f55f,0xf0110100110011d,0x70f70f1c70f1c7,0x4f1c0070f1c32f1c,0x65f070f1c4af1c0c,0x93f00d6fc9fc2f00,0xa4f062f9b0031f,0xb51e41b8b5e08d2c,0x1e06b8b2e01e2001,0x40b43b55d91f56b5,0x14541b02203b50b,0x4410f41b041b4040,0x4f04af00202010f4,0xf20201b0037f0008,0x501b091f50050005,0x1af0010f54410f,0x10f40e01df10f1b,0xb2229292ab22c2c4,0x1e2803b20b20b23,0x21e0220080822c28,0x21514c0220151a2e,0x221e502200220200,0x200202001e202200,0xb202002200200020,0x100010f3f4e0202b,0x30002d31e0bc61e0,0xe0105e10bfe03000,0x51dfbe03ee036365,0x1e411fe080f47e0c,0xe046465e041411e0,0x101037101035102f,0xb1e1bd4143d71199,0x71144151772f1115,0x1440012227064461,0x70011611df170100,0x1b3003411455e144,0x3303301010033,0x30e8f00300333003,0x3023203e3131381f,0x22013130303332e0,0xe3022001101512b0,0xe02002000336b301,0xb003b00b0b000552,0x7b07b0100b03b3,0x4b1e02e1df0004b0,0x1e45e03000304b,0xf060003064640002,0x309fe041415e057,0x1032b101032b18e,0x146c6c1ab1199911,0x2b01f1115b1e19d4,0x20644617114412b1,0x110312b000114402,0x41142b8e14714110,0x1e060f61e0100010,0x3000305b2e0f5f3,0x36be01e11e01e15e,0x8e030dfe036]) (by decide +kernel)
def n41_d8_1 := decStates xRoots6 wBank 9 48 [0x2f080b09f050b0bf,0x61765c1617621161,0x6541fc082c2f4022,0x2a977ba1fc02542e,0xa552f40e552fc1c,0x5828aa5f800aa5f8,0xbb02154bd00954b,0x71763e071760b07,0x3a0e2ec0e0e2ec38,0x58481c5d8141c5c9,0xbb3a038bb25038b,0x717640071760007,0x140e2ec420e2ed02,0x78101c5c8401c5d8,0x4af0382cbf0e02cb,0x597a070596e0705,0xb2fc240b2fc0a,0x7828165f800165b8,0x4bd0082cbb1082ca,0x578fe040597acd05,0x38f8bf5f0fe]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_1 : LevelN true n41_T 8 n41_d8_1 := n41_g8 (decHints n41_P 2554 [0x1e05d4009c700401,0x500071d000162df,0xaf71000351e0375e,0x5e046461e0114143,0x73e0375e07005022,0xe01e13bee0ec67e0,0x30dfe01e6be01e11,0xe01e17e0b0f06fe0,0x7fe056569e01e11,0xdf31e0100019e03,0x3082e0e5f31e024,0x1e11e01e15e0300,0x19e030dfe01e3be,0xeb31e05c61e0100,0x482df5e03000300,0x5fe036369e05e100,0xf4e04000107fe030,0xb0006b0cd2e06b2d,0xb03b3b00ec5e06,0x41411e03b00b0b0,0x6b05fe014446b45e,0x7f6b6e06b446b1e0,0x3b1e090901034e04,0x803b00b0b000b03b,0x11f081e05b000,0x1e12e08082e0bb,0xa64e013e01e10002,0x100010efe02be0a6,0xebeb1e05c61e0,0x8082e0b1f000a2f,0x600010016e05e15e,0x7af0a9f0afe0a6a,0x3b3b1e09090103fe,0xe0803b00b0b000b0,0x1e1ae030002c082,0x56564e013e01e11e,0x82e087e0bb10fe0,0xbc61e02d61e010,0xfe097f000931df0,0x2e012e01e10d2e11,0x1041f309fe01e6,0x71df052e036006b6,0x446ab13999113e07,0x12b2e033e020206,0xf64e030043f6e010,0x4b2e04b07b07b00,0xb3d1df0008d1df00,0x2001e7b5e00e7,0xbab2e7b4e0606464,0x109fe06e7b02e7,0x70f0f32e036006b6,0x2b919193313e0fb0,0xe0223e0464601001,0x7005d4001035e037,0xf042df00bb53e09c,0x2df1e0bb57e0142d,0x104001a1f652df75,0x6461e091919aba1f,0xcc5e0cc00225e04,0x5c61e0eb61e010,0xe0d62df000972df0,0xe16d2e15e082e081,0x5fe01e68e012e01,0x92df8e0105fe043f,0xb0bce0a92df000f,0x1e08a2df8cf000b0,0xd42e042e01414ed1,0xf448cf08fe01444e,0xafe08000806be08c,0x61e02d61e0100010,0xe65e05e18e0300bc,0x800087e015fee01,0x2d61e0100010afe,0xa31df000bc61e,0x1e65e05e13e096f,0xfc8101fe027f065e,0x780d81761df0d72f,0x713d7172f3d2e10d,0xd2b1e139f5b1fc1,0x7111673d73d7676c,0xd31df0d013701013,0xe10d2b13d17010d7,0xf7113d2e75e190f1,0x711713d75af3d10a,0xb1df3ac32e1c0f71,0x7003606b6010101,0xf131331e03ac0ac0,0x366f21df0d331190,0xccf300333000661e,0x11712b13160033,0x360036363601101,0x15f000330366b3,0x8003033f000b2f7,0x1e01000108fe0800,0xe09c00bc61e02d2d,0xf03fe01e75e05e18,0xe4b5c5c4b4b2e0c1,0x6636361131e4b5c7,0xf02d3341df60bcbc,0x30110100110af167,0xb812e0e1f4cf0300,0x90f1101f2b8101ff,0x6c6c101f6c101f11,0xb1e149f5b1fb1fb1,0x11162e6c66c3d0d2,0x5f0d0132b010132b,0xf1116c16c010d2b9,0x10d190f1e10d2b90,0xc113e6c90f1110d1,0xb16c6c87f6c167f6,0x5b5e1fbaaf12b112,0x1010101101101010,0x1131113111614e01,0x5e1001e1002e131,0x3636001100110001,0x100101e10110011,0xdf00080010100011,0x1e010bfe08080b22,0xbf000bc61e02d2d,0xd2e10d18e009f000,0xb1c2b2e014e01e10,0x6b6010107fe01c2,0x700572df37c336,0x13313161e037c07c,0x10011712b110d31,0x6363633663366011,0x331e0366b3036003,0x89f000331bf3003,0xf0008de0fb703300,0x1e1ce08080a72d,0xd02d8e01e1001010,0x80df1cfb00bc0602,0x141df2e02cbe01c9,0x8fe0eaf5e08af2e0,0x10005e14e0482df0,0x2d0300036367e010,0x6af0c7fee0bc060,0x5e13e08000819fe,0x4e01e61e012e012e,0x9f4e02d062e0bc06,0x9c010105fe033e08,0x5f1d0fc0709c701d,0xdfc801d781d82e05,0x19c17082df182df1,0x6f01101001171aaf,0x110d711cafbaf0d8,0xcf7009c2e790f19f,0x9c76709c72bf9c04,0x1f0eaf070079c767,0xf003700376e021f7,0x806fe021f2c71,0x79f016e0105e1008,0x65e01e690f012e0,0xd062e0bc062e066f,0x2e0a7f2e033f2e02,0xcd0cd0101be09af,0xcd2d02d2d2e05ccd,0x110100115af187f,0x6b006b2d12d12d2d,0x6f001e2d084f2bf0,0x2d0241df2d27f006,0x199141f710ebc02d,0x1172e13d714bd411,0x1222706776174114,0x1117011010011100,0x3b1df3011155e177,0x2e036006b6001010,0xe6051df132e13e03,0x2e12e033e020201,0xf0600e80df02e610,0x3015f003bf6e076,0xb1dfbbe41df78e03,0x80df604bf6010104,0x20f034f003331e0e,0x206336bbcb1bb130,0x15160351e0bb02bb,0x2200110151cb0220,0xdf6d41df5056560,0x3000552e020200e8,0xe632e105fe05b1df,0xe01e12e031e02001,0x7b07b00053f61af,0x18e03004b2e04b01,0x8e0601e60002001e,0x17e076f09fe01e1,0x19991132b1990991,0xe16c6c149d411ab1,0x6b6b6174114112b2,0xdf1cb0001e102206,0x8c2e171e10110f41,0x1010111cb5e18c,0x11e0bb3e036006b6,0xb037e0223e05e65e,0x3b304fe03034e0b,0xe69e01e11e01e14e,0x1047e03be02be01,0x4e072e09c7005d40,0x1151df7111552df7,0x225e076761e02e,0xbbde075e070005,0x1e11e01e13e03b0,0x19e0bb07fe01e69e,0x5c61e0eb61e01000,0xe15e082e081e0300,0x3bf05fe01e69e05,0xe03b6001000407fe,0x1e11e01e18e06b7,0x9e04bf0dfe01e69e,0xb0bce06b7e010004,0x7a2df990df000b00,0x1990df15e01e11e0,0xb2e0d41df05fe01e,0xf990df5e0db6b6bd,0xb59494ab1b64e0c6,0x2803b30b40b43b3a,0x331e033000801e,0xb02201e4002c59c5,0x440400141b541b1,0xc50df343430220,0x2001b41b40551df4,0x2e06af0651df0020,0x9096e05500330033,0xb00b0b003b010,0x800083e088003b3b,0x1e11e01e18e03080,0x5b1e02ee01e69e0,0x106b1df36e0bbce,0x5052e036006b6001,0xdf13444110081f00,0x33e020206446851,0x4e033e06b064e]) (by decide +kernel)
def n41_d8_2 := decStates xRoots6 wBank 9 48 [0x3b000f8bf028f8bd,0x58fe041f13a011f1,0xbd05230bf460ffb,0xe17e000e17e050e,0x81c2f4021c2ec20,0x7800405d800d45f8,0x4bf0601cbf0c81cb,0x397e050397a9403,0x2c072f82c072fc24,0x79480e5d9d00e5f8,0x4bf0001caf1c81cb,0x397f110397e4003,0x12072fc9e072fc02,0x38400e578400e5f9,0x4bb1c81cbb1081cb,0x397c040397a0103,0x207f318de631fd68,0x59804105d820770,0x174bf02974bd0082,0x7fde0fe012e97600,0x240]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_2 : LevelN true n41_T 8 n41_d8_2 := n41_g8 (decHints n41_P 3564 [0x407b07b00098f400,0x9d1df0004b2e04b0,0x1e43e02d1df000,0xf043e0401e40002,0x10114fe01e42e08,0x42df32e036006b60,0x64641411e0fb070e,0xe06b0600610df064,0x14e035e037e0221,0x5c61e0eb61e0100,0xc62df000b72df00,0x9e05e100082e081e,0x6ae0020df0601e6,0x1b2e040411fe017f,0x2080f1b4ec1b01b0,0x80f4400141b41b02,0x17f00202080f444,0xf6b006b2020027f,0xf4007f80f80f448,0xb003b0109091e08,0x88003b3b000b00b,0xc32df000bb00083e,0x2001e1008083e0,0xe02be01e69e01e10,0x3b01090909fe05b4,0x3b3b000b00b0b00,0x1b000805b2e0880,0x1e11e01e18e0300,0xfe0770df0601e69e,0x5d4001048e0bb0c,0x23f0001d009c70,0x2e1e9f71374e0705,0xe076761e0770df07,0x70bb57e070050225,0x7bab7b0b465650b4,0xb1253e1df2aba4b1,0x70101350e7b4b4ba,0x7b04ab5dd1df5043,0xd75454bd14bda41e,0x7b4bd4161df443d3,0x7f11a151ae7bab2e,0x545117411410af1e,0x27067762b7411445,0x32e17c072262df,0x1792b9707232df03,0x5b7a17db77474771,0xf455117711772f71,0x6446148f5115475b,0x1001440012223c0,0x48f001001ab15011,0xab1114448f152df1,0x7110cf1db1191919,0x1cc54e1bd14143d1,0x9f6d2b1144414151,0x3711167eb7eb7674,0x15b05b15b7370101,0x6d01c72df5b6d5b0,0x2b1a17016d7d82df,0x39f2e79e15b1e16d,0x15ba1139f7e7f711,0xb5b7117139f72cfa,0xb3d11d2f715b7115,0x2eda019ded1b5e15,0x444cd0ed1257b2df,0xed5046bdb01016b5,0x1b01b41b5ea2df1b,0x4141bd50b40b4bd5,0xd3e41411b1e4ed1b,0x12cf11a151bd444b,0x11dba441411415af,0x410cf14544545545,0xd3d41bd446bfbd1b,0x1091102206336333,0x2b332df03003fb7,0x6b5e3fb2b3311333,0x359f31661df33c13,0xcc137bf133113311,0xb37c360601010311,0x2e0303007c007005,0x2b1159f311331316,0x6336601101001171,0xb303600363636336,0x3abf3003331e0366,0xfb703300029f0003,0x12221211212222e0,0xe286446ab12b9991,0x200022022b008811,0x20021122111e2121,0x1e212b01200220,0x3c3c000220202b22,0x6aa67b1df3cfc1a1,0x2202fc0088ac1e28,0x20002262522b2120,0x201e23c20220200,0x500022020fc1e25,0x444110003035c1df,0x20286446bb1df15,0xb5001013e0500880,0xaf500bb51e036006,0x27e0300024f000f,0x33b63b60b32e053e,0xb337b17b7b31330b,0xe1df2324b0ac1dfa,0x3330004b4b30224,0x61130033ed1df30,0x6033666366330232,0x512b0220033b81df,0x200200011010011,0x76f000332e03030,0xb11103008f000550,0x446cab2b2b9992b2,0x101f12ba5ba2b16c,0x5565542bcb42b2b1,0x2bcb030031102206,0xb552b2b15512bcb0,0xcb10e2b112b8c2b2,0x3f0f11e39112bcb1,0x133802df3c312e31,0x3313cb13311702df,0x31052b02206336,0x2bcb2b1e302bcb03,0x2bcb51e3cb552bcb,0xb1cb13331136b335,0xa02df9e39f0f333c,0x3902df7d1e3112df,0xdf333e02df3e3bb3,0x2bcb2bcb2b1e3c02,0xde352bcb51e3cb55,0x3fc7d557d7d3336b,0x53bb2e357d9bf53e,0xf050003338bf331e,0x599911000303c22d,0x53e020205445ab1,0xf00036006b50013e,0xf500bb500ac000ec,0x150030001cf000da,0x31332e058e010015,0xf702df33115c2df1,0xbac33661e366902d,0x3f22df3003330005,0x1512b01101316003,0x3636066001101001,0x5000366b30360036,0x332e030300ac00,0x3018f0005500bb0,0x336a02df3c31a133,0x800ac032223036,0x222b3c222b022023,0xcac03e2322632231,0xac521e06e2ac502a,0x3220203022020022,0xb2b5e3bb333b01fe,0xb5cb552b1e3cb2bc,0xf13f6e36bbe352bc,0x13f04f5fc13f5513,0x1e53333cf33bb335,0x5445b02df1544411,0xa52df051e02020,0x3066b0500113e05,0x53e0ac00dbf5e,0xe05000500300035f,0x443c02df13444112,0xe0378f033e020203,0x3066b03001103032,0x30558e06b03000,0x33e0300081f1e050,0x8801e6d02df132e1,0xc030300880202202,0x2201001010222e07,0x60030600190df060,0xac1e0200022e06b0,0xd8f0871df00034e0,0xc2df1335e0ac0500,0x2301e3e02dfcb316,0x300f22df032362df,0x3312b151e01e3033,0x2033003636336b53,0xe353550055050320,0x141133033381f501,0x286446f02df19bf4,0x25e004f00880020,0x23e0220020002022,0x223e004f8e02002,0x46012df13414118e,0xf032e033e0202064,0x100f7f011001e42d,0x8f060081f06f0f0,0x6b0600306006b06,0xe032e033f00d7f2e,0x2e031e0500b71df2,0x3368bfcb1e81df13,0x352e018f02dcf206,0x6f42dfe71dff8f00,0x110151cb0220151,0x560220bbf100cbf1,0xf6d81df6cf6b5056,0x69f60081f66b081,0xdffcf0556e020020,0x32e1330520f00c71,0x3b030031e02001e6,0xba1e331fe01e11e0,0xe3112df802df1e35,0x2df3223332228ac7,0xb3c222b1e3223336,0x322b3c232233c552,0x2336b3233224e322,0xe2323222bb52acac,0xf2225522bb222332,0x33115b13133232dc,0x661e366212df6d,0x572df472df2e30,0x2b13160033e82df3,0x1001143f0031171,0x190df3363636011,0x66b306b600363630,0x7f5cf03bf0003303,0xc300c2f7028f700b,0xb16b32e030d7f00a,0x12dfed6b6b411b46,0xb0228b2df26b2003,0xb5006b6b3000cd06,0xb06b3fa2dfba2df6,0x6b50b30b56b31b06,0x11010011518c0220,0x2002006b1516b6b0,0x6b32023e06b06b00,0x1e505500d41df000,0x6b0d81df6cf6b00,0xcf0f2e30330336b,0x35ba331133434333,0x13331115c2df1313,0xb313341336c2df34,0xe31337e1512b2e16,0x15111336b3133113,0x111332e1313113c1,0x31e81df1115511bb,0xb03b3b1e09090101,0xb000803b00b0b000,0x4ae0300030881e05,0x42e01041411e01e,0xe0780df03043435e,0xebfce0f81df042,0x19e032e034e08af0,0xd51df40780df3040,0x3091df00191df000,0xb41b02201e42e030,0x4043430220044041,0xb1b2e0202001b41b,0xbbcb91995b1ab501,0x3b60b50b53b60cab,0x8ac0225b25b280,0x52df500378080350,0xcb0220151600bb5b,0x1101001115b5115b,0x5f6a566a56602200,0x2a1df50391df600b,0x20022acac000b5f6,0x5b000ac05b005b2,0x500ac51e077f70ac,0xb15b15b3e0e2f5bb,0x25b206aa6791df5,0xbbfbf077f00acac,0x110100102201a16,0x491df600b5f60220,0x5b000b5f63a1dfa0,0xb72e0ac05b000ac0,0x891df5b115b15b15,0x6eb7eb766602df5b,0x8f5b378080370006,0x7f82dff91df005b6,0x7115b5b1a1600b1f,0x11010011001115b,0xf600b5f6a766a766,0xcfa05b6005b6591d,0x8f71e025f70b5f67,0x5b000a5f5b68f5b2,0x31f93f99f7000,0x5b0a9f05b3e05bac,0xf6aa6991df5b15b1,0xf05ba5f5b25f0028,0x10011a16051f0a1d,0xf600b5f601101001,0xdfa05b6005b6691d,0x3e05bac00b5f65a1,0x1df4000b007af05b,0xb07b0000b0b1e02f,0x5d004b2e04b0407,0x401e40002001e48e,0xe026f0dfe01e48e0,0x2e036006b7001013,0x741413e070552df7,0x55e057e0223e0474,0xeb1e0100011e0700,0xfe055f005c61e0eb,0xffe01e79e05e101,0xb03b010909ce0a4f,0x20082e0803b00b00,0xe11e01e1008088e0,0x1ab51afe01e59e01,0xb50b53b6abcb919,0x35000801e2803b6,0x16003578f500371e,0x1001151cb022015,0x85f656560220011,0x85f6da1df50a6f60,0xf0ca1df002002000,0xf5bb5051e072e09a,0x2e0a8]) (by decide +kernel)
def n41_d8_3 := decStates xRoots6 wBank 9 48 [0x3d006f4bf08120bf,0x497e000c97e050c9,0x20c2f408192f4141,0x28185f800185f81,0x3f028ecbd02030bd,0x217a041d97a0a1d9,0x42b2fc00942fc0a9,0x2f4142b2ec563d82,0xa5e9280a5e8480a,0x14bd00014bd3a0,0x2810297a140297a4,0x2f442052f402052f,0xa5e8280a5e9240a,0xa38b900814b9080,0x6104017a21df17a0,0x5f7007fdf8fe7f1f,0x507f08168be0516c,0x710848bf00048bf6,0x176100917e0a0917,0x161f808122f40212,0x144a2fc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_3 : LevelN true n41_T 8 n41_d8_3 := n41_g8 (decHints n41_P 3468 [0x81f053e064461441,0xdf0144f0ba1df6e0,0x6009a1df0100aa1,0x60085f0600ea1df,0xba1df0059e08a1df,0x36006b300101ce0,0x413e0fb07088f32e,0xe06b030043431041,0x3032e037e0221,0xb222120b200fb03,0x122212224b7b1e4b,0x7b001e200221e022,0x264640e4b24b4b1e,0xe4b7b0e4b01e202a,0x4b23e4b9e7bab7b0,0x12124e022020024e,0x221122111e2113e2,0x9101200220200211,0x22281e2464612b91,0x22022b0022002818,0x12221242002b0020,0x2111e20220200212,0xb9b11a1f0420111e,0x82246461e291919a,0x2020009b01e28281,0x2122213e20009b20,0xb2df22200221e02,0x20b20b2221b02022,0x21414ed104022001,0x201444a40220200,0x20022023e0202002,0x22200200a44a0220,0xb222620b2a220220,0x4b24ba27b27b2220,0x1e200221e0221e,0xa6a0e4b24b4b611a,0x4b24b4b01e202a26,0x4b022020021a1a0e,0x225e4b22e4b20e,0x26b22b2122e02202,0x80800087c82e26,0x2203220632df0220,0xe2a6a613c13c3c20,0xe27020287c822281,0x2fc00202202fc001,0x2002002272424c24,0x1df9b4c4c21e0220,0xa6a61e2a9b19b18b,0x1e28289b81e25020,0x2229b202020009b0,0x1e022000222a2224,0xb20b222001e20022,0x21a1aa02220a20,0x2200a1a1aa02202,0x200020020200cd0,0x1ea022020022202a,0xba22022022200200,0x200b4b3b03b4b0b4,0x5c4b04b007b07b0,0xe15e00e4b0020002,0x601e60e4b24b4b1,0x4e4b5e01e11e4b4e,0x20202029e04e4b0,0x1e0225e020255f00,0x2e19b1df7100022,0x20808081e076761e,0xe020002075e07002,0xb2df7e02000205c2,0xe00b00b0201b2e01,0x9fe01e1a15e01e13,0x4e0ab1dfa5e01ea0,0xb1e03f1df4000b06,0x4b407b07b0000b0,0x1df000ad1df0004b,0x4b4b1e40e4b5e0fc,0xe4b4e0401e40e4b2,0x4b4b22e4b5e01e41,0x101ae00e4b03e4b0,0x2df3e036006b6b00,0xf700331e0052df13,0x3e0e22dffb00a32d,0x822081e046464141,0x4255e055e022e080,0x200522272424c2,0x4c4c224c80002202,0x27a9b19b1fb1df9b,0x252fca1ca1c1e252,0x21d502221d9b06e,0xa2a29b202020009b,0x82df225b25b2a2a2,0xa5ba5b1ea2e25b22,0xfa40f24ca2a223c,0x1dfa22d70df40fa4,0xd70df1c3c1dfa2cb,0xb4fbb2bb221c1df2,0xc25272524c24c3e2,0xb2e223f2382df22f,0x4c55cb755781d1d9,0xb1dfcb28b8b27227,0xa4cbb5a50c1dfbbe,0x522d70df71e55bbb,0xdf54c1df52db1df,0x7a540f5a540f52d7,0xdf76e2bb52bb2522,0xbbb4f522bb5222c1,0x2e7b62b0b462b0b4,0x9d49d49d149da4ab,0xb49d4302df440e6c,0xb4b12a2a4b17bab7,0xb0432b010132b0e7,0x1e7b04ab2bfd1dfa,0x7bab3e7bab2e7bab,0xdf11a1a11e7bab7b,0x112b4114167f19c1,0x41144f2f8c1df42b,0xb3b10b7b3b7b0b7b,0x31646410232062e7,0x24b07b07b0141401,0x14b4b10225e1df21,0x1e1000e7b1131113,0x1e7b00e7b09e7b00,0x10012e0101002020,0xd22df0400b3e0110,0x20042e7b000b00b0,0x7b07b4e0401e4000,0x4b1e06e1df0004b0,0x1df000bd1df0004b,0x2e7bab5e7b5e06c,0x1308fe07b7b05e7b,0xb33b60b330232061,0xf603366636633b60,0x7b1330220033892d,0x10011712b7b1ab3,0xb09e1df3224b0011,0x300200200224b34,0x30e1df3003335e03,0x70330001d1df0003,0xb1e02001e42e012f,0xb00b00a2df0400,0x7b0407bbe0401e40,0xae1df0004b6e01e4,0x2e0fd00fe04b04b0,0x5e0f81df2e01e1df,0x4b4b61156e06d1df,0xb2220b265650e4b2,0xa1e4b01e202a2620,0x27b2227b2a2151,0xb24b4b23e4b02202,0x23e4b22e4b24b4,0xe200221e02202202,0x1e40002001e43e01,0xb00b03b03b00b0,0xe01a2df04000403b,0xe07b0407b0001e45,0xb04b0be1df0004ba,0x551df0cd1dfce04,0xb24b20e4b1e105fe,0xe0bc0600601e64b4,0x1e14b4b24b20e4b3,0xb1e07b0007b012e0,0x4b05e4b20e4b20e4,0xf3e00e4b00e4b04b,0x1df2e05d1df04d1d,0xe4b1e0491df039,0x601e60002001e19e,0x2e01e17e063f0600,0x4bce07b0007b01,0x33e01d1df4e04b0,0xe4b24b4b1e404fe,0xb0200b5e0a06464,0x41410e4b24b4b00,0x4b24b4b7b0207b8e,0x29e04b4b06e4b02e,0x5d201e40e4bbe020,0xf409c9c754545d02,0xb4650b405d4ca2d,0x14548c1df022065,0x1dfabbc1df044040,0x7b4ab57b4cc1dfdc,0x1df0020207b7c1df,0xd1df4b3e04cf0ce,0xdfdb1df224b0224b,0xf506d1df05007cb1,0xfd5003500376e022,0x64640002001e422f,0x9cf0600ec063e060,0xc1df016e041411e0,0xbce07b07b0007b0e,0xf2e008f4e04b0004,0x113ae0a6f2e07d1d,0x2dfbc65c5c663636,0xf0eb31c2df60bc59,0x110011e7f19c1d,0xdf7e1df300301101,0x691df591df008e1,0x5e00e4b032fce1df,0xb05c66eb6eb611eb,0x2c2df605c5c65c64,0x1100115b15b0ebeb,0xb5b6b006b0110100,0xc4fde1df05b5b005,0xe61e01e15e00e4b0,0xe01e17e03b064e01,0x3e0bb09fe042e012,0x4641e01e404fe06b,0xe03b0600ec068e06,0xf1df016e041411,0x9f09fe0fe1df042e,0xa1df2e01f1df2e06,0x5ab59494ababae08,0x1e2803b50b40b43b,0x590351e03fb00080,0xab02201e4902c59c,0x44040014ab54ab,0x8b0dfe0f4545022,0x1b41b406c1df40,0xe009f05f1df00202,0xdaf5004f1dffb2,0x3b1119191013e055,0x13b3b110b10b0b11,0x101913118121218,0x3730cfe102e10191,0xb1e090901016fe17,0x3b00b0b000b03b3,0x30881e05b0008,0x11e01e492e093e03,0xdfe043439e010414,0x4141b441b447e030,0xb1b1e414141b4541,0xdf7454547410cbb1,0x41b447c1df414280,0x14400f54400f541b,0x119f1bf1df119b15,0x1a59f1dfbb114114,0x41b451175bbba9b1,0x1af1df74113e4bb5,0xe01e4bb1b511bb51,0x1e038f016e014141,0xe0df1df065e04646,0xfe1df042e000f062,0xcf1df2e0bbf09fe0,0x93133ae09a1df2e0,0xb30b33b30cab3391,0x831235b233813b30,0xf301333933301918,0x2b2e13130133c52d,0x10c113ab13131171,0x33113e31331f0f11,0x13113c1711336b31,0x713f41df11332e13,0x677131ef1df111cb,0x2b9332b022062b2b,0x2df02b3119190019,0x2b432df0332b073,0xab2b2b92b92b2bfb,0xc46c41f0e2b17719,0x5b2ba12b8c2b2b46,0xb112b2b11a01f2b1,0x11cb42b002df42b2,0x11102206556152b,0x51e10110f0f1cb10,0xc8c119ab119191e1,0xe19d14146c16c118,0x541144e12b111cb5,0x700744022074475,0x554a1f1b44408b8b,0xb9abcb2b55a1f1b4,0xb8c1df480df91b92,0x102df1146c46c1b1,0x5bcba1a01fcb1aaf,0x12b12b444cb41b11,0x2206446148fcb1b,0xef1df1cb0001144,0xcb001001ab12b011,0xe1448f1411ff1df1,0x2df18c1191919ab3,0x19d14146c16c1140,0x444141cb11fbcb4e,0xaeba62b39f6d2b11,0xb010132b11162beb,0x15b5b01015b2b32,0xa1a016d2b092df6d,0xd15b1e16d2b5b111,0x1116d115b15b1116,0xa1149f2ba2ba2b5b,0xa15ba1149fa9c1df,0xb112b149f2b502df,0x2df15b5b115b5b2,0xd1b5e15b6c11a3f1,0x8c444012a2a01bde,0x1e1b046b8c01016b,0x9d9d0b40b49d9d04,0xed1b1b444ed11b41,0x4441b44ed11b4144,0x11a1a19d4449d41b,0x414114187f1502df,0x9d41b1b48c118ca4,0xd1b41402df149d44,0x6c6c419d44202df9,0xab7dab0cab3ab6b3,0xcab3ab0c30cab0c,0x6b36b36b36b30cab,0xb3ac1df333790df3,0x7d6b790df3312df6,0xfd02df37b1df7dbb,0xdf7d3f21df7d212d,0x1dfbb3bb1df7df02,0x3bbb3fbbb02df305,0x44700851df3012df,0x171d012462df2101,0x351e137101104415,0x919ab71004004111,0x21101146461e191,0x7101010007013c72]) (by decide +kernel)
def n41_d8_4 := decStates xRoots6 wBank 9 48 [0x3f02128bd00928bb,0x797e013a176003a1,0x40a0797c0f1f8140,0x478fe101697c2d1f,0x28785df047f508fe,0x69c1fc523fbf07f0,0x2fc4a002fc80002f,0x5f804005f85000,0x4000bf24800bf108,0x6100017e0a0017e1,0x1fc42002dc42002b,0x247f270ffc21fd60,0x43f828804f824770,0xf17e1e1ff863fc3,0x447f3f0ffc41fc20,0x6d51fd883fbf47f5,0x3fa4c7fe28fe641f,0x41024f8b8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_4 : LevelN true n41_T 8 n41_d8_4 := n41_g8 (decHints n41_P 3681 [0x1113111311161000,0xe1001e10090f5e13,0x1100100111000105,0x1001e10011363600,0x1131010101e101,0xf212ae0110011011,0x116b1cd010229b2d,0x2df11100444116b1,0x40b46b11b010112b,0x4041410220110b,0x14446b4004400440,0x12023e0101002020,0x1006b446b0110100,0x10314014011100,0x562df00036006b2b,0x252df2b1e07c000,0xfb00b32df700331e,0xab2b112b3e04f1df,0x2b00010012b91919,0xb0057e0223e042b4,0xe010054e0412df02,0xdf0005c61e0ebeb1,0x5bae05f1df000d72,0xe11c10006f1df2e0,0xa1c2e01ae01e16d2,0x2074475519fe0a1c,0x8b8b070074051b02,0x1b9b9bfc75579440,0x8b57a1f1b71b55cb,0xb1b4ab52b1b5458b,0xc1b1bbc1df380df1,0xcb186fa12df4dc4d,0xb1dfcb4c14c912df,0xb12b12b444cb41be,0xb0cabdcabaddccb1,0xb0cab1bab0cabdda,0xcaddc1bab0cab0ca,0xdfdcaddcaddcadd,0xddccc1dfaddcad38,0xdad380dfdc322dfa,0x12dfdd8b1dfddbbd,0x9b1dfcafdd122dfe,0xc12df1bddf12df1b,0x42fbb1bbb151dfbb,0x571b3af022df1b1b,0x1b55cbcb9b9bfc75,0xe1b58b8b57a1fcb7,0x75380df72e575790,0xdf5422df55dc1df5,0xad5dc5ad5dc55380,0xfc222df9b79b55fc,0xbbdd9b58b8b57baf,0x1df9bdd5bb5b12df,0xbb557570c1dfbbfb,0x8b51b1b51b5bb51b,0xf7bb5bb5d12df757,0xc201ab16bb42f5e9,0x10011ab1ab0c020,0x614f614f60220011,0xf14f0ec1df60038f,0xf002020038f6922d,0x522df2e079f0822d,0xe006f722df0f7f00,0x6e01e10002001e12,0xdf065e01e61e0901,0x62e038f062e0a22,0x2e0cbf09fe00f1df,0xae0aa1df2e0622df,0x2094ab594ab1b1e4,0x400141b541b1b02,0xb43b50b43b5044,0x1a0df40f4545022,0x1b41b40fc1df40,0x51e03fb000801e28,0x20220802c59c5803,0x2dffb2e08d05b002,0x13e05500faf500e2,0x1e11e0901090001e,0xe00b03b00b03b6e0,0x20082e08ae01e61,0x101e414fe082e08,0xe01041411e090009,0xb03b00b03b03b6,0x8ae046461e00b,0x3e0300030881e05b,0x177e0303fe082e08,0x1001151cb011015,0x12dfbb912dfcb011,0x9f1dfbb11bb511b,0xf500e70df71e5075,0x70df5692df500d1d,0xe70df565bb5650e,0xe01d0a82df009b05,0xbb050075bbb1d9b2,0x500032df76e0bb50,0x2201316bb8d500bb,0x21712b922292320,0xb23b20220022020,0x22002236360b23b2,0x82805b2228001e20,0x2020220020020022,0x20022282320082e0,0x220220032001e,0x9181112122e10202,0x2121121224e19181,0xf0b13b10b13b112,0x1e12112211ae0fae,0x1e21221928192812,0x2110202115e2121,0xe2112112211021e1,0x9282908002201e12,0x22002202200121e1,0x6360b23b20b23b20,0x928001e202200223,0x2200202092828092,0x2e21222121e02020,0xe02202002001e200,0xf4d40df011041412,0xe03066b06b04d40d,0x7c00a62df4e0224,0x52e030344f0fb5e,0xfb2e0742df0fb0,0x752e03000832df0,0x22b13c133c222b00,0xe232263636322312,0x7c7c02227c303301,0x202381e08e27c702,0x230021e027c27c02,0x222b13c170220200,0x22281e2722656561,0x252e04e20702878,0x220200250021e022,0x602201002e102200,0x8006b0600306001e,0x200022080822080,0xc03036e07c1e0200,0x7f07007c07c34e0a,0xe610011006e13e07,0x1d1df0600c90df06,0xe0221e06b0600306,0x34e089f00b62df8,0xe033034e03b1df03,0x46460220414102c,0x20080822080222e,0xe02022025e004fae,0xbf136e02200004f3,0x612df712df0e2b17,0xb4e341f7f1df12b1,0x72df3203636336b6,0x202033002abf30e,0xdf1e01e3033cf330,0x3330070efb300932,0x72b114a1f4733030,0x474741f7171c12df,0x72df72076767db77,0x27c70770021d70f,0x78b055001c1df72,0x30300070750051e,0x522df0141417fb,0x6b0600464641f01,0xe022006b06003060,0x6b1df031e081f03b,0x15165e0700fb3000,0x1151cb1cc130220,0x5636360220011010,0x92df50bb600bb656,0x962df200c90df69,0xb1df78e02020229f,0xdf932df04b1dfbb2,0xe05503330b0f3062,0x1e6de01e11e01e12,0x300302fe0202fe0,0xb02201e4ce05b1df,0x45441b94ab594ab1,0x3b60220044040014,0xdf646460b43b60b4,0x41b402d1df400720,0x2002280228001b,0xb5e096f0c62df002,0x2c59c500351e03f,0xe43e0550051e0fb0,0x414190009012e01,0xb03b00b03b03bae,0x5b0008ae043430b0,0xfe030003ee08080,0xab02201ab167e030,0xab1abab91abab913,0x60220011010011ab,0x60b58f3b60b58f3b,0x600cb0df658f658f,0xf6a92df58f03d1df,0x200228022800cb0d,0xe097f0d62df00200,0x3771df90903fb5,0x50ffbd52dff32df,0x42df0771df1e0fb0,0x162e0f4ffb142df0,0x91ab5b5b025b201a,0x5b5b115b5b91ab5b,0xb602200110100111,0x66aa660ba3b60ba3,0xa04d1df600c5f6aa,0x5b22800c5f6b92df,0x5b2200227c805b,0xc007c05b00227c7c,0x808037c0005b0007,0x2df342df003871df,0x1e07c7c0011ffbe5,0xf442df00d8f871df,0x1a163e046ffb642d,0x115b15b5b025b20,0xf6a6a60220011010,0x92dfa05d1df600c5,0x27c05b200c5f6c,0x7c5b0007c007c05b,0xe0d0f542df0d8f00,0x541b044002201e42,0x201b454bb1b40014,0xf7454501b41b4002,0x45456d1df400b70d,0xdf00202001b01b00,0xbb202bb00eaf0672,0x1b51b001b00bb1b5,0x70005007fa1dfbb,0x1e1901094e01e105,0xb03b00b00b03bae0,0x80008ae073730b03,0x8fbe01b7e0300fe0,0x1093e01001e18e0e,0x3b00b03bae01e190,0x8ae0a40fa40f0b0,0xfe05b3e0801b00,0xf1600fe08088e02,0xabcc91abfb022013,0x11010011cc1fb91,0xf3b60b30f3b60220,0x44f630f630f60b30,0x92df30f07d1df600,0xb772df2280044f6d,0x200228861df805,0xb5e0a7f0872df002,0x1df001b0b42df03f,0xf942df003c71dfb7,0xc42df0fb003fb88,0x2df0c71dfb71df00,0x12e0c3ffbd42dfa4,0xdf0100622df01414,0xe92df06004646cf1,0x1f1df060044f0600,0x81f0fcf01fe02200,0xf1e085f0ba1df1e0,0x1e15e0ba1df5e0fc,0xe0900090101e11e0,0xb00b03b03b053539,0x80008ee00b00b03,0x22015160ffe03ae,0xbabbb1ab510cabab,0x1bb9135910c0ca,0x3b65656022001101,0xdb0df60b53b60b5,0xf6f92df508d1df60,0x22802002000db0d,0x931df0972df00228,0xc8f5bb5051e075e0,0xf5bb500359090370,0x441b02201e43e02a,0xab5940cbbab1b445,0x2200440400191b94,0xb43b60b43b646460,0x9d1df400c20df60,0xb8020020001b41b4,0xdf005bbb2280228b,0x1e075e0a31df0b72,0x351e0370055005,0x101b01b1e02c59c5,0x18183e10c111222e,0x2121121221191819,0xb13b10b13b11e512,0x122121e121122110,0x2121229281928122,0x21121121122115e,0xe11e2021e1021102,0x900090101e11e01,0xb03b00b03b01e69e,0x2ae08000801fe00,0x2201e49e082e089e,0xbbab1b41b541b1b0,0x400191b94ab5940c,0x43b5454502200440,0x2a0df70b43b50b,0xd001b41b40ad1df4,0x80221d805b220221,0x1d05b005b5b22,0xa32df71e01b01b,0x351e037005500bb5,0x3131e0802c59c580,0x1ab391331712b2e1,0x2e31333e1ab11319,0x311330b33b30b33b,0x3813c1711336b313,0x1313112383815b32,0x31bb13910193332e,0x2df301333102f713,0x9101903fe10133f5,0x3b10b13b153539e1,0x8e12181218ee10b1,0x2e10191010199e13,0xcabab02201e41e10,0xc0cabab1b4ab540,0x44040011b94ab594,0x50b43b5454502200,0xdf4009b0df70b43b,0x202001b41b40bd1,0xf0d72df002280228,0xbb500b32df75e00b,0x590351e037005500,0x2013161e0902c59c,0x2922292321712b02,0x2363602200220200,0x200220b23b20b23b,0x228020020001e202,0x2022002282805b2,0x202800082321e02,0xe01e200222022032,0xfe041411e01e43,0xf24fe0ec06004646,0xc51d]) (by decide +kernel)
def n41_d8_5 := decStates xRoots6 wBank 9 48 [0x7e381ff8c3f9c87f,0x7e38feae1fc14382,0x1fe263ff247fe40f,0x4bf878ff141fd9e,0x3f91c7f590fe0a0,0x278fe4d1fda63fc3,0x7e303fc347f8b8fe,0x60a2497f191fcfa3,0x650fe100517e181f,0x707b08084af238df,0x6921ec723d95c7b2,0x1762500176b31e,0x2092cc02092ec02,0x1ec4a3d804805d8,0x402912ec02812ed2,0x12ec42012ee203d,0x40025d828]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_5 : LevelN true n41_T 8 n41_d8_5 := n41_g8 (decHints n41_P 3493 [0x1331512b02201313,0x200110100191ab39,0xb33b30b33b2e302,0x200336b30330033,0x2283805b322802,0x9f001e31b36e0303,0x378f30033305503d,0x1e1030352df1e03,0x9e0902090001e11e,0xb03b00b03b03636,0xee080801b0008ee0,0x13135e0808de0202,0xab391331712b0220,0xe302200110100191,0xf3330b33b30b33b2,0x336b3033300970d,0x283805b322802020,0xe01b3332e0303002,0x33074f70330bb031,0x52df1e03388f3003,0x2df72b4a1f470304,0x74747af1df7171d1,0x73737db77970df7,0x707721d70982df72,0x572c1df7202032df,0x78b0550007075500,0x4f0353bb5078b1e0,0x12e01e11e01e177,0x3b4e01e65e090009,0xb00b03b00b03b0,0x532df4e080008ee,0x1e103fe032e01b2e,0x12e0101e10c11e0,0x3b4e01e65e090009,0xb00b03b00b03b0,0xb8e080805b0008ee,0xe401fe090009030b,0x9012e041411e01,0xb03b4e046465e090,0xee00b00b03b00b03,0xf2e030bb8e080008,0x2001e103fe085,0x809082e0101e10c1,0x3b03b4e01e65e090,0xbbe00b00b03b00b0,0xe090808009082e05,0x1fe0bb2e0d32df6,0x12e01e10002001e1,0xb4e01e65e0900090,0xb00b03b00b03b03,0x1e082e05b4e025e0,0x82e0632df6e0808,0x1e01e403fe030800,0x90009012e0104141,0x3b03b4e046465e0,0x28e00b00b03b00b,0xe08081e082e05b1e,0xbb2e0e32df024fa,0x1e11e01e182e08be,0x65e090009012e010,0x3b00b03b03b4e01e,0xe080008ee00b00b0,0x30900092e0732df4,0x140c11e01e403fe0,0x9038f014e01014,0xb03b4e046466e090,0xee00b00b03b00b03,0x1cf8e080805b0008,0x9be0bb2e0242df0,0xdf9b14001022092e,0x9c070002202e1e12,0x20eb6eb6005d0400,0x2208084e01d1e020,0x42df0442df220808,0x9bbe09b00bb05006,0x9b1e0bb51e0952df,0x41b541b1b02201e4,0x94ab594ab1b4001,0x50df343430220044,0x30b43b3cd1df400d,0x2001b41b400b43b,0x2800c7f0b82df002,0xe03300331e022802,0x1b1e033003300552,0xe4002c59c50001b0,0x1042e01041411e01,0x6046465e0900090,0x1e1df042e0880df,0xb00b03b00b03b03b,0x41df000392dfce00,0xe080805b00080001,0x44f035f2e0832df4,0x11e01e405fe032e0,0x901091e015e0414,0xb00b03bae046461e,0x8ee00b03b03b00,0xf0bb1e0bcf7e080,0x1e1000900098e05,0x1e0901098e01e11e,0xb00b03bae07676,0x808ce00b03b03b,0x1e034f2e05b00080,0x401fe0309c1e003f,0x44141454ab41411e,0xabab94ab54ab44ab,0xdfe0f454549b4194,0xe3f44dd1df4141c0,0xb5e3f41b4ea2df1b,0x19b1510b43b50b43,0x1141d31df1d82df1,0x1232df258128b814,0xc594041b45bb5451,0x354611df111b4952,0x1513abab50138b01,0x1101001151cb0220,0x22091ab8b91ab50,0xed1df30078f35353,0xf3fa2dfba2df6b50,0xb53b30b53b36b078,0xccf0e82df0020200,0x50300322802283e0,0x85f52c51e0bb05bb,0x3300330033030030,0x241414022201e43,0x9080928201222020,0x22002241c41c0220,0x3b220220b2df2a20,0x20020200b23b20b2,0x2809280200200020,0x2121222022020029,0x2002200220200202,0x14c4c022201a1a22,0x292220220200214c,0x22a1ca1c022092ab,0x20b23b201e202200,0x20021d02200b23b,0x222802200202002,0x4f222020025b2228,0x223e0809c2820e,0x1e11e01e12220022,0x1e61e090009026e0,0x3b2e01b2df065e0,0x80008ee00b03b00b,0x800084e022e028e0,0x4ab4ab41411e42e0,0x1b4ab441bab44141,0x94abab940c0cabab,0xf4cb4e0f49b411b,0x44fd1df4144c0dfe,0xb8b0b43b8b41b41b,0x92df119b19b10b43,0x128b814114195f10,0x1b4cb11432df29b8,0x49c8b91b416f8b8b,0xb0135c0df4114049,0x102201e40eab0138,0x1001440104001414,0x220090009438f11,0xf16b401400114343,0xb10b43b110142b2d,0x3e01010020200b43,0x1011010012280228,0x10010bb2e1842df,0x100211100940091,0x11414f12df8b1022,0x86e0246460222e0,0x221e08b00220808,0x2208082208088bde,0xf1002df022018b13,0xf11412df0100115b,0xc812dfab512df082,0x98f1df91ab8b910,0x30088f38b38b3022,0xfda2df6b8b00e1df,0x8b3b36b088f33b2d,0xf0020200b8b3b30b,0x802283e01bf0192d,0xf03cf30062df0322,0x42df064f8b8b742d,0x30032e09c8b44f9,0x8b11033300330033,0x22df0111414022df,0xb2df08b001b04007,0xd04009c074646004,0x8b0052e0225e05,0x500d42df0a42df0,0xb5e0452df8b2e0bb,0x13053e088f08b008,0xc016e01e11e01e,0xae01e61e09090009,0xb00b03b00b03b03b,0x5b0008000808ce00,0x2201e48e085f6e0,0x200440400141b41b,0xf400880df6464602,0x202001b41b40ee1d,0x2e0b11df0492df00,0x1b1b035f00b42df,0xfe01e11e01e12e,0xfe05b2df065e01e6,0xee0c42df3e081f09,0x15b10011a135e01b,0x5b30110100115b,0x300240df3a3a35ba,0xdf36b2dfa02e1df,0xe08080005b05b024,0xe083f162df030032,0xbaaba0caba222ea2,0xfa22a2aba2a22ab5,0x22c0dfe0fae0fae0,0x1c7b2dfa23e1dfa2,0x5b2225b25b22c0df,0x22262df2e2841df2,0xa3aa32e294fbb2bb,0xca23223a5ba5ba22,0x690df3a3a3a22324,0x38b2dfa24e1df322,0x25b5b25b5b2690df,0xfbb232232e282822,0x1ab12211a132e2b6,0x3a223211212211ab,0xe1df322fb0df3a3a,0xb2fb0df39b2dfa25,0x2232e28282225b25,0x42e2401df462df23,0x1b4ab40cab02201e,0x4e0f022004404001,0xf400ab0dfe0f4e0f,0x202001b41b406e1d,0x2df2e0941df05b00,0x32e01b1b0ecf0056,0xc772b33661df3a4e,0x2b3c232233c222b3,0xb32332233322ae32,0x2233387c331e2336,0x62dffb2233e72df3,0x3222962df27c7227,0x166e2323222fb723,0x1712b116d3113313,0x3366011010011001,0x3636003636363366,0xe31e0366b306b600,0xdf3001b1df0b1df2,0xb62df00033192,0xf700862df662df33,0x65e07c30065f7025,0xb115b5b115b5b1a1,0x11001115b5b115b5,0xeba6601105b105b0,0x5f6aa66aa66eba66,0xb6005b67e1df600c,0xf1e0c5f6ab2dfa05,0xf5b35cf80803662d,0x292dff62df005b68,0x2df662df00a2fd1f,0x5b0b7f5cf1e086,0x2df00a5f5b68f5b0,0xd6fc9f372df07,0xb000e62df2e05b7c,0x1100115b15b1a165,0x6a6a601105b105b0,0x5b68e1df600c5f,0xf0c5f6bb2dfa05b6,0x5ba5f5bb7f00862d,0x5b7c0092f272df0,0x1e15b000172df2e,0xebce01e10010100,0xfe01e1c005c060eb,0x2e0392df2e070f02,0x6a1df2e05b2e0ebf,0xb3aa3de0672dfbe0,0xca23223a22aa5ba5,0xf90df3a223a3a324,0x3cb2dfa29e1df322,0x5b5b225b5b2f90df,0x222e6ff72df23223,0x41b41b1e46e2828,0xf440f04404001022,0xa80df40f0220440,0x1b41b40ae1df40,0x1b0dbf00a62df022,0x6e0751df05b0001b,0x3636be01010005e1,0x30005c060eb03000,0xb82df02fe0f50df0,0xe0f3f04fe0651df0,0x15e01014e05e1e,0x60eb0eb6e0a6a60,0x1df0c82df03fe05c,0x172df0e62df000c1,0x1e404fe0800089e0,0x400220400141b41b,0xf400060df3434304,0x1b41b400220be1d,0x1b1b002203003,0x16e0105e15e08008,0xdf0601e61e012e0,0xeb062e05c069e0d9,0xfe039e0b62df4e0,0xdf11c17be0800080,0x1010011001171102,0xdf222df6da12df01,0xbbf1df116d711122,0x7ce1df70055f2e75,0xf1c0de1df1c0055f,0x67eb767055f73c2d,0x72df072df7007eb7,0x9b0672df099f7003,0x371e01d9c3e062f,0x2df682df9b3e0370,0xf00b1f700782df88,0x5e162f70f9b5b23,0x5b012e0822df01ae,0x2e04c2df06be01e6,0x7f2e0eb062e05c06,0xa1df2e0872df8e0d,0x2e08000802fe0c]) (by decide +kernel)
def n41_d8_6 := decStates xRoots6 wBank 9 11 [0x7d02050bd02000bd,0x2084bd02004bd068,0xbd24810bd1f8fa0,0x213a100217a0a02,0x8012e420]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_6 : LevelN true n41_T 8 n41_d8_6 := n41_g8 (decHints n41_P 836 [0xc41ed6b416b30220,0xb6b011010011db18,0x2df6b22006b16b16,0x20020022cd6b00cb,0x2023e06b06b00,0xda2df6b6b006b6b3,0xb31b06b06b33b2df,0x2df06b6b0b30b6b6,0xb005fdb06b300099,0xf6b336b006b001e6,0x2203336b0330792d,0x200242e2a2151a0,0x200cd00a151aa022,0x200202000202002e,0x1e50220200200020,0xa2001e200221e022,0x22200200220b20b2,0x202df0220a220220,0x11f11df1316bf1,0xdb2df20202001101,0xdf5a2df002641df0,0xf0241df0fb2dfeb2,0x1df2a2df31e0ab1d,0x3c6f00792df3345,0xe0b0e01df3a2df,0xb33b3bb50dfb50df,0xa2df4a2df0007f03,0x20200007f047f06,0x11e042e012e01e10,0x3e0200020001e1eb,0x2df2e020002de0cd,0x2a1df2e0c92df0b9,0x8e01eeb1e03a1df0,0xa2dfebce05a2dfeb,0xe061e00b0b000b09,0x11e042e012e01e11,0x2df09fe01e1a90df,0x4e01e52e06b3e099,0xfa90df02fe05b2df,0x1e00b0b000b0aa2d,0x161df4302df02206,0x20201e4044040014,0x3e0341df01c2df00,0xb81df00892df202,0xdf046640f9fca2df,0x3b603b4057f001a2,0x41410002000e0b0,0x2020001444a4015e,0x37f8e0203fe021e0,0x6fe0202000a44a0,0xb03b00b03b1e0a,0x44040014541b022,0x22df1b1b5d4445d4,0xb1b441b544322df4,0x2bf03c2df0020201,0x2cd692df002023e0,0xb3c1df4c1df22002,0xd50091f501b0500d,0x4b2df2e05d5445,0xdb05d403a2df5d1b,0xd59c9c4006b5006b,0xb43b50b43b591ff,0x4001014e041411e0,0xe0922df0101444ec,0x6cf11fe01b042,0xc44ec001af04b2df,0xda1df2e0d92df0e,0x7e06a2dfec001b5e,0x3b00b03b03b1e06,0xf1402df02200b00b,0xc1ec1ecec100110c,0xdf1df100a22df1e,0x66f04c2df00202,0xb05b2df06b1e0202,0xe92df1eecd81df6,0xec4a2dfecea1df0,0xbec1b80f0ec0ecec,0xdfecec3b003b98f3,0x1001100112cf1502,0x6beb1eb1ebeb0110,0xbb2dfab2df6b00,0xaf3c2df05a1df7cf,0x2df00cdbc01eeb04,0xebeb2dfeb17f004c,0x1e0eb0ebeb0fb2df,0xe5c0ebeb00c2dfeb,0]) (by decide +kernel)
def n41_d8 : List (List Nat) := ((n41_d8_0 ++ (n41_d8_1 ++ n41_d8_2)) ++ ((n41_d8_3 ++ n41_d8_4) ++ (n41_d8_5 ++ n41_d8_6)))
theorem n41_l8 : LevelN true n41_T 8 n41_d8 := (LevelN_append (LevelN_append n41_l8_0 (LevelN_append n41_l8_1 n41_l8_2)) (LevelN_append (LevelN_append n41_l8_3 n41_l8_4) (LevelN_append n41_l8_5 n41_l8_6)))
def n41_x8 := toC16 n41_d8
set_option maxHeartbeats 0 in
theorem n41_len8 : 299 = n41_d8.length := by decide +kernel
def n41_d9_0 := decStates xRoots6 wBank 9 29 [0x7e2c1fc0c3f9cc7f,0x43f82c7f070f6551,0x2e8fe071fc383f8f,0x7c763f8307f0c8fe,0x7f090fe051f5283,0x401fc003f9d07f25,0x78047f408fe141fc,0xfe0a1fc923f8847,0x107d008f610]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l9_0 : LevelN true n41_T 9 n41_d9_0 := levelStep_fast (nl := 299) (nx := n41_x8) (decHints n41_P 2735 [0x3b40b40b43b491b9,0xb40cab845b11b481,0xc11b40c11b40cab1,0x412e91b02fe91b40,0xf00f400f400f400f,0xb41b44b0f4146b0d,0x2f1d0f114c14c141,0xb473f1150f411418,0x91b0ce5f411441b1,0xbfd3b2c0ce2f91b,0x5b93f88d3b2c0bfd,0xf11f0e1b88d5bb1f,0xa0f20fbb1dfa8fd1,0xdf32f12f7b1dfa4f,0xf1b8d2cfdfd2c160,0x2f1bc1f1bd2f1b54,0x2cfd2c2e1ba2f1bc,0xfdfd2cfd2cfd2cfd,0x2c36ffd2c84ffd2c,0x8d71f8d26f8dfdfd,0x1b21fc0f8dc4fb8f,0xb2fb4f31f1b8df2f,0xf1b32f12f1b1be1f,0xc11b92f22f1b1bf1,0x3bd20df30c091900,0x3b00b0bf5f30b03b,0x5b05d1df5bbcf080,0xca1df0d1f38846f0,0x1b1b08a1df051f3,0xf022016b1398f02f,0x1101001142f1f4,0xd20df36b36b3022,0x20df3e4f6b0acf30,0xb3f003f0020200d,0xc3f006f3074f032e,0xbd4f002f01b0092f,0xb0b0c63b090c91,0xb05b0803b3b0c60b,0xc0da1df0c0c0805,0xc1df01b09997cf0c,0xc2e90c6e91b00c06,0x8cf68cf602206e90,0x8cf094f600bb0df6,0x20200bb0df665f,0xf00b6f2e056f0b9f,0xe82e0a2f401df083,0x90f05f1ebc1e85cd,0x6f90fe01df90fe6f,0x90f82f90ff9f90f5,0x611dfbcbc62f6ebc,0x45fc9f4af37f0ebc,0xf1aff6fc0f2af91f,0x190910c0d6fb3f3a,0xb00b0b6af63b00c,0x5b05b0803b3b63f6,0x5f0c80df43f23f80,0xf07c1df01b053f7,0xdf0220163f161b0a,0x1101001147f1c11,0x63f663f663f60220,0x627f63f0b11df600,0x9f015f002020063f,0x7f75f043f23f2e0c,0xb2ff11df07afa9f5,0x43b01b490941b3e0,0xb3b9cf40b00b0b1b,0x1b1b0801b05b0803,0x2a1df1b1b0ea1df,0x2201e41b1b098f1b,0x440400141b41b0,0xaf4009cf64646022,0x9cf44cf1b80f408,0xd6f067f00202080f,0x1b1b033f009af2e0,0xc91bd4f01b01b00,0xb3d0bab0bbd3b3d9,0xb6d1df5b0c5b8ab3,0xcab999880c72f5ba,0xdf0c0cabcb1df0c0,0xab8c1df0c1bab2b1,0x3dae90c6e91b1b0c,0x3dbd3dbd3dbd3dbd,0x3d87fbd3dbd0c0df,0x2fbd0c0df3dbafbd,0xcaf5b72f5b72f5b7,0xb72f5b1b5be6f72f,0xb1bbb47fbbf21df1,0x1b42f86f1b1bc1fb,0x1df93993bff0f0c3,0xb33b3dcf0c0bfa3,0x841dfccf833b30b3,0x31dfac5b37d1df5b,0xf95f353ff3fbb88d,0xc1df341df1b3c80d,0xb6b31b141df51f39,0x31dfac96ff0fac36,0x383ff0f3f0fbbbb9,0x36b3f0f73ff0fc7f,0x33d80df36b36b36b,0xd80df376f6b3a7f3,0x397facacbbacac6b,0x345fac941df241df,0xbb95f3eafac2bfac,0xb1bf7afa9f57ff3f,0x3641df66f3bbe1fb,0x1b490941b033f06f,0x1b40b00b0b1b43b0,0x1b801b05b0803b3b,0xdb1df01b0160df1b,0xe41b1b03a1df01b0,0x400141b41b02201,0x4bb4260df0220044,0xd9f400360df260df,0xdf00202001b41b40,0xb00c6f2e0f6f0451,0x881e01bf1f1e1b0b,0x8983b10b20b13b28,0x1df15b2fa1df15b2,0xf25b2eb1df25b259,0x5b2ac1df21b2691d,0xc988898881e91b2,0xfa00fa00f1e89e9,0xdfa207fa226c0df0,0x5b3e826c0df1cc51,0xfe9f296f2217f4e8,0xb25ba929a5b3e254,0x1e85b83ba0b20ba3,0x1df25b2fb1df25b2,0xb25b2bc1df21b249,0x5ba5b8885b881ea1,0xf1e824ca2a223ca,0x221b0df60fa60fa6,0xdf1c6bfa2d51dfa,0x5e85b2e85b88821b,0x1f5bf297f22e7f5b,0x3b25b092905b3e27,0x25c85b83b00b20b0,0x91df05b20b1df05b,0x5b0cc1df01b08881,0x15b15b1e81a161b0,0x6a6a61e801101001,0xfa0161df6004a0df,0xe85b4e804a0df62c,0xb3e021f0cf030034,0xb1b43b01b490941,0x81b83b3b1b40b00b,0xf1b1b01b1df1b1b0,0x1b00c1df01b0091d,0x41b1e81e4888ebf0,0xf1e80440400141b,0xa0df60f460f46,0xb2e801b41b4059f4,0x7bf8881b3e85b885,0xe0b2e01b1b0eaf00,0xbce1df0b0b0e3bb,0x7b29f4b07f7b4b0e,0xf7b94f7babf7b87f,0x4bdaf4b7bb0f7b28,0xf4b18f9bf4bd51df,0x9f4bf7f4b161df62,0xfa7fb11df8bf08f5,0xafbbfd9f84fcbf69,0xd3b6c90c98afacff,0x5b8ab3b6c0bab0b9,0xcab999801f5bab5b,0xdf0c0cab1c1df0c0,0xabdc1df0c1babe71,0xc2e90c5e91b1b0c,0x9d6c1e90c990c3e9,0xdf6c9d6c9d6c9d6c,0x9d6c29f9d6c9d3c0,0xb01f9d3c0df6c3cf,0x1f34f5b01f5b01f5,0xf1b01f5b1b5b05f0,0xb931dfc11df24ff8,0x4f35f1b1bd2f1cf1,0xb30b13b390c91bf,0x18d1df5b0c1813b1,0x3b1df10c3880c15b,0xdf11b1999e8f10c3,0x990cde91b10c1ec1,0xb36b3133c11e90c9,0x6b1abf311eb0df36,0x3c13c11eb0df3b7f,0x132e1e01df15cf11,0x91b92e1c2fecf131,0x1b40b00b0b1b43b0,0x9d1df5b1b0803b3b,0x1df1b1b0881b01b0,0xdf01b0d8f1b1b04b,0xf1e9b71df01b02c1,0xe90c2e90c6e9450d,0xf400f0220991b5,0x28f4007b0df00f4,0xd7f00202001b41b4,0xc7f00dbf2e0f9f0,0xf7c36b6b32e01b1b,0x9f941f0c37c17f41,0xf21df41ff8f930c7,0x1fdbf3b6f41f341f,0x3b36b36b341f50f4,0x36b36b30b33b30b3,0xdf6b308f333c80df,0x1df836bc80df37e1,0x7cfd1dfad1df5b89,0x91df7c7c5b3889f8,0xd1df77f3e7f7c7c9,0xbf7c25f7c337f7cb,0xdf95f363f43f23f7,0xf30d1df68f1b3d80,0xa1dffbf1b851dfd1,0xdf95f343f23f99f0,0x1df3c6f31fa5f791,0x1b002201e49af3f9,0x141b41b901b494,0xb0b43b0022004404,0xdf0b03b1b3b40b1,0xdf580df4580df458,0x1b41b4069f400580,0xb800e1df1b5b0800,0xed1df0020201b081,0x1b0fd1b1b2e091f0,0x1b03d1df5c1df1b0,0x1b1b0d41df4bf1b0,0xba6f1b1bf00791df,0xb1e81ea1e01b00e1,0xc9a5b2925baa5ba5,0xa60f1e824ca2a223,0xba3b20b23baa60f,0xa2dafa222b0df60f,0x3e822b0df1c8e1df,0x85b2e85b885b885b,0x6fbb2bb22991df3e,0x25af25b25b1df222,0x21b2a3f25b21b25b,0x41b41b02201e41e,0x4404001901b4941b,0xb0b43b0434302200,0xdf30b03b1b3b40b1,0x1b41b40bbf400b50,0xe1df1b5b08020200,0x1e1df001b081b803,0x4c1df1b1b3e01af0,0xb1b030031b00af1b,0x9cf1b0d20df1b001,0x161b01b01b6b1df0,0x15b885b85b88815c,0x15b0905b1100115b,0x6885c85c88801109,0xb69bf6005c65c65c,0x5b0b63b00b03b5c3,0x8805c6ae1df5c00b,0xb885b5e85b8885b8,0x77f5b8885b8885,0xdf5b5a1df5b241df,0xe41df5b5b05b06a1,0xb8f3c1df0f41df5b,0x16f05b01b2e08880,0x24f0220153f161b0,0xc0900c110011bb1,0xf653f60220011091,0xf3b68bf60053f653,0x1df0b63b00b03b53,0x3f6be1df53f00b77,0xaf04e1df00202005,0xf1e05b0805b08004,0xbb75f099f0a1dffb,0xbb0f3fd80dfbbf3f,0x1df0075f63f00b4f,0x2d1df01b0074f04d,0x81b881a1a1b0c8f0,0x110100115b15b88,0x60f1e8905b2925b0,0xa003a0df60fa60fa,0xa0df1cde1dfa0f7f,0x880b03b20b23b003,0x1b881b6e85b2e85b,0x2ffc1df02bf0025f,0xf05b25b29a1df00f,0x5b08b1df2e0551d,0xc5d5d9c88809f05b,0xb1b1cf1be9f1b1d9,0xe1b401df1becf1bb,0x6cfd81df0cb81df2,0x9c71df91b0cbb91b,0x5d9c5d9c5d9c5d9c,0xcbf5d9c5d160df9c,0x160df9cee1df5d9c,0x5d3b9c0b5d3b9c5d,0x1df1d5bf1dbb1d0b,0xb0cf2af1d5e1df3c,0x1df81d1b1dfc1df1,0xb661df81d5bbb839,0xbba5f761df861df5,0x2f1ba6f1bbbf11df,0xc3f1d1df3e1b32f1,0xdfbb9b1dfab1df1b,0x2f19faaf51fbb2d1,0xf02201ec1632ffd1,0x101101001186f135,0xc090e81dff81df0c,0xc6ec602209fcf910,0xecec0faf60098f6e,0xc098f60f1dffe1df,0x63b00b03b98f3b6e,0xf0020200b871df0b,0x5b083e03af06e1d,0x4d1df0f91df5b08,0x2f1d1df0641df66f,0x1df0aa1dfba1df02,0x651df751dfa0f02d,0x1b002f01b6b1df0,0x5c02fd20df01b9cf,0xb5cf5bcaf5b34f1e,0xd0f5bd7f2e5bb9f5,0x4f2e5c18f6e5c5b,0x1df0e5c1f1df5c5c,0xf941df15f4e1dfbd,0x1df5b5bdd1dfcd1d,0xe1dfed1df151df05,0xe1df888451dfc4f5,0xe1df67f03f6e1df1,0x51df1bcd5b64f5b2,0xb7f1bbaf1b3cfcdc,0xfcd3e0b2e1b65f1b,0xae1dfcd6bfcd8e1d,0xd2cf611dfcd1f1df,0xdf1e0b1bcdde1dfc,0x1b76f27fbe1df7e1,0x1b1e0b1b36fee1df,0xf1be4f0f1dffe1df,0xe3b1e0b9e1df0b4c,0]) n41_cfg n41_l8 n41_len8 rfl (by decide +kernel)
def n41_d9 : List (List Nat) := n41_d9_0
theorem n41_l9 : LevelN true n41_T 9 n41_d9 := n41_l9_0
def n41_x9 := toC16 n41_d9
set_option maxHeartbeats 0 in
theorem n41_len9 : 29 = n41_d9.length := by decide +kernel
def n41_d10_0 := decStates xRoots6 wBank 9 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l10_0 : LevelN true n41_T 10 n41_d10_0 := levelStep_fast (nl := 29) (nx := n41_x9) (decHints n41_P 52 [0x3f9c0f8d0f981e3b,0xf9c1f9b1f9b2f97,0x31f3b3ba2fae3b92,0x21f811f854f80e3b,0xf8d2f8d1ff5f893f,0x1fb0fe5f84fe1f92,0xe2f71f50fa0fc2ff,0x82f51f]) n41_cfg n41_l9 n41_len9 rfl (by decide +kernel)
def n41_d10 : List (List Nat) := n41_d10_0
theorem n41_l10 : LevelN true n41_T 10 n41_d10 := n41_l10_0
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 11 := lowSearch n41_B n41_l10 (by decide +kernel)

def raw : Nat := 6196765094258208768
def wit : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [8, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n41_T) (V := 13) (p0 := 32) (p1 := 33) (p2 := 49) (p3 := 57)
    (by decide +kernel) (by decide +kernel) n41_B n41_L h hlt

end PEqualNP.Outside.V_meta_129277__k13

theorem PEqualNP.Outside.V_meta_129277__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196765094258208768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196765094258208768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129277__k13.upper, PEqualNP.Outside.V_meta_129277__k13.lower⟩
