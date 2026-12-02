import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127899__k13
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
def w1 : Nat := 0xcccccccccccccccc
def w2 : Nat := 0xf0f0f0f0f0f0f0f0
def w3 : Nat := 0xe0e0e0e0e0e0e0e0
def w4 : Nat := 0xdcdcdcdcdcdcdcdc
def w5 : Nat := 0xeeeeeeeeeeeeeeee
def w6 : Nat := 0x2222222222222222
def w7 : Nat := 0xa0a0a0a0a0a0a0a0
def w8 : Nat := 0x5050505050505050
def w9 : Nat := 0xc4c4c4c4c4c4c4c4
def w10 : Nat := 0xa2a2a2a2a2a2a2a2
def w11 : Nat := 0xa0a0a0a0a0a0a0a
def w12 : Nat := 0xc0c0c0c0c0c0c0c0
def w13 : Nat := 0xc0c0c0c0c0c0c0c
def w14 : Nat := 0xf4f4f4f4f4f4f4f4
def w15 : Nat := 0xc8c8c8c8c8c8c8c8
def w16 : Nat := 0x8888888888888888
def w17 : Nat := 0x4444444444444444
def w18 : Nat := 0xfafafafafafafafa
def w19 : Nat := 0xd0d0d0d0d0d0d0d0
def w20 : Nat := 0x8a8a8a8a8a8a8a8a
def w21 : Nat := 0x3030303030303030
def w22 : Nat := 0xf8f8f8f8f8f8f8f8
def w23 : Nat := 0xe0e0e0e0e0e0e0e
def w24 : Nat := 0x5454545454545454
def w25 : Nat := 0xfcfcfcfcfcfcfcfc
def w26 : Nat := 0xaeaeaeaeaeaeaeae
def w27 : Nat := 0xecececececececec
def w28 : Nat := 0xcececececececece
def w29 : Nat := 0xa8a8a8a8a8a8a8a8
def w30 : Nat := 0xff00ff00ff00ff00
def w31 : Nat := 0xffccffccffccffcc
def w32 : Nat := 0xff0cff0cff0cff0c
def w33 : Nat := 0x7070707070707070
def w34 : Nat := 0x8c8c8c8c8c8c8c8c
def w35 : Nat := 0x44cc44cc44cc44cc
def w36 : Nat := 0xffaaffaaffaaffaa
def w37 : Nat := 0x8c0c8c0c8c0c8c0c
def w38 : Nat := 0xaa00aa00aa00aa00
def w39 : Nat := 0xf0a0f0a0f0a0f0a0
def w40 : Nat := 0x3070307030703070
def w41 : Nat := 0x30f030f030f030f0
def w42 : Nat := 0xcc0ccc0ccc0ccc0c
def w43 : Nat := 0xb0b0b0b0b0b0b0b0
def w44 : Nat := 0xaa00aa00aa00aa
def w45 : Nat := 0x4c4c4c4c4c4c4c4c
def w46 : Nat := 0x5500550055005500
def w47 : Nat := 0x50f050f050f050f0
def w48 : Nat := 0xf000f000f000f0
def w49 : Nat := 0xcc00cc00cc00cc00
def w50 : Nat := 0xcc88cc88cc88cc88
def w51 : Nat := 0xcc44cc44cc44cc44
def w52 : Nat := 0xf050f050f050f050
def w53 : Nat := 0xf000f000f000f000
def w54 : Nat := 0x88cc88cc88cc88cc
def w55 : Nat := 0xa0f0a0f0a0f0a0f0
def w56 : Nat := 0xcc00cc00cc00cc
def w57 : Nat := 0xf030f030f030f030
def w58 : Nat := 0xccc0ccc0ccc0ccc
def w59 : Nat := 0xeaeaeaeaeaeaeaea
def w60 : Nat := 0xffc0ffc0ffc0ffc0
def w61 : Nat := 0x3f003f003f003f00
def w62 : Nat := 0x2a2a2a2a2a2a2a2a
def w63 : Nat := 0x3c3c3c3c3c3c3c3c
def w64 : Nat := 0xfc00fc00fc00fc00
def w65 : Nat := 0xfc00fc00fc00fc
def w66 : Nat := 0xf2f2f2f2f2f2f2f2
def w67 : Nat := 0xffff0000ffff0000
def w68 : Nat := 0x4444cccc4444cccc
def w69 : Nat := 0xbbff22aabbff22aa
def w70 : Nat := 0xf0f0a0a0f0f0a0a0
def w71 : Nat := 0x33ff22aa33ff22aa
def w72 : Nat := 0x4440ccc04440ccc
def w73 : Nat := 0xffffaaaaffffaaaa
def w74 : Nat := 0x8c8c0c0c8c8c0c0c
def w75 : Nat := 0x30f020a030f020a0
def w76 : Nat := 0xaaaa0000aaaa0000
def w77 : Nat := 0xfaaaa000faaaa000
def w78 : Nat := 0xfaaaf000faaaf000
def w79 : Nat := 0x3030707030307070
def w80 : Nat := 0x4400cc004400cc00
def w81 : Nat := 0x105030f0105030f0
def w82 : Nat := 0x5050f0f05050f0f0
def w83 : Nat := 0x5454fcfc5454fcfc
def w84 : Nat := 0xfcfca8a8fcfca8a8
def w85 : Nat := 0xf3f3a2a2f3f3a2a2
def w86 : Nat := 0xbaba3030baba3030
def w87 : Nat := 0xf000a000f000a000
def w88 : Nat := 0xccc08880ccc0888
def w89 : Nat := 0xcccc8888cccc8888
def w90 : Nat := 0x4040c0c04040c0c0
def w91 : Nat := 0xb0b03030b0b03030
def w92 : Nat := 0x5000f0005000f000
def w93 : Nat := 0xaeae0c0caeae0c0c
def w94 : Nat := 0xc0c08080c0c08080
def w95 : Nat := 0xcfcf8a8acfcf8a8a
def w96 : Nat := 0xcc008800cc008800
def w97 : Nat := 0xc0c4c4c0c0c4c4c
def w98 : Nat := 0x3030f0f03030f0f0
def w99 : Nat := 0xcccc0c0ccccc0c0c
def w100 : Nat := 0xffff2222ffff2222
def w101 : Nat := 0xdddd0000dddd0000
def w102 : Nat := 0xfafa0000fafa0000
def w103 : Nat := 0xfafa0000fafa
def w104 : Nat := 0xaaaa0000aaaa
def w105 : Nat := 0x5555000055550000
def w106 : Nat := 0xfcfc0000fcfc0000
def w107 : Nat := 0xfcfc0000fcfc
def w108 : Nat := 0xf0f00000f0f0
def w109 : Nat := 0xcccc0000cccc0000
def w110 : Nat := 0xf0f03030f0f03030
def w111 : Nat := 0xcccc0000cccc
def w112 : Nat := 0xf0f00000f0f00000
def w113 : Nat := 0xbbbbaaaabbbbaaaa
def w114 : Nat := 0x8888aaaa8888aaaa
def w115 : Nat := 0xc0ccccc0c0ccccc
def w116 : Nat := 0xaaaaa0a0aaaaa0a0
def w117 : Nat := 0x5555505055555050
def w118 : Nat := 0xffffccccffffcccc
def w119 : Nat := 0x3333000033330000
def w120 : Nat := 0xfffff0f0fffff0f0
def w121 : Nat := 0xf0f00000f0f0000
def w122 : Nat := 0x30003000300030
def w123 : Nat := 0xf0c0f0c0f0c0f0c
def w124 : Nat := 0xf0c0f0c0f0c0f0c0
def w125 : Nat := 0xc3c0c3c0c3c0c3c
def w126 : Nat := 0x88a888a888a888a8
def w127 : Nat := 0xccfc0000ccfc0000
def w128 : Nat := 0x7774777477747774
def w129 : Nat := 0x88b888b888b888b8
def w130 : Nat := 0xfffcfffcfffcfffc
def w131 : Nat := 0xfaeafaeafaeafaea
def w132 : Nat := 0xa2a0a2a0a2a0a2a
def w133 : Nat := 0xfffff0c0fffff0c0
def w134 : Nat := 0xf3f00000f3f0000
def w135 : Nat := 0x5554555455545554
def w136 : Nat := 0xfffc0000fffc
def w137 : Nat := 0xfcfcf0f0fcfcf0f0
def w138 : Nat := 0x3330fffc3330fffc
def w139 : Nat := 0xccfc0030ccfc0030
def w140 : Nat := 0xf3c0f3c0f3c0f3c
def w141 : Nat := 0x3330333033303330
def w142 : Nat := 0xaaa8aaa8aaa8aaa8
def w143 : Nat := 0xfffc0000fffc0000
def w144 : Nat := 0xccfcccfcccfcccfc
def w145 : Nat := 0x3300330033003300
def w146 : Nat := 0xf3f3f0f0f3f3f0f0
def w147 : Nat := 0xff88ff88ff88ff88
def w148 : Nat := 0x5f5f00005f5f0000
def w149 : Nat := 0x3f3f00003f3f0000
def w150 : Nat := 0xffccff00ffccff00
def w151 : Nat := 0xc0c0f0f0c0c0f0f0
def w152 : Nat := 0xa0aaaaa0a0aaaaa
def w153 : Nat := 0xfafaf0f0fafaf0f0
def w154 : Nat := 0xff00aa00ff00aa
def w155 : Nat := 0xff0fff0aff0fff0a
def w156 : Nat := 0xff0aff0aff0aff0a
def w157 : Nat := 0xffaaff00ffaaff00
def w158 : Nat := 0xffffff00ffffff00
def w159 : Nat := 0xf0f0a0a0f0f0a0a
def w160 : Nat := 0xf0f0fafaf0f0fafa
def w161 : Nat := 0xff00ffaaff00ffaa
def w162 : Nat := 0xff000000ff0000
def w163 : Nat := 0xf5f5f0f0f5f5f0f0
def w164 : Nat := 0xff55ff00ff55ff00
def w165 : Nat := 0xccccc0c0ccccc0c0
def w166 : Nat := 0xff0fff00ff0fff00
def w167 : Nat := 0x707000007070
def w168 : Nat := 0xfffff888fffff888
def w169 : Nat := 0xffffffff00000000
def w170 : Nat := 0x44444444cccccccc
def w171 : Nat := 0xffffffffaaaaaaaa
def w172 : Nat := 0xffff0000aaaa
def w173 : Nat := 0xf0f00000a0a0
def w174 : Nat := 0xfffff0f0ffffa0a0
def w175 : Nat := 0xfcccfcccfcccfccc
def w176 : Nat := 0xffffccccffff8888
def w177 : Nat := 0xf000c000f0008000
def w178 : Nat := 0xfff0ccc0fff0888
def w179 : Nat := 0x303000007070
def w180 : Nat := 0xccccfcfcccccfcfc
def w181 : Nat := 0xff00cf00ff008f00
def w182 : Nat := 0xf030f000f070f0
def w183 : Nat := 0x30300000f0f0
def w184 : Nat := 0xfffffcccfffff000
def w185 : Nat := 0xffff8888ffff8888
def w186 : Nat := 0xf0f0f0f0a0a0a0a0
def w187 : Nat := 0xffffcfcfffff8a8a
def w188 : Nat := 0x3030303070707070
def w189 : Nat := 0xf0f0c0c0f0f08080
def w190 : Nat := 0xff00cc00ff008800
def w191 : Nat := 0xffffccccffff0000
def w192 : Nat := 0x6666666666666666
def w193 : Nat := 0xffffffff22222222
def w194 : Nat := 0xdddddddd00000000
def w195 : Nat := 0xaaaaaaaa
def w196 : Nat := 0xffff8c8cffff8c8c
def w197 : Nat := 0xb0b0b0b030303030
def w198 : Nat := 0x50505050f0f0f0f0
def w199 : Nat := 0xaaaaaaaa00000000
def w200 : Nat := 0xcfcfcfcf8a8a8a8a
def w201 : Nat := 0xcccccccc00000000
def w202 : Nat := 0xcccccccc88888888
def w203 : Nat := 0x30303030b0b0b0b0
def w204 : Nat := 0xcccccccc44444444
def w205 : Nat := 0x7070707030303030
def w206 : Nat := 0x88888888cccccccc
def w207 : Nat := 0xcccccccc
def w208 : Nat := 0x5555555500000000
def w209 : Nat := 0x30303030f0f0f0f0
def w210 : Nat := 0x33333333cccccccc
def w211 : Nat := 0xbbbbbbbbaaaaaaaa
def w212 : Nat := 0x88888888aaaaaaaa
def w213 : Nat := 0xffffccccffff0c0c
def w214 : Nat := 0xeeeeeeeecccccccc
def w215 : Nat := 0xf0f0f0f0
def w216 : Nat := 0x3333333322222222
def w217 : Nat := 0xcccccccceeeeeeee
def w218 : Nat := 0xf0f0f0f050505050
def w219 : Nat := 0xf0f0f0f000000000
def w220 : Nat := 0xddddddddcccccccc
def w221 : Nat := 0xa0a0a0a0f0f0f0f0
def w222 : Nat := 0xbabababababababa
def w223 : Nat := 0xffffffff30303030
def w224 : Nat := 0xcfcfcfcf00000000
def w225 : Nat := 0xffffffffcccccccc
def w226 : Nat := 0xf0f0f0f0c0c0c0c0
def w227 : Nat := 0xf0f0f0f030303030
def w228 : Nat := 0x3333333300000000
def w229 : Nat := 0xc0c0c0c0f0f0f0f0
def w230 : Nat := 0xfcfcfcfccccccccc
def w231 : Nat := 0xc0c0c0ccccccccc
def w232 : Nat := 0xccccccccfcfcfcfc
def w233 : Nat := 0xcccccccc0c0c0c0c

def s0_T : Nat := 0xacacacacacacacac
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [0x4,0x8,0x20,0x80]
def s0_QM : List Nat := [0x1,0x2,0x10,0x40]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0]]
def s0_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 0x2c2c2c2c2c2c2c2c
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [0x4,0x8,0x20]
def s1_QM : List Nat := [0x1,0x2,0x10,0x40,0x80]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w1,w3],[w4,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w1,w5,w2],[w6,w1,w2],[w7,w1,w2],[w8,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [0x10]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [0x3210]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 0x6e6e6e6e6e6e6e6e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [0x2,0x4,0x8,0x20,0x40]
def s2_QM : List Nat := [0x1,0x10,0x80]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w0,w9],[w10,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w7,w0,w1],[w11,w0,w1],[w0,w12,w1],[w13,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [0x10]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [0x3210]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 0x3838383838383838
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,4,5],[0,1,2,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [0x8,0x10,0x20]
def s3_QM : List Nat := [0x1,0x2,0x4,0x40,0x80]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w1,w14],[w15,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w16,w1,w2],[w17,w1,w2],[w1,w2,w18],[w11,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [0x10]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [0x3210]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 0x3636363636363636
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,4,5],[0,3,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [0x2,0x4,0x10,0x20]
def s4_QM : List Nat := [0x1,0x8,0x40,0x80]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3,4]]
def s4_d_1 : List (List Nat) := [[w1,w18]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w0,w1,w18],[w1,w2,w18],[w1,w18],[w11,w1,w2],[w8,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 2 [0x0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 5 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 5) (nx := s4_x_2) (decHints s4_P 5 [0x43210]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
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
def s5_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 0x7a7a7a7a7a7a7a7a
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,4,5,6],[0,2,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [0x2,0x8,0x10,0x20,0x40]
def s6_QM : List Nat := [0x1,0x4,0x80]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[w0,w19],[w20,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w16,w0,w2],[w6,w0,w2],[w0,w12,w2],[w21,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [0x10]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [0x3210]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 0x7474747474747474
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,4,5,6],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [0x4,0x10,0x20,0x40]
def s7_QM : List Nat := [0x1,0x2,0x8,0x80]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 0x3434343434343434
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [0x4,0x10,0x20]
def s8_QM : List Nat := [0x1,0x2,0x8,0x40,0x80]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 31 3 5 32 1057 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w1,w22],[w9,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w16,w1,w2],[w17,w1,w2],[w1,w2,w18],[w11,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [0x10]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [0x3210]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 0x1414141414141414
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,4],[0,1,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [0x4,0x10]
def s9_QM : List Nat := [0x1,0x2,0x8,0x20,0x40,0x80]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 63 2 6 64 65 4095 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1 : List (List Nat) := [[w5,w18],[w17,w8]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w0,w5,w2],[w17,w0,w2],[w0,w1,w18],[w8,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 4 [0x1010]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [0x3210]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 0xa4a4a4a4a4a4a4a4
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,5,7],[0,1,3,4,6])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [0x4,0x20,0x80]
def s10_QM : List Nat := [0x1,0x2,0x8,0x10,0x40]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 31 3 5 32 1057 32767 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3]]
def s10_d_1 : List (List Nat) := [[w23,w0],[w24,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 2 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w0,w5,w2],[w17,w0,w2],[w0,w2,w25],[w13,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 2) (nx := s10_x_1) (decHints s10_P 2 [0x10]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 4 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 4) (nx := s10_x_2) (decHints s10_P 4 [0x3210]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 0xe2e2e2e2e2e2e2e2
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,5,6,7],[0,2,3,4])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [0x2,0x20,0x40,0x80]
def s11_QM : List Nat := [0x1,0x4,0x8,0x10]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 15 4 4 16 4369 65535 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 3 := lowSearch s11_B s11_l_2 (by decide +kernel)

def s12_T : Nat := 0x4e4e4e4e4e4e4e4e
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,6],[0,4,5,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [0x2,0x4,0x8,0x40]
def s12_QM : List Nat := [0x1,0x10,0x20,0x80]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 15 4 4 16 4369 65535 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 3 := lowSearch s12_B s12_l_2 (by decide +kernel)

def s13_T : Nat := 0x6262626262626262
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,5,6],[0,2,3,4,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [0x2,0x20,0x40]
def s13_QM : List Nat := [0x1,0x4,0x8,0x10,0x80]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 31 3 5 32 1057 32767 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3]]
def s13_d_1 : List (List Nat) := [[w0,w15],[w26,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 2 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w0,w1,w18],[w8,w0,w1],[w0,w12,w1],[w13,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 2) (nx := s13_x_1) (decHints s13_P 2 [0x10]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 4 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 4) (nx := s13_x_2) (decHints s13_P 4 [0x3210]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 0x4646464646464646
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,6],[0,3,4,5,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [0x2,0x4,0x40]
def s14_QM : List Nat := [0x1,0x8,0x10,0x20,0x80]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 31 3 5 32 1057 32767 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3]]
def s14_d_1 : List (List Nat) := [[w0,w27],[w20,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1 := toC16 s14_d_1
theorem s14_n_1 : 2 = s14_d_1.length := rfl
def s14_d_2 : List (List Nat) := [[w7,w0,w1],[w11,w0,w1],[w0,w1,w25],[w21,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 2) (nx := s14_x_1) (decHints s14_P 2 [0x10]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 4 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 4) (nx := s14_x_2) (decHints s14_P 4 [0x3210]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 0x1212121212121212
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,4],[0,2,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [0x2,0x10]
def s15_QM : List Nat := [0x1,0x4,0x8,0x20,0x40,0x80]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 63 2 6 64 65 4095 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2,3]]
def s15_d_1 : List (List Nat) := [[w5,w25],[w6,w21]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_1 : LevelN true s15_T 1 s15_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 0) rfl rfl (by decide +kernel)
def s15_x_1 := toC16 s15_d_1
theorem s15_n_1 : 2 = s15_d_1.length := rfl
def s15_d_2 : List (List Nat) := [[w1,w5,w2],[w6,w1,w2],[w0,w1,w25],[w21,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 2) (nx := s15_x_1) (decHints s15_P 4 [0x1010]) s15_cfg s15_l_1 s15_n_1 rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 4 = s15_d_2.length := rfl
def s15_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 4) (nx := s15_x_2) (decHints s15_P 4 [0x3210]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 0x5e5e5e5e5e5e5e5e
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,4,6],[0,5,7])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [0x2,0x4,0x8,0x10,0x40]
def s16_QM : List Nat := [0x1,0x20,0x80]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 7 5 3 8 4681 32767 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2,3]]
def s16_d_1 : List (List Nat) := [[w0,w14],[w26,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_1 : LevelN true s16_T 1 s16_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 0) rfl rfl (by decide +kernel)
def s16_x_1 := toC16 s16_d_1
theorem s16_n_1 : 2 = s16_d_1.length := rfl
def s16_d_2 : List (List Nat) := [[w0,w5,w2],[w17,w0,w2],[w0,w2,w25],[w13,w0,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 2) (nx := s16_x_1) (decHints s16_P 2 [0x10]) s16_cfg s16_l_1 s16_n_1 rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 4 = s16_d_2.length := rfl
def s16_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 4) (nx := s16_x_2) (decHints s16_P 4 [0x3210]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 0x6464646464646464
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,5,6],[0,1,3,4,7])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [0x4,0x20,0x40]
def s17_QM : List Nat := [0x1,0x2,0x8,0x10,0x80]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 31 3 5 32 1057 32767 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,2,3]]
def s17_d_1 : List (List Nat) := [[w0,w28],[w29,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_1 : LevelN true s17_T 1 s17_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 0) rfl rfl (by decide +kernel)
def s17_x_1 := toC16 s17_d_1
theorem s17_n_1 : 2 = s17_d_1.length := rfl
def s17_d_2 : List (List Nat) := [[w7,w0,w1],[w11,w0,w1],[w0,w1,w25],[w21,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 2) (nx := s17_x_1) (decHints s17_P 2 [0x10]) s17_cfg s17_l_1 s17_n_1 rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 4 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 4) (nx := s17_x_2) (decHints s17_P 4 [0x3210]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 0x2cac2cac2cac2cac
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s18_B s1_B s1_L (by decide +kernel)
def s18_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,5,7,10,11,13],[0,1,4,6,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [0x4,0x8,0x20,0x80,0x400,0x800,0x2000]
def s18_QM : List Nat := [0x1,0x2,0x10,0x40,0x100,0x200,0x1000,0x4000,0x8000]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0x5e0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 0xffacffacffacffac
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,5,7,8,9,10,11,12,13,14,15],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [0x4,0x8,0x20,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s19_QM : List Nat := [0x1,0x2,0x10,0x40]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 15 12 4 16 18764998447377 281474976710655 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 0xf2c0f2c0f2c0f2c
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s20_B s1_B s1_L (by decide +kernel)
def s20_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,5,8,9,10,11],[0,1,4,6,7,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [0x4,0x8,0x20,0x100,0x200,0x400,0x800]
def s20_QM : List Nat := [0x1,0x2,0x10,0x40,0x80,0x1000,0x2000,0x4000,0x8000]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [0x8e0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 0xf2a0f2a0f2a0f2a
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,5,8,9,10,11],[0,2,4,6,7,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [0x2,0x8,0x20,0x100,0x200,0x400,0x800]
def s21_QM : List Nat := [0x1,0x4,0x10,0x40,0x80,0x1000,0x2000,0x4000,0x8000]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 0x3f883f883f883f88
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s22_B s3_B s3_L (by decide +kernel)
def s22_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,7,8,9,10,11,12,13],[0,1,2,4,5,6,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [0x8,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000]
def s22_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x4000,0x8000]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [0x5e0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 0x3f223f223f223f22
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,10,14),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,5,8,9,10,11,12,13],[0,2,3,4,6,7,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [0x2,0x20,0x100,0x200,0x400,0x800,0x1000,0x2000]
def s23_QM : List Nat := [0x1,0x4,0x8,0x10,0x40,0x80,0x4000,0x8000]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_3 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 0x3f6e3f6e3f6e3f6e
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s24_B s2_B s2_L (by decide +kernel)
def s24_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,2,3,5,6,8,9,10,11,12,13],[0,4,7,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x100,0x200,0x400,0x800,0x1000,0x2000]
def s24_QM : List Nat := [0x1,0x10,0x80,0x4000,0x8000]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x4e0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 0x3474347434743474
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s25_B s8_B s8_L (by decide +kernel)
def s25_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,4,5,6,10,12,13],[0,1,3,7,8,9,11,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [0x4,0x10,0x20,0x40,0x400,0x1000,0x2000]
def s25_QM : List Nat := [0x1,0x2,0x8,0x80,0x100,0x200,0x800,0x4000,0x8000]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [0x5e0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 0x734073407340734
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s26_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s26_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false) := mkSlice (w := 0) s26_B s7_B s7_L (by decide +kernel)
def s26_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_3
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(1,0,1)]),(1,[(1,0,2)]),(2,[(1,0,2)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,4,5,8,9,10],[0,1,3,6,7,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [0x4,0x10,0x20,0x100,0x200,0x400]
def s26_QM : List Nat := [0x1,0x2,0x8,0x40,0x80,0x800,0x1000,0x2000,0x4000,0x8000]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 7 7 1023 6 10 1024 1127000493261825 1152921504606846975 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,1,5,7,2,9,6,8,3,4]]
def s26_d_2 : List (List Nat) := [[w18,w25,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_2 : LevelN true s26_T 2 s26_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 1 [0x2]) s26_cfg (LevelN_nil true s26_T 1) rfl rfl (by decide +kernel)
def s26_x_2 := toC16 s26_d_2
theorem s26_n_2 : 1 = s26_d_2.length := rfl
def s26_d_3 : List (List Nat) := [[w0,w2,w25,w31],[w0,w1,w2,w32],[w13,w0,w2,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 1) (nx := s26_x_2) (decHints s26_P 3 [0x223]) s26_cfg s26_l_2 s26_n_2 rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 3 = s26_d_3.length := rfl
def s26_d_4 : List (List Nat) := [[w0,w1,w2,w25,w30],[w13,w0,w1,w2,w30],[w0,w1,w2,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 3) (nx := s26_x_3) (decHints s26_P 20 [0x22661e2507413419,0x536]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 3 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 3) (nx := s26_x_4) (decHints s26_P 19 [0x7381e00e141142e1,0x4e05008]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 0xf8c8f8c8f8c8f8c8
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,6,7,11,12,13,14,15],[0,1,2,4,5,8,9,10])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [0x8,0x40,0x80,0x800,0x1000,0x2000,0x4000,0x8000]
def s27_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x100,0x200,0x400]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_3 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 0x1544154415441544
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,10,14),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s28_B s9_B s9_L (by decide +kernel)
def s28_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[2,6,8,10,12],[0,1,3,4,5,7,9,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [0x4,0x40,0x100,0x400,0x1000]
def s28_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [0x7e0]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 0x74ac74ac74ac74ac
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) s29_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (0xcccccccccccccccc,4,[0,2,3],true) := mkSlice (w := 2) s29_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s29_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (0x5555555555555555,3,[1,2,3],false) := mkSlice (w := 0) s29_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false) := mkSlice (w := 1) s29_B s12_B s12_L (by decide +kernel)
def s29_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xcccccccccccccccc,4,[0,2,3],true),(0xff00ff00ff00ff,3,[0,1,2],false),(0xff00ff00ff00ff00,3,[0,1,2],false),(0x5555555555555555,3,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_5
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(0,0,1)]),(1,[(3,0,1)]),(0,[(0,1,2)]),(1,[(2,1,2)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,3,5,7,10,12,13,14],[0,1,4,6,8,9,11,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [0x4,0x8,0x20,0x80,0x400,0x1000,0x2000,0x4000]
def s29_QM : List Nat := [0x1,0x2,0x10,0x40,0x100,0x200,0x800,0x8000]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 10 10 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[2,0,1,3,4,5,6,8,13,15,10,11,12,14,16,18],[21,17,19,20,22,24,25,26,31,34,37,39,7,23,27,28],[29,30,32,33,35,36,38,40,41,42,9]]
def s29_d_3 : List (List Nat) := [[w33,w34,w0,w30],[w35,w1,w2,w36],[w37,w0,w2,w30],[w38,w1,w39,w2],[w40,w0,w1,w30],[w41,w0,w42,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 6 = s29_d_3.length := rfl
def s29_d_4 : List (List Nat) := [[w33,w0,w1,w2,w30],[w33,w0,w1,w30],[w8,w16,w1,w2,w30],[w16,w1,w2,w30,w36],[w0,w43,w1,w2,w30],[w17,w7,w1,w2,w30],[w44,w17,w1,w2,w30],[w45,w0,w1,w2,w30],[w46,w7,w1,w2,w30],[w34,w0,w1,w2,w30],[w34,w0,w2,w30],[w8,w38,w1,w2,w30],[w35,w0,w1,w2,w30],[w47,w0,w1,w2,w30],[w38,w1,w2,w36],[w48,w38,w0,w1,w2],[w0,w49,w1,w2,w36],[w0,w50,w1,w2,w30],[w0,w1,w39,w2,w30],[w0,w51,w1,w2,w30],[w0,w1,w52,w2,w30],[w44,w0,w1,w53,w2],[w54,w0,w1,w2,w30],[w55,w0,w1,w2,w30],[w56,w46,w0,w1,w2],[w41,w0,w1,w2,w30],[w41,w0,w1,w30],[w48,w0,w49,w1,w2],[w0,w1,w57,w2,w30],[w56,w0,w1,w53,w2],[w58,w0,w1,w2,w30],[w0,w42,w1,w2,w30],[w0,w42,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 6) (nx := s29_x_3) (decHints s29_P 38 [0x20b3a6640612a665,0x382b10338300b01b,0x9770712977]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 33 = s29_d_4.length := by decide +kernel
def s29_d_5 : List (List Nat) := [[w16,w0,w1,w2,w30],[w17,w0,w1,w2,w30],[w7,w0,w1,w2,w30],[w8,w0,w1,w2,w30],[w38,w0,w1,w2,w30],[w0,w1,w2,w30,w36],[w44,w0,w1,w2,w30],[w46,w0,w1,w2,w30],[w0,w12,w1,w2,w30],[w0,w49,w1,w2,w30],[w56,w0,w1,w2,w30],[w0,w1,w53,w2,w30],[w48,w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 33) (nx := s29_x_4) (decHints s29_P 264 [0x3300ba40e1442422,0x242262481b440e20,0x5590e2403302b115,0x40330146b224113b,0x50e255114b440e19,0xe1451b0330148b7b,0x109b220301c155b0,0xb0e0ab045b4002c1,0x3c3cb0e03ab0458b,0xc22300331314c232,0xb04303b4336c1135,0x8c1107c220303d,0x115454eb0040054b,0xcb045020e1033012,0xe2ac9c00e100200,0x13204353fb020227,0x30c0e20eb322bc1,0x100c02cc20db0045,0xdc30e2334353102e,0x3fbfc13bb0e10ec,0xe1]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 13 = s29_d_5.length := rfl
def s29_d_6 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 13) (nx := s29_x_5) (decHints s29_P 24 [0xb3b92b8111b0b22a,0xb15b28b27b2114b6,0x19]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)

def s30_T : Nat := 0x342c342c342c342c
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s30_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s30_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (0x5555555555555555,4,[1,2,3],false) := mkSlice (w := 0) s30_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkSlice (w := 1) s30_B s14_B s14_L (by decide +kernel)
def s30_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_3
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[2,3,5,10,12,13],[0,1,4,6,7,8,9,11,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [0x4,0x8,0x20,0x400,0x1000,0x2000]
def s30_QM : List Nat := [0x1,0x2,0x10,0x40,0x80,0x100,0x200,0x800,0x4000,0x8000]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,1,2,3,8,6,7,16,4,5,9,12,13,17,10,11],[14,15,20,21,22,23,24,18,19]]
def s30_d_3 : List (List Nat) := [[w1,w59,w2,w60],[w61,w1,w59,w2],[w62,w1,w2,w60],[w62,w61,w1,w2],[w13,w21,w0,w30],[w63,w0,w1,w30],[w63,w0,w2,w30],[w29,w1,w2,w64],[w65,w29,w1,w2],[w24,w1,w2,w64],[w65,w24,w1,w2],[w13,w63,w0,w30],[w21,w63,w0,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 13 = s30_d_3.length := rfl
def s30_d_4 : List (List Nat) := [[w12,w1,w59,w2,w30],[w62,w12,w1,w2,w30],[w13,w0,w12,w2,w30],[w13,w0,w1,w2,w30],[w21,w0,w12,w1,w30],[w21,w0,w1,w2,w30],[w0,w12,w1,w2,w60],[w61,w0,w12,w1,w2],[w0,w12,w1,w25,w30],[w0,w12,w2,w25,w30],[w29,w1,w2,w25,w30],[w24,w1,w2,w25,w30],[w13,w0,w1,w25,w30],[w21,w0,w2,w25,w30],[w0,w1,w2,w64,w25],[w65,w0,w1,w2,w25],[w0,w12,w1,w2,w30],[w0,w1,w2,w25,w30],[w13,w21,w0,w1,w30],[w13,w21,w0,w2,w30],[w13,w21,w0,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 13) (nx := s30_x_3) (decHints s30_P 48 [0x1058440440653982,0x5b1b20b4b33ba69,0x1235b0b011b4b404,0x76b3ba10320]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 21 = s30_d_4.length := rfl
def s30_d_5 : List (List Nat) := [[w0,w12,w1,w2,w30],[w0,w1,w2,w25,w30],[w13,w0,w1,w2,w30],[w21,w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 21) (nx := s30_x_4) (decHints s30_P 81 [0x13b0a46532923832,0x25b2451b0b004b0e,0x2ba2b71b0b36b323,0x2332011db100cb76,0xab9b7501108b77b5,0x1107b48b2b2332bb,0xbbab9b2b40]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 4 = s30_d_5.length := rfl
def s30_d_6 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 4) (nx := s30_x_5) (decHints s30_P 24 [0x6598011032323232,0x1100110]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 7 := lowSearch s30_B s30_l_6 (by decide +kernel)

def s31_T : Nat := 0x372a372a372a372a
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s31_B s6_B s6_L (by decide +kernel)
def s31_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,5,8,9,10,12,13],[0,2,4,6,7,11,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [0x2,0x8,0x20,0x100,0x200,0x400,0x1000,0x2000]
def s31_QM : List Nat := [0x1,0x4,0x10,0x40,0x80,0x800,0x4000,0x8000]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [0x0]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 0xeac4eac4eac4eac4
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s32_B s10_B s10_L (by decide +kernel)
def s32_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[2,6,7,9,11,13,14,15],[0,1,3,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [0x4,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def s32_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x100,0x400,0x1000]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [0x0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 0x6e226e226e226e22
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,11,15),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s33_B s2_B s2_L (by decide +kernel)
def s33_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,5,9,10,11,13,14],[0,2,3,4,6,7,8,12,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [0x2,0x20,0x200,0x400,0x800,0x2000,0x4000]
def s33_QM : List Nat := [0x1,0x4,0x8,0x10,0x40,0x80,0x100,0x1000,0x8000]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_4 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [0x5e0]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T : Nat := 0x446e446e446e446e
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s34_B s2_B s2_L (by decide +kernel)
def s34_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,2,3,5,6,10,14],[0,4,7,8,9,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x400,0x4000]
def s34_QM : List Nat := [0x1,0x10,0x80,0x100,0x200,0x800,0x1000,0x2000,0x8000]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_4 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [0x5e0]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T : Nat := 0x74fc74fc74fc74fc
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s35_B s7_B s7_L (by decide +kernel)
def s35_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[2,3,4,5,6,7,10,12,13,14],[0,1,8,9,11,15])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [0x4,0x8,0x10,0x20,0x40,0x80,0x400,0x1000,0x2000,0x4000]
def s35_QM : List Nat := [0x1,0x2,0x100,0x200,0x800,0x8000]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_3 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 1 [0x0]) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 4 := lowSearch s35_B s35_l_3 (by decide +kernel)

def s36_T : Nat := 0x77fa77fa77fa77fa
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s36_B s6_B s6_L (by decide +kernel)
def s36_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[1,3,4,5,6,7,8,9,10,12,13,14],[0,2,11,15])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [0x2,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s36_QM : List Nat := [0x1,0x4,0x800,0x8000]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 15 12 4 16 18764998447377 281474976710655 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_4 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [0x5e0]) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 5 := lowSearch s36_B s36_l_4 (by decide +kernel)

def s37_T : Nat := 0xaa04aa04aa04aa04
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s37_B s10_B s10_L (by decide +kernel)
def s37_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[2,9,11,13,15],[0,1,3,4,5,6,7,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [0x4,0x200,0x800,0x2000,0x8000]
def s37_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x40,0x80,0x100,0x400,0x1000,0x4000]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_4 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 2 [0xae0]) s37_cfg (LevelN_nil true s37_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 5 := lowSearch s37_B s37_l_4 (by decide +kernel)

def s38_T : Nat := 0xfef2fef2fef2fef2
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
def s38_Z : List SliceD := []
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := fun _ h => by cases h
def s38_C : List (Nat × List (Nat × Nat × Nat)) := []
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[1,4,5,6,7,9,10,11,12,13,14,15],[0,2,3,8])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [0x2,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s38_QM : List Nat := [0x1,0x4,0x8,0x100]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 0 0 15 12 4 16 18764998447377 281474976710655 s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_3 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s38_l_3 : LevelN true s38_T 3 s38_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 0 []) s38_cfg (LevelN_nil true s38_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 4 := lowSearch s38_B s38_l_3 (by decide +kernel)

def s39_T : Nat := 0x54fe54fe54fe54fe
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false) := mkSlice (w := 0) s39_B s12_B s12_L (by decide +kernel)
def s39_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[1,2,3,4,5,6,7,10,12,14],[0,8,9,11,13,15])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x400,0x1000,0x4000]
def s39_QM : List Nat := [0x1,0x100,0x200,0x800,0x2000,0x8000]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0]]
def s39_d_3 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s39_l_3 : LevelN true s39_T 3 s39_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 1 [0x0]) s39_cfg (LevelN_nil true s39_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 4 := lowSearch s39_B s39_l_3 (by decide +kernel)

def s40_T : Nat := 0x3c383c383c383c38
def s40_R : List Nat := [0,1,2,3]
def s40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s40_B s3_B s3_L (by decide +kernel)
def s40_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[3,4,5,10,11,12,13],[0,1,2,6,7,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [0x8,0x10,0x20,0x400,0x800,0x1000,0x2000]
def s40_QM : List Nat := [0x1,0x2,0x4,0x40,0x80,0x100,0x200,0x4000,0x8000]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0]]
def s40_d_4 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s40_l_4 : LevelN true s40_T 4 s40_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 2 [0xae0]) s40_cfg (LevelN_nil true s40_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 5 := lowSearch s40_B s40_l_4 (by decide +kernel)

def s41_T : Nat := 0x3632363236323632
def s41_R : List Nat := [0,1,2,3]
def s41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s41_B s4_B s4_L (by decide +kernel)
def s41_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[1,4,5,9,10,12,13],[0,2,3,6,7,8,11,14,15])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [0x2,0x10,0x20,0x200,0x400,0x1000,0x2000]
def s41_QM : List Nat := [0x1,0x4,0x8,0x40,0x80,0x100,0x800,0x4000,0x8000]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[0]]
def s41_d_4 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s41_l_4 : LevelN true s41_T 4 s41_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 2 [0x8e0]) s41_cfg (LevelN_nil true s41_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 5 := lowSearch s41_B s41_l_4 (by decide +kernel)

def s42_T : Nat := 0x1436143614361436
def s42_R : List Nat := [0,1,2,3]
def s42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (0xff00ff00ff00ff,4,[0,1,2],false) := mkSlice (w := 0) s42_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_1 : SliceProp true s42_R s42_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s42_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_2 : SliceProp true s42_R s42_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s42_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_3 : SliceProp true s42_R s42_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s42_B s12_B s12_L (by decide +kernel)
def s42_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0x3333333333333333,3,[0,2,3],false)]
theorem s42_Z_ok : ∀ s ∈ s42_Z, SliceProp true s42_R s42_T s := by
  intro s hs
  unfold s42_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_3
  exact absurd hs (by simp)
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(1,0,2)]),(1,[(1,0,1)]),(1,[(1,0,2)])]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[1,2,4,5,10,12],[0,3,6,7,8,9,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [0x2,0x4,0x10,0x20,0x400,0x1000]
def s42_QM : List Nat := [0x1,0x8,0x40,0x80,0x100,0x200,0x800,0x2000,0x4000,0x8000]
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 7 7 1023 6 10 1024 1127000493261825 1152921504606846975 s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := [[0,2,4,7,1,9,6,8,3,5]]
def s42_d_2 : List (List Nat) := [[w5,w18,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_2 : LevelN true s42_T 2 s42_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 1 [0x2]) s42_cfg (LevelN_nil true s42_T 1) rfl rfl (by decide +kernel)
def s42_x_2 := toC16 s42_d_2
theorem s42_n_2 : 1 = s42_d_2.length := rfl
def s42_d_3 : List (List Nat) := [[w1,w5,w18,w30],[w0,w1,w66,w30],[w6,w1,w18,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_3 : LevelN true s42_T 3 s42_d_3 := levelStep_fast (nl := 1) (nx := s42_x_2) (decHints s42_P 3 [0x223]) s42_cfg s42_l_2 s42_n_2 rfl (by decide +kernel)
def s42_x_3 := toC16 s42_d_3
theorem s42_n_3 : 3 = s42_d_3.length := rfl
def s42_d_4 : List (List Nat) := [[w0,w1,w5,w2,w30],[w6,w0,w1,w2,w30],[w0,w1,w18,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_4 : LevelN true s42_T 4 s42_d_4 := levelStep_fast (nl := 3) (nx := s42_x_3) (decHints s42_P 21 [0xe21153540174093,0x622626]) s42_cfg s42_l_3 s42_n_3 rfl (by decide +kernel)
def s42_x_4 := toC16 s42_d_4
theorem s42_n_4 : 3 = s42_d_4.length := rfl
def s42_d_5 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s42_l_5 : LevelN true s42_T 5 s42_d_5 := levelStep_fast (nl := 3) (nx := s42_x_4) (decHints s42_P 20 [0x1041e00e15118738,0x4e04001e]) s42_cfg s42_l_4 s42_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 6 := lowSearch s42_B s42_l_5 (by decide +kernel)

def s43_T : Nat := 0x3f3a3f3a3f3a3f3a
def s43_R : List Nat := [0,1,2,3]
def s43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s43_s_0 : SliceProp true s43_R s43_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s43_B s5_B s5_L (by decide +kernel)
def s43_Z : List SliceD := [(0xff00ff00ff00ff,3,[0,1,2],false)]
theorem s43_Z_ok : ∀ s ∈ s43_Z, SliceProp true s43_R s43_T s := by
  intro s hs
  unfold s43_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_0
  exact absurd hs (by simp)
def s43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s43_t : Tabs := (s43_C.map (mkCut true s43_Z),[],[[]],[1,3,4,5,8,9,10,11,12,13],[0,2,6,7,14,15])
set_option maxHeartbeats 0 in
theorem s43_tp : TabsP true s43_R s43_T s43_t := mkTabsP (cutsGood s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM : List Nat := [0x2,0x8,0x10,0x20,0x100,0x200,0x400,0x800,0x1000,0x2000]
def s43_QM : List Nat := [0x1,0x4,0x40,0x80,0x4000,0x8000]
def s43_C16 := toC16 s43_t.cuts
def s43_K16 := toC16 (s43_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_cfg : DagCfg true s43_R s43_T s43_E s43_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s43_PM s43_QM s43_C16 s43_K16 := mkDagCfg s43_B s43_tp (by decide +kernel)
def s43_P : List (List Nat) := [[0]]
def s43_d_3 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s43_l_3 : LevelN true s43_T 3 s43_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s43_P 1 [0x0]) s43_cfg (LevelN_nil true s43_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 4 := lowSearch s43_B s43_l_3 (by decide +kernel)

def s44_T : Nat := 0x1132113211321132
def s44_R : List Nat := [0,1,2,3]
def s44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s44_s_0 : SliceProp true s44_R s44_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkSlice (w := 0) s44_B s15_B s15_L (by decide +kernel)
def s44_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s44_Z_ok : ∀ s ∈ s44_Z, SliceProp true s44_R s44_T s := by
  intro s hs
  unfold s44_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s44_s_0
  exact absurd hs (by simp)
def s44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s44_t : Tabs := (s44_C.map (mkCut true s44_Z),[],[[]],[1,4,5,8,12],[0,2,3,6,7,9,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s44_tp : TabsP true s44_R s44_T s44_t := mkTabsP (cutsGood s44_Z_ok (by decide +kernel)) (by decide +kernel)
def s44_PM : List Nat := [0x2,0x10,0x20,0x100,0x1000]
def s44_QM : List Nat := [0x1,0x4,0x8,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s44_C16 := toC16 s44_t.cuts
def s44_K16 := toC16 (s44_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_cfg : DagCfg true s44_R s44_T s44_E s44_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s44_PM s44_QM s44_C16 s44_K16 := mkDagCfg s44_B s44_tp (by decide +kernel)
def s44_P : List (List Nat) := [[0]]
def s44_d_4 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s44_l_4 : LevelN true s44_T 4 s44_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s44_P 2 [0x7e0]) s44_cfg (LevelN_nil true s44_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_L : LowN true s44_R s44_T 5 := lowSearch s44_B s44_l_4 (by decide +kernel)

def s45_T : Nat := 0x3730373037303730
def s45_R : List Nat := [0,1,2,3]
def s45_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s45_B : baseOK s45_T s45_R s45_E = true := by decide +kernel
def s45_Z : List SliceD := []
theorem s45_Z_ok : ∀ s ∈ s45_Z, SliceProp true s45_R s45_T s := fun _ h => by cases h
def s45_C : List (Nat × List (Nat × Nat × Nat)) := []
def s45_t : Tabs := (s45_C.map (mkCut true s45_Z),[],[[]],[4,5,8,9,10,12,13],[0,1,2,3,6,7,11,14,15])
set_option maxHeartbeats 0 in
theorem s45_tp : TabsP true s45_R s45_T s45_t := mkTabsP (cutsGood s45_Z_ok (by decide +kernel)) (by decide +kernel)
def s45_PM : List Nat := [0x10,0x20,0x100,0x200,0x400,0x1000,0x2000]
def s45_QM : List Nat := [0x1,0x2,0x4,0x8,0x40,0x80,0x800,0x4000,0x8000]
def s45_C16 := toC16 s45_t.cuts
def s45_K16 := toC16 (s45_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s45_cfg : DagCfg true s45_R s45_T s45_E s45_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s45_PM s45_QM s45_C16 s45_K16 := mkDagCfg s45_B s45_tp (by decide +kernel)
def s45_P : List (List Nat) := [[0]]
def s45_d_3 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s45_l_3 : LevelN true s45_T 3 s45_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s45_P 0 []) s45_cfg (LevelN_nil true s45_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s45_L : LowN true s45_R s45_T 4 := lowSearch s45_B s45_l_3 (by decide +kernel)

def s46_T : Nat := 0xeac8eac8eac8eac8
def s46_R : List Nat := [0,1,2,3]
def s46_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
def s46_Z : List SliceD := []
theorem s46_Z_ok : ∀ s ∈ s46_Z, SliceProp true s46_R s46_T s := fun _ h => by cases h
def s46_C : List (Nat × List (Nat × Nat × Nat)) := []
def s46_t : Tabs := (s46_C.map (mkCut true s46_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s46_tp : TabsP true s46_R s46_T s46_t := mkTabsP (cutsGood s46_Z_ok (by decide +kernel)) (by decide +kernel)
def s46_PM : List Nat := [0x8,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def s46_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x100,0x400,0x1000]
def s46_C16 := toC16 s46_t.cuts
def s46_K16 := toC16 (s46_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_cfg : DagCfg true s46_R s46_T s46_E s46_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s46_PM s46_QM s46_C16 s46_K16 := mkDagCfg s46_B s46_tp (by decide +kernel)
def s46_P : List (List Nat) := [[0]]
def s46_d_3 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s46_l_3 : LevelN true s46_T 3 s46_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s46_P 0 []) s46_cfg (LevelN_nil true s46_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s46_L : LowN true s46_R s46_T 4 := lowSearch s46_B s46_l_3 (by decide +kernel)

def s47_T : Nat := 0x7a707a707a707a70
def s47_R : List Nat := [0,1,2,3]
def s47_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s47_B : baseOK s47_T s47_R s47_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s47_s_0 : SliceProp true s47_R s47_T (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) s47_B s6_B s6_L (by decide +kernel)
def s47_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s47_Z_ok : ∀ s ∈ s47_Z, SliceProp true s47_R s47_T s := by
  intro s hs
  unfold s47_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s47_s_0
  exact absurd hs (by simp)
def s47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s47_t : Tabs := (s47_C.map (mkCut true s47_Z),[],[[]],[4,5,6,9,11,12,13,14],[0,1,2,3,7,8,10,15])
set_option maxHeartbeats 0 in
theorem s47_tp : TabsP true s47_R s47_T s47_t := mkTabsP (cutsGood s47_Z_ok (by decide +kernel)) (by decide +kernel)
def s47_PM : List Nat := [0x10,0x20,0x40,0x200,0x800,0x1000,0x2000,0x4000]
def s47_QM : List Nat := [0x1,0x2,0x4,0x8,0x80,0x100,0x400,0x8000]
def s47_C16 := toC16 s47_t.cuts
def s47_K16 := toC16 (s47_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s47_cfg : DagCfg true s47_R s47_T s47_E s47_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s47_PM s47_QM s47_C16 s47_K16 := mkDagCfg s47_B s47_tp (by decide +kernel)
def s47_P : List (List Nat) := [[0]]
def s47_d_4 : List (List Nat) := [[w0,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s47_l_4 : LevelN true s47_T 4 s47_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s47_P 2 [0x5e0]) s47_cfg (LevelN_nil true s47_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s47_L : LowN true s47_R s47_T 5 := lowSearch s47_B s47_l_4 (by decide +kernel)

def s48_T : Nat := 0xfff2cac0fff2cac
def s48_R : List Nat := [0,1,2,3,4]
def s48_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,7,15),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s48_B : baseOK s48_T s48_R s48_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s48_s_0 : SliceProp true s48_R s48_T (0xffff0000ffff,5,[0,1,2,3],false) := mkSlice (w := 0) s48_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_1 : SliceProp true s48_R s48_T (0xff00ff00ff00ff00,5,[0,1,2,4],false) := mkSlice (w := 8) s48_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_2 : SliceProp true s48_R s48_T (0x3333333333333333,5,[0,2,3,4],false) := mkSlice (w := 0) s48_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_3 : SliceProp true s48_R s48_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false) := mkSlice (w := 1) s48_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_4 : SliceProp true s48_R s48_T (0x5555555555555555,4,[1,2,3,4],false) := mkSlice (w := 0) s48_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_5 : SliceProp true s48_R s48_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false) := mkSlice (w := 4) s48_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_6 : SliceProp true s48_R s48_T (0xaaaa0000aaaa,4,[1,2,3],false) := mkSlice (w := 1) s48_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_7 : SliceProp true s48_R s48_T (0x3300330033003300,4,[0,2,4],false) := mkSlice (w := 8) s48_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_8 : SliceProp true s48_R s48_T (0xaa00aa00aa00aa00,4,[1,2,4],false) := mkSlice (w := 9) s48_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s48_s_9 : SliceProp true s48_R s48_T (0xff000000ff00,4,[0,1,2],false) := mkSlice (w := 8) s48_B s1_B s1_L (by decide +kernel)
def s48_Z : List SliceD := [(0xffff0000ffff,5,[0,1,2,3],false),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0x5555555555555555,4,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0xaaaa0000aaaa,4,[1,2,3],false),(0x3300330033003300,4,[0,2,4],false),(0xaa00aa00aa00aa00,4,[1,2,4],false),(0xff000000ff00,4,[0,1,2],false)]
theorem s48_Z_ok : ∀ s ∈ s48_Z, SliceProp true s48_R s48_T s := by
  intro s hs
  unfold s48_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s48_s_9
  exact absurd hs (by simp)
def s48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[])]
def s48_t : Tabs := (s48_C.map (mkCut true s48_Z),[],[[]],[2,3,5,7,10,11,13,16,17,18,19,20,21,22,23,24,25,26,27],[0,1,4,6,8,9,12,14,15,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s48_tp : TabsP true s48_R s48_T s48_t := mkTabsP (cutsGood s48_Z_ok (by decide +kernel)) (by decide +kernel)
def s48_PM : List Nat := [0x4,0x8,0x20,0x80,0x400,0x800,0x2000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000]
def s48_QM : List Nat := [0x1,0x2,0x10,0x40,0x100,0x200,0x1000,0x4000,0x8000,0x10000000,0x20000000,0x40000000,0x80000000]
def s48_C16 := toC16 s48_t.cuts
def s48_K16 := toC16 (s48_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s48_cfg : DagCfg true s48_R s48_T s48_E s48_t 10 10 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s48_PM s48_QM s48_C16 s48_K16 := mkDagCfg s48_B s48_tp (by decide +kernel)
def s48_P : List (List Nat) := [[0,1,2,3,5,6,9,4,8,7,10,11]]
def s48_d_5 : List (List Nat) := [[w7,w1,w2,w30,w67],[w0,w1,w53,w2,w67]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s48_l_5 : LevelN true s48_T 5 s48_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s48_P 16 [0x41196681e4557533,0x6]) s48_cfg (LevelN_nil true s48_T 4) rfl rfl (by decide +kernel)
def s48_x_5 := toC16 s48_d_5
theorem s48_n_5 : 2 = s48_d_5.length := rfl
def s48_d_6 : List (List Nat) := [[w0,w1,w2,w30,w67]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s48_l_6 : LevelN true s48_T 6 s48_d_6 := levelStep_fast (nl := 2) (nx := s48_x_5) (decHints s48_P 22 [0xe23e01e11e3a31e2,0x5e01e10b13e01e11]) s48_cfg s48_l_5 s48_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s48_L : LowN true s48_R s48_T 7 := lowSearch s48_B s48_l_6 (by decide +kernel)

def s49_T : Nat := 0x777347407773474
def s49_R : List Nat := [0,1,2,3,4]
def s49_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,6,14),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s49_B : baseOK s49_T s49_R s49_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s49_s_0 : SliceProp true s49_R s49_T (0xff00ff00ff00ff00,6,[0,1,2,4],false) := mkSlice (w := 8) s49_B s26_B s26_L (by decide +kernel)
def s49_Z : List SliceD := [(0xff00ff00ff00ff00,6,[0,1,2,4],false)]
theorem s49_Z_ok : ∀ s ∈ s49_Z, SliceProp true s49_R s49_T s := by
  intro s hs
  unfold s49_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s49_s_0
  exact absurd hs (by simp)
def s49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s49_t : Tabs := (s49_C.map (mkCut true s49_Z),[],[[]],[2,4,5,6,10,12,13,16,17,18,20,21,22,24,25,26],[0,1,3,7,8,9,11,14,15,19,23,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s49_tp : TabsP true s49_R s49_T s49_t := mkTabsP (cutsGood s49_Z_ok (by decide +kernel)) (by decide +kernel)
def s49_PM : List Nat := [0x4,0x10,0x20,0x40,0x400,0x1000,0x2000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000]
def s49_QM : List Nat := [0x1,0x2,0x8,0x80,0x100,0x200,0x800,0x4000,0x8000,0x80000,0x800000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s49_C16 := toC16 s49_t.cuts
def s49_K16 := toC16 (s49_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s49_cfg : DagCfg true s49_R s49_T s49_E s49_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s49_PM s49_QM s49_C16 s49_K16 := mkDagCfg s49_B s49_tp (by decide +kernel)
def s49_P : List (List Nat) := [[0]]
def s49_d_6 : List (List Nat) := [[w0,w1,w2,w30,w67]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s49_l_6 : LevelN true s49_T 6 s49_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s49_P 2 [0x1cfe0]) s49_cfg (LevelN_nil true s49_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s49_L : LowN true s49_R s49_T 7 := lowSearch s49_B s49_l_6 (by decide +kernel)

def s50_T : Nat := 0x34742cac34742cac
def s50_R : List Nat := [0,1,2,3,4]
def s50_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,7,15),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s50_B : baseOK s50_T s50_R s50_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s50_s_0 : SliceProp true s50_R s50_T (0xff00ff00ff00ff,7,[0,1,2,4],false) := mkSlice (w := 0) s50_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_1 : SliceProp true s50_R s50_T (0xff00ff00ff00ff00,7,[0,1,2,4],false) := mkSlice (w := 8) s50_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_2 : SliceProp true s50_R s50_T (0xffff0000ffff,5,[0,1,2,3],false) := mkSlice (w := 0) s50_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_3 : SliceProp true s50_R s50_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s50_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_4 : SliceProp true s50_R s50_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false) := mkSlice (w := 4) s50_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_5 : SliceProp true s50_R s50_T (0xcccccccccccccccc,5,[0,2,3,4],true) := mkSlice (w := 2) s50_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_6 : SliceProp true s50_R s50_T (0x5555555555555555,5,[1,2,3,4],false) := mkSlice (w := 0) s50_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_7 : SliceProp true s50_R s50_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false) := mkSlice (w := 1) s50_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_8 : SliceProp true s50_R s50_T (0xff000000ff00,4,[0,1,2],false) := mkSlice (w := 8) s50_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_9 : SliceProp true s50_R s50_T (0x5500550055005500,4,[1,2,4],false) := mkSlice (w := 8) s50_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_10 : SliceProp true s50_R s50_T (0xaa00aa00aa00aa00,4,[1,2,4],false) := mkSlice (w := 9) s50_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_11 : SliceProp true s50_R s50_T (0xff000000ff000000,4,[0,1,2],false) := mkSlice (w := 24) s50_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_12 : SliceProp true s50_R s50_T (0xc0c0c0c0c0c0c0c0,4,[0,3,4],false) := mkSlice (w := 6) s50_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_13 : SliceProp true s50_R s50_T (0x5555000055550000,4,[1,2,3],false) := mkSlice (w := 16) s50_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_14 : SliceProp true s50_R s50_T (0xaaaa0000aaaa,4,[1,2,3],false) := mkSlice (w := 1) s50_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_15 : SliceProp true s50_R s50_T (0xf000f000f000f0,4,[0,1,4],false) := mkSlice (w := 4) s50_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_16 : SliceProp true s50_R s50_T (0xcc00cc00cc00cc,4,[0,2,4],true) := mkSlice (w := 2) s50_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_17 : SliceProp true s50_R s50_T (0xff000000ff,3,[0,1,2],false) := mkSlice (w := 0) s50_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_18 : SliceProp true s50_R s50_T (0x55005500550055,3,[1,2,4],false) := mkSlice (w := 0) s50_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s50_s_19 : SliceProp true s50_R s50_T (0xaa00aa00aa00aa,3,[1,2,4],false) := mkSlice (w := 1) s50_B s12_B s12_L (by decide +kernel)
def s50_Z : List SliceD := [(0xff00ff00ff00ff,7,[0,1,2,4],false),(0xff00ff00ff00ff00,7,[0,1,2,4],false),(0xffff0000ffff,5,[0,1,2,3],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0xcccccccccccccccc,5,[0,2,3,4],true),(0x5555555555555555,5,[1,2,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0xff000000ff00,4,[0,1,2],false),(0x5500550055005500,4,[1,2,4],false),(0xaa00aa00aa00aa00,4,[1,2,4],false),(0xff000000ff000000,4,[0,1,2],false),(0xc0c0c0c0c0c0c0c0,4,[0,3,4],false),(0x5555000055550000,4,[1,2,3],false),(0xaaaa0000aaaa,4,[1,2,3],false),(0xf000f000f000f0,4,[0,1,4],false),(0xcc00cc00cc00cc,4,[0,2,4],true),(0xff000000ff,3,[0,1,2],false),(0x55005500550055,3,[1,2,4],false),(0xaa00aa00aa00aa,3,[1,2,4],false)]
theorem s50_Z_ok : ∀ s ∈ s50_Z, SliceProp true s50_R s50_T s := by
  intro s hs
  unfold s50_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s50_s_19
  exact absurd hs (by simp)
def s50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3),(1,0,3)]),(1,[(0,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(1,[(3,1,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(0,[(0,2,3)]),(0,[(2,2,3)])]
def s50_t : Tabs := (s50_C.map (mkCut true s50_Z),[],[[]],[2,3,5,7,10,11,13,18,20,21,22,26,28,29],[0,1,4,6,8,9,12,14,15,16,17,19,23,24,25,27,30,31])
set_option maxHeartbeats 0 in
theorem s50_tp : TabsP true s50_R s50_T s50_t := mkTabsP (cutsGood s50_Z_ok (by decide +kernel)) (by decide +kernel)
def s50_PM : List Nat := [0x4,0x8,0x20,0x80,0x400,0x800,0x2000,0x40000,0x100000,0x200000,0x400000,0x4000000,0x10000000,0x20000000]
def s50_QM : List Nat := [0x1,0x2,0x10,0x40,0x100,0x200,0x1000,0x4000,0x8000,0x10000,0x20000,0x80000,0x800000,0x1000000,0x2000000,0x8000000,0x40000000,0x80000000]
def s50_C16 := toC16 s50_t.cuts
def s50_K16 := toC16 (s50_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s50_cfg : DagCfg true s50_R s50_T s50_E s50_t 37 37 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s50_PM s50_QM s50_C16 s50_K16 := mkDagCfg s50_B s50_tp (by decide +kernel)
def s50_P : List (List Nat) := [[2,4,3,5,6,12,7,8,0,1,9,10,13,11,15,14],[17,38,39,42,53,54,55,56,40,41,44,49,50,51,37,43],[45,47,52,57,25,48,61,46,58,59,60,19,62,63,66,67],[18,16,64,65,73,75,24,26,27,28,68,69,70,71,72,74],[76,77,78,20,21,22,23,29,30,31,32,33,34,35,36,79],[80,81]]
def s50_d_3 : List (List Nat) := [[w68,w69,w1,w2],[w68,w12,w70,w30],[w71,w68,w1,w2],[w72,w1,w2,w73],[w41,w74,w0,w67],[w75,w76,w1,w2],[w1,w70,w2,w77],[w1,w70,w2,w78],[w58,w79,w0,w67]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s50_l_3 : LevelN true s50_T 3 s50_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s50_P 0 []) s50_cfg (LevelN_nil true s50_T 2) rfl rfl (by decide +kernel)
def s50_x_3 := toC16 s50_d_3
theorem s50_n_3 : 9 = s50_d_3.length := rfl
def s50_d_4 : List (List Nat) := [[w80,w68,w1,w2,w73],[w68,w12,w2,w30,w73],[w21,w68,w2,w30,w73],[w68,w49,w1,w2,w73],[w68,w1,w53,w2,w73],[w68,w1,w70,w2,w30],[w72,w0,w1,w2,w67],[w74,w0,w49,w2,w67],[w81,w0,w1,w2,w67],[w41,w82,w0,w1,w67],[w76,w12,w1,w70,w30],[w83,w1,w2,w30,w73],[w76,w1,w2,w84,w30],[w76,w1,w2,w85,w30],[w13,w76,w1,w70,w30],[w86,w1,w2,w30,w73],[w76,w49,w1,w70,w2],[w76,w1,w87,w70,w2],[w76,w1,w53,w70,w2],[w79,w0,w1,w53,w67],[w88,w0,w1,w2,w67],[w58,w0,w89,w2,w67],[w75,w0,w1,w2,w67]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s50_l_4 : LevelN true s50_T 4 s50_d_4 := levelStep_fast (nl := 9) (nx := s50_x_3) (decHints s50_P 21 [0xeb9db6bdb7b6b3c7,0x5c9fb0b4c8b6beb9,0x8b5c9]) s50_cfg s50_l_3 s50_n_3 rfl (by decide +kernel)
def s50_x_4 := toC16 s50_d_4
theorem s50_n_4 : 23 = s50_d_4.length := rfl
def s50_d_5 : List (List Nat) := [[w33,w0,w1,w53,w67],[w34,w0,w49,w2,w67],[w90,w0,w1,w2,w30,w67],[w0,w91,w1,w2,w30,w67],[w80,w68,w0,w1,w2,w67],[w68,w1,w2,w30,w73],[w68,w0,w12,w2,w30,w67],[w21,w68,w0,w2,w30,w67],[w68,w0,w49,w1,w2,w67],[w68,w0,w1,w53,w2,w67],[w74,w0,w1,w2,w30,w67],[w92,w82,w0,w1,w2,w67],[w82,w0,w1,w25,w30,w67],[w21,w82,w0,w1,w30,w67],[w82,w0,w49,w1,w2,w67],[w82,w0,w1,w53,w2,w67],[w76,w12,w1,w2,w30,w73],[w76,w1,w2,w25,w30,w73],[w13,w76,w1,w2,w30,w73],[w21,w76,w1,w2,w30,w73],[w76,w1,w70,w2,w30],[w83,w0,w1,w2,w30,w67],[w0,w93,w1,w2,w30,w67],[w0,w86,w1,w2,w30,w67],[w0,w94,w1,w2,w30,w67],[w0,w12,w1,w70,w30,w67],[w0,w89,w2,w25,w30,w67],[w0,w1,w2,w84,w30,w67],[w0,w1,w2,w85,w30,w67],[w13,w0,w89,w2,w30,w67],[w13,w0,w1,w70,w30,w67],[w0,w1,w95,w2,w30,w67],[w79,w0,w1,w2,w30,w67],[w0,w96,w89,w1,w2,w67],[w0,w49,w89,w1,w2,w67],[w0,w89,w1,w53,w2,w67],[w97,w0,w1,w2,w30,w67],[w0,w49,w1,w70,w2,w67],[w0,w1,w87,w70,w2,w67],[w0,w1,w53,w70,w2,w67],[w98,w0,w1,w53,w67],[w0,w49,w99,w2,w67]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s50_l_5 : LevelN true s50_T 5 s50_d_5 := levelStep_fast (nl := 23) (nx := s50_x_4) (decHints s50_P 153 [0x3c79899855995599,0x7db7b6b1b1b73c00,0xb071b1b8b7eb1b1b,0xb890eb4c8db987b6,0x98ccfb35c800479f,0x20c75bac06c75b6b,0x7b5b707c2c1c25b7,0x2c6c1b0b1e1b8b1b,0x810bbb0bab220b9b,0x626c98897c89ac29,0x982c2981c0980c12,0xcb18c8980b9cb892,0xbb0b9abec89b89dc,0x5599550e98]) s50_cfg s50_l_4 s50_n_4 rfl (by decide +kernel)
def s50_x_5 := toC16 s50_d_5
theorem s50_n_5 : 42 = s50_d_5.length := by decide +kernel
def s50_d_6 : List (List Nat) := [[w33,w0,w1,w2,w30,w67],[w8,w16,w1,w2,w30,w67],[w0,w1,w2,w30,w100],[w0,w1,w101,w2,w30],[w0,w43,w1,w2,w30,w67],[w17,w7,w1,w2,w30,w67],[w45,w0,w1,w2,w30,w67],[w0,w1,w2,w102,w30],[w103,w0,w1,w2,w30],[w34,w0,w1,w2,w30,w67],[w68,w0,w1,w2,w30,w67],[w82,w0,w1,w2,w30,w67],[w76,w1,w2,w30,w73],[w76,w0,w12,w1,w2,w30,w67],[w76,w0,w1,w2,w25,w30,w67],[w13,w76,w0,w1,w2,w30,w67],[w21,w76,w0,w1,w2,w30,w67],[w0,w12,w1,w2,w30,w67,w73],[w0,w1,w2,w25,w30,w67,w73],[w13,w0,w1,w2,w30,w67,w73],[w21,w0,w1,w2,w30,w67,w73],[w0,w89,w1,w2,w30,w67],[w0,w1,w70,w2,w30,w67],[w104,w0,w12,w1,w2,w30,w67],[w104,w0,w1,w2,w25,w30,w67],[w104,w13,w0,w1,w2,w30,w67],[w104,w21,w0,w1,w2,w30,w67],[w105,w0,w12,w1,w2,w30,w67],[w105,w0,w1,w2,w25,w30,w67],[w13,w105,w0,w1,w2,w30,w67],[w21,w105,w0,w1,w2,w30,w67],[w29,w1,w2,w30,w67],[w24,w1,w2,w30,w67],[w0,w1,w2,w106,w30],[w107,w0,w1,w2,w30],[w98,w0,w1,w2,w30,w67],[w108,w0,w109,w1,w2,w30],[w0,w1,w110,w2,w30,w67],[w111,w0,w1,w112,w2,w30],[w113,w1,w2,w30,w67],[w114,w1,w2,w30,w67],[w115,w0,w1,w2,w30,w67],[w116,w1,w2,w30,w67],[w117,w1,w2,w30,w67],[w0,w99,w1,w2,w30,w67]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s50_l_6 : LevelN true s50_T 6 s50_d_6 := levelStep_fast (nl := 42) (nx := s50_x_5) (decHints s50_P 821 [0x2089984461163113,0xb5aa3ca5a0e54402,0xb4116461b4433461,0xe31e25e43e3a5a51,0x1e35e21ea5a1e27,0x575e07e31e05e41e,0x86641146631311e7,0x60b50b0e50220899,0x541b64331b6110e4,0x9986116441331a5a,0x1e6a5a0e54402208,0x71e01e11e61e03e1,0xde21e03e11e01e75,0xb50b1e11e61e11e6,0x41146631133e11e0,0xb0b0e56602208998,0x23320b554b0b0b6,0x8997988ebdb117b0,0x4c008b044b0e41e0,0x1121b07cc0075cfb,0x97988ac006c337b2,0x7c72c1c0c441e089,0xbbab9b29e08b4e07,0xe7bd71e21e7bd7cb,0xc4c37b0507e28c21,0xdc0100c175b9b3b9,0xec02075bab643bcd,0xbb3bdd025b74601,0xbed1c1fb35b703fc,0x11d522bc70d9bcb3,0x2070d32dab649c3b,0xd2210d7cd3b1227d,0x746dd3b14d33dbb8,0x3ed3bcbfd223020d,0xf00f11bc2266030,0xd2d02208990b9881,0x61b0b30f220b20f3,0xd3bc228c20e60101,0xe24b0b40f4d1d39,0xf02208990b988ad,0x21275d4b250e20b5,0xd7124b22075d644b,0x505d746324b2025,0x75b641b01075b1b,0x31b05b746011b02,0xe15e41e11e3025b7,0x1e11e31ea7e17e31,0x1e0b7e17e31e15e6,0x1e11e71e01e11e3,0xe21e03e11e03e31e,0xe31e11e2b1e11e3d,0x9800211246643e13,0xf7570e54b51e089,0xb0e0230221b00776,0x106464757501201,0x2208998222b0e51,0x1b2102001b0e22b5,0x5e61e3752075030,0x1e757031e07e31e,0xe07e31e05e41e35e,0x20046645e01e7571,0x70e51e08998211,0xe11e21e41e11e475,0xe2123e11e21ea5a1,0x1e11e21e61e11e65,0x5e23e11e21e0b50b,0x99801102251b6464,0xb2b70f2b0e502208,0x2b5222]) s50_cfg s50_l_5 s50_n_5 rfl (by decide +kernel)
def s50_x_6 := toC16 s50_d_6
theorem s50_n_6 : 45 = s50_d_6.length := by decide +kernel
def s50_d_7 : List (List Nat) := [[w16,w0,w1,w2,w30,w67],[w0,w1,w5,w2,w30,w67],[w6,w0,w1,w2,w30,w67],[w17,w0,w1,w2,w30,w67],[w7,w0,w1,w2,w30,w67],[w0,w1,w2,w18,w30,w67],[w11,w0,w1,w2,w30,w67],[w8,w0,w1,w2,w30,w67],[w76,w0,w1,w2,w30,w67],[w0,w1,w2,w30,w67,w73],[w104,w0,w1,w2,w30,w67],[w105,w0,w1,w2,w30,w67],[w0,w12,w1,w2,w30,w67],[w0,w1,w2,w25,w30,w67],[w13,w0,w1,w2,w30,w67],[w21,w0,w1,w2,w30,w67],[w0,w109,w1,w2,w30,w67],[w0,w1,w2,w30,w67,w118],[w111,w0,w1,w2,w30,w67],[w119,w0,w1,w2,w30,w67],[w0,w1,w112,w2,w30,w67],[w0,w1,w2,w30,w67,w120],[w108,w0,w1,w2,w30,w67],[w121,w0,w1,w2,w30,w67]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s50_l_7 : LevelN true s50_T 7 s50_d_7 := levelStep_fast (nl := 45) (nx := s50_x_6) (decHints s50_P 1502 [0x43c41410e46440e3,0x3042424048494948,0xe41b3e46b4e40e34,0x31b3aa380fa35350,0x51b51b1ea80fa31b,0x646464363e3431ea,0x1313500fe3646464,0x30383993393881e3,0xe50b0baa50b03232,0x1313e3433a0ba0b1,0x388339399338353,0x42e3db033237b233,0xa1e51ea5abe39e43,0xb61610e60e40e31e,0x626260686969686e,0x466468b4340e3440,0xb353564b4664646,0xb31b34b30ba390f,0xb51b54b0b0baa90f,0xc43430e40e1a0ba0,0x2404849494846444,0xe40e1418b2e40424,0x1b1eaa0fa51151b8,0xb11b1aa1a0fa51b5,0x163e14164641ea11,0x32e152e164646464,0x8ce11e50b0baa50b,0x21fb011819911918,0x411a0ba0b015c211,0x991181e150e130e1,0xe401212101881191,0xea5a1e15e4142e11,0xe60e11ea7e11e51,0x69696860e4cc6363,0x66466b4062626068,0x464b46464140e144,0xb0baab0f0b511566,0xba1b0f0b51b54b0,0x200a0ba0b11b14b1,0xe010e06c0e030e0,0xe0880090990080ac,0xe00c0401e44b6e40,0x1e7c0f79b7c2c1c1,0x1b1e01e7c0f71e0,0x464646466461b42e,0xbbbab2e0220c0406,0xb00b0b77d0f0b8cc,0xf0b32e2dc200e24,0xe2ec202200b0b77d,0x9282928282022012,0xb0e230e20e00e292,0x9292824b0e210e24,0x2005e44b2e40e282,0xe0fa2d1dbcfc0402,0xaa77e0fa0220aa77,0xe020e022000e24b0,0x1b0e010e01b0e030,0x464640e080909080,0xd042e0646466461b,0xe01e7f0f74d3d8d7,0x455e01e7f0f701b1,0x3b51155335654565,0xe17dfcab1c3b9c9c,0x8599559588550e30,0x5330e13105252505,0x5155155353535535,0xe11e39c3b9c3b151,0xe3b00f162e1fd142,0x133e1318dbcbb2c1,0x8199119188ce17e3,0x120f2112110f011,0x151140e160e11e3b,0x101881191991181e,0x1e3b1e1533501212,0x355132e13d1dcb7c,0xe31e3b7e13535355,0x33835330e140e360,0x323230388339399,0xb3b6d6d3b51151e3,0xe3130e1334d2d8c9,0xb6d3b15151551557,0xb331b004060e06d3,0xe04b001e74b551b4,0x908030f0e010e022,0x301f735350e08090,0x1e701f72e030377,0x72b1e51e32e09d1e,0x7e362e24202202b7,0xb2b7752b2e022030,0x2022012e25202202,0x263e292928292828,0x40f0e210e20e040e,0xb331b0e282929282,0xe202b772b1b551b1,0xb7311f2b35351b00,0x7711f2b030220032,0xe022000e2ad02b2b,0x20060f41e050f62,0x9099008050e010e,0x1e71e51e30e0880,0x1e757032e07e31e,0x4060e04b551b5e,0xe04b1e01e74b111b,0x21f751150070f031,0x908020e0ad1e01e7,0x177121f70e08090,0x2b772b1e11e56e01,0xf262e241f2420220,0x202b2b7752b1e151,0x220103e132e25202,0x92829282820223e0,0xe230e240e263e292,0x2829292820e061f0,0x2b1b111b1b551b0e,0xb511500e21b02b77,0xe29d02b2b7731f2,0x220012b7131f2b0,0xe040e061e022001,0x9099008020050e03,0x1e71e11e50e08800,0xe11e01e7571e11e0,0x2e012e03]) s50_cfg s50_l_6 s50_n_6 rfl (by decide +kernel)
def s50_x_7 := toC16 s50_d_7
theorem s50_n_7 : 24 = s50_d_7.length := rfl
def s50_d_8 : List (List Nat) := [[w0,w1,w2,w30,w67]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s50_l_8 : LevelN true s50_T 8 s50_d_8 := levelStep_fast (nl := 24) (nx := s50_x_7) (decHints s50_P 36 [0xfb4c8bebdb7b6b3c,0xc1c0cac6ccc5c1e8,0xcbbbab9b891e87c2,0x1e8fcecdc8c891e8]) s50_cfg s50_l_7 s50_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s50_L : LowN true s50_R s50_T 9 := lowSearch s50_B s50_l_8 (by decide +kernel)

def s51_T : Nat := 0x7774ffac7774ffac
def s51_R : List Nat := [0,1,2,3,4]
def s51_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s51_B : baseOK s51_T s51_R s51_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s51_s_0 : SliceProp true s51_R s51_T (0xff00ff00ff00ff,7,[0,1,2,4],false) := mkSlice (w := 0) s51_B s29_B s29_L (by decide +kernel)
def s51_Z : List SliceD := [(0xff00ff00ff00ff,7,[0,1,2,4],false)]
theorem s51_Z_ok : ∀ s ∈ s51_Z, SliceProp true s51_R s51_T s := by
  intro s hs
  unfold s51_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s51_s_0
  exact absurd hs (by simp)
def s51_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s51_t : Tabs := (s51_C.map (mkCut true s51_Z),[],[[]],[2,3,5,7,8,9,10,11,12,13,14,15,18,20,21,22,24,25,26,28,29,30],[0,1,4,6,16,17,19,23,27,31])
set_option maxHeartbeats 0 in
theorem s51_tp : TabsP true s51_R s51_T s51_t := mkTabsP (cutsGood s51_Z_ok (by decide +kernel)) (by decide +kernel)
def s51_PM : List Nat := [0x4,0x8,0x20,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s51_QM : List Nat := [0x1,0x2,0x10,0x40,0x10000,0x20000,0x80000,0x800000,0x8000000,0x80000000]
def s51_C16 := toC16 s51_t.cuts
def s51_K16 := toC16 (s51_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s51_cfg : DagCfg true s51_R s51_T s51_E s51_t 1 1 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s51_PM s51_QM s51_C16 s51_K16 := mkDagCfg s51_B s51_tp (by decide +kernel)
def s51_P : List (List Nat) := [[0]]
def s51_d_7 : List (List Nat) := [[w0,w1,w2,w30,w67]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s51_l_7 : LevelN true s51_T 7 s51_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s51_P 2 [0x18fe0]) s51_cfg (LevelN_nil true s51_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s51_L : LowN true s51_R s51_T 8 := lowSearch s51_B s51_l_7 (by decide +kernel)

def s52_T : Nat := 0x7340f2c07340f2c
def s52_R : List Nat := [0,1,2,3,4]
def s52_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s52_B : baseOK s52_T s52_R s52_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s52_s_0 : SliceProp true s52_R s52_T (0xff00ff00ff00ff,7,[0,1,2,4],false) := mkSlice (w := 0) s52_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s52_s_1 : SliceProp true s52_R s52_T (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) s52_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s52_s_2 : SliceProp true s52_R s52_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false) := mkSlice (w := 1) s52_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s52_s_3 : SliceProp true s52_R s52_T (0x3333333333333333,5,[0,2,3,4],false) := mkSlice (w := 0) s52_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s52_s_4 : SliceProp true s52_R s52_T (0x5555555555555555,5,[1,2,3,4],false) := mkSlice (w := 0) s52_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s52_s_5 : SliceProp true s52_R s52_T (0xffff0000ffff,5,[0,1,2,3],false) := mkSlice (w := 0) s52_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s52_s_6 : SliceProp true s52_R s52_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false) := mkSlice (w := 0) s52_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s52_s_7 : SliceProp true s52_R s52_T (0x333300003333,4,[0,2,3],false) := mkSlice (w := 0) s52_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s52_s_8 : SliceProp true s52_R s52_T (0x55005500550055,4,[1,2,4],false) := mkSlice (w := 0) s52_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s52_s_9 : SliceProp true s52_R s52_T (0xaa00aa00aa00aa,4,[1,2,4],false) := mkSlice (w := 1) s52_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s52_s_10 : SliceProp true s52_R s52_T (0xaaaa0000aaaa,4,[1,2,3],false) := mkSlice (w := 1) s52_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s52_s_11 : SliceProp true s52_R s52_T (0xff000000ff,4,[0,1,2],false) := mkSlice (w := 0) s52_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s52_s_12 : SliceProp true s52_R s52_T (0x1111111111111111,4,[2,3,4],false) := mkSlice (w := 0) s52_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s52_s_13 : SliceProp true s52_R s52_T (0xff000000ff0000,4,[0,1,2],false) := mkSlice (w := 16) s52_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s52_s_14 : SliceProp true s52_R s52_T (0x5555000055550000,4,[1,2,3],false) := mkSlice (w := 16) s52_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s52_s_15 : SliceProp true s52_R s52_T (0xaaaa0000aaaa0000,4,[1,2,3],false) := mkSlice (w := 17) s52_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s52_s_16 : SliceProp true s52_R s52_T (0xa0a0a0a0a0a0a0a,3,[1,3,4],false) := mkSlice (w := 1) s52_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s52_s_17 : SliceProp true s52_R s52_T (0xf0f00000f0f0000,3,[0,1,3],false) := mkSlice (w := 16) s52_B s7_B s7_L (by decide +kernel)
def s52_Z : List SliceD := [(0xff00ff00ff00ff,7,[0,1,2,4],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0x5555555555555555,5,[1,2,3,4],false),(0xffff0000ffff,5,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0x333300003333,4,[0,2,3],false),(0x55005500550055,4,[1,2,4],false),(0xaa00aa00aa00aa,4,[1,2,4],false),(0xaaaa0000aaaa,4,[1,2,3],false),(0xff000000ff,4,[0,1,2],false),(0x1111111111111111,4,[2,3,4],false),(0xff000000ff0000,4,[0,1,2],false),(0x5555000055550000,4,[1,2,3],false),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0xa0a0a0a0a0a0a0a,3,[1,3,4],false),(0xf0f00000f0f0000,3,[0,1,3],false)]
theorem s52_Z_ok : ∀ s ∈ s52_Z, SliceProp true s52_R s52_T s := by
  intro s hs
  unfold s52_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s52_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s52_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s52_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s52_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s52_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s52_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s52_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s52_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s52_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s52_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s52_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s52_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s52_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s52_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s52_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s52_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s52_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s52_s_17
  exact absurd hs (by simp)
def s52_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(2,[(1,0,1)]),(2,[(1,0,1),(1,0,2)]),(14,[(1,0,2)]),(2,[(1,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(2,[(0,0,3),(1,0,2)]),(2,[(1,0,2),(2,0,1)]),(0,[(3,1,2)]),(0,[(1,1,2),(0,1,2)]),(7,[(0,0,1)]),(7,[(3,0,1)]),(15,[(1,0,2)]),(10,[(1,0,2)]),(15,[(3,0,2)]),(0,[(3,1,2),(1,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2),(3,1,2)]),(1,[(1,1,3)]),(1,[(1,1,2),(1,1,3)]),(12,[(0,0,2)]),(15,[(1,0,1),(1,0,2)]),(0,[(1,1,2),(2,1,2)]),(1,[(1,1,2)]),(12,[(2,0,2)]),(1,[(2,1,2),(1,1,3)]),(0,[(0,1,2),(3,1,2)])]
def s52_t : Tabs := (s52_C.map (mkCut true s52_Z),[],[[]],[2,3,5,8,9,10,11,18,20,21,24,25,26],[0,1,4,6,7,12,13,14,15,16,17,19,22,23,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s52_tp : TabsP true s52_R s52_T s52_t := mkTabsP (cutsGood s52_Z_ok (by decide +kernel)) (by decide +kernel)
def s52_PM : List Nat := [0x4,0x8,0x20,0x100,0x200,0x400,0x800,0x40000,0x100000,0x200000,0x1000000,0x2000000,0x4000000]
def s52_QM : List Nat := [0x1,0x2,0x10,0x40,0x80,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x80000,0x400000,0x800000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s52_C16 := toC16 s52_t.cuts
def s52_K16 := toC16 (s52_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s52_cfg : DagCfg true s52_R s52_T s52_E s52_t 45 45 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s52_PM s52_QM s52_C16 s52_K16 := mkDagCfg s52_B s52_tp (by decide +kernel)
def s52_P : List (List Nat) := [[3,7,4,8,5,1,2,12,0,10,6,11,20,9,13,34],[31,23,14,26,27,35,19,16,28,37,17,22,15,30,21,36],[49,50,18,45,46,47,48,51,52,61,53,55,62,71,77,29],[38,54,57,81,41,56,58,59,63,64,68,69,70,78,82,84],[86,99,60,65,66,67,72,73,40,79,80,83,24,25,74,75],[76,85,87,43,94,100,101,102,103,104,105,106,107,110,117,118],[126,127,88,89,90,91,95,96,97,98,108,109,111,112,39,32],[42,92,93,33,113,114,121,122,131,132,133,44,115,116,119,120],[123,124,125,128,129,130]]
def s52_d_3 : List (List Nat) := [[w122,w123,w0,w101],[w29,w124,w106,w31],[w122,w123,w29,w67],[w123,w29,w106,w31],[w125,w123,w0,w67],[w122,w123,w0,w106],[w122,w123,w114,w67],[w122,w123,w126,w67],[w122,w123,w0,w127]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s52_l_3 : LevelN true s52_T 3 s52_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s52_P 0 []) s52_cfg (LevelN_nil true s52_T 2) rfl rfl (by decide +kernel)
def s52_x_3 := toC16 s52_d_3
theorem s52_n_3 : 9 = s52_d_3.length := rfl
def s52_d_4 : List (List Nat) := [[w0,w124,w22,w31,w67],[w123,w0,w22,w31,w67],[w128,w0,w2,w31,w67],[w129,w0,w2,w31,w67],[w122,w123,w16,w0,w67],[w0,w101,w124,w2,w31],[w0,w101,w2,w31,w130],[w122,w0,w101,w2,w31],[w123,w0,w101,w2,w31],[w122,w123,w6,w0,w67],[w29,w2,w31,w130,w67],[w65,w29,w2,w31,w67],[w29,w2,w106,w30,w31],[w29,w124,w25,w31,w67],[w123,w29,w25,w31,w67],[w122,w29,w2,w31,w67],[w29,w2,w106,w25,w31],[w29,w2,w106,w31],[w107,w29,w2,w25,w31],[w29,w124,w2,w31,w67],[w123,w29,w2,w31,w67],[w24,w124,w25,w31,w67],[w123,w24,w25,w31,w67],[w24,w2,w106,w25,w31],[w107,w24,w2,w25,w31],[w125,w0,w2,w31,w67],[w123,w0,w124,w25,w67],[w0,w124,w2,w106,w31],[w124,w131,w25,w31,w67],[w132,w124,w25,w31,w67],[w125,w0,w124,w31,w67],[w125,w0,w25,w31,w67],[w0,w124,w25,w31,w133],[w134,w0,w124,w25,w31],[w0,w124,w106,w25,w31],[w107,w0,w124,w25,w31],[w122,w123,w0,w25,w67],[w122,w0,w2,w106,w31],[w123,w0,w2,w106,w31],[w123,w0,w106,w25,w31],[w107,w123,w0,w25,w31],[w0,w2,w106,w31,w130],[w65,w0,w2,w106,w31],[w135,w1,w2,w32,w67],[w136,w0,w1,w2,w32],[w0,w124,w137,w31,w67],[w123,w0,w137,w31,w67],[w138,w0,w2,w31,w67],[w0,w139,w2,w31,w67],[w122,w123,w0,w109,w67],[w114,w124,w2,w31,w67],[w114,w2,w31,w130,w67],[w122,w114,w2,w31,w67],[w123,w114,w2,w31,w67],[w122,w123,w119,w0,w67],[w132,w134,w1,w2,w31],[w140,w0,w1,w2,w67],[w140,w0,w1,w31,w67],[w141,w142,w2,w31,w67],[w142,w1,w2,w31,w143],[w141,w135,w2,w31,w67],[w141,w0,w2,w31,w143],[w136,w141,w0,w2,w31],[w122,w126,w2,w31,w67],[w122,w0,w127,w2,w31],[w122,w123,w0,w144,w67],[w122,w140,w0,w1,w67],[w123,w140,w0,w1,w67]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s52_l_4 : LevelN true s52_T 4 s52_d_4 := levelStep_fast (nl := 9) (nx := s52_x_3) (decHints s52_P 75 [0x11f311b311f131b3,0x39c1bdb2b0e8c1b1,0xdbbc9c1b4dacbcac,0x31b4ddbacdb1b3bb,0xc33f1eb5d5b5c5c1,0xcbc10e6cac9c33f5,0xb35b1315b3b5b5d6,0xfcdc0ecc1b15b311,0xabfcdc]) s52_cfg s52_l_3 s52_n_3 rfl (by decide +kernel)
def s52_x_4 := toC16 s52_d_4
theorem s52_n_4 : 68 = s52_d_4.length := by decide +kernel
def s52_d_5_0 : List (List Nat) := [[w0,w2,w22,w31,w67],[w16,w0,w124,w2,w31,w67],[w16,w0,w2,w31,w130,w67],[w122,w16,w0,w2,w31,w67],[w123,w16,w0,w2,w31,w67],[w0,w2,w66,w31,w67],[w0,w101,w2,w31],[w6,w0,w124,w2,w31,w67],[w6,w0,w2,w31,w130,w67],[w122,w6,w0,w2,w31,w67],[w123,w6,w0,w2,w31,w67],[w0,w2,w25,w60,w67],[w63,w0,w2,w25,w30,w67],[w63,w0,w2,w30,w67],[w21,w29,w2,w25,w30,w67],[w29,w2,w25,w30,w31,w67],[w29,w2,w25,w31,w67],[w29,w1,w2,w30,w130,w67],[w65,w29,w1,w2,w30,w67],[w29,w1,w2,w106,w25,w30],[w29,w1,w2,w106,w30],[w107,w29,w1,w2,w25,w30],[w29,w2,w31,w67],[w24,w1,w2,w25,w31,w67],[w24,w2,w25,w30,w31,w67],[w24,w2,w25,w31,w67],[w56,w24,w2,w25,w30,w67],[w145,w24,w1,w2,w25,w67],[w24,w1,w2,w30,w130,w67],[w65,w24,w1,w2,w30,w67],[w24,w1,w2,w106,w25,w30],[w107,w24,w1,w2,w25,w30],[w21,w0,w2,w25,w31,w67],[w21,w0,w2,w106,w25,w30],[w0,w1,w124,w25,w31,w67],[w123,w0,w1,w25,w31,w67],[w107,w0,w1,w2,w25,w31],[w0,w124,w2,w25,w31,w67],[w0,w124,w25,w31,w67],[w122,w0,w2,w25,w31,w67],[w123,w0,w2,w25,w31,w67],[w123,w0,w25,w31,w67],[w0,w2,w106,w25,w31],[w0,w2,w106,w31],[w107,w0,w2,w25,w31],[w0,w2,w106,w25,w30,w31],[w0,w1,w2,w106,w30,w130],[w65,w0,w1,w2,w106,w30],[w107,w0,w2,w25,w30,w31],[w107,w56,w0,w2,w25,w30],[w107,w145,w0,w1,w2,w25],[w107,w0,w1,w2,w30,w130],[w107,w65,w0,w1,w2,w30],[w0,w1,w2,w32,w130,w67],[w13,w0,w124,w2,w31,w67],[w13,w0,w2,w31,w130,w67],[w122,w13,w0,w2,w31,w67],[w21,w0,w1,w124,w31,w67],[w123,w21,w0,w1,w31,w67],[w0,w2,w137,w31,w67],[w0,w109,w124,w2,w31,w67],[w0,w109,w2,w31,w130,w67],[w122,w0,w109,w2,w31,w67],[w123,w0,w109,w2,w31,w67],[w114,w2,w31,w67],[w0,w2,w146,w31,w67],[w119,w0,w124,w2,w31,w67],[w119,w0,w2,w31,w130,w67],[w122,w119,w0,w2,w31,w67],[w123,w119,w0,w2,w31,w67],[w1,w124,w2,w131,w31,w67],[w132,w1,w124,w2,w31,w67],[w122,w0,w1,w124,w31,w67],[w123,w0,w1,w124,w2,w67],[w0,w1,w124,w2,w31,w133],[w134,w0,w1,w124,w2,w31],[w0,w1,w124,w2,w130,w67],[w0,w1,w124,w31,w130,w67],[w142,w1,w2,w31,w130,w67],[w135,w1,w2,w31,w130,w67]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s52_l_5_0 : LevelN true s52_T 5 s52_d_5_0 := levelStep_fast (nl := 68) (nx := s52_x_4) (decHints s52_P 472 [0x113bbbb1e3bb0e3,0x1b0e12b2b119c8c0,0xb3ac11b32b8c02b1,0x2b2b05c2b3bc1b12,0x16b0c3300335c9c3,0xfcdccc6c5e15e33e,0xc2b311b32b6c321f,0xddc32b32b1b12b3c,0xcb76dfc2b36b86,0x2fb1cb7fb1cb7fb1,0x77bb71b7d33ad0d3,0xddbec370f0d3cdbd,0xb0d2bdb1b1bdd1b1,0xd7ddb7bec9ad37bd,0xded9e3dd1c0edb1,0x2c4d735e1b80f70f,0xf90f773775b2b2b3,0xd00f5b4dfd2b2ba0,0x9343f4d3bb4d3bb4,0x7800f7b91cfddb1c,0x7bb12c1b1ab80041,0xc0fb0f2d1eb10fed,0x2d51f41f90fbd31f,0x9bf0fe0f20f3dd0f,0x2d80f8030f8d70f8,0xfcd9b2d0001f6b8d,0xc5d61f40f8dd0fa0,0xf115bfd5b5d5b1de,0x30f50f0beb140fe0,0x1e11e5b1e11e5b0b,0xb4e101f30f50fb0f,0xff0f1100f1b1bdd1,0xf50f0b5b7d3b3b61,0xf13b50f95d0b0b71,0x153feb13b3b1b171,0xf71c7b0b43f53feb,0xf721f9b882f1ab72,0xf81f121f789b181,0x377ababd0f89bab1,0x1a2f92f00175b337,0xeb1eb0e13b3b1eb1,0xf713b92f03b711f1,0x1f3b173f3b163f11,0x5e391fa2f13b3b09,0x1e2fd2fc2fb2f1e1,0xb2f006b0c1e1335e,0x3b1c2f13b72c181f,0xfd2f13b13b3b12c7,0x2b60fe2f3b16b860,0xf732b5b2c3c0f21f,0xd6b8ab89ba1f1b31,0xb13d81f3b1b2cab2,0x1f9b20f10ba1f5b3,0xbe1fd1f2bc1f04fb,0x2c5bf1f31]) s52_cfg s52_l_4 s52_n_4 rfl (by decide +kernel)
def s52_d_5_1 : List (List Nat) := [[w141,w0,w2,w31,w130,w67],[w122,w0,w1,w2,w130,w67],[w123,w0,w1,w31,w130,w67],[w0,w1,w2,w31,w143,w130],[w136,w0,w1,w2,w31,w130],[w122,w0,w144,w2,w31,w67],[w122,w123,w0,w1,w2,w67],[w122,w123,w0,w1,w31,w67],[w122,w123,w0,w1,w67]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s52_l_5_1 : LevelN true s52_T 5 s52_d_5_1 := levelStep_fast (nl := 68) (nx := s52_x_4) (decHints s52_P 40 [0x812f02fabf1fd1f8,0xb02f5be1fabab8ab,0xff2f9b812f2c1b13,0xfc1fab8db1f22f03,0xd0f22f23f13fabd0,0x60f91f6d5cabab]) s52_cfg s52_l_4 s52_n_4 rfl (by decide +kernel)
def s52_d_5 : List (List Nat) := (s52_d_5_0 ++ s52_d_5_1)
theorem s52_l_5 : LevelN true s52_T 5 s52_d_5 := (LevelN_append s52_l_5_0 s52_l_5_1)
def s52_x_5 := toC16 s52_d_5
theorem s52_n_5 : 89 = s52_d_5.length := by decide +kernel
def s52_d_6 : List (List Nat) := [[w0,w1,w2,w22,w30,w67],[w33,w0,w1,w2,w30,w67],[w0,w1,w2,w147,w67],[w16,w0,w2,w31,w67],[w0,w1,w2,w66,w30,w67],[w0,w1,w19,w2,w30,w67],[w0,w1,w101,w2,w30],[w6,w0,w2,w31,w67],[w148,w0,w1,w2,w30],[w62,w1,w2,w30,w67],[w0,w1,w2,w60,w67],[w149,w0,w1,w2,w30],[w0,w12,w2,w25,w30,w67],[w29,w1,w2,w25,w30,w67],[w29,w1,w2,w30,w67],[w24,w1,w2,w25,w30,w67],[w21,w0,w1,w2,w25,w30,w67],[w21,w0,w2,w25,w30,w67],[w0,w1,w2,w25,w31,w67],[w0,w2,w25,w31,w67],[w0,w1,w2,w106,w25,w30],[w0,w1,w2,w106,w30],[w107,w0,w1,w2,w25,w30],[w0,w1,w2,w32,w67],[w13,w21,w0,w2,w30,w67],[w13,w0,w2,w31,w67],[w21,w0,w1,w2,w31,w67],[w0,w109,w2,w31,w67],[w119,w0,w2,w31,w67],[w0,w1,w124,w2,w31,w67],[w0,w1,w2,w31,w130,w67],[w122,w0,w1,w2,w31,w67],[w123,w0,w1,w2,w31,w67],[w0,w1,w2,w137,w30,w67],[w98,w0,w1,w2,w30,w67],[w0,w1,w2,w150,w67],[w114,w1,w2,w30,w67],[w0,w1,w2,w146,w30,w67],[w0,w151,w1,w2,w30,w67],[w152,w1,w2,w30,w67]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s52_l_6 : LevelN true s52_T 6 s52_d_6 := levelStep_fast (nl := 89) (nx := s52_x_5) (decHints s52_P 1034 [0x37c6260e27c0e200,0x1e08c30060600212,0x24557b5441833811,0x5548a38006006266,0xe09e21e0a11e0224,0x5e11e31e080083,0xe312e02b2e08c003,0xc9c3e10e33c333c2,0x776060225e15cbca,0x833822336c376060,0x2a26020a60724554,0x382237a760607b0e,0x34e11e4de245548a,0x330e01e35e41e1cc,0x10e31180e381e36c,0x3113c5e33c33cc13,0x1b1b10d6dfcdc113,0x9e29e41e211b1b11,0xe21e03a3a3e1a11a,0xe02e1a1a3a3abe09,0xad001e11e7a77a1,0xa0ca0ca1e080082e,0xe05e41e01e42e1a1,0xba0ba7e01e9a99a1,0x9b0bd7d0a0cb7000,0xd0e767c7fb13e0ad,0x1d31e7ec70f7cd7c,0xb90f7b80fdbed3dd,0xf37331e7de2db7b7,0x31e7b1e31e71e3a0,0xffd0ecb7cb72771e,0xf2b77b0f2d10f00,0x51f1c9941f2b31fc,0x83f3d00cb7091c1c,0xcbcda83f81e0fb10,0x2b7730770fb20f00,0x3d03d2e03cfd2b3,0xb8f0fe0f0010109b,0xbb714c18d1e188b4,0xbb37bba0fec37bb7,0xe017bb1bb7bb710f,0xf61f40f4b01f30f0,0x40f4b84b1ebeb150,0xfebeb72f171f189b,0xfed5d1ebeb0e182,0x120f0e1941f95d98,0x59d2e171f92f120f,0x1e91e10b63fa2f0b,0xb0e11e41e11e91e4,0xe41e0b1e41e172f0,0xc7b1c7b90f7b4111,0x8d0efb1fb11c51f1,0x3b11b2f91f82f73f,0xe15e71e03bd2fc2f,0xe2f6b1e080083e01,0x1e0a0bda05e16b6b,0x4b0032e0abaaab,0xf60f1e15e712e00c,0x32b2b35e16bb1fa1,0x1e188b4b8004b03d,0xfc1f108b0e03d070,0xe17115e7031e0d1,0xf1f1003b2e0e1f00,0xe14c1e1f2f12f02f,0x122f1103f37e14c0,0x2c72c70e080e181e,0x3f13f171e12c72c7,0x4c4e14c11a3f93f2,0x4f33c14f2b3dc9c1,0xf8060f080c802b72,0xcc1f60f01f30fe0,0x42f8b32f13ff1f0c,0x144f3b4c3b34f16b,0xcac42f32fc3fb3f1,0x3c64f2b32b754f3f,0x8b74f8b9b9ba1f4b,0xf52fc3fb3f23f02f,0x184f52f8b62f6b62,0x2b2b314c3b94f3b1,0x52f0c32f4b4ba4f3,0xf40f6dbc13b3b14b,0xf32f93f12f8b8bb1,0x2b2b3f3fe3fd3f52,0x4b62f0886b8006b3,0xf0d5c13b3b10c42f,0xb6bd1f6b50f61ff0,0xd3f62f42fa3ff2f6,0x6962627299f3fe3f,0xe0e1f0b005050049,0x50e480b0b849d443,0x5005266240b459d,0x41e0a945548a0b80,0x83e01e45e91e04,0xe1de25e41e0b1e08,0xe41e31e41e103f34,0x2f0b150501162625,0x55080b0b81e4112,0xa0b8440550946262,0xa41411a100455a08,0xa1e43e1a11ade244,0x5e43a3]) s52_cfg s52_l_5 s52_n_5 rfl (by decide +kernel)
def s52_x_6 := toC16 s52_d_6
theorem s52_n_6 : 40 = s52_d_6.length := by decide +kernel
def s52_d_7 : List (List Nat) := [[w16,w0,w1,w2,w30,w67],[w6,w0,w1,w2,w30,w67],[w7,w0,w1,w2,w30,w67],[w11,w0,w1,w2,w30,w67],[w76,w0,w1,w2,w30,w67],[w0,w12,w1,w2,w30,w67],[w0,w1,w2,w25,w30,w67],[w13,w0,w1,w2,w30,w67],[w21,w0,w1,w2,w30,w67],[w0,w1,w2,w31,w67],[w0,w109,w1,w2,w30,w67],[w119,w0,w1,w2,w30,w67],[w0,w1,w112,w2,w30,w67],[w121,w0,w1,w2,w30,w67]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s52_l_7 : LevelN true s52_T 7 s52_d_7 := levelStep_fast (nl := 40) (nx := s52_x_6) (decHints s52_P 809 [0x9c0e08c0e01e606,0x50e0881e0ac3008,0x625e620e601e6405,0x1e35e0bc34e0622e,0xe25c0e21e6065e1,0x2551e280e232826c,0x23e626e606cc4225,0xe30dc373070701e6,0x3117b7b11e310100,0xe600e2720262613,0x252551e280e23282,0xe624e625e626fc42,0xa97790e3733a77a1,0x26261e39a7ba3a3,0xe232820e600e272,0x26621e6425250e28,0x37331e7622e626e6,0x397b7b91e397790e,0xe200e212020e51e,0x580e232821c0e21c,0xe5625e626621e656,0xe5451e342e57e164,0x606d0206060e046,0xb2e01e11e7a77a1e,0xe0881e00d0c00808,0xe07d00ad40050551,0x7702e1a1a0ca0cab,0x67ccdbd277c77c70,0x17c77c7670f67c27,0xec1dec007d00177c,0x4b0ed4bdd4b01d8b,0xb4b9b0e010104b9b,0x1e4b89b19d9d19b4,0x9d59d90f480f189b,0xe019b4b14155a0f,0x6b00804b2e020606,0x405050e0881e0fd,0xe000f3e01e15e71e,0x5e11e6b5e010f6b0,0x4b1dec276a6cb2a,0x4a88b8ba8b8b8a0e,0xa7cba0770415a5fb,0xdec0017cb1cb7cb7,0x8b8b02d8b000f001,0x11afba8ba8ba1010,0x3c70dc77bc01fbfb,0xd0173c13c73c73c7,0xb0f00e82d10f0edd,0xd51f41f31fc0f101,0xe014c4c114c4c13,0x542e55e91e060206,0x80e0f0e020f0e00e,0x505881e0f0f0b00,0xb03e51e0b0f0b4e,0x6466442446e5451e,0xe430f0e40e58d244,0x50580e40b48401f0,0x10101e5455e90110,0xe5050e10c0f0b110,0x41e11e542e51e0b2,0x99a6440f42464642,0x40414041e5451e9a,0x4844e5453e1a11a4,0x50ba0ba54580e40b,0x4246464241e543e,0xe40b4840e500e414,0x142e55e91e154580,0x47e5451e0b42e57e]) s52_cfg s52_l_6 s52_n_6 rfl (by decide +kernel)
def s52_x_7 := toC16 s52_d_7
theorem s52_n_7 : 14 = s52_d_7.length := rfl
def s52_d_8 : List (List Nat) := [[w0,w1,w2,w30,w67]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s52_l_8 : LevelN true s52_T 8 s52_d_8 := levelStep_fast (nl := 14) (nx := s52_x_7) (decHints s52_P 35 [0xc1e86bc6ac69c68c,0x6d88fcdccc6c6555,0x557d1e8ad550d0e8,0x1e8bd]) s52_cfg s52_l_7 s52_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s52_L : LowN true s52_R s52_T 9 := lowSearch s52_B s52_l_8 (by decide +kernel)

def s53_T : Nat := 0x7370f2a07370f2a
def s53_R : List Nat := [0,1,2,3,4]
def s53_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s53_B : baseOK s53_T s53_R s53_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s53_s_0 : SliceProp true s53_R s53_T (0xff00ff00ff00ff,5,[0,1,2,4],false) := mkSlice (w := 0) s53_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s53_s_1 : SliceProp true s53_R s53_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false) := mkSlice (w := 0) s53_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s53_s_2 : SliceProp true s53_R s53_T (0xcccccccccccccccc,5,[0,2,3,4],false) := mkSlice (w := 2) s53_B s44_B s44_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s53_s_3 : SliceProp true s53_R s53_T (0xffff0000ffff0000,4,[0,1,2,3],true) := mkSlice (w := 16) s53_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s53_s_4 : SliceProp true s53_R s53_T (0x3333333333333333,4,[0,2,3,4],false) := mkSlice (w := 0) s53_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s53_s_5 : SliceProp true s53_R s53_T (0xffff0000ffff,4,[0,1,2,3],false) := mkSlice (w := 0) s53_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s53_s_6 : SliceProp true s53_R s53_T (0x5555555555555555,4,[1,2,3,4],false) := mkSlice (w := 0) s53_B s45_B s45_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s53_s_7 : SliceProp true s53_R s53_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],true) := mkSlice (w := 1) s53_B s46_B s46_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s53_s_8 : SliceProp true s53_R s53_T (0xc0c0c0c0c0c0c0c,4,[0,3,4],false) := mkSlice (w := 2) s53_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s53_s_9 : SliceProp true s53_R s53_T (0xcc00cc00cc00cc,4,[0,2,4],false) := mkSlice (w := 2) s53_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s53_s_10 : SliceProp true s53_R s53_T (0xf000f000f000f,4,[0,1,4],false) := mkSlice (w := 0) s53_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s53_s_11 : SliceProp true s53_R s53_T (0x333300003333,3,[0,2,3],false) := mkSlice (w := 0) s53_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s53_s_12 : SliceProp true s53_R s53_T (0x1111111111111111,3,[2,3,4],false) := mkSlice (w := 0) s53_B s7_B s7_L (by decide +kernel)
def s53_Z : List SliceD := [(0xff00ff00ff00ff,5,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0xcccccccccccccccc,5,[0,2,3,4],false),(0xffff0000ffff0000,4,[0,1,2,3],true),(0x3333333333333333,4,[0,2,3,4],false),(0xffff0000ffff,4,[0,1,2,3],false),(0x5555555555555555,4,[1,2,3,4],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],true),(0xc0c0c0c0c0c0c0c,4,[0,3,4],false),(0xcc00cc00cc00cc,4,[0,2,4],false),(0xf000f000f000f,4,[0,1,4],false),(0x333300003333,3,[0,2,3],false),(0x1111111111111111,3,[2,3,4],false)]
theorem s53_Z_ok : ∀ s ∈ s53_Z, SliceProp true s53_R s53_T s := by
  intro s hs
  unfold s53_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s53_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s53_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s53_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s53_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s53_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s53_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s53_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s53_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s53_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s53_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s53_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s53_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s53_s_12
  exact absurd hs (by simp)
def s53_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[])]
def s53_t : Tabs := (s53_C.map (mkCut true s53_Z),[],[[]],[1,3,5,8,9,10,11,16,17,18,20,21,24,25,26],[0,2,4,6,7,12,13,14,15,19,22,23,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s53_tp : TabsP true s53_R s53_T s53_t := mkTabsP (cutsGood s53_Z_ok (by decide +kernel)) (by decide +kernel)
def s53_PM : List Nat := [0x2,0x8,0x20,0x100,0x200,0x400,0x800,0x10000,0x20000,0x40000,0x100000,0x200000,0x1000000,0x2000000,0x4000000]
def s53_QM : List Nat := [0x1,0x4,0x10,0x40,0x80,0x1000,0x2000,0x4000,0x8000,0x80000,0x400000,0x800000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s53_C16 := toC16 s53_t.cuts
def s53_K16 := toC16 (s53_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s53_cfg : DagCfg true s53_R s53_T s53_E s53_t 13 13 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s53_PM s53_QM s53_C16 s53_K16 := mkDagCfg s53_B s53_tp (by decide +kernel)
def s53_P : List (List Nat) := [[3,0,2,4,1,5,6,7,10,9,11,8,14,13,12,15],[17,18,19,22,23,25,16,20,21,24,26,27,28,30,33,29],[31,32,34,35,36]]
def s53_d_4 : List (List Nat) := [[w1,w2,w153,w30,w73],[w154,w76,w1,w2,w30],[w0,w1,w2,w155,w67]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s53_l_4 : LevelN true s53_T 4 s53_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s53_P 1 [0xa]) s53_cfg (LevelN_nil true s53_T 3) rfl rfl (by decide +kernel)
def s53_x_4 := toC16 s53_d_4
theorem s53_n_4 : 3 = s53_d_4.length := rfl
def s53_d_5 : List (List Nat) := [[w0,w1,w2,w147,w67],[w104,w1,w2,w18,w30,w67],[w0,w15,w2,w30,w67],[w0,w1,w2,w156,w67],[w11,w1,w2,w30,w67,w73],[w76,w1,w2,w30,w36,w67],[w44,w105,w1,w2,w30,w67],[w0,w1,w2,w153,w30,w67],[w0,w1,w2,w30,w157,w67],[w76,w1,w2,w30,w73],[w76,w0,w1,w2,w30,w158],[w0,w89,w2,w30,w67],[w121,w0,w1,w2,w30,w73],[w159,w0,w1,w2,w30,w67],[w154,w0,w1,w2,w30,w67],[w0,w1,w2,w160,w30,w67],[w0,w1,w2,w30,w161,w67],[w104,w162,w0,w1,w2,w30],[w0,w1,w2,w163,w30,w67],[w0,w1,w2,w30,w164,w67],[w105,w0,w1,w2,w30,w120],[w0,w1,w2,w150,w67],[w0,w165,w2,w30,w67],[w0,w1,w2,w166,w67]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s53_l_5 : LevelN true s53_T 5 s53_d_5 := levelStep_fast (nl := 3) (nx := s53_x_4) (decHints s53_P 44 [0xb533a73b733a93,0x1b1e0552ba5232b,0x3a093a1b14b0b533,0xa0303]) s53_cfg s53_l_4 s53_n_4 rfl (by decide +kernel)
def s53_x_5 := toC16 s53_d_5
theorem s53_n_5 : 24 = s53_d_5.length := rfl
def s53_d_6 : List (List Nat) := [[w16,w0,w1,w2,w30,w67],[w17,w0,w1,w2,w30,w67],[w0,w1,w2,w18,w30,w67],[w11,w0,w1,w2,w30,w67],[w0,w1,w2,w30,w36,w67],[w44,w0,w1,w2,w30,w67],[w76,w0,w1,w2,w30,w67],[w0,w1,w2,w30,w67,w73],[w104,w0,w1,w2,w30,w67],[w105,w0,w1,w2,w30,w67],[w0,w109,w1,w2,w30,w67],[w111,w0,w1,w2,w30,w67],[w0,w1,w2,w30,w67,w120],[w121,w0,w1,w2,w30,w67],[w0,w1,w2,w30,w67,w158],[w162,w0,w1,w2,w30,w67]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s53_l_6 : LevelN true s53_T 6 s53_d_6 := levelStep_fast (nl := 24) (nx := s53_x_5) (decHints s53_P 448 [0x332b931430b42322,0x236a6930e2500311,0x391430b4230e2332,0xb7a7970e2350031,0x24b731b7870e4644,0x4450051871642723,0x51166bb861463223,0x965b68446460b500,0x231976b0e1611877,0x1150056184748123,0x9650051646843223,0x43223007b6116168,0x666b5515db145cb,0x8b065b77a59b508b,0x20202eb0303b0500,0xe00c101fb404ab0,0x104c1401c432205,0x3002c0060061ba60,0x755156c1455c4322,0x3367353ca506057b,0x7c931430b42053b2,0x5920223223221133,0x21091400b4206070,0x70063c0900e20a02,0xe4202028c030b0,0x2365754481018004,0xb4411559c8514032,0x609b58440450b5a,0x480812023091970,0x236575110100e184,0x8952c50e10458432,0x11015]) s53_cfg s53_l_5 s53_n_5 rfl (by decide +kernel)
def s53_x_6 := toC16 s53_d_6
theorem s53_n_6 : 16 = s53_d_6.length := rfl
def s53_d_7 : List (List Nat) := [[w0,w1,w2,w30,w67]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s53_l_7 : LevelN true s53_T 7 s53_d_7 := levelStep_fast (nl := 16) (nx := s53_x_6) (decHints s53_P 40 [0xb5b14bb4b41b222b,0x140b248bdbcb7b16,0xab414812eb29b192,0x1c10c1fb4]) s53_cfg s53_l_6 s53_n_6 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s53_L : LowN true s53_R s53_T 8 := lowSearch s53_B s53_l_7 (by decide +kernel)

def s54_T : Nat := 0x3fcc3f883fcc3f88
def s54_R : List Nat := [0,1,2,3,4]
def s54_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s54_B : baseOK s54_T s54_R s54_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s54_s_0 : SliceProp true s54_R s54_T (0xffff0000ffff,5,[0,1,2,3],false) := mkSlice (w := 0) s54_B s22_B s22_L (by decide +kernel)
def s54_Z : List SliceD := [(0xffff0000ffff,5,[0,1,2,3],false)]
theorem s54_Z_ok : ∀ s ∈ s54_Z, SliceProp true s54_R s54_T s := by
  intro s hs
  unfold s54_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s54_s_0
  exact absurd hs (by simp)
def s54_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s54_t : Tabs := (s54_C.map (mkCut true s54_Z),[],[[]],[3,7,8,9,10,11,12,13,18,19,22,23,24,25,26,27,28,29],[0,1,2,4,5,6,14,15,16,17,20,21,30,31])
set_option maxHeartbeats 0 in
theorem s54_tp : TabsP true s54_R s54_T s54_t := mkTabsP (cutsGood s54_Z_ok (by decide +kernel)) (by decide +kernel)
def s54_PM : List Nat := [0x8,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000]
def s54_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x4000,0x8000,0x10000,0x20000,0x100000,0x200000,0x40000000,0x80000000]
def s54_C16 := toC16 s54_t.cuts
def s54_K16 := toC16 (s54_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s54_cfg : DagCfg true s54_R s54_T s54_E s54_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s54_PM s54_QM s54_C16 s54_K16 := mkDagCfg s54_B s54_tp (by decide +kernel)
def s54_P : List (List Nat) := [[0]]
def s54_d_5 : List (List Nat) := [[w0,w1,w2,w30,w67]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s54_l_5 : LevelN true s54_T 5 s54_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s54_P 2 [0xee0]) s54_cfg (LevelN_nil true s54_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s54_L : LowN true s54_R s54_T 6 := lowSearch s54_B s54_l_5 (by decide +kernel)

def s55_T : Nat := 0xeaeac0c4eaeac0c4
def s55_R : List Nat := [0,1,2,3,4]
def s55_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s55_B : baseOK s55_T s55_R s55_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s55_s_0 : SliceProp true s55_R s55_T (0xff00ff00ff00ff,5,[0,1,2,4],false) := mkSlice (w := 0) s55_B s32_B s32_L (by decide +kernel)
def s55_Z : List SliceD := [(0xff00ff00ff00ff,5,[0,1,2,4],false)]
theorem s55_Z_ok : ∀ s ∈ s55_Z, SliceProp true s55_R s55_T s := by
  intro s hs
  unfold s55_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s55_s_0
  exact absurd hs (by simp)
def s55_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s55_t : Tabs := (s55_C.map (mkCut true s55_Z),[],[[]],[2,6,7,14,15,17,19,21,22,23,25,27,29,30,31],[0,1,3,4,5,8,9,10,11,12,13,16,18,20,24,26,28])
set_option maxHeartbeats 0 in
theorem s55_tp : TabsP true s55_R s55_T s55_t := mkTabsP (cutsGood s55_Z_ok (by decide +kernel)) (by decide +kernel)
def s55_PM : List Nat := [0x4,0x40,0x80,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s55_QM : List Nat := [0x1,0x2,0x8,0x10,0x20,0x100,0x200,0x400,0x800,0x1000,0x2000,0x10000,0x40000,0x100000,0x1000000,0x4000000,0x10000000]
def s55_C16 := toC16 s55_t.cuts
def s55_K16 := toC16 (s55_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s55_cfg : DagCfg true s55_R s55_T s55_E s55_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s55_PM s55_QM s55_C16 s55_K16 := mkDagCfg s55_B s55_tp (by decide +kernel)
def s55_P : List (List Nat) := [[0]]
def s55_d_5 : List (List Nat) := [[w0,w1,w2,w30,w67]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s55_l_5 : LevelN true s55_T 5 s55_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s55_P 2 [0x7e0]) s55_cfg (LevelN_nil true s55_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s55_L : LowN true s55_R s55_T 6 := lowSearch s55_B s55_l_5 (by decide +kernel)

def s56_T : Nat := 0x3f6e3f223f6e3f22
def s56_R : List Nat := [0,1,2,3,4]
def s56_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,10,14),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s56_B : baseOK s56_T s56_R s56_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s56_s_0 : SliceProp true s56_R s56_T (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) s56_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s56_s_1 : SliceProp true s56_R s56_T (0xff00ff00ff00ff,5,[0,1,2,4],false) := mkSlice (w := 0) s56_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s56_s_2 : SliceProp true s56_R s56_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false) := mkSlice (w := 4) s56_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s56_s_3 : SliceProp true s56_R s56_T (0x5555555555555555,5,[1,2,3,4],false) := mkSlice (w := 0) s56_B s47_B s47_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s56_s_4 : SliceProp true s56_R s56_T (0xffff0000ffff,4,[0,1,2,3],false) := mkSlice (w := 0) s56_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s56_s_5 : SliceProp true s56_R s56_T (0xcccccccccccccccc,4,[0,2,3,4],false) := mkSlice (w := 2) s56_B s45_B s45_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s56_s_6 : SliceProp true s56_R s56_T (0x5555000055550000,4,[1,2,3],false) := mkSlice (w := 16) s56_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s56_s_7 : SliceProp true s56_R s56_T (0x5050505050505050,4,[1,3,4],false) := mkSlice (w := 4) s56_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s56_s_8 : SliceProp true s56_R s56_T (0xff000000ff0000,4,[0,1,2],false) := mkSlice (w := 16) s56_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s56_s_9 : SliceProp true s56_R s56_T (0xf000f000f000f0,4,[0,1,4],false) := mkSlice (w := 4) s56_B s13_B s13_L (by decide +kernel)
def s56_Z : List SliceD := [(0xffff0000ffff0000,5,[0,1,2,3],false),(0xff00ff00ff00ff,5,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0x5555555555555555,5,[1,2,3,4],false),(0xffff0000ffff,4,[0,1,2,3],false),(0xcccccccccccccccc,4,[0,2,3,4],false),(0x5555000055550000,4,[1,2,3],false),(0x5050505050505050,4,[1,3,4],false),(0xff000000ff0000,4,[0,1,2],false),(0xf000f000f000f0,4,[0,1,4],false)]
theorem s56_Z_ok : ∀ s ∈ s56_Z, SliceProp true s56_R s56_T s := by
  intro s hs
  unfold s56_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s56_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s56_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s56_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s56_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s56_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s56_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s56_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s56_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s56_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s56_s_9
  exact absurd hs (by simp)
def s56_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[])]
def s56_t : Tabs := (s56_C.map (mkCut true s56_Z),[],[[]],[1,5,8,9,10,11,12,13,17,18,19,21,22,24,25,26,27,28,29],[0,2,3,4,6,7,14,15,16,20,23,30,31])
set_option maxHeartbeats 0 in
theorem s56_tp : TabsP true s56_R s56_T s56_t := mkTabsP (cutsGood s56_Z_ok (by decide +kernel)) (by decide +kernel)
def s56_PM : List Nat := [0x2,0x20,0x100,0x200,0x400,0x800,0x1000,0x2000,0x20000,0x40000,0x80000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000]
def s56_QM : List Nat := [0x1,0x4,0x8,0x10,0x40,0x80,0x4000,0x8000,0x10000,0x100000,0x800000,0x40000000,0x80000000]
def s56_C16 := toC16 s56_t.cuts
def s56_K16 := toC16 (s56_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s56_cfg : DagCfg true s56_R s56_T s56_E s56_t 10 10 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s56_PM s56_QM s56_C16 s56_K16 := mkDagCfg s56_B s56_tp (by decide +kernel)
def s56_P : List (List Nat) := [[0,1,2,5,9,3,8,7,6,4,10,11]]
def s56_d_5 : List (List Nat) := [[w0,w12,w1,w30,w67],[w0,w109,w1,w2,w30]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s56_l_5 : LevelN true s56_T 5 s56_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s56_P 18 [0x9600864433432274,0x33]) s56_cfg (LevelN_nil true s56_T 4) rfl rfl (by decide +kernel)
def s56_x_5 := toC16 s56_d_5
theorem s56_n_5 : 2 = s56_d_5.length := rfl
def s56_d_6 : List (List Nat) := [[w0,w1,w2,w30,w67]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s56_l_6 : LevelN true s56_T 6 s56_d_6 := levelStep_fast (nl := 2) (nx := s56_x_5) (decHints s56_P 23 [0xe2a21e03e11e21e5,0x6e01e11e00b01e11,0x1]) s56_cfg s56_l_5 s56_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s56_L : LowN true s56_R s56_T 7 := lowSearch s56_B s56_l_6 (by decide +kernel)

def s57_T : Nat := 0x15443f6e15443f6e
def s57_R : List Nat := [0,1,2,3,4]
def s57_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s57_B : baseOK s57_T s57_R s57_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s57_s_0 : SliceProp true s57_R s57_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false) := mkSlice (w := 4) s57_B s42_B s42_L (by decide +kernel)
def s57_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false)]
theorem s57_Z_ok : ∀ s ∈ s57_Z, SliceProp true s57_R s57_T s := by
  intro s hs
  unfold s57_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s57_s_0
  exact absurd hs (by simp)
def s57_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s57_t : Tabs := (s57_C.map (mkCut true s57_Z),[],[[]],[1,2,3,5,6,8,9,10,11,12,13,18,22,24,26,28],[0,4,7,14,15,16,17,19,20,21,23,25,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s57_tp : TabsP true s57_R s57_T s57_t := mkTabsP (cutsGood s57_Z_ok (by decide +kernel)) (by decide +kernel)
def s57_PM : List Nat := [0x2,0x4,0x8,0x20,0x40,0x100,0x200,0x400,0x800,0x1000,0x2000,0x40000,0x400000,0x1000000,0x4000000,0x10000000]
def s57_QM : List Nat := [0x1,0x10,0x80,0x4000,0x8000,0x10000,0x20000,0x80000,0x100000,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s57_C16 := toC16 s57_t.cuts
def s57_K16 := toC16 (s57_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s57_cfg : DagCfg true s57_R s57_T s57_E s57_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s57_PM s57_QM s57_C16 s57_K16 := mkDagCfg s57_B s57_tp (by decide +kernel)
def s57_P : List (List Nat) := [[0]]
def s57_d_6 : List (List Nat) := [[w0,w1,w2,w30,w67]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s57_l_6 : LevelN true s57_T 6 s57_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s57_P 2 [0x1cfe0]) s57_cfg (LevelN_nil true s57_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s57_L : LowN true s57_R s57_T 7 := lowSearch s57_B s57_l_6 (by decide +kernel)

def stop_T : Nat := 0x77734740fff2cac
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,7,15),(4,0,16),(5,3,35)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (0xffff0000ffff,9,[0,1,2,3,5],false) := mkSlice (w := 0) stop_B s50_B s50_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (0xff00ff00ff00ff00,9,[0,1,2,4,5],false) := mkSlice (w := 8) stop_B s52_B s52_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (0xff00ff00ff00ff,8,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s51_B s51_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,8,[0,1,3,4,5],false) := mkSlice (w := 4) stop_B s53_B s53_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (0xffffffff,7,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s48_B s48_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (0xffffffff00000000,7,[0,1,2,3,4],false) := mkSlice (w := 32) stop_B s49_B s49_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (0x5555555555555555,7,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s56_B s56_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4,5],false) := mkSlice (w := 1) stop_B s57_B s57_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (0xff000000ff,7,[0,1,2,5],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (0x3333333333333333,6,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s54_B s54_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (0xcccccccccccccccc,6,[0,2,3,4,5],true) := mkSlice (w := 2) stop_B s55_B s55_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (0xff00ff0000000000,6,[0,1,2,4],false) := mkSlice (w := 40) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (0xaa00aa00aa00aa00,6,[1,2,4,5],false) := mkSlice (w := 9) stop_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (0x555500005555,5,[1,2,3,5],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (0xaaaa0000aaaa,5,[1,2,3,5],false) := mkSlice (w := 1) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (0xffff00000000,5,[0,1,2,3],false) := mkSlice (w := 32) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (0xf000f000f000f0,5,[0,1,4,5],false) := mkSlice (w := 4) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (0xcc00cc00cc00cc,5,[0,2,4,5],true) := mkSlice (w := 2) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (0xff00ff00,5,[0,1,2,4],false) := mkSlice (w := 8) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (0x3300330033003300,5,[0,2,4,5],false) := mkSlice (w := 8) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (0x5500550055005500,5,[1,2,4,5],false) := mkSlice (w := 8) stop_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (0x5555555500000000,5,[1,2,3,4],false) := mkSlice (w := 32) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (0xaaaaaaaa00000000,5,[1,2,3,4],false) := mkSlice (w := 33) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c0,5,[0,3,4,5],false) := mkSlice (w := 6) stop_B s44_B s44_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (0x33333333,5,[0,2,3,4],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (0x1111111111111111,5,[2,3,4,5],false) := mkSlice (w := 0) stop_B s47_B s47_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (0xaaaaaaaa,5,[1,2,3,4],false) := mkSlice (w := 1) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (0xffff,5,[0,1,2,3],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (0xf0f00000f0f0,5,[0,1,3,5],false) := mkSlice (w := 4) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (0xcccc0000cccc,5,[0,2,3,5],true) := mkSlice (w := 2) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (0xf000f000f000f,4,[0,1,4,5],false) := mkSlice (w := 0) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (0xff00ff,4,[0,1,2,4],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (0x3030303030303030,4,[0,3,4,5],false) := mkSlice (w := 4) stop_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (0x55555555,4,[1,2,3,4],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (0x5050505050505050,4,[1,3,4,5],false) := mkSlice (w := 4) stop_B s45_B s45_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a0,4,[1,3,4,5],true) := mkSlice (w := 5) stop_B s46_B s46_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (0x55005500550055,4,[1,2,4,5],false) := mkSlice (w := 0) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (0xaa00aa00aa00aa,4,[1,2,4,5],false) := mkSlice (w := 1) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (0xf0f0f0f0,4,[0,1,3,4],false) := mkSlice (w := 4) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (0xcc000000cc,4,[0,2,5],true) := mkSlice (w := 2) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (0x22222222,4,[2,3,4],false) := mkSlice (w := 1) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (0x1100110011001100,4,[2,4,5],false) := mkSlice (w := 8) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (0x550000005500,4,[1,2,5],false) := mkSlice (w := 8) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (0xaa000000aa00,4,[1,2,5],false) := mkSlice (w := 9) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (0x33003300,4,[0,2,4],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (0xc0c00000c0c0,4,[0,3,5],false) := mkSlice (w := 6) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (0x5500550000000000,4,[1,2,4],false) := mkSlice (w := 40) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (0xaa00aa0000000000,4,[1,2,4],false) := mkSlice (w := 41) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (0xaa00aa00,4,[1,2,4],false) := mkSlice (w := 9) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (0xff00,4,[0,1,2],false) := mkSlice (w := 8) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (0x1111111100000000,4,[2,3,4],false) := mkSlice (w := 32) stop_B s6_B s6_L (by decide +kernel)
def stop_Z : List SliceD := [(0xffff0000ffff,9,[0,1,2,3,5],false),(0xff00ff00ff00ff00,9,[0,1,2,4,5],false),(0xff00ff00ff00ff,8,[0,1,2,4,5],false),(0xf0f0f0f0f0f0f0f0,8,[0,1,3,4,5],false),(0xffffffff,7,[0,1,2,3,4],false),(0xffffffff00000000,7,[0,1,2,3,4],false),(0x5555555555555555,7,[1,2,3,4,5],false),(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4,5],false),(0xff000000ff,7,[0,1,2,5],false),(0x3333333333333333,6,[0,2,3,4,5],false),(0xcccccccccccccccc,6,[0,2,3,4,5],true),(0xff00ff0000000000,6,[0,1,2,4],false),(0xaa00aa00aa00aa00,6,[1,2,4,5],false),(0x555500005555,5,[1,2,3,5],false),(0xaaaa0000aaaa,5,[1,2,3,5],false),(0xffff00000000,5,[0,1,2,3],false),(0xf000f000f000f0,5,[0,1,4,5],false),(0xcc00cc00cc00cc,5,[0,2,4,5],true),(0xff00ff00,5,[0,1,2,4],false),(0x3300330033003300,5,[0,2,4,5],false),(0x5500550055005500,5,[1,2,4,5],false),(0x5555555500000000,5,[1,2,3,4],false),(0xaaaaaaaa00000000,5,[1,2,3,4],false),(0xc0c0c0c0c0c0c0c0,5,[0,3,4,5],false),(0x33333333,5,[0,2,3,4],false),(0x1111111111111111,5,[2,3,4,5],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0xffff,5,[0,1,2,3],false),(0xf0f00000f0f0,5,[0,1,3,5],false),(0xcccc0000cccc,5,[0,2,3,5],true),(0xf000f000f000f,4,[0,1,4,5],false),(0xff00ff,4,[0,1,2,4],false),(0x3030303030303030,4,[0,3,4,5],false),(0x55555555,4,[1,2,3,4],false),(0x5050505050505050,4,[1,3,4,5],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4,5],true),(0x55005500550055,4,[1,2,4,5],false),(0xaa00aa00aa00aa,4,[1,2,4,5],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xcc000000cc,4,[0,2,5],true),(0x22222222,4,[2,3,4],false),(0x1100110011001100,4,[2,4,5],false),(0x550000005500,4,[1,2,5],false),(0xaa000000aa00,4,[1,2,5],false),(0x33003300,4,[0,2,4],false),(0xc0c00000c0c0,4,[0,3,5],false),(0x5500550000000000,4,[1,2,4],false),(0xaa00aa0000000000,4,[1,2,4],false),(0xaa00aa00,4,[1,2,4],false),(0xff00,4,[0,1,2],false),(0x1111111100000000,4,[2,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_49
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_50
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(0,[(0,0,1),(3,5,2)]),(3,[(0,0,1)]),(1,[(0,0,1),(3,5,2)]),(0,[(0,0,1),(3,5,2),(0,2,3)]),(0,[(0,0,1)]),(3,[(0,0,1),(1,5,3)]),(1,[(0,0,1),(1,5,3)]),(2,[(0,0,1),(1,5,3)]),(0,[(0,0,1),(3,0,2)]),(0,[(0,0,1),(1,0,4)]),(2,[(1,0,4),(0,0,1)]),(4,[(0,2,3)]),(0,[(0,0,1),(0,2,3),(1,0,4)]),(3,[(0,0,1),(1,0,4)]),(4,[(0,0,2)]),(0,[(1,0,4),(0,5,2),(0,0,1)]),(3,[(3,0,1)]),(1,[(0,0,1)]),(2,[(0,0,1)]),(6,[(0,1,2)]),(0,[(0,2,3),(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(2,0,1),(3,5,4)]),(1,[(2,0,1),(3,5,4)]),(1,[(2,0,1)]),(0,[(3,0,1),(3,5,2)]),(0,[(3,0,1)]),(0,[(3,0,1),(0,0,2)]),(2,[(2,0,4),(3,0,1)]),(0,[(2,0,4),(3,0,1),(0,2,3)]),(0,[(2,0,4),(3,0,1)]),(2,[(3,0,1)]),(0,[(0,2,3),(3,0,1)]),(0,[(0,0,2),(3,5,1)]),(0,[(0,0,2)]),(0,[(3,0,4),(0,0,2)]),(3,[(3,0,4)]),(0,[(3,0,2),(3,5,1)]),(0,[(3,0,2)]),(0,[(0,0,4),(3,0,2)]),(3,[(0,0,4)]),(0,[(0,0,4),(3,5,1)]),(2,[(0,0,4),(3,5,1),(1,0,4)]),(32,[(1,0,3)]),(14,[(2,0,3)]),(2,[(0,0,4),(3,5,1)]),(0,[(0,0,4),(3,5,1),(0,2,3)]),(0,[(0,0,4),(3,5,2)]),(0,[(0,0,4)]),(3,[(0,0,4),(1,0,4)]),(0,[(0,0,4),(1,0,4),(3,1,2)]),(0,[(0,0,4),(1,0,4)]),(2,[(1,0,4),(0,0,4)]),(0,[(0,0,4),(0,2,3),(1,0,4)]),(0,[(1,0,4),(0,5,2),(0,0,4)]),(0,[(0,0,4),(3,1,2)]),(1,[(0,0,4)]),(2,[(0,0,4)]),(0,[(0,2,3),(0,0,4)]),(0,[(0,0,4),(2,2,4)]),(3,[(1,0,4)]),(0,[(1,0,4),(3,1,2)]),(0,[(1,0,4)]),(0,[(0,1,4),(1,0,4)]),(2,[(1,0,4),(0,1,4)]),(0,[(0,1,4),(0,2,3),(1,0,4)]),(3,[(0,1,4),(1,0,4)]),(0,[(1,0,4),(0,5,2),(0,1,4)]),(0,[(1,0,4),(0,5,1)]),(3,[(1,0,4),(0,5,1)]),(2,[(1,0,4),(0,5,1)]),(0,[(1,0,4),(0,5,1),(0,2,3)]),(2,[(1,0,4)]),(0,[(0,2,3),(1,0,4)]),(0,[(1,0,4),(0,5,2)]),(0,[(2,0,4),(3,5,1)]),(2,[(2,0,4),(3,5,1)]),(0,[(2,0,4),(3,5,1),(0,2,3)]),(0,[(2,0,4),(3,5,2)]),(3,[(2,0,4)]),(0,[(2,0,4)]),(0,[(2,0,4),(3,1,2)]),(2,[(2,0,4)]),(0,[(0,2,3),(2,0,4)]),(0,[(2,0,4),(0,2,4)]),(0,[(3,0,4),(3,5,1)]),(2,[(3,0,4),(3,5,1)]),(0,[(3,0,4),(3,5,1),(0,2,3)]),(0,[(3,0,4),(3,5,2)]),(0,[(3,0,4)]),(0,[(3,0,4),(3,1,2)]),(2,[(3,0,4),(2,1,4)]),(0,[(2,1,4),(3,0,4),(0,2,3)]),(0,[(2,1,4),(3,0,4)]),(2,[(3,0,4)]),(0,[(0,2,3),(3,0,4)]),(0,[(0,1,2)]),(0,[(3,1,2)]),(1,[(3,1,2)]),(3,[(2,1,4)]),(3,[(0,1,4)]),(0,[(0,1,4),(3,5,2)]),(1,[(0,1,4),(3,5,2)]),(0,[(0,1,4),(3,5,2),(0,2,3)]),(0,[(0,1,4)]),(3,[(0,1,4),(1,5,3)]),(1,[(0,1,4),(1,5,3)]),(2,[(0,1,4),(1,5,3)]),(1,[(0,1,4)]),(2,[(0,1,4)]),(0,[(0,2,3),(0,1,4)]),(0,[(0,1,4),(2,2,4)]),(0,[(1,1,4)]),(0,[(2,1,4),(3,5,2)]),(0,[(2,1,4)]),(2,[(2,1,4)]),(0,[(0,2,3),(2,1,4)]),(0,[(2,1,4),(0,2,4)]),(0,[(3,1,4),(3,5,0)]),(1,[(3,1,4),(3,5,0)]),(0,[(3,1,4)]),(1,[(3,1,4)]),(0,[(0,2,4)]),(0,[(0,2,4),(3,5,1)]),(0,[(2,2,4),(3,5,1)]),(0,[(2,2,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,5,7,10,11,13,16,17,18,19,20,21,22,23,24,25,26,27,34,36,37,38,42,44,45,48,49,50,52,53,54,56,57,58],[0,1,4,6,8,9,12,14,15,28,29,30,31,32,33,35,39,40,41,43,46,47,51,55,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [0x4,0x8,0x20,0x80,0x400,0x800,0x2000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x400000000,0x1000000000,0x2000000000,0x4000000000,0x40000000000,0x100000000000,0x200000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x100000000000000,0x200000000000000,0x400000000000000]
def stop_QM : List Nat := [0x1,0x2,0x10,0x40,0x100,0x200,0x1000,0x4000,0x8000,0x10000000,0x20000000,0x40000000,0x80000000,0x100000000,0x200000000,0x800000000,0x8000000000,0x10000000000,0x20000000000,0x80000000000,0x400000000000,0x800000000000,0x8000000000000,0x80000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 178 178 536870911 35 29 536870912 (ofL [288230376688582657,72057594172145664,18014398543036416,4503599635759104,1125899908939776,281474977234944,70368744308736,17592186077184,4398046519296,1099511629824,274877907456,68719476864,17179869216,4294967304,576460753377165314,144115188344291328,67108864]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,36028797018963967]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[4,6,11,5,9,12,7,10,17,3,23,24,21,19,13,22],[18,2,25,1,0,15,14,32,39,30,20,41,26,29,8,40],[44,34,42,62,31,45,27,35,50,16,47,52,36,46,48,28],[92,70,152,49,33,101,131,184,67,88,112,151,179,181,56,157],[180,183,186,43,178,182,185,188,55,156,187,189,194,195,37,124],[149,95,190,71,191,193,196,110,207,162,100,63,117,60,192,115],[198,199,202,125,134,135,206,146,147,208,209,210,214,78,132,141],[228,150,166,54,65,102,104,105,106,123,129,139,155,84,103,107],[109,113,120,126,127,204,137,211,212,213,168,215,73,86,114,148],[172,174,64,66,81,98,118,119,122,144,51,57,59,69,74,77],[82,87,89,91,93,99,197,200,201,203,133,205,142,145,153,158],[163,165,170,176,216,68,90,108,219,220,221,225,226,227,233,234],[237,160,238,239,240,243,244,245,249,177,94,96,58,61,80,97],[116,128,138,143,159,38,53,75,79,83,85,111,121,130,136,140],[154,161,167,169,171,175,72,76,217,218,222,223,224,229,230,231],[232,235,236,241,164,242,246,247,248,173,250,251,252,253]]
def stop_d_5 : List (List Nat) := [[w167,w0,w1,w53,w168,w169],[w108,w170,w1,w53,w67,w171],[w172,w170,w1,w53,w2,w67],[w173,w170,w1,w2,w30,w67],[w170,w1,w2,w30,w67,w174],[w0,w53,w2,w175,w176,w169],[w0,w1,w177,w2,w176,w169],[w178,w0,w1,w2,w176,w169],[w179,w0,w1,w53,w176,w169],[w0,w180,w2,w30,w176,w169],[w0,w1,w2,w181,w176,w169],[w182,w0,w1,w2,w176,w169],[w183,w0,w1,w53,w184,w169]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [0x2b2b]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 13 = stop_d_5.length := rfl
def stop_d_6 : List (List Nat) := [[w167,w0,w1,w53,w185,w169],[w170,w1,w53,w2,w67,w171],[w108,w170,w1,w2,w30,w67,w171],[w170,w1,w186,w2,w30,w67],[w172,w170,w1,w2,w30,w67],[w0,w1,w2,w30,w67,w187,w169],[w188,w0,w1,w53,w67,w169],[w0,w1,w53,w2,w176,w169],[w0,w1,w189,w2,w30,w176,w169],[w179,w0,w1,w2,w30,w176,w169],[w0,w1,w2,w190,w176,w169],[w183,w0,w1,w53,w191,w169]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 13) (nx := stop_x_5) (decHints stop_P 76 [0xc90f7caccbcb2b2b,0xcfc0c0cf8f5b5b7,0xc61f10f61f5b5bfc,0x1b10f1b20f50ffcf,0x20ffc61f20fa0f1e,0x6b7c50f0e3b1b09f,0xebebcb8b8b2beb8b,0xcbb0fcd0e2b60f2b,0xc0f2b4f0f2bcd70f,0x5b5b2b2b01fcd70f,0x8d71facaccbcb]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 12 = stop_d_6.length := rfl
def stop_d_7 : List (List Nat) := [[w33,w0,w1,w53,w67,w169],[w21,w0,w1,w2,w30,w185,w169],[w0,w1,w53,w2,w185,w169],[w167,w0,w1,w2,w30,w185,w169],[w192,w1,w2,w30,w67,w169],[w16,w1,w53,w2,w67,w169,w171],[w16,w1,w186,w2,w30,w67,w169],[w17,w1,w2,w30,w67,w193],[w0,w1,w53,w2,w67,w193],[w0,w1,w194,w53,w2,w67],[w195,w17,w1,w53,w2,w67,w169],[w0,w1,w2,w30,w196,w169],[w0,w197,w1,w2,w30,w67,w169],[w170,w1,w2,w30,w67,w171],[w170,w0,w1,w53,w2,w67,w169],[w21,w198,w0,w1,w30,w67,w169],[w21,w199,w1,w2,w30,w67,w171],[w199,w1,w53,w2,w67,w171],[w199,w1,w186,w2,w30,w67],[w0,w1,w200,w2,w30,w67,w169],[w0,w201,w1,w53,w2,w67,w171],[w0,w201,w1,w186,w2,w30,w67],[w188,w0,w1,w2,w30,w67,w169],[w0,w1,w2,w30,w176,w169],[w0,w202,w1,w53,w2,w67,w169],[w203,w0,w1,w2,w30,w67,w169],[w0,w204,w1,w53,w2,w67,w169],[w205,w0,w1,w2,w30,w67,w169],[w206,w0,w1,w53,w2,w67,w169],[w207,w208,w0,w1,w53,w2,w67],[w21,w0,w1,w2,w30,w191,w169],[w209,w0,w1,w53,w67,w169],[w0,w1,w53,w2,w191,w169],[w183,w0,w1,w2,w30,w191,w169],[w210,w0,w1,w2,w30,w67],[w207,w211,w1,w2,w30,w67],[w211,w1,w53,w2,w67,w169],[w212,w1,w53,w2,w67,w169],[w0,w1,w2,w30,w213,w169]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := levelStep_fast (nl := 12) (nx := stop_x_6) (decHints stop_P 1398 [0xbeb2baa2bfbebafb,0x83fcbeb2b8b2b8be,0xbcbebcbebcb83feb,0xfbebfb1dfb2bfba2,0x2b5cfb2dfb7cfb7c,0xa2ba2ba2ba2ba2ba,0xceb2deb7ceb83feb,0xc1bbbb15c7c2d7c5,0x3b2ccb3b1e2b0e42,0xbcb442c40b1b1b0b,0xdfb1dfb2bfbdb2b2,0xbfb7cfb6cfbcbfb1,0xd2bdb2b5cfb2dfbd,0xb2bdb2bcb2bcb2b1,0xf1d0e2bdb2bdb2bd,0x7c5c1d2d1d7c1d19,0xb5ccb90f30f30fcb,0x3b15c7c2d7ccb2dc,0xb1d3b3b42c2c413b,0xb1b1b0b3bcb1d2b2,0xc7c90f7c30f3bac0,0x51ea1e13b3bcb3b7,0x1b1b0b3b7b7b3b1e,0x3baa3b1e585de40b,0xb3b1b3b5e5a1b1ba,0x8c5bfb2e5c29f550,0xc0c5c02f55c5bfb,0x5f02f02f5c2d5585,0xf5e1b665fb02f557,0xb9d4c85f771b1b93,0x1b575f119d85f661,0x4b3b1e81e4b0e11b,0x8de74b1b1b4b3b4b,0x1b1b4b3baa3b8a1e,0xb1b3b1e83b883b4b,0xdbfbafbafb9e84b3,0x1e84e29e81e2dbfb,0xb1e85e2adb1ea1e2,0xafbafb1e85bfb2d5,0x2e8dbde8dbfbdbfb,0x88db5bdb5ba5ba5b,0x8850cadb1ea1e85b,0x39ffb0e50c3d3d0c,0xfc5c95f95f555b55,0xbbb7bbb7b1e45cfc,0xbbb7bbb7bbb2bbb2,0xf2b0bee4bb0bbb0,0xbcb30fcb30f1e2b3,0x61611e0b5e2b1e0,0xb9b6b8b8b6b44099,0x2beb4403309bebc,0x4b3b4b5b5b2e4b0e,0x4b4b1b1b4b4b3b4b,0xb0b3b0b5b5b2e0b,0xc4b4b1b1b4b4b3b,0x61f3b0c0c5b5b10f,0x4b1b1b20f4b3b50f,0x1b5b4b3b0c5b3b4b,0x2a0f4b3b4b1b3b5b,0x6b2b49f6b5b5b255,0x53c2ba5f3ceb992b,0xc0cfccbcbfb2b522,0xcb1e5b0c0c10f5c0,0x40e045cfccbcba5f,0xf040beb4000beb11,0xe0b6c000b0e4b61,0x3ba3fa3f3b9c229c,0x6c0b4c2e0b9d339d,0x3f4c4cad0cad0b0b,0x5b10f0c5b0c8c5ba,0xb6c5b9c8c5bb3f9c,0xc28c27c5b7c5b6c5,0xad6c6c0c9c0cb3f9,0x3f9c4e27c0cc3f0c,0xadad6c7c1e27c9cb,0x1bc3f6e2ad26cc3f,0x4b1b20f4b1b4b93f,0x1b4b4b1b4b4b1b4b,0xdbb1b4bbb1e24b4b,0x2ad6c6c4c9dcccc9,0xe20e3bb4cd3fbb1e,0x2bbd3f9dd3fccbb1,0x1e2bbad6cbb1e2ad,0x4994cbcb93930101,0xbcb60f9b6b8b8b6b,0xb8c5bfbcbcb03309,0xe25b0c3d0c0c5bf,0x2820c12f23e0c59f,0xb12f22b5f12f12f2,0x1c9d1c1b93f1c1,0xcc5f773e1c334b4b,0x16612b5f9dc5f334,0x8b8b6b4433499eb3,0xb403309bebcb9b6b,0x1e42b2bcd2beb44e,0xbb2bbb2bbb7bbb7b,0xbbabbb0bbb7bbb7b,0xb70f1e2bb0f2bde4,0x2b0babab0bcbf0fc,0xb0b2babab2e2bc0f,0xbd5f6b223e50baba,0xcdeb2b0e92b2b6b2,0x3c2b2bb0fe3f2b3c,0x3f2bcb2bd5f1e23c,0x31661e3fcb1e22be,0xb9b6b8b8b6b44399,0xb447b7b03309bebc,0xc2fb2b5fb55b2be,0xb992b6b2b69f6b22,0xf3f1e23c2bf3f3ce,0x5c22cbf3fcb1e22b,0x8b8b6b4409901661,0x4403309bebcb9b6b,0x6b0e52251b1b2beb,0xf3ceb992b6b2b79f,0xcb555b225b3c2b04,0x5b5b2b04f0c50c55,0x5b2fb25c204fcb55,0x5c2d2d5c880e289f,0xe5fe5f220cfcfc0c,0xb5b5b2b0e42c1e7b,0x40abab0bc2ccbab2,0xcbebcbeb2bcb442c,0x8b5b8bebeb2baa2b,0xcb14feb14fcbeb5b,0xdeb2baa2b5beba5b,0xd5bac0c3d0ceb0c3,0x2ba2ba2ba2b5b0c3,0xceb14feb5b2ba5ba,0xbac8d5b5beb9c5ba,0xc0c3d9c2bdbdb2b5,0xd0c3d0c3dcbcb0c9,0xc2bdb2b5b0c3d5b3,0xb2bdb2bcb2bcb2b9,0x99f9c1e5b2bdb5bd,0xcb8d5b9c9c5b8d9c,0xfcb5bcb01f40f40f,0x1c7b5bdb8d5b5ba9,0x9cbcbc42c2c47b1c,0xabab0bccb9c5b5b,0x8d8d01f8d40fbcac,0x1b4b4b1bbcbccbbc,0xb0b0bab1e21ea1e0,0xb1e24b1b4b1b1e4a,0xb1e2829e4ab1b4ba,0x4b1b4b1b1e2abaaa,0x1b1e84b1b4b1b0e0,0x1e81e4b1e74b1b4b,0x81ea8a1e89e71e4b,0x80e500fe802fe51e,0x5b5baa5badb1ea7e,0xbafbafb5e85bdbdb,0x85bfb2d5bdbfbdbf,0xb1ea5e85b4e8db9e,0x5bdbdb5b5baa5bad,0x7b1e2b1e7b47b1e4,0xf2bde40babab0b1e,0xcb40fcb40f1e2b40,0xabab2e2b0babab0b,0xbabab0b2b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 39 = stop_d_7.length := by decide +kernel
def stop_d_8 : List (List Nat) := [[w33,w0,w1,w2,w30,w67,w169],[w0,w1,w2,w30,w185,w169],[w16,w1,w5,w2,w30,w67,w169],[w8,w16,w1,w2,w30,w67,w169],[w16,w1,w2,w30,w67,w169,w171],[w21,w16,w0,w1,w2,w30,w67,w169],[w16,w0,w1,w53,w2,w67,w169],[w0,w1,w3,w2,w30,w67,w169],[w0,w1,w5,w53,w2,w67,w169],[w0,w1,w19,w2,w30,w67,w169],[w0,w1,w2,w30,w67,w193],[w0,w1,w194,w2,w30,w67],[w6,w17,w1,w2,w30,w67,w169],[w6,w0,w1,w53,w2,w67,w169],[w0,w43,w1,w2,w30,w67,w169],[w17,w7,w1,w2,w30,w67,w169],[w195,w17,w1,w2,w30,w67,w169],[w21,w17,w0,w1,w2,w30,w67,w169],[w17,w0,w1,w53,w2,w67,w169],[w0,w1,w27,w2,w30,w67,w169],[w45,w0,w1,w2,w30,w67,w169],[w208,w7,w1,w2,w30,w67,w169],[w0,w1,w4,w2,w30,w67,w169],[w34,w0,w1,w2,w30,w67,w169],[w8,w199,w1,w2,w30,w67,w169],[w0,w1,w214,w2,w30,w67,w169],[w170,w0,w1,w2,w30,w67,w169],[w198,w0,w1,w2,w30,w67,w169],[w199,w1,w2,w30,w67,w171],[w21,w199,w0,w1,w2,w30,w67,w169],[w199,w0,w1,w53,w2,w67,w169],[w215,w199,w0,w1,w2,w30,w67],[w21,w0,w1,w2,w30,w67,w169,w171],[w0,w201,w1,w2,w30,w67,w171],[w0,w202,w1,w2,w30,w67,w169],[w216,w0,w1,w2,w30,w67,w169],[w0,w1,w53,w2,w67,w169,w171],[w0,w1,w186,w2,w30,w67,w169],[w0,w1,w217,w2,w30,w67,w169],[w0,w204,w1,w2,w30,w67,w169],[w0,w1,w218,w2,w30,w67,w169],[w195,w21,w0,w1,w2,w30,w67,w169],[w195,w0,w1,w53,w2,w67,w169],[w195,w0,w1,w219,w2,w30,w67],[w0,w1,w220,w2,w30,w67,w169],[w206,w0,w1,w2,w30,w67,w169],[w221,w0,w1,w2,w30,w67,w169],[w21,w208,w0,w1,w2,w30,w67,w169],[w207,w208,w0,w1,w2,w30,w67],[w208,w0,w1,w53,w2,w67,w169],[w21,w0,w12,w1,w30,w67,w169],[w21,w0,w222,w1,w2,w30,w67,w169],[w21,w20,w0,w1,w2,w30,w67,w169],[w21,w0,w1,w2,w30,w67,w169,w223],[w21,w0,w1,w224,w2,w30,w67,w169],[w21,w0,w201,w1,w2,w30,w67,w169],[w207,w21,w0,w1,w2,w30,w67,w169],[w209,w0,w1,w2,w30,w67,w169],[w0,w1,w2,w30,w191,w169],[w0,w201,w1,w2,w30,w67,w225],[w0,w201,w1,w53,w2,w67,w169],[w215,w0,w201,w1,w2,w30,w67],[w0,w1,w53,w2,w67,w169,w225],[w0,w1,w226,w2,w30,w67,w169],[w0,w1,w227,w2,w30,w67,w169],[w207,w228,w0,w1,w2,w30,w67],[w207,w0,w1,w53,w2,w67,w169],[w207,w0,w1,w219,w2,w30,w67],[w211,w1,w2,w30,w67,w169],[w212,w1,w2,w30,w67,w169],[w0,w229,w1,w2,w30,w67,w169],[w228,w0,w1,w53,w2,w67,w169],[w0,w1,w2,w230,w30,w67,w169],[w231,w0,w1,w2,w30,w67,w169],[w0,w1,w232,w2,w30,w67,w169],[w0,w233,w1,w2,w30,w67,w169]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 39) (nx := stop_x_7) (decHints stop_P 5073 [0x649a9a64119190e1,0xb8b2b8b2b6beb0e1,0x5febf5fcb9b3b6be,0xb31b31b00b9b3bf,0x42b4a44a4404fe10,0xdeba41b43b4a42b,0xb0da0d2b2b90fb9f,0xb3ba1e1b0b3beba3,0xb3b2b1b2b0b3beb2,0xf430f402fe10b3b1,0x43b4d0f42b42b410,0xf2b2b50f06f0b41b,0xb3b20f30f3b30f06,0xb3b7c2b3b0b1b1b0,0x10b3b1b3b2b1b2b0,0x7e403fe1a0f61161,0x1b2e67b9e6a64e47,0xb1ba3baa3b1e5856,0x1610b3b1b3b5e5a1,0x616f3e60e10e6766,0x1919116110e61b2e,0x16fa3b1e51ea1cde,0xd5a1b1b7b3b4c7b,0x1b1b1c3baca3b1e5,0x16111c3b1b3b5e5a,0x51e0b61101e100de,0xb3b0b0b22f0b3b1e,0x560f572e61e1b0b1,0x1e1b3b22f22f3b1e,0x1b3b1e65e51e6cd6,0xd470e122f2e61b3b,0x7570e4716676117d,0x4740b71b73b72c78,0xf2c44ec484a990e,0xe470b40b42c4d441,0x744740b0b7b2caa0,0xf1d6b80e50e82b84,0xda0d2b6b826f2b26,0xb90f0d6dcb92b990,0xd2b50f81f6d7c3c2,0x25c8c2b3c3c6ddb6,0x58550e8558c5c22b,0x5fb0d5fb50dfb5fb,0xfb60f5fb56dfb81f,0xf82b82b82b1e856d,0xe582b82b881f2b81,0xadb5c82d8db8db80,0xdba2da5ca81fac0d,0x90e692e6a65cdb2d,0x77a179a179a02fe6,0x4b7a7a7bb757577a,0x6b58b58b56b50e67,0xb0a9bbb7b0ea9bbb,0xaabb1e5a50a34b34,0xb4bbb5e5a4b4babb,0x858be588e58551cb,0x95a56b580e56b5de,0x53c5db0e53c0e595,0xb1ea5e82e525258c,0x90e1a2e11edb2ead,0x79a679a00fe190e1,0x7a73b787877a77a6,0xb8bfb6b80e171b7a,0xb4c0ea9b3b6b88bf,0xba80a31b31b0a9b3,0x1b1ba3baa3b8afbf,0x3bfb8fb83b8fb3ba,0x39e1b0f2e14c3b1b,0x77b73b72727a7a1e,0xbaca3b1e270f21e3,0x1e01e15e31e21e33,0x3b78787a7a1e09e1,0xf89e0736f0b36f7,0x3baca3b8c9f5b5bf,0x611a0f6113b85b3b,0xf4b3e12c3e1a2e1,0xb1e585de4de64e1b,0x3b5e5a1b1ba3baa3,0x6b80e50d880b3b1b,0x3c8a89890e86b2e8,0x870f21e83c0e8db8,0x5881e588f0f8c882,0x5fb5fb5fb5fb50e8,0xe52e8db9e85fb5fb,0x1edb2eadb1ea5e80,0xa9a1406fe690e696,0x58b58b56b50e6149,0x46feb46fcb9bbb6b,0xb34b34b00b9bbb,0x4bb4a45454a44a44,0xbebabb1e5dd5a44b,0xb4bbb5e5a4b4b0bb,0xbe6969661e1610bb,0x1d9f3e162e1711dc,0xa3b1e51ea0e14b2e,0xe5dd5a1b1b7b3b7b,0x5a1b1b1c3baca3b1,0x7116111c3b1b3b5e,0xe162e11c3e11c5e1,0x1e51e0b00e60ae60,0x4b1b1b4b3b0b0b3b,0xb56f56f3b1e5c0f5,0x5e54b4b1b1b0b4b3,0xd470b4b3b4b1b3b,0x87570e4716676117,0xe4740b71b73b72c7,0x44d42c4ec484a990,0xb7b2caa47440b40b,0x50d2e52b844740b0,0x590e56b0e5e9f56b,0x3c0e524f53c5dd59,0x2e583e58c52520e5,0x85c0f2e524f5e5dd,0x2b82b82b82b82b1e,0xfc8db8db80e582b8,0x5ca24facddadb5c8,0x74e15cdbfcdbafca,0x1fe171190e19191,0x76b76797976ee7a7,0x7b0e79b76b78b78b,0x8a1e8073737079b7,0x883ba1b1ba3baa3b,0x1912c3b1b3b1e83b,0xb4649494640e192e,0x9f49b46b48b48b46,0xe1043434049b0e4f,0xbdd2b9e4dd2e404f,0x1b1b0b3baca3b1e2,0xb3b1e2b3b2b2b3ba,0x9661b2e61610b3b1,0x166f3e166e16e696,0xe5dc7bcc7b13132e,0xe1b7b1b3b7bdc3b1,0x3b66fcc3b1e5ed51,0x61b3b1b3b5e51e1b,0xe696961696714e67,0x772c5e752e7a701f,0x76b717979712e71c,0x2c0e79b76b78b78b,0x50733773700779b7,0xa4b4babbaabb1e58,0x696161cbb4bbb5e5,0xb4149494140e6169,0xf449b46b48b48b46,0x34049b9b1e401f76,0xe40d2e404fe60434,0x50d50b5e476f4452,0xa4b4b0bbbacabb1e,0xe61610bbb4bbb5e5,0x6633e686f3e60e11,0x8e1919114b2e1633,0x4c3b1e54c7b6c7b6,0x55d54b1b1b4b3b7b,0xb1c4b3b86f6c3b1e,0x4b1b3b5e54b4b1b1,0xe130e134e11c4b3b,0x9797a73e09e74e0b,0xb76b78b78b76b0e7,0xa1e85e09b70b0e79,0x3b883b1e03baa3b8,0x90e40e032e1315e0,0x48b48b46b471f494,0xe09b0e496f49b46b,0xe14b3e14b8e15,0x2b3e09e41e091f01,0xfcb3b2b2b5b5b32f,0x2b5b3b04b1e03b96,0x9191310e04b3e03b,0xe044b74b74b44b31,0xb4b8b5b8b5b6b4b0,0x3b4b4ba6f4b9b3b6,0xfe1009090e09b,0xba1feb0b5d6c0b1e,0x3b0ba6f3beb5b5b0,0xbebfc5b5b5deb1e0,0xeb5b3b3e03beb6c3,0xad0b3be091fae03b,0xb0b34f3b1e211f0b,0xfad3b1e221f21e33,0xe31e21e3b1f33b34,0x4b74b4bcb00734f6,0xc0e0b6c1661000b7,0x3b44f44f3b9c229,0x90b0b47747b0b033,0xc2b2beca1feb0b0e,0x7b0b0b4d0b44f0be,0xe0b11f0b7b7b4c4c,0xcdc0b0c5d0b0b6c0,0x85b80c8c5b0e20bd,0x5b54f9c6b5b32f0c,0x95b96c8c5b6b9c8c,0xc5bc1f7c3c5b5d6c,0xfb5fb5fb0e53c7c8,0xfb5d5fb56dfb5fb5,0x221f25256dfbc1f5,0x6c0c9c0c54f9c552,0x25b7c0cc1f0c5d6c,0xb7c9c54f9c0e25b2,0xc1f5d5d6c7c5b225,0xf25b5b5d228c5b6c,0xe360e30308c5b2c1,0x3000e30af3e30e06,0xe1b6e0909004b2e0,0x1b1b4b1bab1e24b6,0xcab1e2dc0b6c0bab,0xd6cab1e25d2ab0bd,0x11dc0e64c11e2ab5,0x31f2231f0b0bcccc,0xe3dc03b64f64f3b,0xb33733cb79d7004c,0x1f0b7b0b0bb6f9dc,0xb7bcc0bcc1e0b7b1,0xc9eb9ebfdfd74747,0x64f4d4c4d2bec2be,0x4b0b1b0013e07b7b,0xe24b1b4b1b0b4b1b,0xde032e0ab1b4bab1,0x7bab1e27b0b7b0b3,0x2f272e3ab7b0b42f,0xf3ab42f42fab1e25,0x1642f6e31e21e362,0xe44e300fe6061606,0xb48b46b4c6f49490,0x4d6f74f449b46b48,0xaf4402e3039b9b1e,0x2f23e30e474f6e41,0x1e3bb74fcbbb1e27,0x76060066165e31e2,0x76b7a79790e70e31,0xe72c79b76b78b78b,0xfe676074e3039b0,0x7372c6e7a1e71e30,0xe3bbaabb1e2823e3,0x1f5e560f55e31e21,0xf252e221f2526e54,0xcccfd31f41f41f31,0x280f82f82f80ffdc,0xe282e272f2e252f,0xf2e280f31f41f31f,0xf41f26b0e26b241,0xd2e2cc82ffdfdcc8,0xc0e23c2e290e292f,0x692e6cd60e282f23,0xe3b1f363be606960,0xceb7eb4cc7cc4eb2,0xb4c84fbb1e2ebccc,0xb28b26b24e362f3b,0xfeb84fcc9bbb6b28,0x2fd292e3939bbb84,0x1e23e3bbebccbb1e,0x100e1010174e15e3,0xe377b9e74e39e171,0x78b76b0e79797a73,0x9b77b0e79b76b78b,0xbaa3b1e28202e303,0xe1015e31e21e33,0x90e40e312e302fe1,0x48b48b46b4e6f494,0x39b0e494f49b46b,0x3e30e494f7e402e3,0x3b94fcb3b1e2a4f2,0xe10b6e31e21e30b3,0xe3be1910191011c2,0xc7b71c47b71c47b3,0x3b7b4c3b1e2eb7b6,0xb6b28b28b26b24e3,0x9b3b1c1c2af1c9b3,0x6c3b1e2bd292e393,0xb376e31e23e33beb,0xb0b777b37b31ccb7,0xb2beceb997b47740,0x14c7b4d7b4c7bec2,0xb0b7b6c117b0e64c,0xbf6ff6f3b1d221d0,0xb0b7b7b0e0b03303,0xcdc4c0cbd7b0b6c0,0x4f0e280e28c224cd,0xe26b0e292f26b2a,0xe2a2f23c2bd2929,0xc0f5fb56dfb0e23c,0xfb5fb56dfb92f5fb,0x2f1d252e25fb5fb5,0xf0cbd6c6c0c1d0c9,0x1d92f1d4e27c0ca2,0xa2fbdbd6c7c1e27c,0xe30e0a2f6e2bd26c,0x1b6e3939330300b2,0xe06000b4b1b4b0b,0xb4bab1e24b1b4b1b,0xe24c0b6c0b1e0ab1,0xf3e0300ab0b4cab1,0xd6cab1e2bd20e03a,0x36163614e61e2abb,0x72e070b9e74e09e6,0x8b76b0e79797a700,0xb70b0e79b76b78b7,0xabb1e5850e074e09,0x36165e01e51e0bba,0x7f49490e40e01636,0x9b46b48b48b46b40,0xb4e65e09b0e4b4f4,0xb4f7e43e061b9e61,0xbbb1e5b2f53e00e4,0x65e01e51e0bbb4fc,0x71b71b41b9636369,0x58b58b56b50e041b,0xb1b1b4af1b9bbb6b,0xfe6009090e09bb,0x1e5eb0bcc0b061e0,0xd501b1e0bb0bdcbb,0x53e0bbebccbb1e5e,0xb71b1bcb0075e01e,0xe0bcc1661000b71,0x3b17f17f3b9c229c,0x744c0b000b0e3dc0,0xec2b2beceb990b47,0x4cdc0b0b4d0bdc0b,0xcc0b0b7b0b0bdc4c,0x12e30305ced1e0b,0x1b5e07003009e30e,0xe24b6e1b0e01b3e0,0xe0bab1b1b4b1bab1,0xd1f2ab0b0bab1e21,0x4e2ab27f27fab1e2,0x2f56b5b2f0e580e5,0x5ed59590e56b0e5c,0x58c553c0e5d2f53c,0xe20e5d2f5e5ed6e,0xccc5c9c5cc2f9c25,0x5b80f5cd2f80fedc,0x2f9c0e25bd1f228c,0xc5b2c2f25b80f9cc,0xbccd2fededcc80f8,0xe91e75b225b5b225,0xb1e85e49e70e99b0,0x806fe40e91e0b1e7,0x7b77b661e71e0b5e,0x7bb72c78757a0e71,0x4c2c2caa1e71c74b,0xec88ec499a49944c,0xb4ccb0b4d2c2c4d,0x77b11767b7a8a0e7,0x1b73b72c78787a3e,0x8eca994499477cb7,0xbdc0b4d7b2c7bec8,0x77bdc7b2caa770b7,0x7a0e71b74b7a8a0e,0xb331e7ab72c7872,0x4c7bcb7bdcdc00b7,0x491ea8949477a0e7,0xd2c4d2c2c8ec8ec9,0xb0e7cb71c0e72c4,0x7bc72c78787a73,0xb4c0b7b4c0b0e70b,0xca99477a0e794940,0x8774d0b2c0bec88e,0xf471b74b70b2c0ea,0xab72c787270e4700,0x7b47b7b403373007,0xc44ec484a990e40b,0x4474742c4d44e2f2,0x40b2caa2b8447447,0x4a990e47b47b47d7,0x74b7744d42c4ec48,0xab72c787270e471b,0xe4740b7b03373007,0x1c17b0b2caa2b872,0x349a9a3417b61c6,0xeb8b5b8b5b6beb0e,0x37feb37fcb9bbc6b,0x4aa4009090e09bbc,0x5b5b7b1c1ca1ca7b,0xa441e01c7b1c7b1c,0x1e0a4a42b45b4a44,0x7d5b5bf2f5af7deb,0x5bbc3e0aebabc7da,0xc7b47b7b45e05beb,0xc7b1c5b5b7b1c7b1,0xe2f440f41e01c7b1,0x1e0bc4e0f42b45b4,0x40f47f5b5b03f47f,0xbbc1e0bcc4f40fbc,0xb4b1b1e49e05b8d5,0xe3ab1b4bab1e24b1,0x7e4d4f3de03000b2,0xaaab1e2820e00e47,0xb0b6e31e21e3a3ab,0x82b55b6d0c50c8c5,0xb3daa0c80c3d82b8,0x5b252f25bdb0c3dd,0xc5b6af9c6b80e28c,0x95b998ca8c5b6b88,0xc8d3c5bf2f7d8ccb,0xc8cdb8c5b03fe1f8,0xf82b82b82b4e83c3,0x2880e2828e1f2be1,0xadb5b228db8db80e,0x7d228c5bae1fac7d,0xc338c5b2e1f25b5b,0xe00e37330300e31,0xb01b1e00e357f3e3,0x24b1b4b1b4b1b4b1,0x900300ab1b4bab1e,0x7faab1e21ea8e090,0xaab1e27d2abdc0b5,0xedb1ea5e81e2abac,0x2829e852e26d2e21,0x6b282e21e81e283e,0x2e2adb1ea826b0e2,0xc0e23c2e290e292a,0x11b4b771b0e2db23,0xb1b4b1b64b11b64b,0xa1e3ab1b4bab1e24,0x27277a77a079a079,0xb26b24e3a37a7ab7,0xb0ea9bab6b28b28,0xb1e2a292e3939bab,0xb45e31e23e3abaaa,0x64b11b64b11b41b4,0xb4bab1e24b1b4b1b,0x449a049a041e3ab1,0x4e3ab4a42424a44a,0x9bab6b28b28b26b2,0x939bab67feb67fcb,0xebaab1e200f292e3,0x4f0305e31e23e3ab,0xf4b0e09e30e01e3d,0x2c3e0a2e033e0e4,0x1e24b1b4b1b1e40e,0x1e2829e4ab1b4bab,0x26d0e254e2abaaab,0x26b0e27af26b28c2,0xf4f23c200f29290e,0xc82b882b0e23c0e2,0xcfcdbfcaa0c80cf,0x2b82b1e8d1f2e2db,0xb81e282e282b82b8,0xfac00fadb1e2db8d,0x2e3f4f6e200f2af4,0xb6e393933031e04c,0x1b0e04b004b1b4b1,0xb1b4bab1e24b1b4b,0xaab1e21ea0e0700a,0xe08af3e0300ab0b,0xe2abacaab1e200f2,0xb75757a7a1e0de61,0x13f50e4f1e070b7b,0x1e51e0bbacabb1e5,0x8787a7a1e0de15e0,0x1e0777f0b77f73b7,0xca3b89af5b5b05f8,0x5e03b85b3b1e03ba,0xb82ea77a6a1a6a1a,0xa1e01cac1cbc85b5,0xb5b6b80e09a37379,0xac0ea9ba6b88b5b8,0x7a77a009090e09ba,0xa80a1e07a7a78787,0x85b83e01ea8a5b5b,0x885813f51e85e05b,0x6b2e86b80e205f6d,0xe8db83c8a89890e8,0xedb1ea5e88c883c0,0x20e8db9e85b225b1,0xea882822e81e280e,0x5b225b5b225badb1,0xe8671767171ea1e7,0xe7a71e01c2c1cbc1,0x7370072e05e70e01,0x1e01ea8a1e897379,0x79b76b78b78b76b7,0x70e099009b70b0e,0x146464145e01e890,0xb46b4349494340e0,0xe4aaf49b46b48b48,0xaa7b1e492e0909b0,0xe01e7b2b5b5b2b7b,0xf2b3e05e400f2e41,0xaacabc2b2b5b5b00,0xb75e05b2b5b2b1e0,0xb676717671712e71,0x1b4bab1e24b1b4b1,0x2c5e722e7a74e3ab,0xb7079797073e3737,0xe79b76b78b78b76,0x39933930739b72c,0xe21e3abaaab1e282,0xb1e4641464145e31,0xbab1e24b1b4b1b41,0x49494044e3ab1b4,0x49b46b48b48b46b4,0x39b9b1e497f87f4,0x422e47d2e4039393,0x1e27d23e30e487f4,0x5e31e21e3abacaab]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 76 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w16,w0,w1,w2,w30,w67,w169],[w0,w1,w5,w2,w30,w67,w169],[w6,w0,w1,w2,w30,w67,w169],[w17,w0,w1,w2,w30,w67,w169],[w7,w0,w1,w2,w30,w67,w169],[w8,w0,w1,w2,w30,w67,w169],[w199,w0,w1,w2,w30,w67,w169],[w0,w1,w2,w30,w67,w169,w171],[w195,w0,w1,w2,w30,w67,w169],[w208,w0,w1,w2,w30,w67,w169],[w0,w12,w1,w2,w30,w67,w169],[w21,w0,w1,w2,w30,w67,w169],[w0,w201,w1,w2,w30,w67,w169],[w0,w1,w2,w30,w67,w169,w225],[w207,w0,w1,w2,w30,w67,w169],[w228,w0,w1,w2,w30,w67,w169],[w0,w1,w53,w2,w67,w169],[w0,w1,w219,w2,w30,w67,w169],[w215,w0,w1,w2,w30,w67,w169]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 76) (nx := stop_x_8) (decHints stop_P 1582 [0xb190f19190e162e1,0xf119b16b18b18b16,0x31019b9b1e110fd0,0x120f6e150f110131,0xd40e1a0f2e1d0f3e,0xfd0f42b45460f40,0xa7f0b41b43bd0f4d,0xd0f0d3b0da7f55cd,0x57c53b0b1b1b0b3b,0x110b3b1b3b51b50b,0x616161612e61150f,0x57a7a0e161616161,0x674b77b77b7bb757,0x68b66b0e69696b0f,0xb6baf0e69b66b68b,0x1e570f5063636069,0xe5a4b4b1cbbacabb,0xe162e11cbb4bbb5,0x8b18b16b1f0f1919,0x19b0e115f19b16b1,0x101f01131c0f3110,0x75787a7ade171f3e,0xb77b715f7b15f73b,0xca3b8caf5591f871,0x85853ba1b1b4c3ba,0xe10e64c3b1b3b585,0xb66b632f69690e60,0xe623f69b66b68b68,0x16611063636069b0,0x61616616a1f171f1,0x611f1661623f1661,0x423f4545421f4dd4,0xb1e5b1f50b44b4bb,0xb4b4b0bbb23fddb,0xe10e90bbb4bbb5e5,0x6b191952f0e1b6f0,0x25f19b16b18b18b1,0x2e1013131019b0e1,0xb1e962fbe13e9a1f,0x7b3b7b25f3b0c557,0xd57c53bbe9dc1b1b,0xe925f3b1b3b51b52,0x919d6f0e6c6f0e60,0x69b66b68b68b66b6,0x63636069b0e6b7f,0x1612e919661620f1,0x1e9661672f161616,0x4b1cbb4cb7fbb1e5,0xbb4bbb5e5be91c4b,0x4f0e0e6f0e03001c,0xb06b007f09090e0a,0xe0f1f09b06b08b08,0xf3e172f6e10e09b0,0xb1e0b2f0100e1f1,0xf3b0c220bd1f0b5d,0x2e2fc7f1e03b0bf1,0x3bf1f5d3b5dc7f2,0xf3e027c23b0f2f1e,0x1616616a0f10e0f1,0x3b2f010616161616,0x1e203f4cfd4c2e03,0xe3c4f0bb4c35fbb,0x213f2e4f2e3d4f30,0x30330bb35ffdbb1e,0x3301e290e39305f,0x3308b36b38b36b3,0xe335f39b0e39b3,0xe3daf0e397f0e30e,0xb38b36b3eaf39390,0x9b0e333f39b36b38,0x33009e111f2e10e3,0xb1e2d7f7bbd7b010,0xe7f203303b7b33f3,0xf7f03b33fbd3b1e2,0xe3003301e200e3,0xf0e0faf0e030033f,0x6b01bf09090e00b,0x43f09b06b08b08b,0x662f161610e09b0e,0x643f16616161661,0x22508f0bed0b012e,0x18f1e0bb0b43fbb5,0x43fedbb552228f50,0x6a145e025251e0bb,0xb2b7b1e94aa4641a,0xb4c0b4c7b4c7b4c2,0xb2b6b4953f1e90b7,0x445fa9b46b2b8b48,0xe90a343a049ba45f,0xa4a4a42b42b453f3,0xb2b45f2bacbe9a4,0x170bacdc0b2b5c2b,0x53f1e913bf6762bf,0x9b76b88b78b86b79,0xf079b2c51f751f2c,0x1f7760f05bf3734b,0x1f2c863f63f81e92,0xfd7f03fd1f2c51f5,0x72c78782e953f908,0xb8be9748f738f72c,0x1f2c63f863f82c8d,0xb4001060e051f2c5,0x227b1c7b1c7b47b7,0xc4f001c7b1c7b1c,0x6b06bf09090e032e,0xf009b06b08b08b0,0xd40e09b9b1e07bfe,0xfe0f42b42438f47,0x8f2e058f0bce0f4e,0xf7dbc7d68f2278f6,0x8d2bc088f1e0bce0,0x4b771b0e0e0f3e02,0xb4bab1e24b1b4b1b,0xa7a62e3130330ab1,0x58f070b7ab72727,0xcaab1e298f22e033,0xe3938bf30330aba,0xb38b36b303301e29,0x9b0e39b303308b36,0x30e010e363e39bf3,0x38b36b3abf39390e,0xb0e373f39b36b38b,0x1b4b1b41b4b40e39,0xe30ab1b4bab1e24b,0x42448f400f418f00,0xa8f03300ab473f42,0x73f00fab1e2b8f20,0x3301e200e3c8f0ab,0xbbf61e073f00e300,0x9090e0300cbf11e0,0x6b08b08b06b0dbf0,0xb0e09b0e055f09b0,0xc82281caadc0b770,0x787a7a1e01cdc1cb,0xe0755f0b55f70b72,0xc8ebf22d8f80a8f2,0xd5e028281e0aacab,0xe91e6bb1f91f70fc,0x8fe7f13fe2f1e3c1,0xf78f1e3c1e91e6b2,0x5e6b0e8bd8fb8f98,0x1c0b1e3c2e93c1e9,0xd1e9001060e00b4c,0xe01c65f1cbc1c223,0xcf0fbf1e0f7f1,0xb65f0b5c220b1e9,0x6b09090c8f1e0bc,0x65f09b06b08b08b,0x28d2bc990ee99b0e,0xcf0e310e360e35e0,0x8b36b39092cf0e31,0xe3e8f39b36b38b3,0x1e94b1b4b1b0e99b,0x3f2f0ab1b4bab1e2,0xdce8fab1e21e900e,0xe908e900e388f0ab,0x33003301e22]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 19 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w30,w67,w169]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 19) (nx := stop_x_9) (decHints stop_P 44 [0x9a0f20f50f10f90f,0xfcd1e9b1e8b60f9,0xb01f99c0ff0f70fb,0x32f91f71f1e9b1e8,0x1e9b1e8b11f8ba1f,0x1e8b1e9b9b1f921f,0x1e9b]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 0xf888cb8bf000d353
def wit : Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 6) (p3 := 7) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127899__k13

theorem PEqualNP.Outside.V_meta_127899__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17908787720126255955 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17908787720126255955 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127899__k13.upper, PEqualNP.Outside.V_meta_127899__k13.lower⟩
