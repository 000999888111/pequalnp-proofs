import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_132987__k13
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
def Jb : Nat := 0xff00ff00ff00ff00
def Jc : Nat := 0xffff0000ffff0000
def Jd : Nat := 0xf0f0f0f0f0f0f0f0
def Je : Nat := 0xaaaaaaaaaaaaaaaa
def Jf : Nat := 0xffffffff00000000
def Jg : Nat := 0x5500550055005500
def Jh : Nat := 0x0f0f0f0f00000000
def Ji : Nat := 0x0000cccc0000cccc
def Jj : Nat := 0xffffccccffffcccc
def Jk : Nat := 0xffffff00ffffff00
def Jl : Nat := 0xfffffffff0f0f0f0
def Jm : Nat := 0xffccffccffccffcc
def Jn : Nat := 0xcccc0000cccc0000
def Jo : Nat := 0x0000ff000000ff00
def Jp : Nat := 0x3333000033330000
def Jq : Nat := 0x00ff00cc00ff00cc
def Jr : Nat := 0x00cc00cc00cc00cc
def Js : Nat := 0x3030303030303030
def Jt : Nat := 0xfafafafafafafafa
def Ju : Nat := 0x5050505050505050
def Jv : Nat := 0xfcfcfcfcfcfcfcfc
def Jw : Nat := 0x00ff000000ff0000
def Jx : Nat := 0xffccff00ffccff00
def Jy : Nat := 0xfff0fff0fff0fff0
def Jz : Nat := 0x00f000f000f000f0
def JA : Nat := 0x3333330033333300
def JB : Nat := 0xff0fff0fff00ff00
def JC : Nat := 0xff000000ff000000
def JD : Nat := 0xffff00ccffff00cc
def JE : Nat := 0x0000ffcc0000ffcc
def JF : Nat := 0xffff0f0fffff0000
def JG : Nat := 0x5555550055555500
def JH : Nat := 0xf000f000ff00ff00
def JI : Nat := 0xc0c0c0c0cccccccc
def JJ : Nat := 0xffccffcc00000000
def JK : Nat := 0xffffffffcccccccc
def JL : Nat := 0xcfcfcfcfcccccccc
def JM : Nat := 4291624908
def JN : Nat := 0x3300330033003300
def JO : Nat := 0x3333333330303030
def JP : Nat := 0x0000f0f00000f0f0
def JQ : Nat := 0x5544554455445544
def JR : Nat := 0xcccccc00cccccc00
def JS : Nat := 0xffffffccffffffcc
def JT : Nat := 0xffff3300ffff3300
def JU : Nat := 0x0000fcfc0000fcfc
def JV : Nat := 0x00ff00ff00000000
def JW : Nat := 0xeeeeeeeeeeeeeeee
def JX : Nat := 0xff00cc00ff00cc00
def JY : Nat := 0x3333333300000000
def JZ : Nat := 0x00aa00aa00aa00aa
def J0 : Nat := 0x3333ffff3030f0f0
def J1 : Nat := 0xccffccccccffcccc
def J2 : Nat := 0xcfcf0f0fcccc0000
def J3 : Nat := 0x0000ffff0000f0f0
def J4 : Nat := 0xaaeeaaeeaaeeaaee
def J5 : Nat := 0xff00ff00f000f000
def J6 : Nat := 0xff00fff0ff00fff0
def J7 : Nat := 0xffaaffaaffaaffaa
def J8 : Nat := 0xffff5500ffff5500
def J9 : Nat := 0xcc00cc00cc00cc00
def Ka : Nat := 0x00ff00ff00f000f0
def Kb : Nat := 0x3030f0f03030f0f0
def Kc : Nat := 0x3333cccc3333cccc
def Kd : Nat := 0xccccccccc0c0c0c0
def Ke : Nat := 0xf0c0f0c0f0c0f0c0
def Kf : Nat := 0xffffffffffff0000
def Kg : Nat := 3435973836
def Kh : Nat := 0xc8c8c8c8c8c8c8c8
def Ki : Nat := 0xfffff0f0fffff0f0
def Kj : Nat := 0xffffffffff00ff00
def Kk : Nat := 0xddccddccddccddcc
def Kl : Nat := 0xf0f0f000f0f0f000
def Km : Nat := 0xff00ff0000000000
def Kn : Nat := 0xff33ff00ff33ff00
def Ko : Nat := 0x0000fff00000fff0
def Kp : Nat := 0x00fa00fa00fa00fa
def Kq : Nat := 0x0c0c0c0c0c0c0c0c
def Kr : Nat := 0x3232323232323232
def Ks : Nat := 0xccccfcfcccccfcfc
def Kt : Nat := 0xf0f0f0c0f0f0f0c0
def Ku : Nat := 0xc0c0c0c0c0c0c0c0
def Kv : Nat := 0xff00ffccff00ffcc
def Kw : Nat := 0x0000ffff00000000
def Kx : Nat := 0x0f000f000f000f00
def Ky : Nat := 0x0f0f0f000f0f0f00
def Kz : Nat := 0x3333110033331100
def KA : Nat := 0xcccccccc00000000
def KB : Nat := 0xf0c0f0c0ffccffcc
def KC : Nat := 0xf0f00000f0f00000
def KD : Nat := 0xffcc0000ffcc0000
def KE : Nat := 0xffccffccf0c0f0c0
def KF : Nat := 0xfff0ff00fff0ff00
def KG : Nat := 0x0000fafa0000fafa
def KH : Nat := 0xf0f0c0c0ffffcccc
def KI : Nat := 0xf5f0f5f0f5f0f5f0
def KJ : Nat := 0xfcfcccccfcfccccc
def KK : Nat := 0xff50ff50ff50ff50
def KL : Nat := 0xffccccccffcccccc
def KM : Nat := 4278255360
def KN : Nat := 0x00fc00fc00fc00fc
def KO : Nat := 0x0fff0f0f00ff0000
def KP : Nat := 0x3330333033303330
def KQ : Nat := 0x33cc33cc33cc33cc
def KR : Nat := 0xcfcfcfcf00000000
def KS : Nat := 0xf0f0c0c0f0f0c0c0
def KT : Nat := 0xf0f0f0f000000000
def KU : Nat := 0xf0f0f0f0fcfcfcfc
def KV : Nat := 0xff0fff0f00000000
def KW : Nat := 0x0000ffff0000cccc
def KX : Nat := 0x00fafafa00fafafa
def KY : Nat := 0x0f0c0f0c0f0c0f0c
def KZ : Nat := 0x0f0f0c0c0f0f0c0c
def K0 : Nat := 0xaaffaaeeaaffaaee
def K1 : Nat := 0xf0f0f000ffffff00
def K2 : Nat := 0xffff5050ffff5050
def K3 : Nat := 4042322160
def K4 : Nat := 0x0000aaaa0000aaaa
def K5 : Nat := 0x5544550055445500
def K6 : Nat := 0xddcc5500ddcc5500
def K7 : Nat := 0xf0f0fcfcf0f0fcfc
def K8 : Nat := 0xfa00fa00fa00fa00
def K9 : Nat := 0xffff0f0f00000000
def Qa : Nat := 0xffff3333f0f03030
def Qb : Nat := 0xffffffff0000f0f0
def Qc : Nat := 0xffffffff00f000f0
def Qd : Nat := 0xffffffff30303030
def Qe : Nat := 3721190860
def Qf : Nat := 0x0000ddcc0000ddcc
def Qg : Nat := 0x0000ffaa0000ffaa
def Qh : Nat := 0x3330330033303300
def Qi : Nat := 0x3f3f3f3f30303030
def Qj : Nat := 0x88cc88cc88cc88cc
def Qk : Nat := 0xaf00af00af00af00
def Ql : Nat := 0xccccffccccccffcc
def Qm : Nat := 0xccccffffcccccccc
def Qn : Nat := 0xddccddcc00000000
def Qo : Nat := 0xeeeecccceeeecccc
def Qp : Nat := 0xf000f000f000f000
def Qq : Nat := 0xfcfcfc00fcfcfc00
def Qr : Nat := 0xff00fffff000f0f0
def Qs : Nat := 0xffc0ffc0ffc0ffc0
def Qt : Nat := 0xffff3333ffff0000
def Qu : Nat := 0xffffc0c0ffffcccc
def Qv : Nat := 4294954188
def Qw : Nat := 876173328588
def Qx : Nat := 0x5505550555005500
def Qy : Nat := 0x5555555555005500
def Qz : Nat := 0xaaffaaffaaaaaaaa
def QA : Nat := 0xcc00cccccc00cccc
def QB : Nat := 0xccc0ccc0ccc0ccc0
def QC : Nat := 0xfcfcfcccfcfcfccc
def QD : Nat := 0xff30ff30ff30ff30
def QE : Nat := 0xfff0ccc0fff0ccc0
def QF : Nat := 0xffffcc00ffffcc00
def QG : Nat := 0xffffccccf0f0c0c0
def QH : Nat := 0xffffff0fffffff00
def QI : Nat := 4294967244
def QJ : Nat := 0x0000303000003030
def QK : Nat := 0x00fc00cc00fc00cc
def QL : Nat := 0x0f0f0f0c0f0f0f0c
def QN : Nat := 0x0f0fcfcf0000cccc
def QO : Nat := 0x2222222222222222
def QP : Nat := 0x3030fcfc3030fcfc
def QQ : Nat := 0x3330fff03330fff0
def QR : Nat := 0x3333333333330000
def QS : Nat := 0x3333ffcc3333ffcc
def QT : Nat := 0x3f3f0f0f33330000
def QU : Nat := 0x3f3f3f3f00000000
def QV : Nat := 0x5550555055505550
def QW : Nat := 0xa0f0a0f0a0f0a0f0
def QX : Nat := 0xaaff0000aaff0000
def QY : Nat := 0xaaffaa00aaffaa00
def QZ : Nat := 0xaaffaaffaafaaafa
def Q0 : Nat := 0xcccc0000cccccccc
def Q1 : Nat := 0xcccc4400cccc4400
def Q2 : Nat := 0xcccccccccccc0000
def Q3 : Nat := 0xcfcfcf0fcccccc00
def Q4 : Nat := 0xf030f030f030f030
def Q5 : Nat := 0xf0f00000ffff0000
def Q6 : Nat := 0xf0f03030f0f03030
def Q7 : Nat := 0xf0f0f0f030303030
def Q8 : Nat := 0xff00ffaaff00ffaa
def Q9 : Nat := 0xff330000ff330000
def Va : Nat := 0xff505050ff505050
def Vb : Nat := 0xffccffcccccccccc
def Vc : Nat := 0xfff0fff0f0f0f0f0
def Vd : Nat := 0xffff88ccffff88cc
def Ve : Nat := 0xffffccccffffc0c0
def Vf : Nat := 0xfffffcfcfffffcfc
def Vg : Nat := 0xffffffcc00000000
def Vh : Nat := 0xffffffffc0c0c0c0
def Vi : Nat := 0xffffffffffffcccc
def Vj : Nat := 1030792151280
def Vk : Nat := 0x0000c0c00000cccc
def Vl : Nat := 0x0000cfcf0000cccc
def Vm : Nat := 0x0000eeee0000eeee
def Vn : Nat := 0x0030003000300030
def Vo : Nat := 0x0033000000330000
def Vp : Nat := 0x00ee00ee00ee00ee
def Vq : Nat := 0x00ff000f00ff0000
def Vr : Nat := 0x00ff00ff00ff0000
def Vs : Nat := 0x0a0a0a0a0a0a0a0a
def Vt : Nat := 0x0f0f00000f0f0000
def Vu : Nat := 0x5550550055505500
def Vv : Nat := 0x5555554455555544
def Vw : Nat := 0x8888888888888888
def Vx : Nat := 0xa0a0a0a0a0a0a0a0
def Vy : Nat := 0xaa00aa00aa00aa00
def Vz : Nat := 0xaaccaaccaaccaacc
def VA : Nat := 0xaaffaaff00000000
def VB : Nat := 0xcccc00cccccc00cc
def VC : Nat := 0xcccc0c0ccccc0c0c
def VD : Nat := 0xccccffffc0c0f0f0
def VE : Nat := 0xcfcccfcccfcccfcc
def VF : Nat := 0xeecceecceecceecc
def VG : Nat := 0xeeffcccceeffcccc
def VH : Nat := 0xff00ff00ffccffcc
def VI : Nat := 0xff0fff0ff000f000
def VJ : Nat := 0xffc0ffc0ffccffcc
def VK : Nat := 0xffff0000ffffcccc
def VL : Nat := 0xffff0f00ffff0f00
def VM : Nat := 0xffff3030ffff3030
def VN : Nat := 0xffffccccffff0000
def VO : Nat := 0xffffcfcfffffcccc
def VP : Nat := 0xfffff000ffffff00
def VQ : Nat := 0xffffffff55005500
def VR : Nat := 4294901760
def VS : Nat := 0x0000333300000000
def VT : Nat := 0x0000333300003030
def VU : Nat := 0x0000cccc0000c0c0
def VV : Nat := 0x0000f5f00000f5f0
def VW : Nat := 0x0000ff300000ff30
def VX : Nat := 0x0000ffc00000ffc0
def VY : Nat := 0x00ee00cc00ee00cc
def VZ : Nat := 0x00eeeeee00eeeeee
def V0 : Nat := 0x00ff00f000ff00f0
def V1 : Nat := 0x00ff00ff00cc00cc
def V2 : Nat := 0x00ffff0000ffff00
def V3 : Nat := 0x0f0fffff00000000
def V4 : Nat := 0x3300333033003330
def V5 : Nat := 0x3333030333330000
def V6 : Nat := 0x5500555055005550
def V7 : Nat := 0x55ff55cc55ff55cc
def V8 : Nat := 0xaaff88ccaaff88cc
def V9 : Nat := 0xcccc0000cccc0c0c
def Xa : Nat := 0xcccc0c0ccccc0000
def Xb : Nat := 0xccccffffccccfcfc
def Xc : Nat := 0xccff0000ccff0000
def Xd : Nat := 0xcf0fcf0fcc00cc00
def Xe : Nat := 0xefccefccefccefcc
def Xf : Nat := 0xf0fcf0fcf0fcf0fc
def Xg : Nat := 0xfafa00fafafa00fa
def Xh : Nat := 0xfcfc0000fcfc0000
def Xi : Nat := 0xff00ffcc00000000
def Xj : Nat := 0xff00ffff00000000
def Xk : Nat := 0xff0fff00ff0fff00
def Xl : Nat := 0xffccff00f0c0f000
def Xm : Nat := 0xffcfff0fffccff00
def Xn : Nat := 0xfff0ffc0fff0ffc0
def Xo : Nat := 0xffff000000000000
def Xp : Nat := 0xffff0000f0f00000
def Xq : Nat := 0xffff00f0ffff00f0
def Xr : Nat := 0xffff0c0cffff0c0c
def Xs : Nat := 0xffff3333ffff3030
def Xt : Nat := 0xffffaaaaffffaaaa
def Xu : Nat := 0xffffc0c0ffffc0c0
def Xv : Nat := 0xffffcccc00000000
def Xw : Nat := 0xffffddccffffddcc
def Xx : Nat := 0xfffff000fffff000
def Xy : Nat := 0xfffffff0fffffff0
def Xz : Nat := 0xffffffff00ff0000
def XA : Nat := 0xfffffffff0f00000
def XB : Nat := 0xfffffffffcfcf0f0
def XC : Nat := 4278255564
def XD : Nat := 0x0000330000003300
def XE : Nat := 0x00aaaaaa00aaaaaa
def XF : Nat := 0x00cccccc00cccccc
def XG : Nat := 0x00f000f0f0f0f0f0
def XH : Nat := 0x00ff00ccffffcccc
def XI : Nat := 0x00ffffcc00ffffcc
def XJ : Nat := 0x0f0fcfcf00000000
def XK : Nat := 0x0fcf0fcf00cc00cc
def XL : Nat := 0x0fff0fff00000000
def XM : Nat := 0x3130313031303130
def XN : Nat := 0x3300ff003300ff00
def XO : Nat := 0x333333ff303030f0
def XP : Nat := 0x3333ddcc3333ddcc
def XQ : Nat := 0x3333ff003333ff00
def XR : Nat := 0x3333ffff00000000
def XS : Nat := 0x33ff33ff00000000
def XT : Nat := 0x3c3c3c3c3c3c3c3c
def XU : Nat := 0x4400cccc4400cccc
def XV : Nat := 0x50fa50fa50fa50fa
def XW : Nat := 0x5500ddcc5500ddcc
def XX : Nat := 0x5500f5f05500f5f0
def XY : Nat := 0x55cc55cc55cc55cc
def XZ : Nat := 0x5f0f5f0f00000000
def X0 : Nat := 0xaaaaaa00aaaaaa00
def X1 : Nat := 0xaaaaffaaaaaaffaa
def X2 : Nat := 0xaafaaafaaafaaafa
def X3 : Nat := 0xaaffaaaaaaffaaaa
def X4 : Nat := 0xafaaafaaafaaafaa
def X5 : Nat := 0xafafaf00afafaf00
def X6 : Nat := 0xcc00ff00cc00ff00
def X7 : Nat := 0xccc0cc00ccc0cc00
def X8 : Nat := 0xccccccccffccffcc
def X9 : Nat := 0xcccceeeecccceeee
def Ya : Nat := 0xccffcc00ccffcc00
def Yb : Nat := 0xcfcfcccccfcfcccc
def Yc : Nat := 0xd0d0d0d0d0d0d0d0
def Yd : Nat := 0xddcc0000ddcc0000
def Ye : Nat := 0xeeeeaaaaeeeeaaaa
def Yf : Nat := 0xf050f050f050f050
def Yg : Nat := 0xf0f05050f0f05050
def Yh : Nat := 0xf0f0fafaf0f0fafa
def Yi : Nat := 0xf0faf0faf0faf0fa
def Yj : Nat := 0xf2f2f2f2f2f2f2f2
def Yk : Nat := 0xfa00fafafa00fafa
def Yl : Nat := 0xfafafa00fafafa00
def Ym : Nat := 0xfcf0fcf0fcf0fcf0
def Yn : Nat := 0xfcfcf0f0fcfcf0f0
def Yo : Nat := 0xff00ff00cccccccc
def Yp : Nat := 0xff00ffffff00ff00
def Yq : Nat := 0xff0cff0cff0cff0c
def Yr : Nat := 0xff33ff33f030f030
def Ys : Nat := 0xffccffccff00ff00
def Yt : Nat := 0xfff03330fff03330
def Yu : Nat := 0xffff0000ffffff00
def Yv : Nat := 0xffff00aaffff00aa
def Yw : Nat := 0xffff3330ffff3330
def Yx : Nat := 0xfffffa00fffffa00
def Yy : Nat := 0xffffff00f0f0f000
def Yz : Nat := 0xffffff00ffff0000
def YA : Nat := 0xffffffffa0f0a0f0
def YB : Nat := 0xffffffffcc00cc00
def YC : Nat := 0xffffffffcccc0000
def YD : Nat := 0xfffffffff000f000
def YE : Nat := 4294967040
def YF : Nat := 730144440490
def YG : Nat := 1073741824250
def YH : Nat := 1082331758844
def YI : Nat := 1095216660480
def YJ : Nat := 1095216660720
def YK : Nat := 0x0000333000003330
def YL : Nat := 0x00003333ffffcccc
def YM : Nat := 0x0000cccc0c0ccccc
def YN : Nat := 0x0000cccccccccccc
def YO : Nat := 0x0000ccfc0000ccfc
def YP : Nat := 0x0000eecc0000eecc
def YQ : Nat := 0x0000f0c00000ffcc
def YR : Nat := 0x0000fa000000fa00
def YS : Nat := 0x0000ff500000ff50
def YT : Nat := 0x0033003300000000
def YU : Nat := 0x0033003300300030
def YV : Nat := 0x003300cc003300cc
def YW : Nat := 0x00aaffaa00aaffaa
def YX : Nat := 0x00cc00cccccccccc
def YY : Nat := 0x00cf00cf00cc00cc
def YZ : Nat := 0x00f000cc00f000cc
def Y0 : Nat := 0x00f000fc00f000fc
def Y1 : Nat := 0x00ff005000ff0050
def Y2 : Nat := 0x00ff00cc00ff0000
def Y3 : Nat := 0x00ff00fc00ff00fc
def Y4 : Nat := 0x00ff00ff00ff00cc
def Y5 : Nat := 0x00ff33cc00ff33cc
def Y6 : Nat := 0x00ffcccc00ffcccc
def Y7 : Nat := 0x03030f0f00000000
def Y8 : Nat := 0x0c0ccccc0000cccc
def Y9 : Nat := 0x0c0ccccc0c0ccccc
def Za : Nat := 0x0f0f0ff00f0f0ff0
def Zb : Nat := 0x0f0f0fff00000000
def Zc : Nat := 0x0f0f3c3c0f0f3c3c
def Zd : Nat := 0x0f0f3f3f00000000
def Ze : Nat := 0x0fcf0fcf00000000
def Zf : Nat := 0x3000f0003300ff00
def Zg : Nat := 0x303030f0303030f0
def Zh : Nat := 0x30f030f030f030f0
def Zi : Nat := 0x3130110031301100
def Zj : Nat := 0x3130f5f03130f5f0
def Zk : Nat := 0x3300cc003300cc00
def Zl : Nat := 0x3300ffcc3300ffcc
def Zm : Nat := 0x33330000ffffcccc
def Zn : Nat := 0x3333303033333030
def Zo : Nat := 0x33333333cccccccc
def Zp : Nat := 0x3333ffff0000cccc
def Zq : Nat := 0x33cc33cc00000000
def Zr : Nat := 0x33ff00cc33ff00cc
def Zs : Nat := 0x3f3f0c0c3f3f0c0c
def Zt : Nat := 0x5050ff505050ff50
def Zu : Nat := 0x50f050f050f050f0
def Zv : Nat := 0x50ff505050ff5050
def Zw : Nat := 0x5500554455005544
def Zx : Nat := 0x5500ffff5000f0f0
def Zy : Nat := 0x5510551055105510
def Zz : Nat := 0x5540554055405540
def ZA : Nat := 0x7070707070707070
def ZB : Nat := 0x7373505073735050
def ZC : Nat := 0x7733550077335500
def ZD : Nat := 0xa0aaa0aaa0aaa0aa
def ZE : Nat := 0xaaaa0000aaaa0000
def ZF : Nat := 0xaaaa00aaaaaa00aa
def ZG : Nat := 0xafaf0000afaf0000
def ZH : Nat := 0xafff0f0faaff0000
def ZI : Nat := 0xc0c0ccccc0c0cccc
def ZJ : Nat := 0xc0c0f0c0c0c0f0c0
def ZK : Nat := 0xc0f0c0c0ccffcccc
def ZL : Nat := 0xc0ffc0c0ccffcccc
def ZM : Nat := 0xc4c0c4c0c4c0c4c0
def ZN : Nat := 0xc8c8fafac8c8fafa
def ZO : Nat := 0xcc00ccc0cc00ccc0
def ZP : Nat := 0xccc0fff0ccc0fff0
def ZQ : Nat := 0xccccc0c0ccccc0c0
def ZR : Nat := 0xcccccccc0000cccc
def ZS : Nat := 0xccccccccffffcccc
def ZT : Nat := 0xccccfffcccccfffc
def ZU : Nat := 0xcfcfcf00cfcfcf00
def ZV : Nat := 0xee00cc00ee00cc00
def ZW : Nat := 0xee00ee00ee00ee00
def ZX : Nat := 0xeeeeee00eeeeee00
def ZY : Nat := 0xeeeeeecceeeeeecc
def ZZ : Nat := 0xefefccccefefcccc
def Z0 : Nat := 0xf0f000c0ffff00cc
def Z1 : Nat := 0xf0f03000f0f03000
def Z2 : Nat := 0xf0f0c0c0f0f0f0f0
def Z3 : Nat := 0xf0f0ccccf0f0cccc
def Z4 : Nat := 0xf0f0f0f0fffcfffc
def Z5 : Nat := 0xf0f0f3f3f0f0f0f0
def Z6 : Nat := 0xf0f0fc00f0f0fc00
def Z7 : Nat := 0xf0ffc0ccf0ffc0cc
def Z8 : Nat := 0xf5f05500f5f05500
def Z9 : Nat := 0xf5f0c4c0f5f0c4c0
def Jaa : Nat := 0xf8f8f8f8f8f8f8f8
def Jab : Nat := 0xfac8c8c8fac8c8c8
def Jac : Nat := 0xfaf0faf0faf0faf0
def Jad : Nat := 0xfafa0000fafa0000
def Jae : Nat := 0xfc00cc00fc00cc00
def Jaf : Nat := 0xfc30fc30fc30fc30
def Jag : Nat := 0xfcfcccccffffcccc
def Jah : Nat := 0xff000500ff000500
def Jai : Nat := 0xff000f00ff000f00
def Jaj : Nat := 0xff003300ff003300
def Jak : Nat := 0xff005500ff005500
def Jal : Nat := 0xff00f000ff00f000
def Jam : Nat := 0xff00fc30ff00fc30
def Jan : Nat := 0xff00ff00ffffff00
def Jao : Nat := 0xff00ff30ff00ff30
def Jap : Nat := 0xff00ff33f000f030
def Jaq : Nat := 0xff00ff33ff00ff00
def Jar : Nat := 0xff00fffaff00fffa
def Jas : Nat := 0xff00fffcff00fffc
def Jat : Nat := 0xff00ffffff00fff0
def Jau : Nat := 0xff03ff0fff00ff00
def Jav : Nat := 0xff33cc00ff33cc00
def Jaw : Nat := 0xff33ff33ff00ff00
def Jax : Nat := 0xff33ff33ff30ff30
def Jay : Nat := 0xffaaff00ffaaff00
def Jaz : Nat := 0xffc8c8c8ffc8c8c8
def JaA : Nat := 0xffcc3300ffcc3300
def JaB : Nat := 0xffccff00fcccf000
def JaC : Nat := 0xffccffccffc0ffc0
def JaD : Nat := 0xffcfffcfffccffcc
def JaE : Nat := 0xfff0ff00ffffff00
def JaF : Nat := 0xfffcfff0fffcfff0
def JaG : Nat := 0xfffcfffcf0f0f0f0
def JaH : Nat := 0xfffcfffcfffcfffc
def JaI : Nat := 0xffff00faffff00fa
def JaJ : Nat := 0xffff333300000000
def JaK : Nat := 0xffff3333cccc0000
def JaL : Nat := 0xffffaa00ffffaa00
def JaM : Nat := 0xffffaf00ffffaf00
def JaN : Nat := 0xffffccc0ffffccc0
def JaO : Nat := 0xffffcccc33330000
def JaP : Nat := 0xffffcccccccccccc
def JaQ : Nat := 0xffffccccfcfccccc
def JaR : Nat := 0xffffcfcf00000000
def JaS : Nat := 0xffffff0000000000
def JaT : Nat := 0xffffff00ff00ff00
def JaU : Nat := 0xffffff50ffffff50
def JaV : Nat := 0xffffffaaffffffaa
def JaW : Nat := 0xffffffff00003030
def JaX : Nat := 0xffffffff0000cccc
def JaY : Nat := 0xfffffffff0f03030
def JaZ : Nat := 0xfffffffff0f0c0c0
def Ja0 : Nat := 0xffffffffffccffcc
def Ja1 : Nat := 0xffffffffffffff00

def s0_T : Nat := 0x6666666666666666
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 (ofL [5]) (ofL [15]) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 0x0ab00ab00ab00ab0
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (8738,3,[2,3],false) := mkSlice (w := 1) s1_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_s_1 : SliceProp true s1_R s1_T (34952,3,[2,3],false) := mkSlice (w := 3) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(8738,3,[2,3],false),(34952,3,[2,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  unfold s1_Z
  simp only [List.forall_mem_cons]
  exact ⟨s1_s_0,s1_s_1,by simp⟩
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[4,5,7,9,11],[0,1,2,3,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [16,32,128,512,2048]
def s1_QM : List Nat := [1,2,4,8,64,256,1024,4096,8192,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 2 2 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[1,0,2,3,4,5,6]]
def s1_d_3 : List (List Nat) := [[Jz,Kx,Je,Ja],[0x0aaa0aaa0aaa0aaa,Ja,Jd,Jb],[0xaaa0aaa0aaa0aaa0,Ja,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 3 = s1_d_3.length := rfl
def s1_d_4 : List (List Nat) := [[Jz,Je,Ja,Jd,Jb],[Kx,Je,Ja,Jd,Jb],[Je,Ja,Qp,Jd,Jb],[Je,Ja,Jd,Jb,Jy]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 3) (nx := s1_x_3) (decHints s1_P 11 [0x0000014013202105]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
def s1_x_4 := toC16 s1_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_4 : 4 = s1_d_4.length := rfl
def s1_d_5 : List (List Nat) := [[Je,Ja,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 4) (nx := s1_x_4) (decHints s1_P 8 [844366086]) s1_cfg s1_l_4 s1_n_4 rfl (by decide +kernel)
def s1_x_5 := toC16 s1_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_5 : 1 = s1_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 0xacacacacacacacac
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32,128]
def s2_QM : List Nat := [1,2,16,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[Je,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 1 = s2_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 0xeaeceaeceaeceaec
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(3855,3,[0,1,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_s_0,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,6,7,9,11,13,14,15],[0,1,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,64,128,512,2048,8192,16384,32768]
def s3_QM : List Nat := [1,2,16,256,1024,4096]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 63 10 6 64 (ofL [18300341342965825]) (ofL [1152921504606846975]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1]]
def s3_d_4 : List (List Nat) := [[Je,Ja,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [1]) s3_cfg (LevelN_nil true s3_T 3) rfl rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_4 : 1 = s3_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 0x2e2e2e2e2e2e2e2e
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32]
def s4_QM : List Nat := [1,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[Je,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_2 : 1 = s4_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 0x08b808b808b808b8
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (255,3,[0,2,1],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(255,3,[0,2,1],false),(43690,3,[1,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_s_0,s5_s_1,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,16,32,128,2048]
def s5_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 2 2 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3,4]]
def s5_d_3 : List (List Nat) := [[Jz,Je,Ja,Jd],[Vw,Ja,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 2 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[Je,Ja,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 2) (nx := s5_x_3) (decHints s5_P 5 [131380]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 1 = s5_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 0xeac8eac8eac8eac8
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s6_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 : List (List Nat) := [[Je,Ja,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 1 = s6_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 0x00eaefc800eaefc8
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (65535,5,[1,3,0,2],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (1431655765,5,[1,2,3,4],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (16711935,4,[0,1,2,4],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (21845,3,[1,3,2],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (202116108,3,[0,3,4],false) := mkSlice (w := 2) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_6 : SliceProp true s7_R s7_T (1145324612,3,[2,3,4],false) := mkSlice (w := 2) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_7 : SliceProp true s7_R s7_T (33686018,3,[3,4],false) := mkSlice (w := 1) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_8 : SliceProp true s7_R s7_T (538976288,3,[3,4],false) := mkSlice (w := 5) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(858993459,6,[0,2,3,4],false),(65535,5,[1,3,0,2],false),(1431655765,5,[1,2,3,4],false),(16711935,4,[0,1,2,4],false),(21845,3,[1,3,2],false),(202116108,3,[0,3,4],false),(1145324612,3,[2,3,4],false),(33686018,3,[3,4],false),(538976288,3,[3,4],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_s_0,s7_s_1,s7_s_2,s7_s_3,s7_s_4,s7_s_5,s7_s_6,s7_s_7,s7_s_8,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(8,[]),(4,[]),(7,[]),(6,[]),(1,[]),(3,[]),(2,[]),(2,[(2,2,3)]),(0,[(2,2,3)]),(0,[]),(0,[(1,2,3)]),(0,[(3,2,3)]),(0,[(0,2,3)]),(5,[]),(0,[(2,2,3),(3,2,3)]),(0,[(0,2,3),(3,4,0)]),(2,[(0,0,1)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,6,7,8,9,10,11,13,14,15,17,19,21,22,23],[0,1,2,4,5,12,16,18,20,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,64,128,256,512,1024,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608]
def s7_QM : List Nat := [1,2,4,16,32,4096,65536,262144,1048576,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 17 17 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3,4,5,6,13,7,8,10,9,11,12,19,40],[17,18,20,64,67,21,23,24,25,38,48,57,59,69,85,87],[33,34,37,45,51,55,58,22,26,27,28,29,31,32,35,36],[39,41,43,46,47,50,56,63,66,70,74,75,84,96,119,205],[210,211,14,49,53,54,60,62,68,79,81,82,98,135,151,228],[300,30,42,44,52,65,71,72,76,77,78,80,83,86,101,107],[109,120,121,139,141,160,179,15,61,88,89,90,91,92,93,94],[97,100,102,103,106,108,110,111,114,115,117,118,123,126,127,128],[133,136,142,152,163,165,166,169,173,174,175,177,178,180,194,195],[196,197,199,206,212,213,215,224,225,235,237,257,73,95,99,112],[113,116,122,124,125,130,131,132,134,137,138,140,144,145,146,147],[148,149,150,153,154,155,156,157,158,159,161,162,164,167,168,170],[171,172,176,181,182,183,184,185,190,193,200,203,207,208,209,216],[218,220,221,223,226,227,231,232,233,234,236,238,239,255,259,260],[274,275,276,277,278,290,291,309,313,318,322,323,326,327,16,104],[105,129,143,186,187,188,189,191,192,198,201,202,204,214,217,219],[222,229,230,240,241,242,243,244,245,246,247]]
def s7_d_3 : List (List Nat) := [[KG,Je,Jb,Jaz],[Jo,Jq,JW,Jt],[VZ,Jt,Jb,Jj],[Je,Jb,0xffc8cdc8ffc8cdc8,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 4 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[YR,Je,Kh,Jb,Jc],[KG,Jo,Kp,Je,Ja],[KG,Jo,Je,Kh,Jb],[KG,Je,Kh,JC,Jb],[Jo,VY,Je,Ja,Jd],[Jo,VY,Je,Qo,Jd],[Jo,Vp,Je,Jd,Jj],[Jo,Kp,Kr,Je,Jc],[Jo,Kp,Ju,Ja,Jc],[Jo,Jq,Js,Je,Jd],[Jo,Jq,Ju,Je,Ja],[Jo,Jq,Je,Ja,Jt],[Jo,Jq,Je,JW,Jd],[Jo,XI,Je,Ja,Jd],[Jo,Ju,Je,ZZ,Jb],[Jo,ZB,Je,Ja,Jb],[Jo,Je,ZJ,Jb,Jj],[Jo,Je,Kh,K8,Jc],[Jo,Je,ZN,Ja,Jb],[Jo,Je,ZV,Qo,Jd],[Jo,Je,Ke,Jb,Jj],[Jo,JW,Jt,Jb,Jj],[Qg,Je,Jd,Jb,KL],[JE,JW,Jt,Jb,Jc],[0x0032323200323232,KX,Je,Jb,Jc],[0x0050505000505050,KX,Ja,Jb,Jc],[YW,Ju,Ja,Jb,Jc],[0x00c8c8c800c8c8c8,KX,Je,Jb,Jc],[VZ,Je,Jd,Jb,Jj],[VZ,Ja,Jt,Jb,Jc],[Kp,Kr,Je,Jc,Jk],[Kp,Ju,Ja,Jc,Jk],[0x00fa32fa00fa32fa,Je,Ja,Jb,Jc],[KX,Kr,Je,Jb,Jc],[KX,Ju,Ja,Jb,Jc],[KX,Je,Kh,Jb,Jc],[KX,Ja,JW,Jb,Jc],[Jq,XI,Je,Ja,Jd],[Jq,JW,Jt,Jb,Jc],[V2,Ju,Je,Ja,Jb],[V2,Je,Ja,Jt,Jb],[XI,Je,Ja,Jd,Jb],[Za,Je,Ja,Jb,Jc],[0x1032103210321032,Ju,XV,Jb,Jc],[Kr,Je,Xg,Jb,Jc],[Ju,Ja,Xg,Jb,Jc],[Ju,Ja,JC,J7,Jk],[Ju,Jb,J7,KL,Jc],[XV,Ja,Jb,KK,Jc],[0x555555aa555555aa,Ja,Jd,Jb,Jc],[Je,Kh,K8,Jc,Jk],[Je,Kh,Yk,Jb,Jc],[Je,Kh,Yl,Jb,Jc],[Je,Kh,Jah,Jb,Jc],[Je,Kh,Jb,Jc,Yx],[Je,Ja,JC,KK,K2],[Je,Ja,Jb,0xff50dc50ff50dc50,Jc],[Je,Xe,Jb,KK,Jc],[Je,Ke,JC,Jb,Jj],[Je,Jd,Jab,Jb,Jc],[Je,Jab,Jt,Jb,Jc],[Je,Jt,Jb,Jaz,Jc],[X5,Ja,Jt,Jb,Jc],[Ja,ZX,Jt,Jb,Jc],[Ja,Jt,Jb,Va,Jc],[Ja,Jb,Va,J7,Jc],[Ja,Jb,Va,0xfffafafafffafafa,Jc],[ZY,Jt,Jb,Jc,Jk],[JW,Jt,JC,Jb,Jj]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 4) (nx := s7_x_3) (decHints s7_P 13 [0xb6b3b3b0e6b5b0ab,62404023]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 69 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[YF,JG,Ja,Jd,Jb,Jc],[1022202216686,Je,Ja,Jd,Jb,Jc],[Vj,Ky,Je,Ja,Jb,Jc],[YG,Je,Ja,Jd,Jb,Jc],[YG,Je,Ja,Jt,Jb,Jc],[K4,Jo,X1,Ja,Jd,Jb],[K4,Jo,Ja,Jd,Jb,J7],[K4,Ja,Jd,JC,Jb,J7],[0x0000af000000af00,Ju,Je,Ja,Jb,Jc],[0x0000ccee0000ccee,Je,Ja,Jd,Jb,Jc],[YP,Je,Ja,Jd,Jb,Jc],[YP,Je,VF,Jd,Jb,Jc],[Vm,Jo,Je,Ja,Jd,Jb],[Vm,JZ,Ja,Jd,Jb,Jc],[Vm,Je,Ja,Jd,JC,Jb],[Vm,Je,Jd,Jb,Jm,Jc],[YR,Je,Ja,Jt,Jb,Jc],[KG,Jo,Je,Ja,Jd,Jb],[KG,Jo,Je,Ja,Jt,Jb],[KG,Kp,Je,Ja,Jb,Jc],[KG,Je,Kh,Jb,Jc],[KG,Je,Ja,Jd,JC,Jb],[KG,Je,Ja,Jt,JC,Jb],[Jo,Qg,Je,Ja,Jd,Jb],[Jo,JZ,Ju,Ja,Jb,Jc],[Jo,Vp,Je,Ja,Jd,Jc],[Jo,Kp,Je,Ja,Jd,Jc],[Jo,Kp,Je,Ja,Jt,Jc],[Jo,Jw,Ju,Je,Ja,Jb],[Jo,Jw,Je,Ja,Jt,Jb],[Jo,Jq,Je,Ja,Jd],[Jo,Jq,Je,Ja,Jd,Jb],[Jo,Jq,Je,Ja,Jd,Jc],[Jo,Jq,Je,Ja,Jd,Jj],[Jo,V0,Je,Ja,Jd,Jc],[Jo,0x0c0c0f0c0c0c0f0c,Je,Ja,Jb,Jc],[Jo,KY,Je,Ja,Jb,Jc],[Jo,QO,Ja,Jt,Jb,Jc],[Jo,Js,Je,Jd,Jb,Jj],[Jo,Kr,Je,Jd,Jb,Jc],[Jo,Kr,Je,Jt,Jb,Jc],[Jo,Jp,Ju,Je,Ja,Jb],[Jo,Jp,Je,Ja,Jt,Jb],[Jo,JA,Je,Ja,Jd,Jb],[Jo,XQ,Je,Ja,Jd,Jb],[Jo,Ju,ZF,Ja,Jb,Jc],[Jo,Ju,Je,ZG,Ja,Jb],[Jo,Ju,Je,Ja,Jb,Jc],[Jo,Ju,Je,Ja,Jb,K2],[Jo,Ju,Je,Ja,Jb,Jj],[Jo,Ju,Je,Ja,Jb,Jk],[Jo,Ju,X1,Ja,Jb,Jc],[Jo,Ju,Ja,Jt,Jb,Jc],[Jo,Ju,Ja,Jb,J7,Jc],[Jo,0x5050f0505050f050,Je,Ja,Jb,Jc],[Jo,Je,0xaaaaff00aaaaff00,Ja,Jd,Jb],[Jo,Je,ZJ,Ja,Jb,Jc],[Jo,Je,Kh,Jt,Jb,Jc],[Jo,Je,Ja,X9,Jd,Jb],[Jo,Je,Ja,J1,Jd,Jb],[Jo,Je,Ja,Yc,Jb,Jc],[Jo,Je,Ja,Qo,Jd,Jb],[Jo,Je,Ja,Yf,Jb,Jc],[Jo,Je,Ja,Ke,Jb,Jc],[Jo,Je,Ja,Yg,Jb,Jc],[Jo,Je,Ja,Jd,JX,Jj],[Jo,Je,Ja,Jd,Jb,Q8],[Jo,Je,Ja,Jd,Jb,Kn],[Jo,Je,Ja,Jd,Jb,Jay],[Jo,Je,Ja,Jd,Jb,K2],[Jo,Je,Ja,Jd,Jb,JS],[Jo,Je,Ja,Jd,Q8,Jc],[Jo,Je,Ja,Jd,J6,Jc],[Jo,Je,Ja,Yh,Jb,Jc],[Jo,Je,Ja,Yi,Jb,Jc],[Jo,Je,Ja,Yj,Jb,Jc],[Jo,Je,Ja,K8,Jt,Jc],[Jo,Je,Ja,Jad,Jt,Jb],[Jo,Je,Ja,0xfafaf0fafafaf0fa,Jb,Jc],[Jo,Je,Ja,Jt,Jb,Jc],[Jo,Je,Ja,Jt,Jb,Jj],[Jo,Je,Ja,Jt,Jb,Jk],[Jo,Je,Ql,Jd,Jb,Jj],[Jo,Je,Qo,Jd,Jb],[Jo,Je,JW,Jd,Jb,Jj],[Jo,Je,Jd,Jb,Jm,Jj],[Jo,Ja,JW,Jt,Jb,Jc],[YS,Ju,Je,Ja,Jb,Jc],[YS,Je,Ja,Jd,Jb,Jc],[Qg,Jw,Je,Ja,Jd,Jb],[Qg,Je,Ja,Jd,JC,Jb],[Qg,Je,Ja,Jd,Jb,Q8],[Qg,Je,Ja,Jd,Jb,Jk],[JE,Jw,Je,Ja,Jd,Jb],[JE,KY,Je,Ja,Jb,Jc],[JE,Js,Je,Jd,Jb,Jc],[JE,Ju,Je,Ja,Jb,Jc],[JE,Je,Ja,Ke,Jb,Jc],[JE,Je,Ja,Jd,Jb,Jk],[JE,Je,Ja,Jt,Jb,Jc],[JE,Je,JW,Jd,Jb,Jc],[Ko,Jw,Je,Ja,Jd,Jb],[Ko,Je,Ja,Jd,Jb,Jk],[JZ,Ju,Qk,Ja,Jb,Jc],[JZ,Ju,Ja,Jb,KK,Jc],[JZ,Ju,Ja,Jb,Jc,K2],[JZ,Ju,Ja,Jb,Jc,Jk],[JZ,Ja,Jd,Jb,Jc,K2],[JZ,Ja,Jd,Jb,Jc,J8],[XE,Jz,Ja,Jd,Jb,Jc],[XE,Ja,Jd,Jb,Jy,Jc],[YW,Je,Ja,Jd,Jb,Jc],[0x00cc00ee00cc00ee,Je,Ja,Jd,Jb,Jc],[VY,Je,Ja,Jd,Jb,Jc],[VY,Je,Qo,Jd,Jb,Jc],[Vp,Je,Ja,Jd,Jc,Jk],[Vp,Je,Jd,Jb,Jc,Jj],[VZ,Je,Ja,Jd,Jb,Jc],[Jz,Je,Ja,Jb,Jc,VL],[Jz,Je,VE,Jb,Jc],[0x00f0fff000f0fff0,Je,Ja,Jd,Jb,Jc],[Kp,Kr,Je,Jb,Jc],[Kp,Ju,Ja,Jb,Jc],[Kp,Je,Ja,Jd,Jc,Jk],[Kp,Je,Ja,K8,Jb,Jc],[Kp,Je,Ja,Jt,Jc,Jk],[KX,Je,Ja,Jd,Jb,Jc],[KX,Je,Ja,Jt,Jb,Jc],[KX,Je,Ja,Jb,Jc],[Jw,KY,Je,Ja,Jb,Jc],[Jw,Kr,Je,Jd,Jb,Jc],[Jw,Kr,Je,Jt,Jb,Jc],[Jw,Ju,Je,Qk,Ja,Jc],[Jw,Ju,Je,Ja,KK,Jc],[Jw,Ju,Ja,Jt,Jb,Jc],[Jw,Ju,Ja,Jb,J7,Jc],[Jw,Je,Qk,Ja,Jd,Jc],[Jw,Je,Kh,Jt,Jb,Jc],[Jw,Je,Ja,Ke,Jb,Jc],[Jw,Je,Ja,Jd,Jb,Xq],[Jw,Je,Ja,Jd,KK,Jc],[Jw,Je,VE,Jd,Jb,Jc],[Jw,X4,Ja,Jd,Jb,Jc],[Jw,Ja,JW,Jt,Jb,Jc],[Y1,Ju,Je,Ja,Jb,Jc],[Y1,Je,Ja,Jd,Jb,Jc],[Jq,Js,Je,Jd,Jb,Jc],[Jq,Ju,Je,Ja,Jb,Jc],[Jq,Je,Ja,Jd,JC,Jb],[Jq,Je,Ja,Jd,Jc,Jk],[Jq,Je,Ja,Jt,Jb,Jc],[Jq,Je,JW,Jd,Jb,Jc],[V0,Je,Ja,Jd,Jc,Jk],[V2,Je,Ja,Jd,Jb],[V2,Je,Ja,Jd,Jb,Jk],[0x0500ff000500ff00,Je,Ja,Jt,Jb,Jc],[KY,Je,Ja,JC,Jb,Jc],[KY,Je,Ja,Jb,KD,Jc],[KY,Je,Ja,Jb,Jc,Jk],[QL,Je,Ja,Jb,Jc,Jk],[0x0ff00ff00ff00ff0,Je,Ja,Jb,Jc],[0x0fff0f000fff0f00,Je,Ja,Jd,Jb,Jc],[QO,Ja,Jt,Jb,Jc,Jk],[Js,Je,Jd,JC,Jb,Jj],[Kr,Je,Jd,JC,Jb,Jc],[Kr,Je,Jd,Jb,Jc,Jk],[Kr,Je,Jt,JC,Jb,Jc],[Kr,Je,Jt,Jb,Jc,Jk],[JA,Je,Ja,Jd,JC,Jb],[0x5000ff005000ff00,Ju,Je,Ja,Jb,Jc],[Ju,Zt,Je,Ja,Jb,Jc],[Ju,XV,Ja,Jb,Jc],[Ju,Zv,Je,Ja,Jb,Jc],[Ju,Je,Qk,Ja,JC,Jc],[Ju,Je,Qk,Xe,Jb,Jc],[Ju,Je,X5,Ja,Jb,Jc],[Ju,Je,X6,Ja,Jb,Jc],[Ju,Je,Ja,JC,Jb,K2],[Ju,Je,Ja,JC,Jb,Jj],[Ju,Je,Ja,JC,Jb,Jk],[Ju,Je,Ja,JC,KK,Jc],[Ju,Je,Ja,0xff005000ff005000,Jb,Jc],[Ju,Je,Ja,JX,Jb,Jc],[Ju,Je,Ja,Jb,Kn,Jc],[Ju,Je,Ja,Jb,Va,Jc],[Ju,Je,Ja,Jb,0xffafff00ffafff00,Jc],[Ju,Je,Ja,Jb,Jc,JT],[Ju,Je,Ja,Jb,Jc,JaM],[Ju,Je,Ja,Jb,Jc,Jk],[Ju,Je,Ja,Jb,Jc,JaU],[Ju,Je,Xe,Jb,Jc],[Ju,Je,ZZ,Jb,Jc],[Ju,Je,Jb,KL,Jc],[Ju,Ja,Jt,JC,Jb,Jc],[Ju,Ja,Jt,Jb,Jc,Jk],[Ju,Ja,JC,Jb,J7,Jc],[Ju,Ja,Jb,J7,Jc,Jk],[0x505050f0505050f0,Je,Ja,Jb,Jc,Jk],[Zt,Je,Ja,Jd,Jb,Jc],[Zu,Je,Ja,Jb,Jc,Jk],[Zv,Je,Ja,Jd,Jb,Jc],[JG,Ja,Jt,Jb,Jc,Jk],[Vv,Ja,Jd,Jb,Jc,Jk],[0x55aa55aa55aa55aa,Ja,Jd,Jb,Jc],[0x55ff550055ff5500,Je,Ja,Jd,Jb,Jc],[ZB,Je,Ja,Jb,Jc],[ZD,Ja,Jd,Jb,Jc,Jk],[X0,Ja,Jd,Jb,Jc,JaV],[X0,Ja,Jt,Jb,Jc,Jk],[0xaaaaaa0aaaaaaa0a,Ja,Jd,Jb,Jc,Jk],[0xaaaaaa88aaaaaa88,Ja,Jd,Jb,Jc,Jk],[Je,Qk,Ja,Jb,KK,Jc],[Je,0xaf8caf8caf8caf8c,Ja,Jb,Jc],[Je,X5,Ja,Jd,Jb,Jc],[Je,Kh,K8,Jb,Jc],[Je,Kh,Jt,JC,Jb,Jc],[Je,Kh,Jt,Jb,Jc,Jk],[Je,ZN,Ja,Jb,Jc],[Je,X6,Ja,Jt,Jb,Jc],[Je,Ja,X9,Jd,JC,Jb],[Je,Ja,Yc,Jb,Jc,Jk],[Je,Ja,ZW,Jd,Jc,Jk],[Je,Ja,0xee00eeeeee00eeee,Jd,Jb,Jc],[Je,Ja,0xeeee00eeeeee00ee,Jd,Jb,Jc],[Je,Ja,ZX,Jd,Jb,Jc],[Je,Ja,Yf,Jb,Jc,Jk],[Je,Ja,Ke,JC,Jb,Jc],[Je,Ja,Ke,Jb,KD,Jc],[Je,Ja,Ke,Jb,Jc,Jk],[Je,Ja,Yg,Jb,Jc,Jk],[Je,Ja,Kl,Jb,Jc,Xy],[Je,Ja,0xf0f0f050f0f0f050,Jb,Jc,Jk],[Je,Ja,Kt,Jb,Jc,Jk],[Je,Ja,Jd,0xf0fff000f0fff000,Jb,Jc],[Je,Ja,Jd,K8,Jc,Jk],[Je,Ja,Jd,Yk,Jb,Jc],[Je,Ja,Jd,Xg,Jb,Jc],[Je,Ja,Jd,Yl,Jb,Jc],[Je,Ja,Jd,JC,Jb,Q8],[Je,Ja,Jd,JC,Jb,K2],[Je,Ja,Jd,JC,Jb,JS],[Je,Ja,Jd,JC,KK,Jc],[Je,Ja,Jd,JC,J7,Jk],[Je,Ja,Jd,JC,Jy,Jk],[Je,Ja,Jd,Jai,Jc,Jk],[Je,Ja,Jd,Jak,Jc,Jk],[Je,Ja,Jd,JX,Jc,Jk],[Je,Ja,Jd,Jal,Jc,Jk],[Je,Ja,Jd,Jb,0xff00ffeeff00ffee,Jc],[Je,Ja,Jd,Jb,Jar,Jc],[Je,Ja,Jd,Jb,Va,Jc],[Je,Ja,Jd,Jb,0xfff000f0fff000f0,Jc],[Je,Ja,Jd,Jb,Jc,0xffff00eeffff00ee],[Je,Ja,Jd,Jb,Jc,JaI],[Je,Ja,Jd,Jb,Jc,JaM],[Je,Ja,Jd,Jb,Jc,0xffffee00ffffee00],[Je,Ja,Jd,Jb,Jc,Yx],[Je,Ja,Jd,Jb,Jc,JaU],[Je,Ja,Jd,Jb,Yv,Jk],[Je,Ja,Jd,Jb,Xq,Jk],[Je,Ja,Jd,Q8,Jc,Jk],[Je,Ja,Jd,J6,Jc,Jk],[Je,Ja,0xf0f0f0faf0f0f0fa,Jb,Jc,Jk],[Je,Ja,Yh,Jb,Jc,Jk],[Je,Ja,Yi,Jb,Jc,Jk],[Je,Ja,Yj,Jb,Jc,Jk],[Je,Ja,K8,Jt,Jc,Jk],[Je,Ja,Yk,Jt,Jb,Jc],[Je,Ja,0xfac8fac8fac8fac8,Jb,Jc],[Je,Ja,Jac,Jb,Jc,Jk],[Je,Ja,Xg,Jt,Jb,Jc],[Je,Ja,Yl,Jt,Jb,Jc],[Je,Ja,0xfafafaf0fafafaf0,Jb,Jc,Jk],[Je,Ja,Jt,JC,Jb,Jj],[Je,Ja,Jt,JC,Jb,Jk],[Je,Ja,Jt,Jah,Jb,Jc],[Je,Ja,Jt,JX,Jb,Jc],[Je,Ja,Jt,Jb,Jar,Jc],[Je,Ja,Jt,Jb,Kn,Jc],[Je,Ja,Jt,Jb,0xfffaff00fffaff00,Jc],[Je,Ja,Jt,Jb,Jc,JaI],[Je,Ja,Jt,Jb,Jc,JT],[Je,Ja,Jt,Jb,Jc,Yx],[Je,Ja,Jt,Jb,Jc,Jk],[Je,Ja,Jb,Va,Jc],[Je,Ja,Jb,KK,Jc,K2],[Je,Ja,Jb,Jy,Jc,Xx],[Je,VE,Jd,Jb,Jc,Jk],[Je,0xcfcfcfcccfcfcfcc,Jd,Jb,Jc,Jk],[Je,ZV,Qo,Jd,Jb,Jc],[Je,VF,Jd,Jb,Jc,Jk],[Je,ZY,Jd,Jb,Jc,Jk],[Je,JW,Jd,JC,Jb,Jj],[Je,Xe,Jd,Jb,Jc],[Je,Ke,Jb,Jc,Jj],[Je,Jd,Jt,Jb,KL,Jc],[Je,Jd,JC,Jb,Jm,Jj],[Je,Jd,Jb,J7,KL,Jc],[Je,Jd,Jb,KL,Jy,Jc],[Je,Jd,Jb,0xffcccfccffcccfcc,Jc],[Je,Jd,Jb,0xffcceeccffcceecc,Jc],[Je,Jd,Jb,Jm,Jc,JT],[Je,Jt,Jb,KL,Jc],[0xaaaaaafaaaaaaafa,Ja,Jd,Jb,Jc,Jk],[X4,Ja,Jd,Jb,Jc,Jk],[Ja,JW,Jt,JC,Jb,Jc],[Ja,JW,Jt,Jb,Jc,Jk],[Ja,Jd,Jb,J7,Jc,JaL],[VF,Jd,Jb,J7,Jc],[JW,Jt,Jb,Jm,Jc],[JW,Jt,Jb,Jc,Jj]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 69) (nx := s7_x_4) (decHints s7_P 389 [0x301030811c0dd22f,0xbed5b06b16b3b5b0,0xbcbdbdbbb7d7b3b7,0x70f0da0f61f0cbd6,0xbd2f2dc0bcdcecfc,0xc0f0ec8011d3d2dc,0x070f3b6c05b5c1db,0x70f80170f107cab1,0xcc4d815c8fceb6c0,0xeb037c2b0d4bbeb0,0x4b4b30bc8205d801,0xcc1ab017d8a1f030,0xdbfbcb9d208c8dbb,0x09c13c2f9d0fbfb1,0xd81f71f1ad91f9c3,0x01dc0303d0f090f6,0x0c0dacfcac270fec,0x03203030103030bd,0x1a1f01019d03ad03,0xf0103e0f03fdb0f0,0x6f101c1fbdcd01c1,0x1730fd371f0f0301,0x9c07f0f8b171d130,0xcdcd7d8b01ffbe0f,0xd08010f8dd2d1306,0x6c9b5bb1f2e0f73f,0x03bf7b91f0f1f3bf,0x0f03002f3d132c9b,0xcd2bc12c0f1c3070,0xf9b01010103f0f01,0x2c01d2fc0f0303d0,0x0f01010ed300c13c,0x1f01b1f010101018,0x4d20101c1f012f10,0x00f053018c3c810f,0x25d18b900fd1f77c,0xd3c035023e1f7535,0x4b3030502f0390f8,2889790400]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 311 = s7_d_5.length := rfl
def s7_d_6 : List (List Nat) := [[YF,Je,Ja,Jd,Jb,Jc,Jk],[Vj,Je,Ja,Jd,Jb,Jc,Jk],[XD,Je,Ja,Jd,Jb,Jc],[K4,Jo,Je,Ja,Jd,Jb],[K4,Jo,Je,Ja,Jd,Jb,Jc],[K4,Je,Ja,Jd,JC,Jb],[K4,Je,Ja,Jd,Jb,Jc,Jk],[K4,Ja,Jd,Jb,J7,Jc],[Vm,Je,Ja,Jd,Jb,Jc],[JP,Jo,Je,Ja,Jd,Jb,Jc],[JP,Je,Ja,Jd,Jb,Jc,Jk],[JP,Je,Ja,Jb,Jy,Jc],[KG,Je,Ja,Jd,Jb,Jc],[KG,Je,Ja,Jt,Jb,Jc],[Jo,JZ,Je,Ja,Jd,Jb,Jc],[Jo,Jz,Je,Ja,Jd,Jb,Jc],[Jo,Jw,Je,Ja,Jd,Jb],[Jo,Vs,Je,Ja,Jd,Jb,Jc],[Jo,QO,Je,Ja,Jd,Jb,Jc],[Jo,Js,Je,Ja,Jd,Jb,Jc],[Jo,Jp,Je,Ja,Jd,Jb],[Jo,Ju,Je,Ja,Jd,Jb,Jc],[Jo,Ju,Je,Ja,Jb,Jc],[Jo,Vx,Je,Ja,Jd,Jb,Jc],[Jo,ZE,Je,Ja,Jd,Jb],[Jo,ZF,Je,Ja,Jd,Jb,Jc],[Jo,Je,X1,Ja,Jd,Jb,Jc],[Jo,Je,Ja,Ql,Jd,Jb,Jc],[Jo,Je,Ja,JW,Jd,Jb,Jc],[Jo,Je,Ja,0xf0f000f0f0f000f0,Jd,Jb,Jc],[Jo,Je,Ja,Jd,0xf0f0fff0f0f0fff0,Jb,Jc],[Jo,Je,Ja,Jd,Jt,Jb,Jc],[Jo,Je,Ja,Jd,Jv,Jb,Jc],[Jo,Je,Ja,Jd,Jb,J7,Jc],[Jo,Je,Ja,Jd,Jb,Jm,Jc],[Jo,Je,Ja,Jd,Jb,Jy,Jc],[Jo,Je,Ja,Jd,Jb,Jc],[Jo,Je,Ja,Jd,Jb,Jc,Xt],[Jo,Je,Ja,Jd,Jb,Jc,Jj],[Jo,Je,Ja,Jd,Jb,Jc,Ki],[Jo,Je,Ja,Jd,Jb,Jc,Jk],[Jo,Je,Ja,Jd,Jb,Jj],[Jo,Je,Ja,Jd,Jb,Jk],[Jo,Je,Ja,Jt,Jb,Jc],[Qg,Je,Ja,Jd,Jb],[Qg,Je,Ja,Jd,Jb,Jc],[JE,Je,Ja,Jd,Jb,Jm,Jc],[JE,Je,Ja,Jd,Jb,Jc],[Ko,Je,Ja,Jd,Jb,Jc],[JZ,Ju,Ja,Jd,Jb,Jc],[JZ,Ju,Ja,Jb,Jc],[JZ,Jg,Ja,Jd,Jb,Jc],[JZ,Je,Ja,Jd,Jb,Jc,Jk],[JZ,Ja,JW,Jd,Jb,Jc],[JZ,Ja,Jd,Jb,Jc,Xt],[XE,Ja,Jd,Jb,Jc],[Vp,Je,Ja,Jd,Jb,Jc],[Jz,Jw,Je,Ja,Jd,Jb,Jc],[Jz,Kx,Je,Ja,Jb,Jc],[Jz,Je,Ja,Jd,JC,Jb,Jc],[Jz,Je,Ja,Jd,Jb,Jc,Jk],[Jz,Je,Ja,Jb,Jc,Ki],[0x00f0f0f000f0f0f0,Je,Ja,Jb,Jc],[Kp,Je,Ja,Jd,Jb,Jc],[Kp,Je,Ja,Jt,Jb,Jc],[Jw,Kx,Je,Ja,Jd,Jb,Jc],[Jw,Js,Je,Ja,Jd,Jb,Jc],[Jw,JN,Je,Ja,Jd,Jb,Jc],[Jw,Ju,Je,Ja,Jd,Jb,Jc],[Jw,Ju,Je,Ja,Jb,Jc],[Jw,Jg,Je,Ja,Jd,Jb,Jc],[Jw,Je,Ja,JW,Jd,Jb,Jc],[Jw,Je,Ja,Qp,Jd,Jb,Jc],[Jw,Je,Ja,Jd,Jt,Jb,Jc],[Jw,Je,Ja,Jd,Jv,Jb,Jc],[Jw,Je,Ja,Jd,Jb,J7,Jc],[Jw,Je,Ja,Jd,Jb,Jm,Jc],[Jw,Je,Ja,Jd,Jb,Jy,Jc],[Jw,Je,Ja,Jt,Jb,Jc],[0x00ff00aa00ff00aa,Je,Ja,Jd,Jb,Jc],[Jq,Je,Ja,Jd,Jb,Jc],[Jq,Je,Ja,Jd,Jb,Jc,Jj],[V0,Je,Ja,Jd,Jb,Jc],[Vs,Je,Ja,Jd,Jb,Jc,Jk],[Kx,Je,Ja,Jd,Jb,Jc,Jk],[0x0f00ff000f00ff00,Je,Ja,Jd,Jb,Jc],[KY,Je,Ja,Jb,Jm,Jc],[KY,Je,Ja,Jb,Jc],[Ky,Je,Ja,Jd,Jb,Jc,Jk],[QO,Je,Ja,Jd,Jb,Jc,Jk],[QO,Ja,Jt,Jb,Jc],[Js,Je,Ja,Jd,JC,Jb,Jc],[Js,Je,Ja,Jd,Jb,Jc,Jk],[Js,Je,Jd,Jb,Jm,Jc],[Js,Je,Jd,Jb,Jc,Jj],[Kr,Je,Jd,Jb,Jc],[Kr,Je,Jt,Jb,Jc],[JN,Ju,Je,Ja,Jb,Jc],[JN,Je,Ja,Xc,Jd,Jb,Jc],[JN,Je,Ja,Jd,Jb,Jc,JT],[JN,Je,Ja,Jd,Jb,Jc,Jk],[JN,Je,Ja,Jt,Jb,Jc],[JN,Je,Jd,Jb,Jm,Jc],[Jp,Ju,Je,Ja,Jb,Jc],[Jp,Je,Ja,Jt,Jb,Jc],[JA,Je,Ja,Jd,Jb,Jc],[JA,Je,Ja,Jd,Jb,Jc,Jk],[Ju,Je,Qk,Ja,Jb,Jc],[Ju,Je,ZG,Ja,Jb,Jc],[Ju,Je,Ja,Jd,JC,Jb,Jc],[Ju,Je,Ja,Jd,Jb,Jc,Jk],[Ju,Je,Ja,JC,Jb,Jc],[Ju,Je,Ja,Jb,KK,Jc],[Ju,Je,Ja,Jb,Jm,Jc],[Ju,Je,Ja,Jb,Jc],[Ju,Je,Ja,Jb,Jc,K2],[Ju,Je,Ja,Jb,Jc,Jj],[Ju,Je,Ja,Jb,Jc,Jk],[Ju,Ja,Jt,Jb,Jc],[Ju,Ja,Jb,J7,Jc],[0x5050f0f05050f0f0,Je,Ja,Jb,Jc],[Zu,Je,Ja,Jb,Jc],[Jg,Je,Ja,Jd,Jb,Jc,Jk],[0x5500ff005500ff00,Je,Ja,Jd,Jb,Jc],[JG,Je,Ja,Jd,Jb,Jc,Jk],[Vx,Je,Ja,Jd,Jb,Jc,Jk],[ZD,Ja,Jd,Jb,Jc],[Vy,Je,Ja,Jd,Jb,Jc,Jk],[Vy,Ja,Jd,Jb,J7,Jc],[0xaa00ff00aa00ff00,Je,Ja,Jd,Jb,Jc],[X0,Je,Ja,Jd,Jb,Jc,Jk],[Je,Qk,Ja,Jd,Jb,Jc],[Je,0xc0c0f0f0c0c0f0f0,Ja,Jb,Jc],[Je,Kh,Jt,Jb,Jc],[Je,X6,Ja,Jd,Jb,Jc],[Je,Ja,X9,Jd,Jb,Jc],[Je,Ja,Ql,Jd,Jb,Jc],[Je,Ja,0xcceecceecceeccee,Jd,Jb,Jc],[Je,Ja,J1,Jd,Jb,Jc],[Je,Ja,Yc,Jb,Jc],[Je,Ja,ZW,Jd,Jb,Jc],[Je,Ja,VF,Jd,Jb,Jc],[Je,Ja,Qo,Jd,Jb,Jc],[Je,Ja,JW,Jd,JC,Jb,Jc],[Je,Ja,JW,Jd,Jb,Jc,Jk],[Je,Ja,Qp,Jd,Jb,Jc,Jk],[Je,Ja,Qp,Jb,Jy,Jc],[Je,Ja,0xf000ff00f000ff00,Jd,Jb,Jc],[Je,Ja,Yf,Jb,Jc],[Je,Ja,Ke,Jb,Jm,Jc],[Je,Ja,Ke,Jb,Jc],[Je,Ja,Yg,Jb,Jc],[Je,Ja,Kl,Jd,Jb,Jc,Jk],[Je,Ja,Jd,K8,Jb,Jc],[Je,Ja,Jd,Jt,JC,Jb,Jc],[Je,Ja,Jd,Jt,Jb,Jc,Jk],[Je,Ja,Jd,Jv,JC,Jb,Jc],[Je,Ja,Jd,Jv,Jb,Jc,Jk],[Je,Ja,Jd,JC,Jb,J7,Jc],[Je,Ja,Jd,JC,Jb,Jm,Jc],[Je,Ja,Jd,JC,Jb,Jy,Jc],[Je,Ja,Jd,JC,Jb,Jj],[Je,Ja,Jd,JC,Jb,Jk],[Je,Ja,Jd,Jai,Jb,Jc],[Je,Ja,Jd,Jak,Jb,Jc],[Je,Ja,Jd,0xff00aa00ff00aa00,Jb,Jc],[Je,Ja,Jd,JX,Jb,Jc],[Je,Ja,Jd,JX,Jb,Jc,Jj],[Je,Ja,Jd,Jal,Jb,Jc],[Je,Ja,Jd,Jb,Q8,Jc],[Je,Ja,Jd,Jb,J6,Jc],[Je,Ja,Jd,Jb,Xk,Jc],[Je,Ja,Jd,Jb,Kn,Jc],[Je,Ja,Jd,Jb,KK,Jc],[Je,Ja,Jd,Jb,0xff55ff00ff55ff00,Jc],[Je,Ja,Jd,Jb,0xffaa0000ffaa0000],[Je,Ja,Jd,Jb,Jay,Jc],[Je,Ja,Jd,Jb,J7,Jc,Jk],[Je,Ja,Jd,Jb,KD,Jm,Jc],[Je,Ja,Jd,Jb,KL,Jc],[Je,Ja,Jd,Jb,Jm,Jc,Jk],[Je,Ja,Jd,Jb,KF,Jc],[Je,Ja,Jd,Jb,Jy,Jc,Jk],[Je,Ja,Jd,Jb,Jc,Yv],[Je,Ja,Jd,Jb,Jc,Xq],[Je,Ja,Jd,Jb,Jc,VL],[Je,Ja,Jd,Jb,Jc,JT],[Je,Ja,Jd,Jb,Jc,K2],[Je,Ja,Jd,Jb,Jc,J8],[Je,Ja,Jd,Jb,Jc,JaL],[Je,Ja,Jd,Jb,Jc,Xt,Jk],[Je,Ja,Jd,Jb,Jc,Jj,Jk],[Je,Ja,Jd,Jb,Jc,Xx],[Je,Ja,Jd,Jb,Jc,Ki,Jk],[Je,Ja,Jd,Jb,Jc,Jk],[Je,Ja,Jd,Jb,Jc,Jk,JaV],[Je,Ja,Jd,Jb,Jc,Jk,JS],[Je,Ja,Jd,Jb,Jc,Jk,Xy],[Je,Ja,Jd,Jb,Jc,JS],[Je,Ja,Yh,Jb,Jc],[Je,Ja,Yi,Jb,Jc],[Je,Ja,Yj,Jb,Jc],[Je,Ja,0xf3f3f0f0f3f3f0f0,Jb,Jc],[Je,Ja,K8,Jt,Jb,Jc],[Je,Ja,Jac,Jb,Jc],[Je,Ja,Jad,Jt,Jb,Jc],[Je,Ja,0xfafaf0f0fafaf0f0,Jb,Jc],[Je,Ja,Jt,JC,Jb,Jc],[Je,Ja,Jt,Jb,Jm,Jc],[Je,Ja,Jt,Jb,Jc],[Je,Ja,Jt,Jb,Jc,Jj],[Je,Ja,Jt,Jb,Jc,Jk],[Je,Ja,Jb,0xfff0f0f0fff0f0f0,Jc],[Je,VE,Jd,Jb,Jc],[Je,Yb,Jd,Jb,Jc],[Je,VF,Jd,Jb,Jc],[Je,Qo,Jd,Jb,Jc],[Je,JW,Jd,Jb,Jm,Jc],[Je,JW,Jd,Jb,Jc,Jj],[Je,Jd,Jb,KL,Jc],[Je,Jd,Jb,Jm,Jc,Jj],[X4,Ja,Jd,Jb,Jc],[Ja,JW,Jt,Jb,Jc],[Ja,Jd,Jb,0xffaaaaaaffaaaaaa,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 311) (nx := s7_x_5) (decHints s7_P 1842 [0xf8f0df711df841df,0x9f041df5b806af8a,0x3a5733b207af9af9,0xb81cc12f00f84b05,0x180e2ff0f03f510b,0x811df8cb102aff9f,0x01010601df8afecf,0xf5040bbcb1065208,0x0d1d2d61f26b901d,0x501df9af20f2f520,0x1df5101202502020,0xdf5c16ceb0207ba0,0x14d7c0421dfab621,0x8e0f13f544f3d5d0,0x54d1f848f45e6f6d,0x01020f12070f8c8d,0xc20302a0fe1f23f8,0xc1c10f49481ad2fa,0x2c422f20260b5f5b,0x06c0f0d0f1db9bf0,0xa1f20f2c40f9b103,0x8c9b1bcdd86dedcd,0x63ff1f81c1f8b820,0x85c0f8b1f26f503c,0xf16f36f954bccd0f,0xf83f8cf050304c91,0x05202500d471f532,0x6c47d5bd92cdf0df,0x2b54b4bbed152020,0x1df544c90f02f73f,0x88b20fa5202910c0,0x80f549a381010159,0x4c9436f949c52020,0x473fac98dd53f32f,0x9b11f9dadfb4c01f,0xf5c0301014b0f4c8,0x0f83f51f11f1f11d,0xf1c53f0cfd82c8ba,0x8d11f13d43f81f33,0xf0164042f8a3f4b0,0xd3f31393f4b52f42,0x9f3f319202910c3f,0x3fe3f46f9356f66f,0x202604f30f01240b,0xabf60201020286f5,0x030176f62f72f010,0x269f066d14f10303,0x46afacf911df96f5,0x503032030114f010,0xc2f3c2f6501261f0,0x424f34f543c2f353,0xc6f54f26bd01df10,0x205f020b7f12071f,0x4fc01df021f64f25,0x0210202047af2072,0x2f27be01df120425,0x21df192f7d07f208,0xf4d92ff6f82f0ab9,0xbd7f1e7f15f81f74,0xfc7f2023cf1a3011,0x0f103101bbf31f87,0xf8c84f67f77f31f4,0xf0dfa2f1af210379,0xf1b31fcf0df0120a,0x393f184f60620147,0x020b3f137fa7f1ba,0xf1c11df010304f12,0x8d57f97f31fa2f51,0xa4f1b7021b101010,0xf94f18f28f1b38f1,0x72b19d80ffbb4fa4,0x251f9cc4f01210ad,0x31df89f141df0120,0x302012425af0dfa0,0xff4fd4f0c3f7e4f0,0xf3b02a131df37f90,0xf1b2f0101f5fa11d,0x20225f03020a0fb2,0x12046f7020705230,0xf88f2094fac25f70,0xb8fa8ff6f47fbd98,0x30109f3036757f0c,0xa21df3031beaf3a0,0xf35cf0193eaf2301,0xe9f010bc130e8ff8,0x731c130e5f721df3,0xfa3b0fc8fa3a39a4,0x2f0662f41f41f0b0,0x8f0db1cf119fcbf6,0xf0cf129f010167fd,0x1df50b01dfcd108b,0x0276050f1001df20,0xf02060f7cf5af212,0xf1010d21dffbf150,0x395f161035fd8f65,0x55f8b45f101039f1,0xf72fe21df41f41f0,0xbf85f177f65f0672,0x56f31030306cf704,0x1e21df08b40f1060,0x85febfa1f35f76f0,0xdd45f303063f7fdb,0x85f51f60f018f75f,0x303010114fa5fdbf,0x0f82f09b8b9b155f,0xa5f95f631f2c60f5,0x5149f52624284fed,0xf5b259f164202306,0xa331df189f501040,0x1df0579f49fe11df,0x405441df69f05254,0x2cf121dfa431df10,0x1df050508c5fd5f0,0x287f501f01df5263,0xffdd9fc9f7cb9f04,0x0291e8fe5f010197,0xf06bf35030304342,0x9203239397300ff9,0xa71b7dc310303931,0xe1ff5f1060d1f41b,0x11df520506505050,0x03030303050af010,0x6f35043030ec3101,0x01caf030faff1f4a,0xf0af00bf701d1d6f,0xf05f0215f6b9cfc6,0x0facf1240405f21d,0x1df2d3f7ccf0232e,0x26a7f02fdcfbcf73,0xf5207fcf0f0fecf1,0x6050f5bf0df1111d,0xf01202831df88f2b,0x0298fa0660feb17b,0xbef0df07fbf0df02,0xb695f02020202037,0xf13af44f20a31dfc,0x9d4fbcf2daf03042,0x6f2b31df34f0106f,0x445faaf2bcaf4afe,0xb494daf2b425f2b1,0xaf555fbafa4f06f1,0xf58f4afc8f06f513,0x252c31df52652148,0x656565501df10125,0x5601df1052023030,0x1df120d31df10510,0xb453065105075f52,0x701df1b525205052,0x50301f1b42030305,0x7030365801df1250,0xe2f12f8af2af1020,0x1f2f9af21a3f02af,0x0101f8f721df4010,0x20210f10f402024a,0xbf5af1c7f201df20,0x0304642404040405,0xaf06a5f3c3c40207,0xe4fccf3031052f43,0xf304957432b35739,0xf02421ae3f4f4fdc,0x201030312030f44a,0x01b7f7af21406af1,0x21df0124521f0204,0x0202aeaf010109fa,0x01df021286f031a5,0x596f008f5af522f0,0x5020103441df1014,0x4f701df301010104,0x021045f21df23a9b,0x51f0202c4f801df4,0x51540202a010140f,0x3a4cfa9f52f10c5f,0xe3f4cb4f78f9f0df,0x70363230fc4ffcf0,0xf107931b4c06f072,0x3f911df1003f811d,0x9f04023fa11df101,0x92f05cb21df192fb,0x01e11df533fb11df,0x43f1068f821df101,0xc9f161050f1faf40,0xaf1010f31df13a8f,0x20f5d27f117f010a,0x0d11df3031bf0baf,0xbf020f51f1066f31,0x521df53faaf01032,0x0f40fb2f0bf028f3,0x8fd9f59f010d5f66,0x21df74fb11df303b,0x1f20f11f1bafab00,0xd7f031df564f0401,0xfc710357541df640,0x761331df50201020,0x3f402024b6f231df,0xf702d2635031bf06,0xf340154f032bf0f3,0xf831df1038f32fca,0x35a31df139f7f31d,0x342b35475b31df71,0x13573fdaf0731df7,0xf0e7f141df520343,0x2f83f0bffaf2bf1b,74]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_x_6 := toC16 s7_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_6 : 224 = s7_d_6.length := rfl
def s7_d_7 : List (List Nat) := [[K4,Je,Ja,Jd,Jb,Jc],[JP,Je,Ja,Jd,Jb,Jc],[Jo,Je,Ja,Jd,Jb,Jc],[JZ,Je,Ja,Jd,Jb,Jc],[Jz,Je,Ja,Jd,Jb,Jc],[Jw,Je,Ja,Jd,Jb,Jc],[Vs,Je,Ja,Jd,Jb,Jc],[Kx,Je,Ja,Jd,Jb,Jc],[Vt,Je,Ja,Jd,Jb,Jc],[QO,Je,Ja,Jd,Jb,Jc],[Js,Je,Ja,Jd,Jb,Jc],[JN,Je,Ja,Jd,Jb,Jc],[Jp,Je,Ja,Jd,Jb,Jc],[Ju,Je,Ja,Jd,Jb,Jc],[Ju,Je,Ja,Jb,Jc],[Jg,Je,Ja,Jd,Jb,Jc],[0x5555000055550000,Je,Ja,Jd,Jb,Jc],[Vx,Je,Ja,Jd,Jb,Jc],[Vy,Je,Ja,Jd,Jb,Jc],[ZE,Je,Ja,Jd,Jb,Jc],[Je,Ja,JW,Jd,Jb,Jc],[Je,Ja,Qp,Jd,Jb,Jc],[Je,Ja,KC,Jd,Jb,Jc],[Je,Ja,Jd,Jt,Jb,Jc],[Je,Ja,Jd,Jv,Jb,Jc],[Je,Ja,Jd,JC,Jb,Jc],[Je,Ja,Jd,Jb,J7,Jc],[Je,Ja,Jd,Jb,Jm,Jc],[Je,Ja,Jd,Jb,Jy,Jc],[Je,Ja,Jd,Jb,Jc,Xt],[Je,Ja,Jd,Jb,Jc,Jj],[Je,Ja,Jd,Jb,Jc,Ki],[Je,Ja,Jd,Jb,Jc,Jk],[Je,Ja,Jt,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := levelStep_fast (nl := 224) (nx := s7_x_6) (decHints s7_P 806 [0xf2649f06084f69cf,0x304cb6088f8bf638,0xcc12010202103030,0xc2025f9bf27babbb,0x71f0507d65dcec4f,0x9d2593b587f81f96,0xc960f1c0c428d050,0x5deb6cb0ffb4b3d8,0x97baba0f6d41dad5,0x7c4bcac959c4d80f,0xc1c0cdcbd42d91f5,0xa4f263cf06097f65,0xfd0f9bdded64f8f6,0x01020210303030b1,0x0f24fbf2021d2c12,0x04fd2de1fd1ff1f0,0x160f424040a7f464,0x2f3c26f03f11be2f,0x3f12f13f1b4c23f2,0x01ffd43ff2f410f3,0x3f1202420299f05c,0x00b7cf7bf0af06c6,0x1f32f500f040cf02,0x0418fabf00bb9f00,0x06040606b7f59f04,0x402023d93f10642f,0x52fa3f2c3fb3f020,0x230f0b6306312f4d,0xe3f3b309f66f4320,0x03030303d3f04f04,0x3f50202020230f0b,0x4cf040b4610410ff,0x72f031fbbf467f24,0x2020b40b1010162f,0x241cf57fd8f07c40,0xf24f0202020dd21f,0xf6bf99f21f3ceb34,0x9b664f0696fc6f86,0x2f54fd3fa6f06060,0x0f0622f5dd6f44f6,0xcbf04c82f5d0f044,0x4020b6f24040437f,0xfd7f64b74f106020,0xf6f6f2679f060bc9,0x21030303027f6485,0xe7f6117f50201020,0x4e6f2489f040bd9f,0x202430304607fe8f,0xe5fe9fed1af06d40,0xf7fa2fdb2416fc7f,0x594f2439f20e2f8c,0x42073febf2f2f08f,0x20202046f20b21f0,0x8f58f0d0402f48f0,0x4f0204020203ffb6,0x2ba2f113f80fe4fd,0x40444f24fc5f58f1,0xcc45f4f1c1f468cf,0x0f9f55f4a3fd4f2b,0x4015f4578f2b40b4,0x4d1f05f5e0f426cf,0x6cb27f64f0b2f90f,0xdbf4023fad35ff4f,0xd5f00be9fd2fc0f0,0x3030630630303a6f,0x2f5f30f30fb3f0b0,0x83f02028fb4f2020,0xf9c65f78f02024bf,0x048bcdb5f3445f33,0xf91f75f05f2fc94f,0x9f404b1fa1f04043,0x5f0b620f98f0a0f1,0x0303030354fa9f0e,0x24f5fc3f0b063063,0xf15f402020202020,0xb5f3a8fb8fbcac29,0xf424f1f053f11f3b,0xf7fa236fc8f0bd50,0xf63f41f68f74f93f,0x82f2c35f17fd6f34,0x5b095f647fbb19f4,0xf65f52fe4fa092f6,0x14fb5fa5fa429ff3,0x432fe1f75f08f76f,0x26b02cf2c4fec50f,0x0f0c1c0cb2f405bf,0x21fb6f42f1af01c9,0x5f56f77f06060606,0xf0f69f72fa9f04fd,0xfb0f41fc5f61f5cf,38]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_x_7 := toC16 s7_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_7 : 34 = s7_d_7.length := rfl
def s7_d_8 : List (List Nat) := [[Je,Ja,Jd,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_8 : LevelN true s7_T 8 s7_d_8 := levelStep_fast (nl := 34) (nx := s7_x_7) (decHints s7_P 36 [0xbbad4b6cdc7c0b9c,0xd4d2d7b7d3d1d61f,0x9dfc81fec6d5c5b8,0x6bfb5dcbab8ceb0d,0x0000cc3b80f71fdb]) s7_cfg s7_l_7 s7_n_7 rfl (by decide +kernel)
def s7_x_8 := toC16 s7_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_8 : 1 = s7_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 9 := lowSearch s7_B s7_l_8 (by decide +kernel)

def s8_T : Nat := 0x02ca02ca02ca02ca
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (255,3,[1,0,2],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (43690,3,[3,2,1],true) := mkSlice (w := 1) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(255,3,[1,0,2],false),(43690,3,[3,2,1],true)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_s_0,s8_s_1,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,64,128,512]
def s8_QM : List Nat := [1,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3,4]]
def s8_d_3 : List (List Nat) := [[Jr,Je,Ja,Jd],[Vs,Ja,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 2 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[Je,Ja,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 5 [131860]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 1 = s8_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 0x008afe8a008afe8a
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,2,10),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (65535,5,[3,0,1,2],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (858993459,5,[0,3,2,4],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (13107,3,[3,0,2],false) := mkSlice (w := 0) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (202116108,3,[0,3,4],false) := mkSlice (w := 2) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (2694881440,3,[1,3,4],false) := mkSlice (w := 5) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_5 : SliceProp true s9_R s9_T (3233857728,3,[0,3,4],false) := mkSlice (w := 6) s9_B s4_B s4_L (by decide +kernel)
def s9_Z : List SliceD := [(65535,5,[3,0,1,2],false),(858993459,5,[0,3,2,4],false),(13107,3,[3,0,2],false),(202116108,3,[0,3,4],false),(2694881440,3,[1,3,4],false),(3233857728,3,[0,3,4],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_s_0,s9_s_1,s9_s_2,s9_s_3,s9_s_4,s9_s_5,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(5,[]),(0,[]),(3,[]),(4,[]),(1,[(2,1,3)]),(1,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,7,9,10,11,12,13,14,15,17,19,23],[0,2,4,5,6,8,16,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,128,512,1024,2048,4096,8192,16384,32768,131072,524288,8388608]
def s9_QM : List Nat := [1,4,16,32,64,256,65536,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 7 7 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[1,0,3,7,8,2,6,9,10,4,5]]
def s9_d_4 : List (List Nat) := [[Jo,JZ,Je,Ja,Jd],[Jo,Vy,Je,Ja,Jd],[Je,Ja,Jd,Jb,Yv]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 3 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[Jo,Je,Ja,Jd,Jb],[JZ,Je,Ja,Jd,Jb,Jc],[Vy,Je,Ja,Jd,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 3) (nx := s9_x_4) (decHints s9_P 13 [0x00042010317a3418]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_5 : 3 = s9_d_5.length := rfl
def s9_d_6 : List (List Nat) := [[Je,Ja,Jd,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 3) (nx := s9_x_5) (decHints s9_P 13 [0x0003502026547968]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_x_6 := toC16 s9_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_6 : 1 = s9_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 0x000240ca000240ca
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (65535,5,[1,2,0,3],false) := mkSlice (w := 0) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (16711935,5,[0,1,2,4],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (52428,3,[2,0,3],false) := mkSlice (w := 2) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (11141290,3,[4,2,1],true) := mkSlice (w := 1) s10_B s2_B s2_L (by decide +kernel)
def s10_Z : List SliceD := [(65535,5,[1,2,0,3],false),(16711935,5,[0,1,2,4],false),(52428,3,[2,0,3],false),(11141290,3,[4,2,1],true)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_s_0,s10_s_1,s10_s_2,s10_s_3,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(0,[]),(1,[]),(1,[(2,1,3)]),(0,[(2,2,3)]),(0,[(0,0,1)]),(1,[(2,0,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,6,7,14,17],[0,2,4,5,8,9,10,11,12,13,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,64,128,16384,131072]
def s10_QM : List Nat := [1,4,16,32,256,512,1024,2048,4096,8192,32768,65536,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 8 8 67108863 6 26 67108864 (ofL [4503599694479361,17592186306560,1024]) (ofL [1152921504606846975,1152921504606846975,68719476735]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[8,9,10,1,11,2,3,12,0,4,13,14,15,5,6,7]]
def s10_d_3 : List (List Nat) := [[Ji,JZ,Vw,Jd],[Ji,Je,Jaa,Jb],[JZ,ZA,Ja,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_3 : 3 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[Ji,JZ,Je,Ja,Jd],[Ji,Kq,Je,Jd,Jb],[Ji,Vw,Je,Jd,Jb],[JZ,Vw,Ja,Jd,Jc],[JZ,Vx,Ja,Jd,Jc],[ZA,Je,Ja,Jb,Jc],[Je,Ja,Jaa,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 3) (nx := s10_x_3) (decHints s10_P 8 [302121220]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 7 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[Ji,Je,Ja,Jd,Jb],[JZ,Je,Ja,Jd,Jc],[Vs,Je,Ja,Jd,Jb,Jc],[Kq,Je,Ja,Jd,Jb,Jc],[Vw,Je,Ja,Jd,Jb,Jc],[Vx,Je,Ja,Jd,Jb,Jc],[Je,Ku,Ja,Jd,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 7) (nx := s10_x_4) (decHints s10_P 21 [0xb02b78491309231b,255320525588]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 7 = s10_d_5.length := rfl
def s10_d_6 : List (List Nat) := [[Je,Ja,Jd,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 7) (nx := s10_x_5) (decHints s10_P 17 [0x56430b5162a8371b,1376]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_x_6 := toC16 s10_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_6 : 1 = s10_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 0x08a808a808a808a8
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,32,128,2048]
def s11_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 4095 4 12 4096 (ofL [68736258049]) (ofL [281474976710655]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[Je,Ja,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_3 : 1 = s11_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 0x0088fa880088fa88
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,1,9),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (65535,4,[0,3,2,1],false) := mkSlice (w := 0) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (252645135,4,[0,1,3,4],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (2694881440,3,[1,3,4],false) := mkSlice (w := 5) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (3233857728,3,[0,3,4],false) := mkSlice (w := 6) s12_B s4_B s4_L (by decide +kernel)
def s12_Z : List SliceD := [(65535,4,[0,3,2,1],false),(252645135,4,[0,1,3,4],false),(2694881440,3,[1,3,4],false),(3233857728,3,[0,3,4],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_s_0,s12_s_1,s12_s_2,s12_s_3,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(3,[]),(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,7,9,11,12,13,14,15,19,23],[0,1,2,4,5,6,8,10,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,128,512,2048,4096,8192,16384,32768,524288,8388608]
def s12_QM : List Nat := [1,2,4,16,32,64,256,1024,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 4 4 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[4,0,5,1,2,3,6]]
def s12_d_3 : List (List Nat) := [[Jo,Jr,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_3 : 1 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[Jo,Je,Ja,Jd,Jb],[Jr,Je,Jd,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 1) (nx := s12_x_3) (decHints s12_P 3 [2]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 2 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[Je,Ja,Jd,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 2) (nx := s12_x_4) (decHints s12_P 8 [85140502]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 1 = s12_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 0x0676067606760676
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (3840,3,[0,1],false) := mkSlice (w := 8) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(13107,3,[0,2,3],false),(21845,3,[1,2,3],false),(3840,3,[0,1],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨s13_s_0,s13_s_1,s13_s_2,by simp⟩
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,16,32,64,512,1024]
def s13_QM : List Nat := [1,8,128,256,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 3 3 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[1,3,0,2,4]]
def s13_d_4 : List (List Nat) := [[Je,Ja,JW,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [1]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 1 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[Je,Ja,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 1) (nx := s13_x_4) (decHints s13_P 5 [143620]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 1 = s13_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 0x2c2c2c2c2c2c2c2c
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (170,3,[1,2],false) := mkSlice (w := 1) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(170,3,[1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_s_0,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,32]
def s14_QM : List Nat := [1,2,16,64,128]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 31 3 5 32 (ofL [1057]) (ofL [32767]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1]]
def s14_d_3 : List (List Nat) := [[Je,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [1]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_3 : 1 = s14_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 0x3e3e3e3e3e3e3e3e
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (85,3,[1,2],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(85,3,[1,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨s15_s_0,by simp⟩
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,16,32]
def s15_QM : List Nat := [1,64,128]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 7 5 3 8 (ofL [4681]) (ofL [32767]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1]]
def s15_d_3 : List (List Nat) := [[Je,Ja,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [1]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_3 : 1 = s15_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def stop_T : Nat := 0x113055c0103054cc
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,8,12),(3,3,11),(4,2,18),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,9,[2,3,5,1,4],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (281470681808895,7,[1,2,5,3,0],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (1085102592571150095,7,[1,3,5,4,0],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (3689348814741910323,6,[2,4,5,3,0],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (4042322160,6,[1,4,3,0],false) := mkSlice (w := 4) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (23925738098196565,6,[2,5,1,4],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (47851476196393130,6,[2,5,1,4],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (17361641477096079360,6,[1,4,3,0],false) := mkSlice (w := 36) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (16557098929935,5,[1,3,5,0],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (93823560602965,5,[3,1,2,5],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (361700864190383365,5,[3,5,1,4],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (1229782938247303441,4,[2,3,5,4],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (11141290,4,[2,1,4],false) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (5787213825698693120,4,[3,1,4],false) := mkSlice (w := 36) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (61680,3,[1,3,0],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (808464432,3,[4,3,0],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (1426085120,3,[2,1,4],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (5519032976645,3,[3,1,5],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (13245679143948,3,[0,5,3],true) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (225176545394688,3,[2,3,0],false) := mkSlice (w := 34) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (264913582817280,3,[1,3,0],false) := mkSlice (w := 36) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (360293467831665920,3,[5,1,4],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (3472328295419215872,3,[4,3,0],false) := mkSlice (w := 36) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (3689292519746568192,3,[2,3,0],false) := mkSlice (w := 48) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (5242960,3,[1,4],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (45036683468472320,3,[1,4],false) := mkSlice (w := 37) stop_B s0_B s0_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,9,[2,3,5,1,4],false),(281470681808895,7,[1,2,5,3,0],false),(1085102592571150095,7,[1,3,5,4,0],false),(3689348814741910323,6,[2,4,5,3,0],false),(4042322160,6,[1,4,3,0],false),(23925738098196565,6,[2,5,1,4],false),(47851476196393130,6,[2,5,1,4],false),(17361641477096079360,6,[1,4,3,0],false),(16557098929935,5,[1,3,5,0],false),(93823560602965,5,[3,1,2,5],false),(361700864190383365,5,[3,5,1,4],false),(1229782938247303441,4,[2,3,5,4],false),(11141290,4,[2,1,4],false),(5787213825698693120,4,[3,1,4],false),(61680,3,[1,3,0],false),(808464432,3,[4,3,0],false),(1426085120,3,[2,1,4],false),(5519032976645,3,[3,1,5],false),(13245679143948,3,[0,5,3],true),(225176545394688,3,[2,3,0],false),(264913582817280,3,[1,3,0],false),(360293467831665920,3,[5,1,4],false),(3472328295419215872,3,[4,3,0],false),(3689292519746568192,3,[2,3,0],false),(5242960,3,[1,4],false),(45036683468472320,3,[1,4],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,stop_s_1,stop_s_2,stop_s_3,stop_s_4,stop_s_5,stop_s_6,stop_s_7,stop_s_8,stop_s_9,stop_s_10,stop_s_11,stop_s_12,stop_s_13,stop_s_14,stop_s_15,stop_s_16,stop_s_17,stop_s_18,stop_s_19,stop_s_20,stop_s_21,stop_s_22,stop_s_23,stop_s_24,stop_s_25,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(25,[]),(18,[]),(23,[]),(24,[]),(21,[]),(8,[]),(15,[]),(4,[]),(6,[]),(1,[(2,3,4)]),(1,[]),(6,[(1,2,3)]),(3,[]),(14,[]),(9,[]),(7,[]),(4,[(1,0,1)]),(6,[(2,2,3)]),(8,[(2,1,3)]),(16,[]),(2,[]),(19,[]),(3,[(2,3,4)]),(12,[]),(6,[(0,2,3)]),(6,[(3,2,3)]),(0,[(3,0,2),(1,3,4)]),(2,[(2,1,4)]),(10,[]),(5,[]),(2,[(2,0,3)]),(0,[(2,3,4),(1,1,4),(2,6,3)]),(17,[]),(2,[(2,0,3),(2,1,4)]),(0,[(2,3,4)]),(13,[]),(1,[(2,0,3)]),(3,[(2,1,3),(2,3,4)]),(0,[(1,3,4),(1,0,2)]),(0,[(1,3,4),(2,5,1)]),(0,[(1,3,4),(1,5,1)]),(7,[(1,0,1)]),(22,[]),(3,[(2,1,3)]),(0,[(2,3,4),(3,0,2)]),(5,[(0,2,3),(3,4,0)]),(0,[(3,0,2),(3,1,3),(1,6,4)]),(1,[(0,0,3)]),(0,[(2,3,4),(1,0,2)]),(1,[(2,0,3),(2,3,4)]),(0,[(1,3,4)]),(11,[]),(6,[(2,2,3),(3,2,3)]),(0,[(3,0,2)]),(0,[(1,0,2)]),(0,[(1,1,3),(2,5,4)]),(0,[(0,3,4),(1,5,1)]),(0,[]),(20,[]),(0,[(2,3,4),(3,0,2),(1,1,4)]),(0,[(2,3,4),(1,5,1)]),(5,[(1,2,3),(0,4,0)]),(0,[(2,3,4),(2,0,4)]),(0,[(3,0,2),(2,0,3)]),(0,[(2,3,4),(1,1,4)]),(0,[(3,3,4)]),(0,[(3,1,3),(1,5,4)]),(0,[(1,1,4),(2,5,3)]),(0,[(1,1,3),(1,1,4)]),(0,[(3,0,2),(0,3,4),(1,5,6)]),(0,[(0,3,4),(1,0,2),(3,5,6)]),(0,[(3,0,2),(3,1,3)]),(0,[(3,0,2),(1,1,3)]),(0,[(3,0,2),(1,1,4)]),(0,[(1,1,4),(1,0,2)]),(0,[(3,1,3),(1,0,2)]),(0,[(1,1,3),(1,0,2)]),(0,[(1,1,3),(2,5,2)]),(0,[(1,1,3),(0,5,2)]),(0,[(0,3,4)]),(2,[(0,0,1)]),(0,[(2,0,4)]),(0,[(3,0,2),(3,3,4)]),(0,[(0,3,4),(1,3,4),(3,5,6)]),(1,[(2,3,4),(0,0,3)]),(0,[(0,3,4),(3,5,0)]),(0,[(2,0,3)]),(0,[(0,0,4),(1,5,3)]),(0,[(3,3,4),(1,0,2)]),(0,[(3,0,2),(0,3,4)]),(0,[(0,3,4),(1,0,2)]),(0,[(2,3,4),(1,3,4)]),(0,[(0,0,3)]),(0,[(1,0,2),(0,3,4),(1,6,1)]),(0,[(1,1,4)]),(0,[(0,0,4)]),(5,[(1,2,3)]),(0,[(3,1,3)]),(0,[(2,3,4),(1,3,4),(2,6,1)]),(0,[(0,3,4),(1,3,4),(2,6,1)]),(0,[(1,1,3)]),(0,[(1,0,2),(0,3,4),(1,6,1),(0,7,5)]),(0,[(1,1,3),(1,0,2),(0,5,6)]),(8,[(2,0,2)]),(1,[(2,0,3),(1,5,4)]),(0,[(2,3,4),(3,3,4)]),(0,[(2,3,4),(2,5,1)]),(0,[(0,3,4),(1,3,4)]),(0,[(3,0,2),(1,1,3),(3,5,6)]),(0,[(3,0,2),(3,5,3),(1,6,4)]),(0,[(3,0,2),(3,5,3),(1,6,1)]),(0,[(1,0,2),(0,5,3),(1,6,4)]),(0,[(0,0,4),(1,5,1),(3,3,6)]),(0,[(3,3,4),(3,0,2),(3,6,3)]),(0,[(3,0,2),(3,3,4),(1,5,6)]),(0,[(1,0,2),(3,3,4),(3,6,5)]),(0,[(1,1,4),(2,5,3),(2,3,4),(1,7,6)]),(0,[(2,3,4),(1,0,2),(2,6,4)]),(0,[(2,3,4),(0,0,4),(1,6,1),(3,3,7)]),(0,[(3,0,2),(1,3,4),(3,5,6)]),(0,[(1,0,2),(1,3,4),(0,6,5)]),(0,[(1,3,4),(1,0,2),(0,6,3)]),(0,[(2,3,4),(3,0,2),(1,6,4)]),(0,[(3,0,2),(0,3,4),(1,5,4)]),(0,[(0,3,4),(1,0,2),(2,6,4)]),(0,[(2,0,3),(3,0,2),(1,6,4)]),(2,[(2,1,2)]),(0,[(0,0,3),(1,5,1),(2,6,4)]),(0,[(3,0,2),(1,5,4)]),(0,[(3,0,2),(3,5,3)]),(0,[(1,0,2),(2,5,4)]),(0,[(1,0,2),(0,5,3)]),(0,[(2,0,4),(3,5,3)]),(0,[(0,0,4),(3,5,3)]),(0,[(0,0,4),(1,5,1)]),(0,[(2,3,4),(0,0,4),(1,6,1)]),(0,[(2,3,4),(0,0,4)]),(0,[(1,3,4),(0,5,0)]),(0,[(2,3,4),(1,1,4),(1,6,3)]),(0,[(2,0,4),(0,3,4)]),(0,[(0,3,4),(1,1,4),(1,6,3)]),(2,[(2,1,4),(2,1,2)]),(0,[(2,0,3),(1,5,4)]),(0,[(2,0,4),(1,5,3)]),(0,[(0,0,3),(1,5,4)]),(0,[(1,1,4),(0,5,3)]),(0,[(0,0,3),(1,5,1)]),(0,[(3,0,2),(1,1,4),(2,6,3)]),(0,[(3,0,2),(1,1,4),(0,6,3)]),(0,[(3,0,2),(1,1,4),(0,6,3),(1,5,7)]),(0,[(3,0,2),(1,5,4),(3,3,6)]),(0,[(3,0,2),(1,5,4),(0,3,6)]),(0,[(3,0,2),(1,5,3),(2,6,4)]),(0,[(1,0,2),(2,5,4),(3,6,3)]),(0,[(1,0,2),(2,5,4),(1,6,3)]),(0,[(1,0,2),(2,5,1)]),(0,[(1,0,2),(2,5,3),(1,6,4)]),(0,[(2,0,4),(1,5,1),(3,3,6)]),(0,[(3,0,2),(3,3,4),(1,5,3)]),(0,[(3,3,4),(1,0,2),(2,6,1)]),(0,[(3,2,3),(3,3,4)]),(0,[(2,3,4),(1,2,4)]),(0,[(3,0,2),(2,3,4),(2,6,5)]),(0,[(3,0,2),(2,3,4),(1,6,5)]),(0,[(2,3,4),(1,0,2),(2,6,1)]),(0,[(1,0,2),(2,3,4),(3,6,5)]),(0,[(1,0,2),(2,3,4),(0,6,5)]),(0,[(2,3,4),(3,0,2),(1,1,4),(2,7,3)]),(0,[(1,3,4),(1,2,4)]),(0,[(1,3,4),(1,5,1),(0,0,6)]),(0,[(3,0,2),(1,3,4),(1,5,6)]),(0,[(1,0,2),(1,3,4),(3,6,5)]),(0,[(1,3,4),(1,0,2),(2,6,1)]),(0,[(2,3,4),(1,0,2),(2,6,3)]),(0,[(1,3,4),(1,0,2),(2,6,3)]),(0,[(2,3,4),(1,0,2),(0,6,3)]),(0,[(1,3,4),(0,5,0),(1,5,0)]),(0,[(1,0,1),(1,3,4),(0,5,6)]),(0,[(3,2,3),(1,3,4)]),(0,[(3,0,2),(0,3,4),(1,1,4)]),(0,[(3,0,2),(3,5,3),(0,3,4)]),(0,[(3,0,2),(0,3,4),(1,5,3)]),(0,[(0,3,4),(1,0,2),(2,6,1)]),(0,[(2,3,4),(2,0,4),(1,6,1)]),(0,[(2,3,4),(2,0,4),(1,6,3)]),(0,[(1,2,3),(0,3,4),(1,6,1)]),(2,[(0,1,2)]),(0,[(1,1,3),(1,1,4),(0,5,2)]),(0,[(2,0,3),(3,0,2),(3,6,3)]),(0,[(2,0,3),(1,3,4)]),(0,[(2,0,3),(1,5,1),(2,6,4)]),(0,[(3,0,2),(2,0,3),(1,3,4)]),(0,[(1,0,3),(2,5,4),(0,3,4),(1,7,1)]),(0,[(3,0,2),(1,0,3),(0,3,4),(1,7,1)]),(0,[(1,0,3),(0,3,4),(1,6,1)]),(0,[(2,2,4),(3,5,3)]),(0,[(2,2,4)]),(0,[(1,2,4),(0,5,3)]),(0,[(1,2,4)]),(0,[(3,0,2),(1,5,3)]),(0,[(1,0,2),(2,5,3)]),(0,[(1,0,1),(1,1,4)]),(0,[(1,0,1),(1,1,4),(1,0,2)]),(0,[(0,2,3),(1,5,4)]),(0,[(3,2,3)]),(0,[(0,2,3)]),(0,[(3,3,4),(1,1,2)]),(0,[(3,3,4),(3,1,2)]),(0,[(2,3,4),(1,1,2)]),(0,[(2,3,4),(3,1,2)]),(0,[(2,3,4),(3,0,2),(3,1,4)]),(0,[(2,3,4),(1,1,4),(1,0,2)]),(0,[(2,3,4),(3,1,4),(1,0,2)]),(0,[(2,3,4),(1,0,1),(1,1,4)]),(0,[(2,3,4),(1,0,1),(1,1,4),(1,0,2)]),(0,[(2,3,4),(1,0,1),(1,0,2)]),(0,[(2,3,4),(1,0,1)]),(0,[(2,3,4),(2,0,1),(1,0,2)]),(0,[(2,3,4),(2,0,1)]),(0,[(2,3,4),(3,1,4)]),(0,[(1,3,4),(2,5,2)]),(0,[(3,2,3),(1,5,4)]),(0,[(1,1,2),(1,3,4)]),(0,[(3,1,2),(1,3,4)]),(0,[(1,0,2),(1,3,4),(0,6,0)]),(0,[(1,0,1),(1,3,4),(1,0,2)]),(0,[(1,0,1),(1,3,4)]),(0,[(2,0,1),(1,3,4),(1,0,2)]),(0,[(2,0,1),(1,3,4)]),(0,[(1,1,2),(0,3,4)]),(0,[(3,1,2),(0,3,4)]),(0,[(3,3,4),(1,1,3)]),(0,[(1,1,3),(1,3,4)]),(0,[(3,3,4),(3,1,3)]),(0,[(3,1,3),(1,3,4)]),(0,[(1,3,4),(3,5,0)]),(0,[(1,0,3),(2,5,4)]),(0,[(3,1,2)]),(0,[(1,1,2)]),(0,[(3,0,2),(3,1,4)]),(0,[(3,1,4),(1,0,2)]),(0,[(3,1,4)]),(0,[(3,3,4),(1,5,1)]),(0,[(3,0,2),(0,3,4),(1,6,1)]),(5,[(0,2,3)]),(0,[(0,3,4),(1,1,4)]),(0,[(2,0,1),(1,0,2)]),(0,[(2,0,1)]),(0,[(2,0,4),(1,5,1)]),(0,[(1,0,1),(1,0,2)]),(0,[(2,0,3),(1,5,1)]),(0,[(1,0,1)]),(0,[(3,1,3),(1,1,3)]),(0,[(2,2,4),(3,5,3),(1,6,1)]),(0,[(3,2,4),(1,5,1)]),(0,[(3,2,4)]),(0,[(3,1,2),(1,1,4)]),(0,[(3,1,2),(1,1,4),(2,6,3)]),(0,[(3,0,2),(3,1,4),(3,6,3)]),(0,[(3,0,2),(3,5,4),(1,6,1)]),(0,[(3,0,2),(3,5,4),(2,3,6)]),(0,[(3,0,2),(3,5,4),(1,3,6)]),(0,[(3,0,2),(1,5,3),(1,5,4)]),(0,[(3,0,2),(1,5,3),(3,5,3),(1,7,1)]),(0,[(3,0,2),(3,5,3),(1,5,3)]),(0,[(1,0,2),(0,5,4),(2,3,6)]),(0,[(1,0,2),(0,5,4),(1,3,6)]),(0,[(1,0,2),(2,5,4),(0,5,1)]),(0,[(1,0,2),(2,5,4),(3,6,3),(0,5,1),(1,7,8)]),(0,[(1,0,2),(2,5,4),(3,6,3),(0,5,1)]),(0,[(1,0,2),(3,1,4),(3,6,3)]),(0,[(1,0,2),(1,1,4),(2,6,3)]),(0,[(1,1,4),(0,5,3),(1,0,2),(3,6,7)]),(0,[(1,0,2),(1,1,4),(0,6,3)]),(0,[(1,0,2),(2,5,4),(2,5,3)]),(0,[(1,0,2),(2,5,1),(2,5,3)]),(0,[(1,0,2),(0,5,3),(0,5,1)]),(0,[(1,0,2),(2,5,3),(0,5,3)]),(0,[(1,0,2),(0,5,1),(0,5,3),(1,7,4)]),(0,[(1,0,4),(0,5,3),(1,6,1)]),(0,[(0,0,4),(1,5,1),(0,3,6)]),(0,[(1,0,1),(2,5,4),(1,6,3)]),(0,[(1,0,1),(1,1,4),(2,6,3)]),(0,[(1,0,1),(1,0,2),(1,1,4),(2,7,3)]),(0,[(1,1,4),(1,0,1),(2,6,3)]),(0,[(1,0,1),(2,5,3),(1,6,4)]),(0,[(1,0,1),(0,5,3),(1,6,4)]),(0,[(2,2,3),(3,2,3),(1,6,4)]),(0,[(2,2,3),(3,2,3),(1,6,1)]),(0,[(3,2,3),(1,5,1)]),(0,[(2,2,4),(1,2,3)]),(0,[(1,2,3),(0,2,3),(1,6,4)]),(0,[(3,3,4),(1,0,2),(0,6,1)]),(0,[(3,0,2),(3,3,4),(1,0,2)]),(0,[(3,3,4),(1,0,2),(3,5,6),(0,6,1)]),(0,[(3,3,4),(1,0,1),(1,0,2)]),(0,[(3,3,4),(1,0,1),(3,5,6)]),(0,[(3,3,4),(1,0,1)]),(0,[(3,3,4),(2,2,3),(1,6,4)]),(0,[(2,2,3),(3,3,4)]),(0,[(3,3,4),(3,2,3),(1,6,1)]),(0,[(3,3,4),(3,2,3),(1,6,0)]),(0,[(3,3,4),(1,2,3),(2,6,4)]),(0,[(3,3,4),(1,2,3)]),(0,[(3,3,4),(0,2,3)]),(0,[(2,3,4),(2,2,4),(1,6,3)]),(0,[(2,2,4),(2,3,4)]),(0,[(2,3,4),(3,1,4),(1,6,3)]),(0,[(3,1,4),(2,3,4),(1,6,5)]),(0,[(2,3,4),(3,1,2),(1,1,4)]),(0,[(2,3,4),(1,1,4),(0,6,0)]),(0,[(2,3,4),(3,1,2),(1,1,4),(2,7,3)]),(0,[(2,3,4),(1,1,4),(0,6,3)]),(0,[(2,3,4),(3,1,4),(3,0,2),(1,6,7)]),(0,[(2,3,4),(3,0,2),(3,6,4),(1,7,1)]),(0,[(3,0,2),(2,3,4),(3,5,4)]),(0,[(2,3,4),(3,0,2),(1,1,4),(0,7,0)]),(0,[(2,0,2),(2,3,4)]),(0,[(2,3,4),(1,0,2),(0,6,4)]),(0,[(2,3,4),(1,0,2),(2,6,4),(0,6,1)]),(0,[(2,3,4),(1,0,2),(0,6,1)]),(0,[(2,3,4),(3,1,4),(1,0,2),(3,6,7)]),(0,[(2,3,4),(1,0,2),(1,1,4),(2,7,3)]),(0,[(2,3,4),(1,0,2),(2,6,4),(2,6,3)]),(0,[(2,3,4),(1,0,2),(2,6,1),(2,6,3)]),(0,[(2,3,4),(1,0,2),(0,6,3),(0,6,1)]),(0,[(1,0,2),(2,5,1),(2,3,4),(3,7,5)]),(0,[(3,0,2),(2,3,4),(1,0,2),(3,6,7)]),(0,[(2,3,4),(1,0,2),(0,5,6),(0,6,1)]),(0,[(2,3,4),(0,0,2)]),(0,[(2,3,4),(2,0,4),(3,6,2)]),(0,[(2,3,4),(2,0,4),(1,6,2)]),(0,[(2,3,4),(1,0,4)]),(0,[(2,3,4),(0,0,4),(1,6,1),(0,3,7)]),(0,[(2,3,4),(0,0,4),(1,6,3)]),(0,[(2,3,4),(0,0,4),(1,5,6)]),(0,[(2,3,4),(2,0,1),(3,6,2)]),(0,[(2,3,4),(2,0,1),(1,6,2)]),(0,[(2,3,4),(1,0,1),(1,1,4),(2,7,3)]),(0,[(2,3,4),(1,0,1),(1,0,2),(1,1,4),(2,8,3)]),(0,[(2,3,4),(1,1,4),(1,0,1),(2,7,3)]),(0,[(2,3,4),(1,0,1),(3,5,6)]),(0,[(2,2,3),(2,3,4)]),(0,[(2,3,4),(3,0,2),(3,3,4)]),(0,[(2,3,4),(3,3,4),(1,0,2)]),(0,[(2,3,4),(3,3,4),(1,6,1)]),(0,[(2,3,4),(1,1,4),(1,5,1),(0,7,2)]),(0,[(2,3,4),(1,5,1),(2,6,2)]),(0,[(2,3,4),(1,5,1),(0,6,2)]),(0,[(1,1,4),(2,3,4),(1,6,1)]),(0,[(2,3,4),(3,5,0),(3,6,2)]),(0,[(2,3,4),(3,5,0),(1,6,2)]),(0,[(2,3,4),(2,0,4),(1,5,0)]),(0,[(1,3,4),(3,5,2),(3,6,0)]),(0,[(1,3,4),(3,5,2),(1,6,0)]),(0,[(1,3,4),(2,5,2),(3,5,2)]),(0,[(1,3,4),(2,5,2),(1,6,1)]),(0,[(1,3,4),(1,5,2)]),(0,[(1,3,4),(0,5,2),(1,5,2),(3,6,7)]),(0,[(1,3,4),(0,5,2),(1,5,2)]),(0,[(1,3,4),(2,2,4),(3,6,3)]),(0,[(1,3,4),(2,2,4),(1,6,3)]),(0,[(2,2,4),(1,3,4)]),(0,[(2,3,4),(1,2,4),(2,6,3)]),(0,[(1,3,4),(1,2,4),(2,6,3)]),(0,[(1,3,4),(1,2,4),(0,6,3)]),(0,[(1,3,4),(1,5,1),(2,6,2)]),(0,[(1,3,4),(1,5,1),(0,6,2)]),(0,[(1,3,4),(1,5,1),(3,0,6)]),(0,[(1,3,4),(1,1,4),(2,6,3)]),(0,[(1,3,4),(1,1,4),(0,6,3)]),(0,[(1,3,4),(1,1,4)]),(0,[(3,0,2),(3,1,4),(1,6,3)]),(0,[(2,0,2),(1,3,4)]),(0,[(1,0,2),(0,5,1),(1,3,4),(0,7,5)]),(0,[(1,3,4),(1,0,2),(0,6,1)]),(0,[(1,0,2),(3,1,4),(1,6,3)]),(0,[(3,0,2),(1,3,4),(1,0,2)]),(0,[(1,0,2),(3,0,2),(1,3,4),(3,6,7)]),(0,[(1,3,4),(1,0,2),(2,6,1),(2,6,3)]),(0,[(2,3,4),(3,0,2),(1,0,2),(2,7,3)]),(0,[(3,0,2),(1,3,4),(1,0,2),(2,7,3)]),(0,[(1,3,4),(1,0,2),(0,6,3),(0,6,1)]),(0,[(0,0,2),(1,3,4)]),(0,[(1,3,4),(2,5,0),(3,5,0)]),(0,[(1,3,4),(3,5,0),(3,6,2)]),(0,[(1,3,4),(3,5,0),(1,6,2)]),(0,[(1,3,4),(1,5,0)]),(0,[(1,3,4),(0,5,0),(1,5,0),(3,6,7)]),(0,[(1,3,4),(0,5,0),(3,6,2)]),(0,[(1,3,4),(0,5,0),(1,6,2)]),(0,[(1,3,4),(1,0,2),(0,5,0),(1,7,1)]),(0,[(1,3,4),(0,5,0),(1,6,1)]),(0,[(1,3,4),(2,0,4),(3,6,2)]),(0,[(1,3,4),(2,0,4),(1,6,2)]),(0,[(1,3,4),(2,0,4),(3,6,3)]),(0,[(1,3,4),(2,0,4),(1,6,3)]),(0,[(2,0,4),(1,3,4)]),(0,[(1,3,4),(1,0,4)]),(0,[(1,3,4),(2,0,1),(3,6,2)]),(0,[(1,3,4),(2,0,1),(1,6,2)]),(0,[(1,0,1),(1,3,4),(2,5,6)]),(0,[(1,0,2),(1,0,1),(1,3,4),(0,6,7)]),(0,[(2,3,4),(1,0,1),(2,6,3)]),(0,[(1,3,4),(2,2,3),(1,6,4)]),(0,[(2,2,3),(1,3,4)]),(0,[(3,2,3),(1,3,4),(3,5,6)]),(0,[(1,3,4),(3,2,3),(1,6,1)]),(0,[(1,3,4),(3,2,3),(3,6,0)]),(0,[(1,3,4),(3,2,3),(1,6,0)]),(0,[(1,3,4),(1,2,3),(2,6,4)]),(0,[(1,3,4),(1,2,3)]),(0,[(0,2,3),(1,3,4),(3,5,6)]),(0,[(0,2,3),(1,3,4)]),(0,[(2,3,4),(3,0,2),(1,3,4)]),(0,[(3,1,2),(0,3,4),(1,1,4)]),(0,[(0,3,4),(1,1,4),(2,6,3)]),(0,[(0,3,4),(3,0,2),(1,6,3),(1,6,4)]),(0,[(3,0,2),(0,3,4),(1,5,6),(1,7,0)]),(0,[(0,3,4),(1,0,2),(2,6,4),(0,6,1)]),(0,[(1,0,2),(2,5,4),(0,3,4),(0,5,1),(1,7,8)]),(0,[(1,0,2),(0,3,4),(0,5,1),(1,6,7)]),(0,[(0,3,4),(1,0,2),(0,6,1)]),(0,[(0,3,4),(1,1,4),(1,0,2)]),(0,[(2,3,4),(3,0,2),(1,0,2)]),(0,[(3,0,2),(0,3,4),(1,0,2)]),(0,[(3,0,2),(1,0,2)]),(0,[(1,0,2),(3,0,2),(0,3,4),(1,6,7)]),(0,[(1,0,2),(2,5,1),(0,3,4),(3,7,5)]),(0,[(0,3,4),(1,0,2),(3,5,6),(0,6,1)]),(0,[(3,0,2),(0,3,4),(1,0,2),(3,6,7)]),(0,[(0,3,4),(1,0,2),(3,5,6),(2,7,1)]),(0,[(0,3,4),(1,0,2),(3,5,6),(0,7,1)]),(0,[(0,3,4),(1,0,2),(3,5,6),(2,7,0)]),(0,[(0,3,4),(2,0,4),(1,6,1)]),(0,[(2,3,4),(1,0,1),(2,6,4)]),(0,[(0,3,4),(1,0,1),(2,6,4)]),(0,[(0,3,4),(1,0,1),(1,1,4)]),(0,[(0,3,4),(1,0,1),(1,1,4),(1,0,2)]),(0,[(1,0,1),(0,3,4),(1,0,2),(3,6,7)]),(0,[(0,3,4),(1,0,1),(1,0,2)]),(0,[(1,1,4),(0,3,4),(1,0,1),(3,6,7)]),(0,[(1,1,4),(1,0,2),(0,3,4),(1,0,1),(3,7,8)]),(0,[(1,0,2),(0,3,4),(1,0,1),(3,6,7)]),(0,[(0,3,4),(1,0,1),(3,5,6)]),(0,[(0,3,4),(1,0,1)]),(0,[(2,2,3),(0,3,4),(1,5,6)]),(0,[(2,2,3),(0,3,4)]),(0,[(0,3,4),(1,2,3),(3,5,6)]),(0,[(2,3,4),(1,2,3)]),(0,[(0,3,4),(1,2,3)]),(0,[(3,0,2),(0,3,4),(1,3,4)]),(0,[(2,3,4),(1,3,4),(1,0,2)]),(0,[(0,3,4),(1,3,4),(1,0,2)]),(0,[(0,3,4),(1,3,4),(1,2,3)]),(0,[(3,0,2),(0,3,4),(1,3,4),(3,6,7)]),(0,[(1,0,2),(0,3,4),(1,3,4),(3,6,7)]),(0,[(1,0,2),(0,5,1)]),(0,[(2,2,3),(0,3,4),(3,6,0)]),(0,[(1,2,3),(0,3,4),(3,6,0)]),(0,[(3,0,2),(1,0,2),(2,6,3)]),(0,[(3,0,4)]),(0,[(1,0,2),(3,1,3),(1,6,4)]),(0,[(1,1,3),(2,5,2),(2,5,4)]),(0,[(1,1,3),(2,5,4),(0,5,2)]),(0,[(1,1,3),(2,5,2),(0,5,4)]),(0,[(1,1,3),(0,5,4),(0,5,2)]),(0,[(3,1,2),(1,1,3),(2,6,4)]),(0,[(3,1,2),(1,1,3)]),(0,[(3,0,2),(1,1,3),(2,6,4)]),(0,[(1,0,2),(1,1,3),(2,6,4)]),(0,[(1,1,3),(1,0,1),(2,6,4)]),(0,[(1,0,1),(1,1,3),(2,6,4)]),(0,[(1,0,1),(1,0,2),(1,1,3),(2,7,4)]),(0,[(1,1,3),(1,0,1),(1,0,2)]),(0,[(1,1,3),(1,0,1)]),(0,[(3,3,4),(1,1,3),(2,6,2)]),(0,[(3,3,4),(1,1,3),(0,6,2)]),(0,[(3,3,4),(1,1,3),(2,6,4)]),(0,[(2,3,4),(1,1,4),(1,1,3),(0,7,2)]),(0,[(2,3,4),(1,1,3),(1,1,4)]),(0,[(1,3,4),(1,1,3),(2,6,2)]),(0,[(1,3,4),(1,1,3),(0,6,2)]),(0,[(1,3,4),(1,1,3),(2,6,4)]),(0,[(2,3,4),(1,1,3),(2,6,2)]),(0,[(0,3,4),(1,1,3),(2,6,2)]),(0,[(2,3,4),(1,1,3),(0,6,2)]),(0,[(0,3,4),(1,1,3),(0,6,2)]),(0,[(0,3,4),(1,1,4),(1,1,3),(0,7,2)]),(0,[(0,3,4),(1,1,3),(1,1,4)]),(0,[(1,1,3),(3,1,3),(1,6,4)]),(0,[(2,3,4),(1,1,3)]),(0,[(0,3,4),(1,1,3)]),(2,[(2,0,2)]),(0,[(3,0,2),(2,0,3),(1,5,3)]),(0,[(3,0,2),(2,0,3),(1,5,6),(2,7,1)]),(0,[(3,0,2),(2,0,3),(1,5,6),(1,5,3)]),(0,[(2,0,3),(1,0,1),(2,6,4)]),(0,[(2,0,3),(1,0,1)]),(0,[(2,0,3),(2,3,4)]),(0,[(2,3,4),(3,0,2),(2,0,3)]),(0,[(2,3,4),(2,0,3),(3,6,2)]),(0,[(1,3,4),(2,0,3),(3,6,2)]),(0,[(2,3,4),(2,0,3),(1,6,2)]),(0,[(1,3,4),(2,0,3),(1,6,2)]),(0,[(1,3,4),(2,0,3),(1,6,4)]),(0,[(1,3,4),(1,0,1),(2,6,3)]),(0,[(3,3,4),(3,0,3)]),(0,[(2,0,3),(3,0,3),(1,6,4)]),(0,[(1,0,3),(2,5,4),(1,6,3)]),(0,[(2,0,4),(1,0,3)]),(0,[(3,3,4),(1,0,3),(2,6,4)]),(0,[(3,0,2),(3,3,4),(1,0,3)]),(0,[(3,3,4),(1,0,3)]),(0,[(1,3,4),(1,0,3),(2,6,4)]),(0,[(2,3,4),(1,0,3),(2,6,4)]),(0,[(3,0,2),(1,0,3),(1,3,4)]),(0,[(1,0,3),(1,3,4)]),(0,[(0,3,4),(1,0,3),(2,6,4)]),(0,[(0,3,4),(2,0,4),(1,6,3)]),(0,[(2,3,4),(3,0,2),(1,0,3)]),(0,[(3,0,2),(0,3,4),(1,0,3)]),(0,[(1,0,3),(3,0,2),(0,3,4),(1,6,7)]),(0,[(2,3,4),(2,0,4),(1,0,3)]),(0,[(2,0,4),(0,3,4),(1,0,3)]),(0,[(3,0,2),(0,3,4),(1,0,3),(1,3,4)]),(0,[(0,3,4),(1,0,3),(1,3,4)]),(0,[(3,0,2),(0,3,4),(1,0,3),(3,6,7)]),(0,[(0,3,4),(1,0,3),(3,5,6)]),(0,[(2,3,4),(1,0,3)]),(0,[(0,3,4),(1,0,3)]),(0,[(0,0,3),(1,3,4),(3,5,6)]),(0,[(3,0,3),(1,3,4)]),(0,[(0,0,3),(1,3,4)]),(0,[(1,3,4),(0,0,3),(3,6,2)]),(0,[(1,3,4),(0,0,3),(1,6,2)]),(0,[(1,0,3),(0,0,3),(1,6,4)]),(0,[(1,3,4),(1,0,1),(0,6,3)]),(0,[(1,3,4),(0,0,3),(1,6,1)]),(0,[(1,0,3),(0,0,3),(1,6,1)]),(0,[(3,2,4),(3,5,3)]),(0,[(3,2,4),(1,5,3)]),(0,[(0,2,4),(3,5,3)]),(0,[(0,2,4),(1,5,3)]),(0,[(0,2,4)]),(0,[(3,0,2),(3,5,4)]),(0,[(2,0,2)]),(0,[(1,0,2),(0,5,4)]),(0,[(0,0,2)]),(0,[(3,0,4),(3,5,3)]),(0,[(3,0,4),(1,5,3)]),(0,[(2,0,4),(3,5,2)]),(0,[(2,0,4),(1,5,2)]),(0,[(1,0,4),(2,5,3)]),(0,[(1,0,4),(0,5,3)]),(0,[(1,0,4)]),(0,[(0,0,4),(3,5,2)]),(0,[(0,0,4),(1,5,2)]),(0,[(2,2,3),(1,2,4)]),(0,[(2,2,3),(1,5,4)]),(0,[(3,2,3),(2,2,3)]),(0,[(3,2,3),(3,5,0)]),(0,[(3,2,3),(1,5,0)]),(0,[(2,2,4),(1,5,3)]),(0,[(2,2,3)]),(0,[(1,2,3)]),(0,[(0,2,3),(1,2,3),(3,5,6)]),(0,[(0,2,3),(1,2,3)]),(0,[(1,2,4),(2,5,3)]),(0,[(1,2,3),(2,5,4)]),(0,[(2,3,4),(1,1,4),(3,6,0)]),(0,[(2,3,4),(1,5,2)]),(0,[(2,3,4),(3,5,2)]),(0,[(3,0,2),(2,3,4),(1,6,0)]),(0,[(3,0,2),(2,3,4),(3,6,0)]),(0,[(2,3,4),(3,5,0)]),(0,[(1,3,4),(0,5,2)]),(0,[(1,0,2),(1,3,4),(2,6,0)]),(0,[(1,3,4),(2,5,0)]),(0,[(1,3,4),(3,5,2)]),(0,[(0,3,4),(3,5,2)]),(0,[(0,3,4),(1,5,2)]),(0,[(0,3,4),(1,5,0)]),(0,[(2,0,3),(3,0,2),(1,6,5)]),(0,[(2,0,3),(1,0,4)]),(0,[(2,0,3),(3,5,2)]),(0,[(2,0,3),(1,5,2)]),(0,[(3,0,3),(2,0,3)]),(0,[(3,0,3),(1,5,4)]),(0,[(2,3,4),(1,5,0)]),(0,[(1,0,3),(0,5,4)]),(0,[(3,0,2),(1,0,3)]),(2,[(2,1,4),(0,0,1)]),(0,[(1,0,3)]),(0,[(0,0,3),(1,0,3),(3,5,6)]),(0,[(0,0,3),(1,0,3)]),(0,[(0,0,3),(3,5,2)]),(0,[(0,0,3),(1,5,2)]),(0,[(3,0,3)]),(0,[(3,0,2),(3,1,4),(1,5,6)]),(0,[(3,1,4),(1,0,2),(3,5,6)]),(0,[(3,1,4),(3,5,2)]),(0,[(3,1,4),(1,5,2)]),(0,[(3,1,4),(3,5,3)]),(0,[(3,1,4),(1,5,3)]),(0,[(2,0,1),(3,5,2)]),(0,[(2,0,1),(1,5,2)]),(0,[(1,0,1),(2,5,4)]),(0,[(1,0,1),(2,5,3)]),(0,[(1,0,1),(0,5,3)]),(0,[(3,1,3),(3,5,4)]),(0,[(1,1,3),(0,5,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,6,7,10,12,14,20,21,28,38,39,40,42,44,46,52,53,56,60],[0,1,4,5,8,9,11,13,15,16,17,18,19,22,23,24,25,26,27,29,30,31,32,33,34,35,36,37,41,43,45,47,48,49,50,51,54,55,57,58,59,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,64,128,1024,4096,16384,1048576,2097152,268435456,274877906944,549755813888,1099511627776,4398046511104,17592186044416,70368744177664,4503599627370496,9007199254740992,72057594037927936,1152921504606846976]
def stop_QM : List Nat := [1,2,16,32,256,512,2048,8192,32768,65536,131072,262144,524288,4194304,8388608,16777216,33554432,67108864,134217728,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,2199023255552,8796093022208,35184372088832,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,18014398509481984,36028797018963968,144115188075855872,288230376151711744,576460752303423488,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 612 612 17592186044415 20 44 17592186044416 (ofL [17592186044417,268435456,72057594037932032,1099511627776,16777216,4503599627370752,68719476736,1048576,281474976710672,4294967296,65536,17592186044417,268435456,72057594037932032]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,2,4,3,5,6,7,21,8,19,12,13,9,11,10],[16,15,17,18,20,23,22,25,24,27,14,42,36,28,30,41],[58,29,33,26,35,40,39,32,47,43,31,37,44,49,45,55],[80,618,619,52,616,617,38,612,614,615,649,672,675,738,46,48],[64,613,623,625,648,664,666,674,683,688,693,694,701,784,56,60],[66,244,622,627,643,647,652,655,676,680,695,706,708,733,735,740],[620,621,624,626,631,636,637,641,644,645,650,651,653,657,658,659],[665,670,671,677,678,679,682,686,690,692,696,699,700,710,719,721],[722,723,729,744,751,781,782,783,833,67,96,629,633,634,635,638],[642,660,661,663,668,673,681,684,687,689,702,703,707,709,712,717],[724,725,728,730,736,737,743,772,957,973,51,628,630,632,640,656],[667,669,685,691,698,704,711,714,716,718,720,726,734,739,741,742],[745,746,747,749,750,752,832,835,837,906,960,977,992,1027,1034,1073],[1459,34,53,59,61,71,103,639,646,654,662,705,727,732,758,761],[764,765,768,769,773,774,787,811,812,828,829,830,858,861,863,878],[904,905,914,917,922,934,947,974,983,986,1008,1013,1019,1042,1067,1075],[1157,1196,1206,1257,1376,1980,74,75,77,108,697]]
def stop_d_4 : List (List Nat) := [[Ji,JO,Jg,JB,Jc],[Jq,Jh,Jg,Jn,Jv],[Jq,0x113355cc113355cc,Ja,Jd,Jf],[JO,Jg,JB,Jc,Jj],[J0,Jg,Ja,Jau,Jc],[J0,Jg,Ja,JB,Jc],[Jg,Ja,JB,Jc,Qa],[Jg,Ja,Xm,Jc,XB],[Je,Q3,QC,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 9 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[YL,Jg,Ja,Jd,Jb,Jc],[Vk,Jg,Ja,JH,Jd,Jc],[Ji,J3,JO,Jg,Jd,Jb],[Ji,YZ,Jg,Ja,Jd,Jf],[Ji,Jz,Jg,Ja,Jk,Jl],[Ji,QK,Jg,Ja,Jd,Jf],[Ji,Jq,Jh,Jg,Ja,Jd],[Ji,Jq,Jg,Ja,Jd,Jl],[Ji,Jq,V7,Ja,Jd,Jf],[Ji,Ky,Jh,JA,Je,Jb],[Ji,Jh,Kz,Jg,Jd,Jb],[Ji,Jh,JA,Jg,Jd,Jb],[Ji,Jh,JA,JG,Jd,Jb],[Ji,Jh,JO,Jg,Jb,Jc],[Ji,Jh,JG,Ja,Kl,Jb],[Ji,Jh,Je,JR,Kl,Jb],[Ji,Jh,Je,Ja,Z6,Jb],[Ji,Jh,Je,Ja,Qq,Jb],[Ji,KO,Jg,Ja,Jd,Jb],[Ji,Zi,Jg,Jd,Jb,Jf],[Ji,Qh,Jg,Jd,Jb,Jf],[Ji,Qh,Vu,Jd,Jb,Jf],[Ji,Kz,Jg,Jd,Jb,Jl],[Ji,JA,Jg,Jd,Jb,Jl],[Ji,JA,Je,Jb,Jy,Jl],[Ji,JA,QY,Jd,Jb,Jf],[Ji,JO,Je,Jb,JB,Jc],[Ji,XP,Jg,Jd,Jb,Jf],[Ji,QS,Jg,Jd,Jb,Jf],[Ji,Jg,Zx,Ja,Jd,Jb],[Ji,Jg,ZH,Ja,Jd,Jb],[Ji,Jg,Ja,JH,Jd,JF],[Ji,Jg,Ja,Jd,Jb,Qr],[Ji,Jg,Ja,JB,Jc,Jl],[Ji,Je,Ja,Jb,Qr,Jy],[Ji,QY,JR,Jd,Jb,Jf],[JU,Jq,Jg,Ja,Jd,Jf],[JU,Jg,Ja,Jd,Jx,Jf],[JU,K5,Ja,Jd,Jx,Jf],[JU,Ja,K6,Jd,Jb,Jf],[KW,Jq,Jg,Ja,Jd,Jf],[J3,Je,Ja,Jd,Jb,JaB],[YV,Kc,Jg,Ja,Jd,Jf],[0x00f000c00fff0ccc,Je,Ja,Jb,Jc,Jl],[Jz,XO,Je,Ja,Jb,Jc],[Jz,Jg,JR,Ja,Jc,Jl],[Jz,Jg,Ja,Jc,JD,Jl],[Jq,KZ,Jg,Ja,Jc,Jl],[Jq,Jh,Jg,Jn,Ja,Jd],[Jq,Jh,Jg,Ja,Jv,Jc],[Jq,Jh,Je,Jn,Jv,Jb],[Jq,Kc,Jg,Ja,Jd,Jf],[Jq,Jg,Jn,Ja,Jd,Jl],[Jq,Jg,Jn,Jd,Jv,Jf],[Jq,Jg,Jn,Jd,Jf,JK],[Jq,Jg,Ja,KU,Jc,Jf],[Jq,V7,Jn,Ja,Jd,Jf],[Y7,J0,Jg,Ja,Jb,Jc],[Jh,QP,Jg,Ja,Jb,Jc],[Jh,QP,Je,Ja,Jb,Jk],[Jh,JO,Jg,Jb,Jc,Jj],[Jh,Kc,Jg,Ja,Jd,Jb],[Jh,J0,Jg,Ja,Jb,Jc],[Jh,Jg,Jn,Jv,Jb,Jj],[Jh,Jg,Ja,Jv,Jx,Jc],[Jh,Jg,Ja,Jb,Jc,Qa],[Jh,K5,Ja,Jv,Jx,Jc],[Jh,JG,Ja,QC,Jb,Jc],[Jh,Je,Jn,Ja,Qq,Jb],[Jh,Je,JR,QC,Jb,Jc],[Jh,Ja,K6,Jv,Jb,Jc],[Zc,Jg,Ja,Jb,Jc,Jf],[QN,Jg,Ja,Jd,JB,Jc],[Zf,Jg,Ja,J2,Jd,Jc],[Js,Jg,JI,Ja,JH,Jc],[Js,Jg,Ja,JL,JB,Jc],[Js,Jg,Ja,JH,Jc,JF],[0x30c030c033cc33cc,KQ,Je,Ja,Jd,Jc],[Zj,Jg,Ja,Jb,Jc,Jl],[Zk,Kc,Jg,Ja,Jd,Jf],[QQ,Jg,Ja,Jb,Jc,Jl],[QQ,Je,Ja,Jb,Jk,Jl],[Jp,Jg,JI,JH,Jd,Jc],[Jp,Jg,Ja,JB,Jc,Jl],[Jp,Jg,JL,Jd,JB,Jc],[Kz,XP,Jg,Jd,Jb,Jf],[JA,QS,Jg,Jd,Jb,Jf],[JO,Jg,Ja,JB,Jc],[JO,Je,Jb,JB,Jc,Jj],[XO,Jg,Ja,Jd,Jb,Jc],[0x3333bbff3030b0f0,Jg,Ja,Jd,Jb,Jc],[Kc,Jg,Ja,Jd,JX,Jf],[Kc,Jg,Ja,Jd,Jb,Jl],[Kc,0xaabbaaeeaabbaaee,Ja,Jd,Jb,Jf],[Kc,K0,Ja,Jd,Jb,Jf],[XP,Jg,Ja,Jd,Jb,Jf],[QS,Jg,Ja,Jd,Jb,Jf],[J0,Jg,Ja,KI,Jb,Jc],[J0,Jg,Ja,Jb,Jy,Jc],[J0,Je,Ja,Jb,Jau,Jc],[J0,Je,Ja,Jb,JB,Jc],[J0,0xaabbaaffaabaaafa,Ja,Jd,Jb,Jc],[J0,QZ,Ja,Jd,Jb,Jc],[0x33cc33cc30c030c0,KQ,Je,Ja,Jd,Jc],[QT,Jg,Ja,JH,Jd,Jc],[Qi,Jg,Ja,JL,Jb,Jc],[Qi,Jg,Ja,JB,Jc],[Jg,JI,Jn,JH,Jd,Jc],[Jg,Jn,Ja,JH,Jd,JF],[Jg,Jn,Ja,JB,Jc,Jl],[Jg,Jn,JL,Jd,Jb,JF],[Jg,Jn,JL,Jd,JB,Jc],[Jg,Xa,Ja,JH,Jd,Jc],[Jg,Ja,J2,JH,Jd,Jc],[Jg,Ja,J2,Jd,JB,Jc],[Jg,Ja,J2,Jd,Xm,Jc],[Jg,Ja,J2,Jv,Jb,Jc],[Jg,Ja,J2,Jb,Jc,Jl],[Jg,Ja,J2,Jb,Jc,XB],[Jg,Ja,0xcfcf4f0fcccc4400,Jd,Jb,Jc],[Jg,Ja,Q3,Jd,Jb,Jc],[Jg,Ja,JH,KH,Jd,Jc],[Jg,Ja,JH,Jd,Jc,Qu],[Jg,Ja,KS,JX,Jc,Jl],[Jg,Ja,KH,Jb,Jc,Jl],[Jg,Ja,Jd,Jam,Jc,Jf],[Jg,Ja,Z9,Jb,Jc,Jl],[Jg,Ja,Jb,QE,Jc,Jl],[Jg,Ja,JB,Jc,Jj,Jl],[Qx,Ja,J2,Jd,Jb,Jc],[0x5545550555445500,Ja,J2,Jd,Jb,Jc],[JG,Ja,Q3,Jd,Jb,Jc],[Je,JI,Jn,K1,Jd,Jb],[Je,Jn,JL,Jd,Jb,QH],[Je,Ja,J2,Jd,Jb,VP],[Je,Ja,Q3,Kl,Jb,Jc],[Je,Ja,Jd,Jb,0xffccff00fcccfc0c,Jc],[Je,Ja,JX,Xn,Jc,Jl],[Je,Ja,Jb,VI,Jc,QG],[Je,Ja,Jb,JB,Jc,Qa],[Je,Ja,Jb,Xm,Jc,XB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 9) (nx := stop_x_4) (decHints stop_P 59 [0x51df0cd6d0df062f,0x0f04a1dfcd6d0cd3,0x60faded9ddd0d1e6,0xab1df3052f108b6d,0x0a0ad9dccedcded0,0xd7da7d0aad03030a,0xd6d0c01df52f030e,7]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 141 = stop_d_5.length := rfl
def stop_d_6 : List (List Nat) := [[869020620,KQ,Je,Ja,Jd,Jc],[1426120140,Ji,Jg,Ja,Jd,Jb,Jc],[Kg,Jq,Jg,Ja,Jd,Jc,Jf],[Qe,Ji,Jg,Ja,Jd,Jb,Jc],[Qe,Qf,Jg,Ja,Jd,Jb,Jc],[Qe,Jp,Jg,Ja,Jd,Jb,Jc],[Qe,Jg,Jn,Ja,Jd,Jb,Jc],[Qe,Jg,Ja,Yd,Jd,Jb,Jc],[Qe,Jg,Ja,Jd,Jb,Jc,Jj],[XC,Ji,Jg,Ja,Jd,Jb,Jc],[JM,Ji,Jg,Ja,Jd,Jb,Jc],[JM,JE,Jg,Ja,Jd,Jb,Jc],[JM,Kb,Je,Ja,Jb,Jc],[JM,Jp,Jg,Ja,Jd,Jb,Jc],[JM,KQ,Je,Ja,Jd,Jc],[JM,Jg,Jn,Ja,Jd,Jb,Jc],[JM,Jg,Ja,Jd,Jb,KD,Jc],[JM,Jg,Ja,Jd,Jb,Jc,Jj],[JM,Je,Ja,Kt,Jb,Jc],[JM,Je,Ja,Jd,Jx,Jc],[JM,Vz,Ja,Jd,Jb,Jc],[Qv,VS,Jg,Ja,Jd,Jb,Jc],[Qv,Jq,Jg,Ja,Jd,Jc,Jf],[4294958540,Jg,Ja,Jd,Jb,Jc,Jj],[QI,Jg,Ja,Jd,Jb,Jc,Jj],[QI,Je,Ja,Kt,Jb,Jc],[1099511627520,Je,Ja,Jd,Jb,Jc],[QJ,KZ,Jg,Ja,Jb,Jc,Jf],[QJ,Jg,Ja,Jd,JX,Jc,Jf],[0x0000313000003130,Jg,Ja,Jd,Jb,Jc,Jf],[YK,Jg,Ja,Jd,Jb,Jc,Jf],[VT,Jg,Ja,Jd,Jb,Jc,Jf],[VT,Jg,Ja,Jd,Jb,Jc,Jl],[YL,Je,Ja,Jd,Jb,Jc],[0x0000753000007530,Jg,Ja,Jd,Jb,Jc,Jf],[Vk,Jh,Jg,Ja,Jd,Jb,Jc],[Vk,Je,Ja,JH,Jd,Jb,Jc],[VU,Jz,Je,Ja,Jb,Jc,Jl],[VU,Jg,Ja,Jd,Jb,Jc,Jl],[VU,Je,Ja,Jd,J5,Jb,Jc],[Ji,JP,Jg,Ja,K7,Jb,Jf],[Ji,JP,Jg,Ja,Jv,Jb,Jf],[Ji,VV,Jg,Ja,Jd,Jb,Jf],[Ji,JU,Jg,Ja,Jd,Jb,Jf],[Ji,Ko,Jg,Ja,Jd,Jb,Jf],[Ji,J3,Jz,Je,Ja,Jb,Jl],[Ji,J3,JO,Je,Jd,Jb],[Ji,J3,Jg,Ja,Jd,Jb,Jf],[Ji,J3,Jg,Ja,Jd,Jb,Jl],[Ji,J3,Je,Ja,Jd,J5,Jb],[Ji,YZ,Je,Ja,Jd,Jb,Jf],[Ji,Jz,Jg,Ja,Jd,Jk,Jf],[Ji,Jz,Jg,Ja,Jb,Jc,Jl],[Ji,Jz,Je,Kd,Jb,Jc,Jl],[Ji,Jz,Je,Ja,Jb,Jk,Jl],[Ji,Y0,Jg,Ja,Jd,Jc,Jf],[Ji,QK,Je,Ja,Jd,Jb,Jf],[Ji,KN,Jg,Ja,Jd,Jc,Jf],[Ji,Jw,Jh,Jg,Ja,Jd,Jb],[Ji,Jw,Jg,Ja,Jd,Jb,Jl],[Ji,Jw,Je,Ja,Jb,Jy,Jl],[Ji,Vq,Jh,Je,Ja,Jd,Jb],[Ji,Vq,Je,Ja,Jd,Jb,Jf],[Ji,Jq,Jh,Je,Ja,Jd,Jb],[Ji,Jq,Jg,Ja,Jd,Jb,Jf],[Ji,Jq,Jg,Ja,Jd,Jc,Jf],[Ji,Jq,Jg,Ja,Jd,Jj,Jf],[Ji,Jq,Jg,Ja,Jd,Jf],[Ji,Jq,Je,Ja,Jd,Jb,Jl],[Ji,Jq,K0,Ja,Jd,Jb,Jf],[Ji,JV,JA,Je,Jd,Jb,Jf],[Ji,Ka,JO,Je,Jd,Jb,Jc],[Ji,Y6,Jg,Ja,Jd,Jb,Jf],[Ji,Ky,Jh,Je,Ja,Jb,Jk],[Ji,Ky,JA,Je,Jd,Jb,Jf],[Ji,Jh,KO,Je,Ja,Jd,Jb],[Ji,Jh,Js,Jg,Ja,Jb,Jc],[Ji,Jh,Js,Je,Ja,Jb,Jk],[Ji,Jh,Jp,Jg,Ja,Jd,Jb],[Ji,Jh,JA,Je,Jd,Jb],[Ji,Jh,JA,Je,Jd,Jb,Jk],[Ji,Jh,JA,Je,Jd,Jb,Jf],[Ji,Jh,JO,Je,Jb,Jc],[Ji,Jh,Jg,QX,Ja,Jd,Jb],[Ji,Jh,Jg,Ja,JH,Jd,Jc],[Ji,Jh,Jg,Ja,Q5,Jd,Jb],[Ji,Jh,Jg,Ja,Q6,Jb,Jc],[Ji,Jh,Jg,Ja,Jd,Jb,JF],[Ji,Jh,Jg,Ja,Jd,Jb,J8],[Ji,Jh,Jg,Ja,Jd,Jb,Jj],[Ji,Jh,Jg,Ja,Jd,Jb,Jk],[Ji,Jh,Jg,Ja,Jd,JB,Jc],[Ji,Jh,Jg,Ja,K7,Jb,Jc],[Ji,Jh,Jg,Ja,Jv,Jb,Jc],[Ji,Jh,Jg,Ja,Jb,Jc,Jl],[Ji,Jh,Qx,Ja,Jd,Jb,Jc],[Ji,Jh,JG,Ja,Jd,Jb,Jc],[Ji,Jh,JG,Ja,Jd,Jb,Jk],[Ji,Jh,Je,JR,Jd,Jb,Jk],[Ji,Jh,Je,Ja,Q6,Jb,Jk],[Ji,Jh,Je,Ja,Kl,Jb,Jk],[Ji,Jh,Je,Ja,K1,Jd,Jb],[Ji,Jh,Je,Ja,Jd,Jb,Kn],[Ji,Jh,Je,Ja,Jd,Jb,JaE],[Ji,Jh,Je,Ja,Jd,Jb,VP],[Ji,Jh,Je,Ja,Jd,Jb,QH],[Ji,Jh,Je,Ja,K7,Jb,Jk],[Ji,Jh,Je,Ja,Jv,Jb,Jk],[Ji,Zb,Je,Ja,Jd,Jb,Jk],[Ji,XJ,Jg,Ja,Jd,Jb,Jc],[Ji,XJ,Je,Ja,Jd,Jb,Jk],[Ji,KO,Je,Ja,Jd,Jb],[Ji,KO,Je,Ja,Jd,Jb,Jf],[Ji,XM,Jg,Jd,Jb,Jc,Jf],[Ji,Qh,Je,Jd,Jb,KF,Jf],[Ji,Qh,Je,Jd,Jb,Jf],[Ji,KP,Jg,Jd,Jb,Jc,Jf],[Ji,KP,Je,Jd,Jb,Jk,Jf],[Ji,Jp,Jg,Ja,Jd,Jb,Jl],[Ji,Kz,Jg,Ja,Jd,Jb,Jf],[Ji,Kz,Jg,Jd,Jb,Jc,Jf],[Ji,Kz,Jg,Jd,Jb,J8,Jf],[Ji,Kz,Jg,Jd,Jb,Jf],[Ji,JA,Jg,Ja,Jd,Jb,Jf],[Ji,JA,Jg,Jd,Jb,Jc,Jf],[Ji,JA,Jg,Jd,Jb,Jk,Jf],[Ji,JA,Jg,Jd,Jb,Jf],[Ji,JA,JG,Jd,Jb,Jf],[Ji,JA,Je,Jd,Jb,Jy,Jf],[Ji,JA,Je,Jd,Jb,Jl],[Ji,JO,Jg,Jd,Jb,Jc,Jf],[Ji,JO,Jg,Jd,Jb,Jc,Jl],[Ji,QR,Jg,Jd,Jb,Jc,Jf],[Ji,QS,Je,Jd,Jb,Jf],[Ji,Jg,0x5500ddcc00000000,Ja,Jd,Jb,Jc],[Ji,Jg,XX,Ja,Jd,Jb,Jf],[Ji,Jg,XZ,Ja,Jd,Jb,Jc],[Ji,Jg,ZC,Ja,Jd,Jb,Jf],[Ji,Jg,QW,Ja,Jb,Jc,Jl],[Ji,Jg,QX,Ja,Jd,Jb,Jl],[Ji,Jg,V8,Ja,Jd,Jb,Jf],[Ji,Jg,0xaaffccccaaffcccc,Ja,Jd,Jb,Jf],[Ji,Jg,Q1,Jd,Jb,J8,Jf],[Ji,Jg,JR,Jd,Jb,Jk,Jf],[Ji,Jg,Kd,Jd,Jb,Jc,Jl],[Ji,Jg,Ja,Ks,Jd,Jb,Jf],[Ji,Jg,Ja,J1,Jd,Jb,Jf],[Ji,Jg,Ja,KR,Jd,Jb,Jc],[Ji,Jg,Ja,Qn,Jd,Jb,Jc],[Ji,Jg,Ja,VG,Jd,Jb,Jf],[Ji,Jg,Ja,Z3,Jd,Jb,Jf],[Ji,Jg,Ja,Jd,Z8,Jb,Jf],[Ji,Jg,Ja,Jd,KJ,Jb,Jf],[Ji,Jg,Ja,Jd,JX,Jj,Jf],[Ji,Jg,Ja,Jd,Jb,Xi,Jc],[Ji,Jg,Ja,Jd,Jb,J6,Jf],[Ji,Jg,Ja,Jd,Jb,KV,Jc],[Ji,Jg,Ja,Jd,Jb,Kn,Jf],[Ji,Jg,Ja,Jd,Jb,JJ,Jc],[Ji,Jg,Ja,Jd,Jb,KF,Jf],[Ji,Jg,Ja,Jd,Jb,Xp,Jl],[Ji,Jg,Ja,Jd,Jb,Jc,K9],[Ji,Jg,Ja,Jd,Jb,Jc,Qb],[Ji,Jg,Ja,Jd,Jb,Jc,Qc],[Ji,Jg,Ja,Jd,Jb,Jc,Qd],[Ji,Jg,Ja,Jd,Jb,Jc,YA],[Ji,Jg,Ja,Jd,Jb,Jc,JaY],[Ji,Jg,Ja,Jd,Jb,JF,Jf],[Ji,Jg,Ja,Jd,Jb,J8,Jl],[Ji,Jg,Ja,Jd,Jb,Jj,Jl],[Ji,Jg,Ja,Jd,Jb,Xw,Jf],[Ji,Jg,Ja,Jd,Jb,Jk,Jl],[Ji,Jg,Ja,Jd,Jb,JS,Jf],[Ji,Jg,Ja,Jd,Kv,Jk,Jf],[Ji,Jg,Ja,Jd,JB,Jc,Jf],[Ji,Jg,Ja,Jd,Jm,Jk,Jf],[Ji,Jg,Ja,KI,Jb,Jc,Jl],[Ji,Jg,Ja,Jb,Jy,Jc,Jl],[Ji,Jg,Ks,Jd,Jb,Jc,Jf],[Ji,Jg,Qm,Jd,Jb,Jc,Jf],[Ji,V6,Ja,Jd,Jb,J6,Jf],[Ji,XW,Ja,Jd,Jb,J8,Jf],[Ji,Vu,Ja,Jd,Jb,KF,Jf],[Ji,JG,Ja,Kl,Jd,Jb,Jf],[Ji,Je,X7,Jd,Jb,KF,Jf],[Ji,Je,JR,Kl,Jd,Jb,Jf],[Ji,Je,Kd,Jd,J5,Jb,Jc],[Ji,Je,Ja,KR,Jd,Jb,Jk],[Ji,Je,Ja,JH,Jd,Jb,JF],[Ji,Je,Ja,K1,Jd,Jb,Jf],[Ji,Je,Ja,Jd,Z6,Jb,Jf],[Ji,Je,Ja,Jd,Qq,Jb,Jf],[Ji,Je,Ja,Jd,Jb,Xi,Jk],[Ji,Je,Ja,Jd,Jb,Qr],[Ji,Je,Ja,Jd,Jb,KV,Jk],[Ji,Je,Ja,Jd,Jb,JJ,Jk],[Ji,Je,Ja,K7,Jb,J6,Jf],[Ji,Je,Ja,Jv,Jb,J6,Jf],[Ji,Je,Ja,Jb,VI,Jc,Jl],[Ji,Je,Ja,Jb,JB,Jc,Jl],[Ji,Je,Ja,Jb,Jy,Jk,Jl],[Ji,QY,Ja,Jd,Jb,Jk,Jf],[Ji,K0,Ja,Jd,Jb,Jj,Jf],[Ji,QZ,Ja,Jd,Jb,Jc,Jl],[Ji,Ja,Kk,Jd,Jb,J8,Jf],[YM,Jg,Ja,Jd,Jb,Jc,Jl],[Vl,Jh,Jg,Ja,Jd,Jb,Jc],[Vl,Jh,Je,Ja,Jd,Jb,Jk],[Vl,Jg,Ja,Jd,Jb,Jc,Jf],[0x0000d5c00000d5c0,Jg,Ja,Jd,Jb,Jc,Jf],[Qf,Jh,Jg,Ja,Jd,Jb,Jc],[Qf,Jp,Jg,Ja,Jd,Jb,Jf],[Qf,Jg,Ja,Qn,Jd,Jb,Jc],[Qf,Jg,Ja,Jd,Jb,Jc,Jl],[Qf,Jg,Ja,Jd,Jb,Jj,Jf],[YQ,Jh,Je,Ja,Jd,Jb,Jc],[YQ,Je,Ja,KB,Jd,Jb,Jc],[0x0000f0c0ffccffcc,Je,Ja,Jd,Jb,Jc],[JP,Jg,Jn,Ja,Jv,Jb,Jf],[VV,Js,Jg,Ja,Jb,Jc,Jf],[VV,Jg,Jn,Ja,Jd,Jb,Jf],[JU,Jq,Je,Ja,Jd,Jb,Jf],[JU,Jp,Jg,Ja,Jd,Jb,Jf],[JU,Jg,Jn,Ja,Jd,Jb,Jf],[JU,Jg,Ja,Ks,Jd,Jb,Jf],[JU,Jg,Ja,Jd,Jb,Jj,Jf],[JU,Je,Ja,Jd,Jb,Jx,Jf],[JU,Je,Ja,Jd,Jx,Jf],[Jo,Jq,Jh,Je,Ja,Jd,Jc],[Jo,Je,Ja,Jd,KE,Jc],[VW,Jg,Ja,Jd,Jb,Jc,Jf],[VW,Zy,Ja,Jd,Jb,Jc,Jf],[VX,Jg,Ja,Jd,Jb,Jc,Jf],[VX,Zz,Ja,Jd,Jb,Jc,Jf],[0x0000ffc00000ffcc,Jh,Je,Ja,Jd,Jb,Jc],[JE,Jh,Jg,Ja,Jd,Jb,Jc],[JE,Jh,Je,Ja,Jd,Jb,JF],[JE,Jp,Jg,Ja,Jd,Jb,Jf],[JE,JA,Je,Jd,Jb,Jf],[JE,Jg,Ja,Jd,Jb,JJ,Jc],[JE,Jg,Ja,Jd,Jb,Jc,Jl],[JE,Jg,Ja,Jd,Jb,Jj,Jf],[JE,Je,Ja,Kt,Jb,Jf],[JE,Je,Ja,Jb,Jy,Jc,Jl],[JE,Je,Ks,Jd,Jb,Jf],[JE,Vz,Ja,Jd,Jb,Jc,Jf],[Ko,Js,Jg,Ja,Jb,Jc,Jf],[Ko,Jg,Jn,Ja,Jd,Jb,Jf],[Ko,Je,Ja,Jd,Jx,Jf],[KW,Jq,Je,Ja,Jd,Jb,Jf],[KW,Jp,Jg,Ja,Jd,Jb,Jf],[KW,Jg,Ja,Jd,Jb,Jj,Jf],[J3,JO,Jg,Ja,Jd,Jb,Jc],[J3,Jg,Jn,Ja,Jd,Jb,Jf],[J3,Jg,Jn,Ja,Jd,Jb,Jl],[J3,Je,Jn,Ja,Jd,J5,Jb],[0x00330000ffffffcc,Je,Ja,Jd,Jb,Jc],[0x00330033ffccffcc,Je,Ja,Jd,Jb,Jc],[YV,Kc,Je,Ja,Jd,Jb,Jf],[0x003300ff003000f0,J0,Je,Ja,Jd,Jb,Jc],[0x0033ffcc0033ffcc,Je,Ja,Jd,Jb,Jf],[0x003c003c003c003c,XT,Je,Ja,Jb,Jc,Jf],[0x003f003f00300030,Jh,Qi,Je,Ja,Jb,Jc],[0x00c000c0ffccffcc,Je,Ja,Jd,Jb,Jc],[0x00cc0000ffccffcc,Je,Ja,Jd,Jb,Jc],[Jr,Jz,Jg,Ja,Jc,Jl],[Jr,Jh,Jp,Je,Jv,Jb,Jc],[Jr,Jg,Ja,J1,Jd,Jc,Jf],[Jr,Je,Ja,Jd,KE,Jc],[Jz,Jg,JR,Ja,Jd,Jc,Jf],[Jz,Jg,Ja,Jd,Jc,JD,Jf],[Jz,Jg,Ja,Jb,Jc,Jj,Jl],[Jz,Jg,Ja,Jc,Jk,Jl],[Jz,Je,V9,Ja,Jb,Jc,Jl],[Jz,Je,JR,Ja,Jb,Jc,Jl],[Jz,Je,Kd,Jb,Jc,Jj,Jl],[Jz,Je,Ja,Jb,KE,Jc],[Jz,Je,Ja,Jb,Jc,JD,Jl],[Jz,Je,Ja,Jb,Jc,QG,Jl],[Jz,Je,Ja,Jb,Jc,Ve,Jl],[QK,Jg,Ja,Jd,KJ,Jc,Jf],[QK,Jg,Ja,Jd,Jc,Jf],[KN,Jp,Jg,Ja,Jd,Jc,Jf],[KN,Jg,Jn,Ja,Jd,Jc,Jf],[KN,Jg,Ja,Jd,Jc,Jj,Jf],[0x00ff0000ffffffcc,Je,Ja,Jd,Jb,Jc],[Vq,Je,Ja,JL,Jd,Jb,Jc],[Y2,Je,Ja,Jd,Jb,Jc,JK],[Jq,Y5,Je,Ja,Jd,Jc,Jf],[Jq,Kq,Jg,Ja,Jd,Jc,Jf],[Jq,KZ,Jg,Ja,Jd,Jc,Jf],[Jq,KZ,Je,Ja,Jb,Jc,Jl],[Jq,Jh,Jg,Ja,Jd,Jc],[Jq,Jh,Jg,Ja,Jd,Jc,Jj],[Jq,Jh,Je,Jn,Ja,Jd,Jb],[Jq,Jh,Je,Ja,Jv,Jb,Jc],[Jq,Kc,Je,Ja,Jd,Jb,Jf],[Jq,Jg,Jn,Ja,Jd,Jb,Jf],[Jq,Jg,Jn,Ja,Jd,Jj,Jf],[Jq,Jg,Jn,Ja,Jd,Jf],[Jq,Jg,Ja,J1,Jd,Jc,Jf],[Jq,Jg,Ja,VG,Jd,Jc,Jf],[Jq,Jg,Ja,Jd,Jv,Jc,Jf],[Jq,Jg,Ja,Jd,Jc,JD,Jf],[Jq,Jg,Ja,Jd,Jc,Vd,Jf],[Jq,Jg,Ja,Jd,Jc,Jj,Jl],[Jq,Jg,Ja,Jd,Jc,Ki,Jf],[Jq,Jg,Ja,Jd,Jc,Vf,Jf],[Jq,Jg,Ja,Jd,Jc,Jf,JK],[Jq,Jg,Ja,Jd,Jc,Jf,Jl],[Jq,Jg,Ja,Jd,Jc,Jf,Kf],[Jq,Jg,Ja,Jd,Jc,Jf,Vi],[Jq,Jg,Ja,Jd,Jc,Jl],[Jq,JQ,Ja,Jd,Jc,Jf],[Jq,JG,Ja,Jd,Jc,Jf],[Jq,Vv,Ja,Jd,Jc,Jf],[Jq,V7,Ja,Jd,Jc,Jj,Jf],[Jq,V7,Ja,Jd,Jc,Jf],[Jq,Je,Jn,Ja,Jd,Jb,Jl],[Jq,Je,Jn,Jd,Jv,Jb,Jf],[Jq,Je,Jn,Jd,Jb,Jf,JK],[Jq,Je,Ja,Jd,J5,Jc,Jl],[Jq,Je,Ja,Jd,JT,Jf],[Jq,Je,Ja,KU,Jb,Jc,Jf],[Jq,K0,Jn,Ja,Jd,Jb,Jf],[0x00ff00cc0fff0ccc,Je,Ja,Jd,Jb,Jc,Jl],[XH,Je,Ja,Jd,Jb,Jc,Kf],[Y3,Jg,Ja,Jd,Jc,Jj,Jf],[Ka,JO,Je,Jd,Jb,Jc,Jj],[Ka,J0,Je,Ja,Jd,Jb,Jc],[Ka,Je,Ja,Jd,Jb,Jc,Qa],[Y4,Jg,Ja,Jd,Jc,Jj,Jf],[Y5,Je,Ja,Jd,Jc,Jf],[Y7,J0,Je,Ja,Jb,Jc],[Y8,Jh,Jg,Ja,Jd,Jb,Jc],[KZ,Jg,Ja,Jb,Jc,Jj,Jl],[0x0f0f0d0c0f0f0d0c,Jg,Ja,Jb,Jc,Jj,Jf],[Ky,Jh,JA,Je,Ja,Jb,Jc],[Ky,Jh,Je,Jn,Ja,Jb,Jk],[QL,Jg,Ja,Jb,Jc,Jj,Jf],[Jh,QN,Jg,Ja,Jd,Jb,Jc],[Jh,Js,Jg,JI,Ja,Jb,Jc],[Jh,Js,Jg,Ja,JL,Jb,Jc],[Jh,Js,Jg,Ja,JH,Jc],[Jh,Js,Jg,Ja,Jb,Jc,JF],[Jh,Js,Jg,Ja,Jb,Jc,Jj],[Jh,Js,Jg,Ja,JB,Jc],[Jh,Js,Qx,Ja,Jb,Jc],[Jh,Js,JQ,Ja,Jb,Jc],[Jh,Js,JG,Ja,Jb,Jc],[Jh,Js,Je,J9,Jb,Jc,Jj],[Jh,Js,Je,Ja,KB,Jb,Jc],[Jh,Js,Je,Ja,KH,Jb,Jc],[Jh,Js,Je,Ja,K1,Jb,Jc],[Jh,Js,Je,Ja,Jb,Jc,JD],[Jh,Js,Je,Ja,Jb,Jc,Qu],[Jh,Js,Je,Ja,Jb,Jc,QF],[Jh,Js,Je,Ja,Jb,Jc,VP],[Jh,Js,Je,Ja,Jb,JT],[Jh,Js,J4,Ja,Jb,Jc],[Jh,QP,Je,Ja,Jb,Jc],[Jh,Jp,Jg,JI,Jd,Jb,Jc],[Jh,Jp,Jg,Ja,JH,Jd,Jc],[Jh,Jp,Jg,Ja,Jd,JB,Jc],[Jh,Jp,Jg,Ja,Jv,Jb,Jc],[Jh,Jp,Jg,Ja,Jb,Jc,Jl],[Jh,Jp,Jg,JL,Jd,Jb,Jc],[Jh,Jp,Qx,Ja,Jd,Jb,Jc],[Jh,Jp,J4,Ja,Jd,Jb,Jc],[Jh,V5,Jg,Ja,Jd,Jb,Jc],[Jh,Kz,Jg,Ja,Jd,Jb,Jc],[Jh,JA,Jg,Ja,Jd,Jb,Jc],[Jh,JA,JG,Ja,Jd,Jb,Jc],[Jh,JA,Je,JI,Jd,Jb,Jc],[Jh,JO,Jg,Ja,Jb,Jc],[Jh,JO,Je,Jb,Jc,Jj],[Jh,Kc,Je,Ja,Jd,Jb],[Jh,XQ,Je,Ja,Jd,Jb,Jk],[Jh,J0,Je,Ja,Jb,Jc],[Jh,KQ,Je,Ja,Jd,Jc],[Jh,Zr,Je,Ja,Jd,Jb,Jc],[Jh,QT,Jg,Ja,Jd,Jb,Jc],[Jh,0x3f3f3f0033333300,Je,Ja,Jd,Jb,Jc],[Jh,0x3f3f3f0f33333300,Je,Ja,Jd,Jb,Jc],[Jh,Qi,Jg,Ja,Jb,Jc],[Jh,Qi,Je,Ja,Jb,Jm,Jc],[Jh,XU,Jg,Ja,Jd,Jb,Jc],[Jh,Jg,JI,Jn,Jd,Jb,Jc],[Jh,Jg,QA,Ja,Jd,Jb,Jc],[Jh,Jg,Jn,Ja,JH,Jd,Jc],[Jh,Jg,Jn,Ja,Jd,Jb,JF],[Jh,Jg,Jn,Ja,Jd,Jb,J8],[Jh,Jg,Jn,Ja,Jd,Jb,Jj],[Jh,Jg,Jn,Ja,Jd,Jb,Jk],[Jh,Jg,Jn,Ja,Jd,JB,Jc],[Jh,Jg,Jn,Ja,Jv,Jb,Jc],[Jh,Jg,Jn,Ja,Jb,Jc,Jl],[Jh,Jg,Jn,JL,Jd,Jb,Jc],[Jh,Jg,Xa,Ja,Jd,Jb,Jc],[Jh,Jg,Q1,Ja,Jd,Jb,Jc],[Jh,Jg,JR,Ja,Jd,Jb,Jc],[Jh,Jg,Ja,J1,Jd,Jb,Jc],[Jh,Jg,Ja,J2,Jd,Jb,Jc],[Jh,Jg,Ja,VG,Jd,Jb,Jc],[Jh,Jg,Ja,JH,Jd,Jc,Jj],[Jh,Jg,Ja,KH,Jd,Jb,Jc],[Jh,Jg,Ja,Jd,Jag,Jb,Jc],[Jh,Jg,Ja,Jd,JX,Jc,Jj],[Jh,Jg,Ja,Jd,Jb,Jc,JD],[Jh,Jg,Ja,Jd,Jb,Jc,Vd],[Jh,Jg,Ja,Jd,Jb,Jc,Qu],[Jh,Jg,Ja,Jd,Jb,Jc,VO],[Jh,Jg,Ja,Jd,JB,Jc,Jj],[Jh,Jg,Ja,Jd,Jx,Jc],[Jh,Jg,Ja,Jv,Jb,Jc,Jj],[Jh,Jg,Ja,Jb,Jc,Jj,Jl],[Jh,Qx,Jn,Ja,Jd,Jb,Jc],[Jh,Qx,Ja,Jd,Jb,Jc,Jj],[Jh,K5,Ja,Jd,Jx,Jc],[Jh,JG,Jn,Ja,Jd,Jb,Jk],[Jh,JG,JR,Ja,Jd,Jb,Jc],[Jh,JG,Ja,Kl,Jb,Jc],[Jh,JG,Ja,Jd,Jb,Jc,Jj],[Jh,Je,JI,Jn,Jd,Jb,Jk],[Jh,Je,JI,J1,Jd,Jb,Jc],[Jh,Je,ZK,Ja,Jd,Jb,Jc],[Jh,Je,ZL,Ja,Jd,Jb,Jc],[Jh,Je,Jn,Ja,K1,Jd,Jb],[Jh,Je,Jn,Ja,Jd,Jb,VP],[Jh,Je,Jn,Ja,Jd,Jb,QH],[Jh,Je,Jn,Ja,Jv,Jb,Jk],[Jh,Je,Jn,JL,Jd,Jb,Jk],[Jh,Je,Jn,Jv,Jb,Jj],[Jh,Je,VB,Jd,Jb,Jc,Jj],[Jh,Je,JR,Ja,Kl,Jb,Jc],[Jh,Je,JR,Jd,Jb,Jc,Jj],[Jh,Je,Ja,Ya,Jd,Jc,Jk],[Jh,Je,Ja,ZU,Jb,Jc],[Jh,Je,Ja,Q4,Jb,Jc,JD],[Jh,Je,Ja,Q5,Jd,Jb,JD],[Jh,Je,Ja,Z0,Jd,Jb,Jc],[Jh,Je,Ja,Z1,Jb,JT],[Jh,Je,Ja,Jd,0xf0fc00ccffff00cc,Jb,Jc],[Jh,Je,Ja,Jd,Jb,Jav,Jc],[Jh,Je,Ja,Jd,Jb,Jc,0xffff00c0ffff00cc],[Jh,Je,Ja,Jd,Jb,Jc,0xffff00cfffff00cc],[Jh,Je,Ja,Jd,Jb,Jc,0xffff0cccffff00cc],[Jh,Je,Ja,Jd,Jb,Jc,0xffff0fcfffff00cc],[Jh,Je,Ja,Jd,Jb,JD,JF],[Jh,Je,Ja,Xf,Jb,Jc,JD],[Jh,Je,Ja,Jaf,Jb,Jc],[Jh,Je,Ja,Qq,Jb,Jc],[Jh,Je,Ja,Qq,Jb,Jc,Jk],[Jh,Je,Ja,QC,Jb,Jc,Jk],[Jh,Je,Ja,Jv,Jb,Kn,Jc],[Jh,Je,Ja,Jv,Jb,Jx,Jc],[Jh,Je,Ja,Jv,Jb,Jc,JD],[Jh,Je,Ja,Jv,Jx,Jc],[Jh,Je,Ja,Jb,Yr,Jc],[Jh,Je,Ja,Jb,Jc,Qa],[Jh,Je,Ja,Jb,Jc,Yy],[Jh,Je,Ja,Jx,Jc,Jl],[Jh,J4,Ja,Q4,Jb,Jc],[Jh,J4,Ja,Jd,Jb,Q9,Jc],[Jh,J4,Ja,Jd,Jb,Jc,JD],[Jh,J4,Ja,Jd,Jb,Jc,Jj],[Jh,K0,Ja,Jd,Jb,Jc,Jj],[Jh,Ja,K6,Jd,Jb,Jc],[Za,Je,Ja,Jb,Jc,Jf],[Zc,Je,Ja,Jb,Jc,Jf],[Zd,Jg,Ja,Jd,Jb,Jc,Jj],[QN,Jg,Ja,Jd,Jb,Jc,Jf],[QN,Je,Ja,Jd,Jb,JB,Jc],[0x0f0fff3f00000000,Je,Ja,Jd,Jb,Jc,JD],[0x0f3c0f3c0f3c0f3c,Je,Ja,Jb,Jc,Jf],[Ze,Je,Ja,Jd,Jb,Jc,JD],[XK,Je,Ja,Jd,Jb,Jc,JF],[KO,Jg,Ja,Jd,Jb,Jc],[KO,Je,0xc000c0c0cc00cccc,Ja,Jd,Jb,Jc],[KO,Je,JI,Ja,Jd,Jb,Jc],[KO,Je,Ja,Jv,Jb,Jc],[0x1100313011003130,Jg,Ja,Jd,Jb,Jc,Jf],[Zf,Je,Ja,J2,Jd,Jb,Jc],[Js,Jg,Ja,Jb,Jc,Xr,Jf],[Js,Jg,Ja,Jb,Jc,JF,Jf],[Js,Jg,Ja,JB,Jc,Jf],[Js,Je,JI,Ja,JH,Jb,Jc],[Js,Je,Ja,Xd,Jb,Jc],[Js,Je,Ja,JL,Jb,JB,Jc],[Js,Je,Ja,JH,Jb,Jc,JF],[Js,Je,Ja,KB,Jb,Jc],[Js,Je,Ja,Jb,QE,Jc,Jf],[Zg,JG,Ja,Jb,Jc,Jf],[Kb,JY,Jg,Ja,Jb,Jc,Jf],[Kb,Jg,Ja,Jb,Jc,Jf,JK],[Kb,JQ,Ja,Jb,Jc,Jf],[Kb,Qy,Ja,Jb,Jc,Jf],[Kb,Je,Ja,Jb,JJ,Jc],[Kb,Je,Ja,Jb,JT,Jf],[Kb,Qz,Ja,Jb,Jc,Jf],[QP,Jg,Ja,Jd,Jb,Jc,Jf],[QP,Je,Ja,Jd,Jb,Jk,Jf],[Zi,Jg,Ja,Jd,Jb,Jc,Jf],[XM,Jg,Jd,Jb,Jc,Jj,Jf],[Zj,Jg,Ja,Jd,Jb,Jc,Jf],[V4,Jg,Ja,Jd,Jb,Jc,Jf],[V4,V6,Ja,Jd,Jb,Jc,Jf],[0x330033ff00000000,Je,Ja,Ya,Jd,Jc,Jk],[Zk,Kc,Je,Ja,Jd,Jb,Jf],[0x3300ff003000f000,J0,Je,Ja,Jd,Jb,Jc],[Zl,Je,Ja,Jd,Jk,Jf],[Qh,Jg,Ja,Jd,Jb,Jc,Jf],[Qh,Vu,Ja,Jd,Jb,Jc,Jf],[KP,Jg,Jd,Jb,Jc,Jj,Jf],[KP,Je,Jd,Jb,Jc,JD,Jf],[0x3330fff03030f0f0,Je,Ja,Jb,Jc,Jf],[QQ,Jg,Ja,Jd,Jb,Jc,Jf],[QQ,Je,Ja,Jd,Jb,Jk,Jf],[QQ,Je,Ja,Jb,Jc,Jl],[Jp,Jg,JI,Jd,Jb,Jc,Jf],[Jp,Jg,Ja,Qn,Jd,Jb,Jc],[Jp,Jg,Ja,Jd,Jb,JJ,Jc],[Jp,Jg,Ja,Jd,Jb,Qt,Jf],[Jp,Jg,Ja,Jd,JB,Jc,Jf],[Jp,Jg,Ja,KU,Jb,Jc,Jf],[Jp,Jg,Ja,KI,Jb,Jc,Jl],[Jp,Jg,Ja,Jb,Jy,Jc,Jl],[Jp,Jg,JL,Jd,Jb,Jc,Jf],[Jp,Je,JI,JH,Jd,Jb,Jc],[Jp,Je,Ja,Xd,Jd,Jb,Jc],[Jp,Je,Ja,Jd,Yo,Jb,Jc],[Jp,Je,Ja,Jb,JB,Jc,Jl],[Jp,Je,JL,Jd,Jb,JB,Jc],[Jp,QZ,Ja,Jd,Jb,Jc,Jl],[Zm,Jg,Ja,Jd,Jb,Jc,Jf],[V5,Jg,Ja,Jd,Jb,Jc,Jf],[Kz,Jg,Jn,Ja,Jd,Jb,Jf],[Kz,Jg,Ja,Jd,Jb,Jc,Jl],[Kz,Jg,Jd,Jb,Jc,Jj,Jf],[JA,QS,Je,Jd,Jb,Jf],[JA,Jg,Jn,Ja,Jd,Jb,Jf],[JA,Jg,Ja,Jd,Jb,Jc,Jl],[JA,Jg,Jd,Jb,Jc,Jj,Jf],[JA,Je,Ja,Jb,Jy,Jc,Jl],[JA,QY,Ja,Jd,Jb,Jc,Jf],[JY,Jg,Ja,Jd,Jb,Jc,VK],[JO,Jg,Kd,Ja,Jd,Jb,Jc],[JO,Jg,Jd,Jb,Jc,Jj,Jf],[JO,Jg,Jd,Jb,Jc,Jj,Jl],[JO,Je,Ja,Jb,VI,Jc],[JO,Je,Ja,Jb,JB,Jc],[QR,Jg,Jd,Jb,Jc,Jj,Jf],[Zo,Jg,Ja,Jd,Jb,Jc],[0x333333cc333333cc,Je,Jd,Jb,Jc,Jf],[XO,Je,Ja,Jd,Jb,Jc],[Kc,Jg,Ja,Jd,Jb,Jj,Jf],[Kc,Jg,Ja,Jd,Jb,Jf],[Kc,Je,Ja,Jd,JX,Jb,Jf],[Kc,Je,Ja,Jd,Jb,Jl],[QS,Je,Ja,Jd,Jb,Jf],[Zp,Jg,Ja,Jd,Jb,Jc,Jf],[J0,Jg,Ja,Jd,Jb,Jc],[J0,Jg,Ja,Jd,Jb,Jc,Jf],[J0,Jg,Ja,Jd,Jb,Jc,Jl],[J0,Je,Ja,Jd,J5,Jb,Jc],[J0,Je,Ja,Jb,Jy,Jc],[Zq,KQ,Je,Ja,Jd,Jm,Jc],[Zq,KQ,Je,Ja,Jd,Jc],[KQ,Je,Ja,Jd,JJ,Jc],[KQ,Je,Ja,Jd,Jc,Jl],[XT,Jg,Ja,Jb,Jc,Jf],[Zs,Jg,Ja,Jd,Jb,Jc,Jf],[QT,Jg,Ja,Jd,Jb,Jc,Jf],[QT,Je,Ja,JH,Jd,Jb,Jc],[QU,Jg,Ja,Jd,Jb,Jc,Jj],[Qi,Je,Ja,JL,Jb,Jc],[Qi,Je,Ja,Jb,JB,Jc],[XU,Jg,Ja,Jd,Jb,Jc,Jl],[Jg,XX,Jn,Ja,Jd,Jb,Jf],[Jg,Zx,Ja,Jd,Jb,Jc],[Jg,XZ,Ja,Jd,Jb,Jc,Jj],[Jg,QW,Ja,Jb,Jc,Jj,Jl],[Jg,V8,Jn,Ja,Jd,Jb,Jf],[Jg,ZH,Ja,Jd,Jb,Jc],[Jg,JI,Ja,JL,Jd,Jb,Jc],[Jg,JI,Ja,JH,Jd,Jc],[Jg,ZM,Jd,Jb,Jc,Jj,Jf],[Jg,0xc4c0f5f0c4c0f5f0,Ja,Jd,Jb,Jc,Jf],[Jg,QA,Ja,Jd,Jb,Jc,Jl],[Jg,QB,Jd,Jb,Jc,Jj,Jf],[Jg,ZP,Ja,Jd,Jb,Jc,Jf],[Jg,Jn,Ja,Ks,Jd,Jb,Jf],[Jg,Jn,Ja,Qn,Jd,Jb,Jc],[Jg,Jn,Ja,Jd,JX,Jj,Jf],[Jg,Jn,Ja,Jd,Jb,J6,Jf],[Jg,Jn,Ja,Jd,Jb,JJ,Jc],[Jg,Jn,Ja,Jd,Jb,JF,Jf],[Jg,Jn,Ja,Jd,Jb,J8,Jl],[Jg,Jn,Ja,Jd,Jb,Jj,Jl],[Jg,Jn,Ja,Jd,Jb,Xw,Jf],[Jg,Jn,Ja,Jd,Jb,Jk,Jl],[Jg,Jn,Ja,Jd,Jb,JS,Jf],[Jg,Jn,Ja,Jd,JB,Jc,Jf],[Jg,Jn,Ja,Jd,Jm,Jk,Jf],[Jg,Jn,Ja,KI,Jb,Jc,Jl],[Jg,Jn,Ja,Jb,Jy,Jc,Jl],[Jg,Jn,JL,Jd,Jb,Jc,Jf],[Jg,Jn,Jd,Jv,Jb,Jj,Jf],[Jg,Jn,Jd,Jb,Jj,Jf,JK],[Jg,V9,Ja,Jd,Jb,Jc,Jl],[Jg,Q0,Jd,Jb,Jc,Jj,Jf],[Jg,VC,Jd,Jb,Jc,Jj,Jf],[Jg,Q1,Ja,Jd,Jb,Jc,Jl],[Jg,Q1,Jd,Jb,Jc,Jj,Jf],[Jg,JR,Ja,Jd,Jb,Jc,Jl],[Jg,JR,Jd,Jb,Jc,Jj,Jf],[Jg,Kd,Jd,Jb,Jc,Jj,Jf],[Jg,Kd,Jd,Jb,Jc,Jj,Jl],[Jg,Q2,Jd,Jb,Jc,Jj,Jf],[Jg,Ja,0xccccfdfcccccfdfc,Jd,Jb,Jc,Jf],[Jg,Ja,ZT,Jd,Jb,Jc,Jf],[Jg,Ja,VD,Jd,Jb,Jc,Jf],[Jg,Ja,VD,Jd,Jb,Jc,Jl],[Jg,Ja,Xb,Jd,Jb,Jc,Jf],[Jg,Ja,Xb,Jd,Jb,Jc,Jl],[Jg,Ja,J1,Jd,Jb,Jc,Jl],[Jg,Ja,J2,Jd,Jb,Jc],[Jg,Ja,J2,Jd,Jb,Jc,Jf],[Jg,Ja,KR,Jd,Jb,Jc,Jj],[Jg,Ja,JL,Jd,Jb,Jc,JF],[Jg,Ja,JL,Jd,JB,Jc],[Jg,Ja,0xd0c0d0c0ddccddcc,Jd,Jb,Jc],[Jg,Ja,Yd,Qn,Jd,Jb,Jc],[Jg,Ja,Qn,Jd,Jb,Jc,Jj],[Jg,Ja,0xddccddccd0c0d0c0,Jd,Jb,Jc],[Jg,Ja,VG,Jd,Jb,Jc,Jl],[Jg,Ja,JH,Jd,Jc,JF],[Jg,Ja,KB,Jd,Jb,Jc],[Jg,Ja,KS,Jd,JX,Jc,Jf],[Jg,Ja,KS,Jb,Jc,Jj,Jl],[Jg,Ja,KS,Jb,Jc,Vf,Jf],[Jg,Ja,Z2,Jb,Jc,Jj,Jf],[Jg,Ja,KH,Jd,Jb,Jc,Jf],[Jg,Ja,0xf0f0d0c0f0f0d0c0,Jb,Jc,Jj,Jf],[Jg,Ja,Kt,Jb,Jc,Jj,Jf],[Jg,Ja,Q7,Jb,Jc,Jj,Jf],[Jg,Ja,Jd,0xf5f03130f5f03130,Jb,Jc,Jf],[Jg,Ja,Jd,Z9,Jb,Jc,Jf],[Jg,Ja,Jd,Jae,KJ,Jc,Jf],[Jg,Ja,Jd,Jv,Jx,Jc,Jf],[Jg,Ja,Jd,JX,Jc,Jj,Jl],[Jg,Ja,Jd,Jb,Qr,Jc],[Jg,Ja,Jd,Jb,KV,Jc,Jj],[Jg,Ja,Jd,Jb,KD,JJ,Jc],[Jg,Ja,Jd,Jb,JJ,Jc,Jj],[Jg,Ja,Jd,Jb,KE,Jc],[Jg,Ja,Jd,Jb,Yt,Jc,Jf],[Jg,Ja,Jd,Jb,QE,Jc,Jf],[Jg,Ja,Jd,Jb,Jc,JD,Jl],[Jg,Ja,Jd,Jb,Jc,K9,Jj],[Jg,Ja,Jd,Jb,Jc,0xffff3130ffff3130,Jf],[Jg,Ja,Jd,Jb,Jc,Yw,Jf],[Jg,Ja,Jd,Jb,Jc,JaK,Jf],[Jg,Ja,Jd,Jb,Jc,Qa,Jf],[Jg,Ja,Jd,Jb,Jc,Qa,Jl],[Jg,Ja,Jd,Jb,Jc,Xs,Jf],[Jg,Ja,Jd,Jb,Jc,Xs,Jl],[Jg,Ja,Jd,Jb,Jc,Vd,Jl],[Jg,Ja,Jd,Jb,Jc,Qu,Jf],[Jg,Ja,Jd,Jb,Jc,0xffffc4c0ffffc4c0,Jf],[Jg,Ja,Jd,Jb,Jc,JaN,Jf],[Jg,Ja,Jd,Jb,Jc,Xv,Vi],[Jg,Ja,Jd,Jb,Jc,JaO,Jf],[Jg,Ja,Jd,Jb,Jc,QG,Jf],[Jg,Ja,Jd,Jb,Jc,QG,Jl],[Jg,Ja,Jd,Jb,Jc,JaQ,Jl],[Jg,Ja,Jd,Jb,Jc,VN,JK],[Jg,Ja,Jd,Jb,Jc,Ve,Jf],[Jg,Ja,Jd,Jb,Jc,Ve,Jl],[Jg,Ja,Jd,Jb,Jc,Jj,JaR],[Jg,Ja,Jd,Jb,Jc,Jj,0xffffddcc00000000],[Jg,Ja,Jd,Jb,Jc,Jj,Vg],[Jg,Ja,Jd,Jb,Jc,Jj,JaW],[Jg,Ja,Jd,Jb,Jc,Jj,Qb],[Jg,Ja,Jd,Jb,Jc,Jj,Qc],[Jg,Ja,Jd,Jb,Jc,Jj,Qd],[Jg,Ja,Jd,Jb,Jc,Jj,YA],[Jg,Ja,Jd,Jb,Jc,Jj,Vh],[Jg,Ja,Jd,Jb,Jc,Jj,JaZ],[Jg,Ja,Jd,Jb,Jc,VO,Jf],[Jg,Ja,Jd,Jb,VM,Jj,Jf],[Jg,Ja,Jd,Jb,Qt,Jj,Jf],[Jg,Ja,Jd,Jao,Jc,Jj,Jf],[Jg,Ja,Jd,Jaq,Jc,Jj,Jf],[Jg,Ja,Jd,JB,Jc,Jj,Jf],[Jg,Ja,Jd,Jx,Jc,Jf,JK],[Jg,Ja,Jd,Jx,Jc,Jf,Jl],[Jg,Ja,Jd,Jx,Jc,Jl],[Jg,Ja,Jd,Jm,Jc,JD,Jf],[Jg,Ja,KU,Jb,Jc,Jj,Jf],[Jg,Ja,Z5,Jb,Jc,Jj,Jf],[Jg,Ja,KI,Jb,Jc,Jj,Jl],[Jg,Ja,Jv,Jb,Jc,Xu,Jf],[Jg,Ja,Jb,Jy,Jc,Jj,Jl],[Jg,Ja,JB,Jc,Jl],[Jg,Ks,Jd,Jb,Jc,Jj,Jf],[Jg,Qm,Jd,Jb,Jc,Jj,Jf],[V6,ZO,Ja,Jd,Jb,Jc,Jf],[K5,Ja,Jd,Jv,Jx,Jc,Jf],[K5,Ja,Jd,Jx,Jc,Jf,JK],[K5,Ja,Jd,Jx,Jc,Jf,Jl],[K5,Ja,Jd,Jx,Jc,Jl],[JQ,Ja,KB,Jd,Jb,Jc],[JQ,Ja,Kt,Jb,Jc,Jf],[JQ,Ja,Jd,Jb,KE,Jc],[JQ,Ja,Jd,Jx,Jc,Jf],[Vu,X7,Ja,Jd,Jb,Jc,Jf],[QV,Ja,Jd,Jx,Jc,Jf],[0x5554555055545550,Ja,Jd,Jx,Jc,Jf],[JG,Ja,Kt,Jb,Jc,Jf],[JG,Ja,Jd,QC,Jb,Jc,Jf],[Vv,Ja,Kt,Jb,Jc,Jf],[Qy,Ja,Jd,Jx,Jc,Jf],[0x5555555555445500,Ja,Jd,Jx,Jc,Jf],[XY,Ja,Jd,Jb,Q9,Jc,Jf],[XY,Ja,Jd,Jb,Jc,JD,Jf],[Je,JI,Jn,JH,Jd,Jb,Jc],[Je,JI,Ja,JH,Jd,VJ,Jc],[Je,JI,Ja,KB,Jd,Jb,Jc],[Je,JI,Ja,K1,Jd,Jb,Jc],[Je,JI,J1,Jd,Jb,Jc,Jf],[Je,ZK,Ja,Jd,Jb,Jc,Jf],[Je,ZL,Ja,Jd,Jb,Jc,Jf],[Je,J9,Ja,Jd,KE,Jc],[Je,QB,J1,Jd,Jb,Jc,Jf],[Je,Jn,Ja,JH,Jd,Jb,JF],[Je,Jn,Ja,K1,Jd,Jb,Jf],[Je,Jn,Ja,Jd,Qq,Jb,Jf],[Je,Jn,Ja,Jd,Jb,JJ,Jk],[Je,Jn,Ja,Jb,JB,Jc,Jl],[Je,Jn,Ja,Jb,Jy,Jk,Jl],[Je,Jn,JL,Jd,Jb,JB,Jc],[Je,Jn,JL,Jd,Jb,JF],[Je,Jn,JL,Jd,Jb,Jk,Jf],[Je,V9,Ja,Jd,J5,Jb,Jc],[Je,0xcccc0000ffccffcc,Ja,Jd,Jb,Jc],[Je,Xa,Ja,JH,Jd,Jb,Jc],[Je,JR,Jd,QC,Jb,Jc,Jf],[Je,Kd,Jd,J5,Jb,Jc,Jj],[Je,Q2,Jd,Jb,Vb,Jc],[Je,Ja,VD,Jd,J5,Jb,Jc],[Je,Ja,0xccffccc0ccffccc0,Jd,Jb,Jc,Jf],[Je,Ja,J1,Jb,Jy,Jc,Jl],[Je,Ja,Xd,Jd,Jb,Jc,Jj],[Je,Ja,J2,JH,Jd,Jb,Jc],[Je,Ja,J2,Jd,Jb,JB,Jc],[Je,Ja,J2,Jd,Jb,Xm,Jc],[Je,Ja,J2,Jv,Jb,Jc],[Je,Ja,J2,Jb,Jc,Jl],[Je,Ja,J2,Jb,Jc,XB],[Je,Ja,Q3,Jd,Jb,Jc],[Je,Ja,Q3,Jd,Jb,Jc,Jk],[Je,Ja,KR,Jd,Jb,Jc,JD],[Je,Ja,JL,Jd,Jb,VJ,Jc],[Je,Ja,JL,Jd,Jb,Jc,QH],[Je,Ja,JH,KH,Jd,Jb,Jc],[Je,Ja,JH,Jd,Jb,Jc,Qu],[Je,Ja,0xf000f0c0ff00ffcc,Jd,Jb,Jc],[Je,Ja,0xf0c00000ffccffcc,Jd,Jb,Jc],[Je,Ja,Ke,Z4,Jb,Jc],[Je,Ja,Ke,Jb,JaG,Jc],[Je,Ja,KB,Jd,Jb,Jc],[Je,Ja,KB,Jd,Jb,Jc,JF],[Je,Ja,KB,Jv,Jb,Jc],[Je,Ja,Z0,Jd,Jb,Jc,Jf],[Je,Ja,KS,JX,Jb,Jc,Jl],[Je,Ja,KH,Jd,Jb,Jc,JF],[Je,Ja,KH,Jb,Jc,Jl],[Je,Ja,K1,Jd,Jb,Jc,JF],[Je,Ja,Kt,Jb,JJ,Jc],[Je,Ja,Kt,Jb,Jc,Vg],[Je,Ja,Kt,Jb,JT,Jf],[Je,Ja,0xf0f0f0c0ffffffcc,Jd,Jb,Jc],[Je,Ja,Jd,0xfcccfc00fcccfc00,Jx,Jc,Jf],[Je,Ja,Jd,0xff0000ccff0000cc,Jb,JD,Jf],[Je,Ja,Jd,JX,Xn,Jc,Jf],[Je,Ja,Jd,0xff00ccc0ff00ccc0,Jb,Jc,Jf],[Je,Ja,Jd,Jam,Jb,Jc,Jf],[Je,Ja,Jd,Yo,Jb,Jc,Jj],[Je,Ja,Jd,J5,Jb,Jc,QG],[Je,Ja,Jd,J5,Jb,Jc,Ve],[Je,Ja,Jd,J5,Jx,Jc,Jl],[Je,Ja,Jd,Jb,Jap,Jc,Jf],[Je,Ja,Jd,Jb,Jap,Jc,Jl],[Je,Ja,Jd,Jb,0xff00ffccf000f0c0,Jc],[Je,Ja,Jd,Jb,J6,Yw,Jf],[Je,Ja,Jd,Jb,KV,Jc,JD],[Je,Ja,Jd,Jb,Xl,Jc,Jf],[Je,Ja,Jd,Jb,Xl,Jc,Jl],[Je,Ja,Jd,Jb,JaB,Jc,Jl],[Je,Ja,Jd,Jb,JJ,Jc,JD],[Je,Ja,Jd,Jb,0xffccffcc0000f0c0,Jc],[Je,Ja,Jd,Jb,0xffccffcc00c000c0,Jc],[Je,Ja,Jd,Jb,0xffccffcc00cc0000,Jc],[Je,Ja,Jd,Jb,0xffccffcccccc0000,Jc],[Je,Ja,Jd,Jb,0xffccffccf0c00000,Jc],[Je,Ja,Jd,Jb,KE,Jc],[Je,Ja,Jd,Jb,Yt,Jk,Jf],[Je,Ja,Jd,Jb,Jc,0xffffffcc00330000],[Je,Ja,Jd,Jb,Jc,0xffffffcc00ff0000],[Je,Ja,Jd,Jb,Jc,0xffffffccf0f0f0c0],[Je,Ja,Jd,JaA,Jk,Jf],[Je,Ja,Jd,Xl,Jx,Jc,Jf],[Je,Ja,Jd,Xl,Jx,Jc,Jl],[Je,Ja,Jd,Jx,JJ,Jc],[Je,Ja,Jd,Jx,JT,Jf],[Je,Ja,Jd,KE,Jc,Jk],[Je,Ja,Jb,Qr,Jy,Jc],[Je,Ja,Jb,VI,Jc,Jj,Jl],[Je,Ja,Jb,JB,Jc,Jj,Jl],[Je,Ja,Jb,0xff30fff03030f0f0,Jc,Jf],[Je,Ja,Jb,KE,Jy,Jc],[Je,Ja,Jb,QE,Jc,Jj,Jl],[Je,Ja,Jb,QE,Jc,Jl],[Je,Ja,Jb,Xn,Jc,Jj,Jl],[Je,Ja,Jb,Jy,Jc,JD,Jl],[Je,Ja,Jx,Vc,Jc,Jf],[Je,Ja,Jx,Jy,Jc,Jl],[Je,Ja,Jx,0xfffcfff0f0f0f0f0,Jc,Jf],[Je,Ja,Jx,JaF,Jc,Jl],[0xaabbaaffaaaaaaaa,Ja,Jd,Jx,Jc,Jf],[Vz,Ja,Jd,Jb,KD,Jc,Jf],[Vz,Ja,Jd,Jb,JJ,Jc],[J4,Ja,Jd,KJ,Jb,Jc,Jf],[0xaafeaaeeaafeaaee,Ja,Jd,KJ,Jb,Jc,Jf],[QY,JR,Ja,Jd,Jb,Jc,Jf],[K0,Jn,Ja,Jd,Jb,Jj,Jf],[K0,Ja,Jd,Jb,Jc,Jj,Jl],[Qz,Ja,Jd,Jx,Jc,Jf],[QZ,Jn,Ja,Jd,Jb,Jc,Jl],[QZ,Ja,Jd,Jb,Jc,Jj,Jl],[Jn,Ja,Kk,Jd,Jb,J8,Jf],[Ja,K6,Jd,Jv,Jb,Jc,Jf],[Ja,K6,Jd,Jb,Jc,Jf,JK],[Ja,K6,Jd,Jb,Jc,Jf,Jl],[Ja,K6,Jd,Jb,Jc,Jl],[Ja,Kk,Jd,Jb,Jc,Vd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 141) (nx := stop_x_5) (decHints stop_P 1558 [0x03040d357f41f2df,0x1303030304030303,0x4a6fd0f01303cd0a,0x3cd661df03030303,0x6841df160f060f30,0x16dd341df286138b,0x0df0ed6f31df1dd0,0x9d19d7d0df309d5d,0xd2f3d0df89f17fad,0x52f2da80df6d1d9f,0x8d0d7d16d7da80df,0x0d26441df26731df,0x5f73f63f62f62f10,0x2f172f70f7a0df8a,0x280fc71df645f286,0x91fd80df60f055f1,0xd0df06d7c71f91f0,0x8be2f30c5f7c70f2,0x2f030380fe2f83f0,0x82fc31df81f182f7,0xf1507f1a31df181f,0xdf117f931df01005,0x127f670df115f670,0xcfc9f16fa7f451df,0xfb2f12f71f25ffcf,0xf2fc270f35f97f37,0xf2a2f8d251df2172,0xf80f81a2f35f241d,0x30137f470df2dd80,0x8b0da1ffc0dc2f8d,0x8dad92fedfb0d00d,0xffbfcfb30a32df0d,0x7c8d7d7c25f03027,0xdf09d35f4d0df00d,0xe2f40300d7cfc260,0xf15fd41df9d0dfdb,0xf0126541df81f182,0xf1a51df05f07f191,0xfd1df1d9fd2f141d,0x0df45fe2f94f0151,0x130b2fa1fdba2f6d,0x90f403037c1316f0,0xf90f07c40fd7c03f,0x5f2f0c0df0fd0c0d,0x19d1df31312f18b2,0xddb1f8bb1f630303,0x0836113f03a1df10,0x6cc9c2dfe9ffb0af,0x1df34014036fa1df,0x3f02cb0333f030fe,0xc0df3031e0df33f2,0xf1010323f9d8b30a,0x98f0133f0147f023,0x30303ad2d3ad2d01,0xf0df4f3b61b610a0,0x65f75f343fa40343,0xf75f4f9f65f6d06d,0xfc80df85ffb02ff9,0xa0fb0f53f0d95f85,0x52df30d3b0d3b65f,0x3f3090f2d75f53f0,0x1f2db0f90fa6f7d4,0x30da7da0f3b1f4ab,0x52f95fa352f3b132,0xb4b0ff9f53fa0f13,0x0dec57f49c01f4f3,0xc5bb71df05b3b1b1,0x641df6ca1df6c7fc,0x67f1b1dfb7f613b6,0x0162f01343f08b02,0xd5f46f0c3f30c5f3,0x3e0fe0fc3f0d80df,0xb0243030d5fe7f30,0xdf60241061612125,0xd7f01f73f163ff02,0xf3ff1ff1ff3f01f0,0xf72f0370f0371f03,0xdf15b14f80f00f04,0x1a5f7c1df200fd71,0xab2c0fea1df36f60,0x46f08b610d7f1e5f,0xf334f0304108be7f,0x80df0a0f7f34fa66,0x10fa5f8bf7f54f0d,0x64fa08f8b0cc065f,0xf63fb3f76f03044f,0xf0a0a44f74f10fd1,0x03056f8b54f64fc0,0x4f032af0303bd2df,0x22f03030366f08f7,0xf30a08b3022f96fa,0x1fa8ba042f303018,0xf96f42f75f010f3d,0x93fa8ba03038fa00,0x8ba3f0230b6f8b03,0x4f08b9f084f3082f,0x73f01058f1068f18,0xfd02df61058fe1f1,0x1fb5f1078ff9f110,0xf102010610213608,0xb5f5a3f2c0405fe1,0x60d1f1c0df05d041,0xdf94f6a193f1c0df,0xa8ba02a32083f741,0xf034d0f481df3b3f,0xb9f017f8b30303c5,0x68f8bf6f3010b9f0,0xd5f061c3f404077f,0x7c3033d134c31e0f,0xd3f8b392f973f63f,0x60b1df1216187fab,0xd6315f27f91213d1,0x1dfe3f0301b0c5c3,0xe3fbb1df616f0f9b,0x1b01f0ccf1ff0f1b,0xfc325f0fcf3f0f1f,0x5f08d197f470df21,0xfdba2fb11df0fc33,0xf010100f000f8bb2,0x011df63245f14f04,0x7f85f06f47f6211f,0x106fa5fa7ffbe9f8,0x470df216a7f8c1df,0xcc26f67f8b12812f,0x1df1c0f0c0f24f8b,0x24f7b1df626161da,0x3bc2df042ab4011b,0x2046f0f1df230d7f,0xc2f8b30e7f303013,0xc3f055f8b00d3030,0x301f34fc3f60f18f,0x303cc0d06f034030,0x00d16fa0f8ba7f40,0xd8b12f360df8b0cc,0xf3ab37b44fa03030,0xfe3f43cc0326f0d3,0x8b0b0f53f2b10f24,0xf11f0303f5f0303a,0xf8b76fcc03030323,0x0374f04377f1af86,0xff3f64fd5f08b54f,0xfe0f0303030303d5,0x0a30360f56f91ff7,0x99fd0f7c332f32f4,0xf7c399f96f30347c,0x3450df20f307c399,0x3032ffd2b3dbd1f0,0xf030a0303d2f8b30,0xf83f8b3030333f28,0xb308b03cd4303083,0x0303030303434348,0x2f3b7c3ba3030303,0x0a57f0bb2dacca04,0xf028f303e0df320f,0xa304ff1fe2f42f44,0xccaf2f2b3db93f40,0x234030303013031a,0x410a34f0323a3f8b,0xf1010af7f016884f,0x03044f308e1df0e1,0xf64ff0f06b1df36f,0x010154f1a1df0158,0xf0d01df01b58f11b,0xfb5f1a56f461ce2d,0xd45c621df05be71d,0x38f08f68fcc66f05,0xfa8f48fa02df1af0,0x74fba1df1b611b76,0xfa8f686f2a1df631,0xb6f590df62af590d,0x2f658f0701df678f,0x01ecf81013818fa2,0x1df88fb9f5b32f21,0x199f13832a296fa7,0xb6a6f88f062db213,0x5b611df15b671df5,0xf0c560df1a130164,0x3f0365a1df16560d,0x123132423660df11,0x616560df0c560df2,0x1d9f1b0131db61f3,0x3d314f42f98fc1f0,0x3628f291df601b0c,0x13c5b388f781df5b,0x43631b0ca631b0ca,0x02fa1f40cc0860df,0x7b303c7f03030303,0x50dfa03f2b3dbb3f,173]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 847 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[252448524,Je,Ja,Jd,Jb,Jm,Jc],[Kg,Jq,Je,Ja,Jd,Jb,Jc,Jf],[Kg,Jp,Jg,Ja,Jd,Jb,Jc,Jf],[Kg,Jp,Je,Ja,Jd,Km,Jb,Jc],[Kg,JY,Jg,Ja,Jd,Jb,Jc],[Kg,Jg,Ja,Jd,Jb,Jc,Jj,Jf],[Kg,Je,Ja,Jd,Km,Jb,Jc,Jj],[Kg,Je,Ja,Jd,Jb,Vb,Jc],[Qe,Jg,Ja,Kk,Jd,Jb,Jc],[Qe,Jg,Ja,Jd,Jb,Jc],[K3,Ji,Jg,Ja,Jd,Jb,Jc,Jf],[K3,Jg,Ja,Jd,Jb,Jc,Jj,Jf],[KM,Kb,Je,Ja,Jb,Jc,Jf],[KM,Je,Q0,Ja,Jd,Jb,Jc],[KM,Je,Ja,Jd,Jb,Jc,VN],[KM,Je,Ja,Jd,Jx,Jc,Jf],[XC,Ji,Je,Ja,Jd,Jb,Jc],[XC,Je,Ja,Jd,Jb,Kv,Jc],[4291624704,Je,Ja,Jd,Jx,Jc,Jf],[JM,Ji,Je,Ja,Jd,Jb,Jc],[JM,Jo,Je,Ja,Jd,Jm,Jc],[JM,JE,Je,Ja,Jd,Jb,Jc],[JM,Vn,Je,Ja,Jd,Jb,Jc],[JM,Vo,Je,Ja,Jd,Jb,Jc],[JM,YT,Je,Ja,Jd,Jb,Jc],[JM,Jr,Je,Ja,Jd,Jb,Jc],[JM,Jr,Je,Ja,Jd,Jm,Jc],[JM,Jw,Je,Ja,Jd,Jb,Jc],[JM,Jp,Je,Ja,Jd,Jb,Jc],[JM,Jg,Ja,Jd,Jb,Jm,Jc],[JM,Jg,Ja,Jd,Jb,Jc],[JM,JQ,Ja,Jd,Jb,Jm,Jc],[JM,JQ,Ja,Jd,Jb,Jc],[JM,Je,J9,Ja,Jd,Jm,Jc],[JM,Je,Jn,Ja,Jd,Jb,Jc],[JM,Je,Ja,Ke,Jd,Jb,Jc],[JM,Je,Ja,Jd,Jb,KD,Jc],[JM,Je,Ja,Jd,Jb,JJ,Jc],[JM,Je,Ja,Jd,Jb,Jc,Jj],[JM,Je,Ja,Jd,Jb,Jc,Jk],[JM,Je,Ja,Jd,Jb,Jc,JS],[JM,Je,Ja,Jd,Jm,Jc,Jk],[4294770684,Je,Ja,Jd,Jb,Jm,Jc],[Qv,VS,Je,Ja,Jd,Jb,Jc],[Qv,Jq,Je,Ja,Jd,Jb,Jc,Jf],[Qv,Jg,Ja,Jd,Jb,Jc,Jj,Jf],[Qv,Je,Ja,Jd,Km,Jb,Jc,Jj],[YE,YI,Je,Ja,Jd,Jb,Jc],[QI,Je,Ja,Jd,Jb,Jm,Jc],[QI,Je,Ja,Jd,Jb,Jc,Jj],[QI,Je,Ja,Jd,Jb,Jc,Jk],[QI,Je,Ja,Jd,Jb,Jc,JS],[Qw,Jh,Je,Ja,Jd,Jb,Jc],[Qw,JA,Je,Jd,Jb,Jc,Jf],[Qw,Jg,Ja,Jd,Jb,Jc,Jf],[Qw,JG,Ja,Jd,Jb,Jc,Jf],[Qw,Je,Ja,Jd,Jb,Jc,Jl],[Vj,Ky,Je,Ja,Jb,Jc,Jf],[Vj,JG,Ja,Jd,Jb,Jc,Jf],[YH,JU,Je,Ja,Jd,Jb,Jf],[YH,Je,Ja,Jd,Jb,Jc,Jf],[1095216660684,Je,Ja,Jd,Jb,Jc,Jf],[YJ,Je,Ja,Jd,Jb,Jc,Jf],[YJ,Je,Ja,Jd,Jb,Jc,Jl],[QJ,KZ,Je,Ja,Jb,Jc,Jf],[QJ,Jg,Ja,Jd,Jb,Jc,Jj,Jf],[QJ,Je,Ja,Jd,JX,Jb,Jc,Jf],[XD,Jq,Je,Ja,Jd,Jc,Jf],[YK,Je,Ja,Jd,Jb,Jc,Jf],[VS,Jg,Ja,Jd,Jb,Jc,Jj,Jf],[VT,Je,Ja,Jd,Jb,Jc,Jf],[VT,Je,Ja,Jd,Jb,Jc,Jl],[0x000088cc000088cc,Jg,Ja,Jd,Jb,Jc,Jf],[Vk,Jh,Je,Ja,Jd,Jb,Jc],[Vk,Jh,Je,Ja,Jd,Jb,Jc,JF],[0x0000c0f00000c0f0,Je,Ja,Jd,Jb,JT,Jf],[VU,Je,Ja,Jd,Jb,Jc,Jl],[Ji,JP,Jg,Ja,Jd,Jb,Jc,Jf],[Ji,JP,Jg,Ja,Jd,Jb,Jf],[Ji,JP,Je,Ja,K7,Jb,Jf],[Ji,JP,Je,Ja,Jv,Jb,Jf],[Ji,JU,Je,Ja,Jd,Jb,Jf],[Ji,Jo,Jh,Je,Ja,Jd,Jb,Jc],[Ji,Ko,Je,Ja,Jd,Jb,Jf],[Ji,Kw,Jg,Ja,Jd,Jb,Jc,Jf],[Ji,J3,Je,Ja,Jd,Jb,Jf],[Ji,J3,Je,Ja,Jd,Jb,Jl],[Ji,Jz,Jg,Ja,Jd,Jb,Jc,Jf],[Ji,Jz,Je,Ja,Jd,Jb,Jk,Jf],[Ji,Jz,Je,Ja,Jb,Jc,Jf,Jl],[Ji,Jz,Je,Ja,Jb,Jc,Jl],[Ji,XG,Je,Ja,Jb,Jc,Jf],[Ji,Y0,Je,Ja,Jd,Jb,Jc,Jf],[Ji,KN,Je,Ja,Jd,Jb,Jc,Jf],[Ji,Jw,JV,Je,Ja,Jd,Jb,Jf],[Ji,Jw,Jh,Je,Ja,Jd,Jb],[Ji,Jw,Jh,Je,Ja,Jd,Jb,Jf],[Ji,Jw,Jg,Ja,Jd,Jb,Jf],[Ji,Jw,Je,Ja,Jd,Jb,Jy,Jf],[Ji,Jw,Je,Ja,Jd,Jb,Jl],[Ji,Jq,Je,Ja,Jd,Jb,Jc,Jf],[Ji,Jq,Je,Ja,Jd,Jb,Jj,Jf],[Ji,Jq,Je,Ja,Jd,Jb,Jf],[Ji,JV,Jg,Ja,Jd,Jb,Jc,Jf],[Ji,JV,Je,Ja,Jd,Jb,Jk,Jf],[Ji,Ka,Je,Ja,Jd,Jb,Jc,Jf],[Ji,Ka,Je,Ja,Jd,Jb,Jc,Jl],[Ji,Vr,Je,Ja,Jd,Jb,Jc,Jf],[Ji,Y6,Je,Ja,Jd,Jb,Jf],[Ji,Ky,Je,Ja,Jd,Jb,Jk,Jf],[Ji,Jh,Js,Je,Ja,Jb,Jc],[Ji,Jh,Jp,Je,Ja,Jd,Jb],[Ji,Jh,Jg,Ja,Jd,Jb,Jc],[Ji,Jh,Jg,Ja,Jd,Jb,Jc,Jf],[Ji,Jh,Je,Ja,JH,Jd,Jb,Jc],[Ji,Jh,Je,Ja,Q5,Jd,Jb],[Ji,Jh,Je,Ja,Q6,Jb,Jc],[Ji,Jh,Je,Ja,Jd,Jb,JB,Jc],[Ji,Jh,Je,Ja,Jd,Jb,Jc,JF],[Ji,Jh,Je,Ja,Jd,Jb,Jc,Jk],[Ji,Jh,Je,Ja,Jd,Jb,JF],[Ji,Jh,Je,Ja,Jd,Jb,Jj],[Ji,Jh,Je,Ja,Jd,Jb,Jk],[Ji,Jh,Je,Ja,Jd,Jb,Jk,Jf],[Ji,Jh,Je,Ja,K7,Jb,Jc],[Ji,Jh,Je,Ja,Jv,Jb,Jc],[Ji,Jh,Je,Ja,Jb,Jc,Jl],[Ji,XJ,Je,Ja,Jd,Jb,Jc],[Ji,XL,Je,Ja,Jd,Jb,Jc],[Ji,Js,Jg,Ja,Jd,Jb,Jc,Jf],[Ji,Js,Je,Ja,Jd,Jb,Jk,Jf],[Ji,JN,Jp,Je,Jd,Jb,Jf],[Ji,JN,Je,Ja,Jd,Jk,Jf],[Ji,KP,Je,Jd,Jb,Jc,Jf],[Ji,Jp,Jg,Ja,Jd,Jb,Jf],[Ji,Jp,Je,Ja,Jd,Jb,Jl],[Ji,JA,Je,Ja,Jd,Jb,Jf],[Ji,JA,Je,Jd,Jb,Jc,Jf],[Ji,JA,Je,Jd,Jb,Jk,Jf],[Ji,JA,Je,Jd,Jb,Jf],[Ji,JY,Jg,Ja,Jd,Jb,Jc,Jf],[Ji,JO,Je,Jd,Jb,Jc,Jf],[Ji,JO,Je,Jd,Jb,Jc,Jl],[Ji,QR,Je,Jd,Jb,Jc,Jf],[Ji,Jg,XW,Ja,Jd,Jb,Jc,Jf],[Ji,Jg,QW,Ja,Jd,Jb,Jc,Jf],[Ji,Jg,QX,Ja,Jd,Jb,Jf],[Ji,Jg,VA,Ja,Jd,Jb,Jc,Jf],[Ji,Jg,Ja,Kk,Jd,Jb,Jc,Jf],[Ji,Jg,Ja,KC,Jd,Jb,Jf],[Ji,Jg,Ja,Q6,Jd,Jb,Jc,Jf],[Ji,Jg,Ja,KT,Jd,Jb,Jc,Jf],[Ji,Jg,Ja,Jd,K7,Jb,Jc,Jf],[Ji,Jg,Ja,Jd,KI,Jb,Jc,Jf],[Ji,Jg,Ja,Jd,Jv,Jb,Jc,Jf],[Ji,Jg,Ja,Jd,Jb,Kv,Jc,Jf],[Ji,Jg,Ja,Jd,Jb,Jm,Jc,Jf],[Ji,Jg,Ja,Jd,Jb,Jy,Jc,Jf],[Ji,Jg,Ja,Jd,Jb,Jc,JaJ,Jf],[Ji,Jg,Ja,Jd,Jb,Jc,J8,Jf],[Ji,Jg,Ja,Jd,Jb,Jc,Jj,Jf],[Ji,Jg,Ja,Jd,Jb,Jc,Ki,Jf],[Ji,Jg,Ja,Jd,Jb,Jc,Jk,Jf],[Ji,Jg,Ja,Jd,Jb,Jc,Jf,JaX],[Ji,Jg,Ja,Jd,Jb,Jc,Jf,VQ],[Ji,Jg,Ja,Jd,Jb,Jc,Jf,JK],[Ji,Jg,Ja,Jd,Jb,Jc,Jf,Jl],[Ji,Jg,Ja,Jd,Jb,Jc,Jf,Kj],[Ji,Jg,Ja,Jd,Jb,Jc,Jf,Kf],[Ji,Jg,Ja,Jd,Jb,Jc,Jl],[Ji,Jg,Ja,Jd,Jb,J8,Jf],[Ji,Jg,Ja,Jd,Jb,Jj,Jf],[Ji,Jg,Ja,Jd,Jb,Jk,Jf],[Ji,Zw,Ja,Jd,Jb,Jc,Jf],[Ji,JQ,Ja,Jd,Jb,Jc,Jf],[Ji,QV,Ja,Jd,Jb,Jc,Jf],[Ji,JG,Ja,Jd,Jb,Jc,Jf],[Ji,JG,Ja,Jd,Jb,Jk,Jf],[Ji,Qy,Ja,Jd,Jb,Jc,Jf],[Ji,Je,JR,Jd,Jb,Jk,Jf],[Ji,Je,Kd,Jd,Jb,Jc,Jl],[Ji,Je,Ja,Ks,Jd,Jb,Jf],[Ji,Je,Ja,J1,Jd,Jb,Jf],[Ji,Je,Ja,KR,Jd,Jb,Jc],[Ji,Je,Ja,Q6,Jd,Jb,Jk,Jf],[Ji,Je,Ja,Z3,Jd,Jb,Jf],[Ji,Je,Ja,Kl,Jd,Jb,Jk,Jf],[Ji,Je,Ja,KT,Jd,Jb,Jk,Jf],[Ji,Je,Ja,Jd,K7,Jb,Jk,Jf],[Ji,Je,Ja,Jd,KJ,Jb,Jf],[Ji,Je,Ja,Jd,Jv,Jb,Jk,Jf],[Ji,Je,Ja,Jd,Jaj,Jk,Jf],[Ji,Je,Ja,Jd,JX,Jb,Jj,Jf],[Ji,Je,Ja,Jd,Km,Jb,Jc,Kf],[Ji,Je,Ja,Jd,J5,Jb,Jc,Jl],[Ji,Je,Ja,Jd,Jb,Xi,Jc],[Ji,Je,Ja,Jd,Jb,Kv,Jk,Jf],[Ji,Je,Ja,Jd,Jb,J6,Jc,Jf],[Ji,Je,Ja,Jd,Jb,J6,Jf],[Ji,Je,Ja,Jd,Jb,KV,Jc],[Ji,Je,Ja,Jd,Jb,JB,Jc,Jf],[Ji,Je,Ja,Jd,Jb,Kn,Jf],[Ji,Je,Ja,Jd,Jb,JJ,Jc],[Ji,Je,Ja,Jd,Jb,Jm,Jk,Jf],[Ji,Je,Ja,Jd,Jb,KF,Jf],[Ji,Je,Ja,Jd,Jb,Jy,Jk,Jf],[Ji,Je,Ja,Jd,Jb,Xp,Jl],[Ji,Je,Ja,Jd,Jb,Jc,K9],[Ji,Je,Ja,Jd,Jb,Jc,Qb],[Ji,Je,Ja,Jd,Jb,Jc,Qc],[Ji,Je,Ja,Jd,Jb,Jc,Qd],[Ji,Je,Ja,Jd,Jb,Jc,YD],[Ji,Je,Ja,Jd,Jb,Jc,JaY],[Ji,Je,Ja,Jd,Jb,Yu,Jf],[Ji,Je,Ja,Jd,Jb,VL,Jf],[Ji,Je,Ja,Jd,Jb,JF,Jf],[Ji,Je,Ja,Jd,Jb,JT,Jf],[Ji,Je,Ja,Jd,Jb,Jj,Jl],[Ji,Je,Ja,Jd,Jb,Xx,Jf],[Ji,Je,Ja,Jd,Jb,Yz,Jf],[Ji,Je,Ja,Jd,Jb,Jk,Jl],[Ji,Je,Ja,Jd,Jb,JS,Jf],[Ji,Je,Ja,Jd,Kv,Jk,Jf],[Ji,Je,Ja,Jd,Jm,Jk,Jf],[Ji,Je,Ja,Jb,Vc,Jc,Jf],[Ji,Je,Ja,Jb,Jy,Jc,Jl],[Ji,Je,Ks,Jd,Jb,Jc,Jf],[Ji,Je,Ql,Jd,Jb,Jc,Jf],[Ji,Je,Qm,Jd,Jb,Jc,Jf],[Ji,X2,Ja,Jd,Jb,Jc,Jf],[Ji,Qz,Ja,Jd,Jb,Jc,Jf],[0x0000cccc0000ffcc,Je,Ja,Jd,Jb,Jc,Jf],[YM,Je,Ja,Jd,Jb,Jc,Jl],[YN,Jg,Ja,Jd,Jb,Jc,Jf],[0x0000ccccff00ffcc,Je,Ja,Jd,Jb,Jc,Jf],[YO,Je,Ja,Jd,Jb,Jc,Jf],[YO,Je,Ja,Jd,Jb,Jf],[0x0000ccff0000cccc,Je,Ja,Jd,Jb,Jc,Jf],[0x0000cfcc0000cfcc,Je,Ja,Jd,Jb,Jc,Jf],[Vl,Jh,Je,Ja,Jd,Jb,Jc],[Vl,Je,Ja,Jd,Jb,Jc,Jf],[Qf,Jg,Ja,Kk,Jd,Jb,Jc,Jf],[Qf,Jg,Ja,Jd,Jb,Jc,Jf],[JP,JE,Je,Ja,Jd,Jb,Jf],[JP,Jg,Jn,Ja,Jd,Jb,Jf],[JP,Jg,Ja,Jd,Jb,Jc,Jj,Jf],[JP,Jg,Ja,Jv,Jb,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 847) (nx := stop_x_6) (decHints stop_P 2156 [0x3b80204660df059f,0xecdd49c03b7a3df3,0x1b5b8b074dfa74df,0x0c84df405c1674df,0x405df8cff15df5cf,0xc61b875df5bdd0bb,0xd37d030ab1014074,0x0f404aded52f6d09,0xde70df303bd40404,0x45df242323d5c613,0x60ca0c414282324d,0x0cb51df0c5c30ca2,0x34a12862fb51df13,0x260ca10c101b51df,0x30c4e1df0c5c30ca,0x210812871f4e1df1,0x0ffc1df130102180,0x63dfa1019c107a17,0x563df831219c1014,0x3200c9c201019c10,0xc10183df802030c0,0xf231cd1df5c41019,0x43027f34180fcd1d,0x05f81f070f307f03,0x01031dcfab80f71f,0x0c0d45df82f82108,0x2f10281f5e1df010,0x65df101280192f37,0xd1df81013565df07,0x08413292f13107f1,0x10105f1e1df4c802,0x5dfa1010209c2013,0x31a13017f1039cc8,0x1e2f80204092f35c,0xb015f361df101020,0x5f0425f5b9c03b33,0x5c2045fa14c415f2,0xfe61df210209c340,0x010209c2013101a2,0x0b2f101e61df342a,0x3a30f35a06460613,0x3bb41f321d84df26,0xb3232ac37b3bba3b,0xdf42313216420237,0x4ab308b243402834,0x2032401020202402,0x2402403240306420,0x101b0934df102023,0xf525dfc9f081df10,0x05df0615df3b815d,0xf7c37fc9f3b05dfe,0x483df3b37f40775d,0xf1f4f3babf10b3df,0x55f191df2031191d,0x5e4df025df625df1,0xfa40715df3b915df,0x031261df2ba0df15,0x191fba0df2281df1,0x0df20305202ba0df,0x3b3db3215b1d2fba,0x3056062a0df13bba,0x0df90f62a0df5b60,0x01b5b5011b6a1f2a,0xa0df8366a0df1402,0xf3030303ffd6f2f6,0x1f2b9afaafbb613d,0xdf78f7cb1f2b7c0c,0x13fe30dfff2df5f2,0xb1f061df823df17c,0x3fb02df923df153c,0x2df218216302df11,0x589f6150316c1f30,0x647f3b1df3c23601,0x2801bb713df40404,0x2800c643f570df28,0x3f33f665f570df28,0x8d0df303030375f2,0x85fa0f7af703df7c,0x85f623df22bfc7b0,0x019d0df16104b0f1,0x0dfa23df1610fd13,0xb23fb0f53f1a0f9d,0xfb7b107b17b61367,0xb067f2fb7b1057f2,0x9f64fd5f10101fb7,0x5f56f863f2d0df88,0xf50f2b00d7b2b3bc,0x0dfb2b7b2b7c2b3a,0xc7bfb3c1ec63f73f,0x523df82101000f1e,0x1c8100f873f4d0df,0x60df283fecfc7b12,0xfb5fec293fe23df2,0xa3fd1f260df1260d,0xd0df4040410fe1f1,0x2102b3f531df7b00,0x21024a0df2fb7b40,0x9d0dff23dfea3df0,0x01026d0f4a0df216,0xfec1ec122d0df7b4,0x77fc3f101c5f431d,0xf61364f1dfcc3df6,0xd3dfe5f16e0f4f1d,0x16d3f751dfc7f16c,0xa7f8b03a1f8b3df0,0x2f8c11f030eb97f0,0xfcf04ff3f06f40f0,0x8be0f0aff1f14f1d,0xbb63ff5f7cd3f11f,0x213df404eb0b34df,0x90f002f2bb03df7b,0xff3f023dfe70df0a,0xb31df616010101d7,0x1e32df6bc2df1fcf,0x7f197fe32df61360,0x6fcaf03030c34dfb,0x165b50146f16f1d0,0x616512f1d030301b,0xf6a70df010606061,0x1b604fa70df1023d,0x1fe91df60a5f46f1,0x010b7fe7f5010f11,0x5f89f9c2df46f201,0x3f24f1e5f34f26ff,0xf20177f3c36f87fe,0xd32df623cf0f123d,0xf1a7fd32df616105,0xdf616105802df6e7,0x8a1df634f10af802,0x1dfcaff24df608a2,0x6e51df801f202f8a,0x654f144fe51df683,0xb854df7b17b1367b,0xe0f7f2df803df7cb,0xe5f1f13df21954df,0x212264df18d18dfc,0x4f176f391df83121,0xcbb88f094df2bbb7,0xf86f8dfb8d2b8af7,0xf851df82294df8d3,0xfc12394df8161286,0x196ffc218212132f,0x3f2128f2a6ffc212,0x8df74df58f21e3fc,0x20ffc2121fc82121,0x7ff0f38f218d42f1,0x28bb494dfb3f28d8,0x6801f21648fda0df,0x01f216b6fda0df28,0x184fb61df33fd0f8,0xf68fb4f913df7bbb,0x2df903df7c030360,0xb7b2b1f2df098fce,0xf2b50f7c2b4affb2,0x3dfdb340404f1f94,0xdfed8f2df2bb4f03,0xc5affbbf2df7caf2,0xa03df7cbb0303df7,0x1f3bb1d34097f44f,0x30c1f2b57f7ba7fb,0x3df66fbbae4df0bb,0xaf13f8bbbe9f2b41,0x6f0bbc1f2b67f7b0,0xef2df7b21f113dff,0x1fbaf7bf6fdb362f,0x0bb3071f203df2b2,0xf76fbbad0df4f4df,0xb3b3bb047f2b513d,0x083f7b2b2afbb2b7,0x2bfb7b3b37c8b08b,0xf040404bb2b96fbb,0xbbf4df0bb404af4d,0x404043f2b02f48fb,0x3084fbb40401d0df,0xf2fbda4f030308b0,0x0f98f413dfcf4df0,0x6fa4f8b94fc03df4,0x0f513dfb6f4f2df8,0x6f73fc4f02f1d7ca,0xf7b2b913df7b65fc,0x4f2f2df2b033dfb4,0xdf7c18f22fbd2dfb,0x4ff6f2b50f14fc03,0xaf11fa4f7c2ba8fb,0x2b0a3f93fd1f21f6,0xfd23df21f113df7b,0x1f3f2df7bbafbd0d,0xf7c85f20fa6f32f2,0x7b87b141f2bf5fc4,0x67b67b17b87b17b1,0x7b3027b61b67b63b,0xb2027b12f22b27b2,0xb2b26fb13df28f27,0xdf27b0c27b27b0c7,0x13df2fc23f2df831,0xffa0df2852ec24fd,0xe13df8253f624f2d,0x121215f2df8b0df5,0x1ec1ec13af331df0,0x2df5f1df1365f1df,0x7f54f2f13df1817f,0xf9f1af2dff41df5b,0x1d13dfb13df631df,0xfe7f189f136ff7f2,0xf15afe41df52223d,0x210323df34f28595,0x1010c61ec6afdc21,0x13df041df003f212,0x6c51df75f212616e,0x3df1ef2dfc51df83,0xb113dfd51df7b642,0xbfb102302423df17,0xb0df13c823df5257,0x923df813dfff2df7,0x130501051df3c83c,0x23df617af051df16,0xfb213df403030616,0x8af951df152caf7b,0xe1df1c7f21fc28d2,0xf1203df6e1df8366,0xbbaf0e1dfdb6723d,0xf780df152723df17,0xfc13df8a13df303d,0xdf0b85df23c1af08,0xaf3c42f74f27b5d0,0x82161c6fe31df01d,0x41df2030542a41df,0x30cb41df61219afa,0x51df821aafb41df8,0x1703df151df830c1,0xf7f1df8367f1df82,0xb27b17b82161803d,0xf836f51df7b10c17,0x8282161a03dff51d,0xb627b1027b0c27b0,0x03dfa70df2010604,0x7b27b1026c0f262b,0x1a4f4c1df64b1fc1,0x17b8010e1f213c16,0x0204b627b4101b7b,0xaf38f2c4f3d0df01,0x024d0df289f1b0fd,0xc13c1fc121fa80df,0x5df1017b1217b21e,0x1b7b12121217b2f8,0x61b67b406463b67b,0x5b60367d0df60c7b,0xdf656513df7d0df6,0xb0df2100fdaf69d0,0x217b202121613df8,0x7b17b1713df131df,0x63b67b67b17b1041,0xb17b27b17b61b67b,0xdf901df836901df7,0x1042b42b42161133,0x8080208927b1a02a,0x106317b27b17b020,0xdf890df613058010,0x01890df333df1233,0x121433df890df836,0x8b7b9d833df32b30,0xfa33df34d40a7b30,0x01633df933df733d,0xb6a4df132a853df1,0xb7c2bfb7cf3b4df8,0xc4df525df0bf8b02,0x037f4dff05df0307,0x3f0bf340ebbb07c3,11009]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[JP,JQ,Ja,Jd,Jb,Jc,Jf],[JP,JG,Ja,Jd,Jb,Jc,Jf],[JP,Je,Jn,Ja,Jv,Jb,Jf],[JP,Je,Ja,Jd,Jb,JT,Jf],[JP,J4,Ja,Jd,Jb,Jc,Jf],[VV,Jg,Ja,Jd,Jb,Jc,Jf],[0x0000fccc0000fccc,Je,Ja,Jd,Jb,Jc,Jf],[JU,Jr,Je,Ja,Jd,Jb,Jf],[JU,Jw,Je,Ja,Jd,Jb,Jf],[JU,Jp,Je,Ja,Jd,Jb,Jf],[JU,Jg,Ja,Jd,Jb,Jc,Jf],[JU,Jg,Ja,Jd,Jb,Jf],[JU,Je,Jn,Ja,Jd,Jb,Jf],[JU,Je,Ja,Ks,Jd,Jb,Jf],[JU,Je,Ja,Jd,Jb,Jas,Jf],[JU,Je,Ja,Jd,Jb,Jm,Jf],[JU,Je,Ja,Jd,Jb,Jj,Jf],[JU,Je,Ja,Jd,Jb,Jk,Jf],[Jo,Jq,Je,Ja,Jd,Jc,Jf],[Jo,Jh,Js,Je,Ja,Jb,Jc],[Jo,Jh,Je,Ja,Jd,Jb,Jc,Jj],[Jo,Jh,Je,Ja,Jd,Jm,Jc],[Jo,Je,Ja,Jd,Kv,Jc,Jf],[Jo,Je,Ja,Jd,J6,Jc,Jf],[Jo,Je,Ja,Jd,Qs,Jc,Jf],[Jo,Je,Ja,Jd,JJ,Jm,Jc],[Jo,Je,Ja,Jd,Jm,Jc,Jl],[VW,Je,Ja,Jd,Jb,QD,Jc,Jf],[VW,Je,Ja,Jd,Jb,Jc,Jf],[VX,Je,Ja,Jd,Jb,Qs,Jc,Jf],[VX,Je,Ja,Jd,Jb,Jc,Jf],[0x0000ffcc0000cccc,Je,Ja,Jd,Jb,Jc,Jf],[JE,Vo,Je,Ja,Jd,Jb,Jf],[JE,Jw,Je,Ja,Jd,Jb,Jf],[JE,JV,Je,Ja,Jd,Jb,Jc,Jf],[JE,Jh,Je,Ja,Jd,Jb,Jc],[JE,Jh,Je,Ja,Jd,Jb,Jc,Jf],[JE,Jp,Je,Ja,Jd,Jb,Jf],[JE,Jg,Ja,Jd,Jb,Jm,Jc,Jf],[JE,Jg,Ja,Jd,Jb,Jc,Jf],[JE,JQ,Ja,Jd,Jb,Jc,Jf],[JE,Je,Ja,KC,Jd,Jb,Jf],[JE,Je,Ja,Jd,Jb,JJ,Jc],[JE,Je,Ja,Jd,Jb,Jy,Jc,Jf],[JE,Je,Ja,Jd,Jb,Jc,Jl],[JE,Je,Ja,Jd,Jb,Jj,Jf],[JE,Je,Ja,Jd,Jb,Jk,Jf],[JE,Je,Ja,Jd,Jb,JS,Jf],[JE,Je,Ja,Jd,Jm,Jk,Jf],[0x0000ffccffccffcc,Je,Ja,Jd,Jb,Jc,Jf],[Ko,Jw,Je,Ja,Jd,Jb,Jf],[Ko,Js,Je,Ja,Jb,Jc,Jf],[Ko,Jg,Ja,Jd,Jb,Jc,Jf],[Ko,Je,Jn,Ja,Jd,Jb,Jf],[Ko,Je,Ja,Jd,Jb,Jm,Jc,Jf],[Ko,Je,Ja,Jd,Jb,Jk,Jf],[0x0000fffc0000fffc,Je,Ja,Jd,Jb,Jm,Jf],[Kw,Jg,Ja,Jd,Jb,Jc,Jj,Jf],[Kw,Jg,Ja,Jd,Jb,Jc,JK],[Kw,Je,Ja,X8,Jd,Jb,Jc],[KW,Jw,Je,Ja,Jd,Jb,Jf],[KW,Jp,Je,Ja,Jd,Jb,Jf],[KW,Jg,Ja,Jd,Jb,Jc,Jf],[KW,Je,Ja,Jd,Jb,Jj,Jf],[KW,Je,Ja,Jd,Jb,Jk,Jf],[J3,Jz,Je,Ja,Jb,Jc,Jl],[J3,JO,Je,Ja,Jd,Jb,Jc],[J3,Jg,Ja,Jd,Jb,Jc,Jf],[J3,Jg,Ja,Jd,Jb,Jc,Jl],[J3,Je,Jn,Ja,Jd,Jb,Jf],[J3,Je,Jn,Ja,Jd,Jb,Jl],[J3,Je,Ja,Jd,J5,Jb,Jc],[Vn,KY,Je,Ja,Jb,Jc,Jf],[Vn,JQ,Ja,Jd,Jb,Jc,Jf],[Vn,Je,Ja,Jd,Jb,JJ,Jc],[Vo,JQ,Ja,Jd,Jb,Jc,Jf],[Vo,Je,Ja,Jd,Jb,JJ,Jc],[YU,Je,Ja,Jd,Jb,Jc,Jf],[YU,Je,Ja,Jd,Jb,Jc,Jl],[0x0033003300330000,Je,Ja,Jd,Jb,Jc,Jf],[0x003300ff00000000,Je,Ja,Jd,Jx,Jc,Jf],[0x00c000c000cc00cc,Jh,Je,Ja,Jd,Jb,Jc],[0x00cc00cc00c000c0,Je,Ja,Jd,Jb,Jc,Jl],[Jr,Jz,Jg,Ja,Jd,Jc,Jf],[Jr,Jz,Je,Ja,Jb,Jc,Jl],[Jr,Jw,Jg,Ja,Jd,Jc,Jf],[Jr,Ka,Je,Ja,Jd,Jc,Jf],[Jr,Ka,Je,Ja,Jd,Jc,Jl],[Jr,Jh,Js,Je,Ja,Jb,Jc],[Jr,Jh,JN,Je,Ja,Jd,Jc],[Jr,Jh,Jp,Je,Ja,Jd,Jb,Jc],[Jr,Jh,Jg,Ja,Jd,Jb,Jc],[Jr,Jh,Je,Ja,Q4,Jb,Jc],[Jr,Jh,Je,Ja,Q5,Jd,Jb,Jc],[Jr,Jh,Je,Ja,Jd,Jb,Q9,Jc],[Jr,Jh,Je,Ja,Jd,Jb,Jc,JD],[Jr,Jh,Je,Ja,Jd,Jb,Jc,JF],[Jr,Jh,Je,Ja,Jd,Jb,Jc,Jj],[Jr,Jh,Je,Ja,Jd,Jm,Jc],[Jr,Jh,Je,Ja,Xf,Jb,Jc],[Jr,Jh,Je,Ja,Jv,Jb,Jc],[Jr,Jh,Je,Ja,Jb,Jc,Jl],[Jr,Jh,J4,Ja,Jd,Jb,Jc],[Jr,V3,Je,Ja,Jd,Jb,Jc],[Jr,Ze,Je,Ja,Jd,Jb,Jc],[Jr,JN,Je,Ja,Jd,Jc,Jl],[Jr,KP,Je,Jd,Jb,Jc,Jf],[Jr,Jp,Jg,Ja,Jd,Jb,Jc,Jf],[Jr,Jp,Je,Jd,Jv,Jb,Jc,Jf],[Jr,JA,Je,Jd,Jb,Jc,Jf],[Jr,Jg,Ja,Jd,Jb,Q9,Jc,Jf],[Jr,Jg,Ja,Jd,Jb,Jc,JD,Jf],[Jr,Jg,Ja,Jd,Jb,Jc,Jj,Jf],[Jr,Jg,Ja,Jd,Jb,Jc,Jl],[Jr,Jg,Ja,Jd,Jm,Jc,Jf],[Jr,JQ,Ja,Jd,Jm,Jc,Jf],[Jr,XY,Ja,Jd,Jb,Jc,Jf],[Jr,Je,Ja,J1,Jd,Jb,Jc,Jf],[Jr,Je,Ja,KR,Jd,Jb,Jc],[Jr,Je,Ja,Jd,Xh,Jb,Jf],[Jr,Je,Ja,Jd,KJ,Jb,Jc,Jf],[Jr,Je,Ja,Jd,J5,Jc,Jl],[Jr,Je,Ja,Jd,Jb,Xj,Jc],[Jr,Je,Ja,Jd,Jb,KV,Jc],[Jr,Je,Ja,Jd,Jb,JJ,Jc],[Jr,Je,Ja,Jd,Jb,Jc,K9],[Jr,Je,Ja,Jd,Jb,Jc,Qb],[Jr,Je,Ja,Jd,Jb,Jc,Qc],[Jr,Je,Ja,Jd,Jb,Jc,Xz],[Jr,Je,Ja,Jd,Jb,Jc,Qd],[Jr,Je,Ja,Jd,Jb,Jc,0xfffffffff030f030],[Jr,Je,Ja,Jd,Jb,Jc,XA],[Jr,Je,Ja,Jd,JJ,Jm,Jc],[Jr,Je,Ja,Jd,Jm,Jc,Jl],[Jr,Je,Ja,Jb,Jy,Jc,Jl],[Jr,Je,Ks,Jd,Jb,Jc,Jf],[Jr,Je,Qm,Jd,Jb,Jc,Jf],[Jr,Je,J1,Jd,Jb,Jc,Jf],[Jr,J4,Ja,Jd,Jb,Jc,Jl],[0x00cc00cc00ff00cc,Je,Ja,Jd,Jb,Jc,Jf],[0x00cc00cc0ccc0ccc,Je,Ja,Jd,Jb,Jc,Jl],[YX,Jp,Je,Jd,Jb,Jc,Jf],[0x00cc00ccffff00cc,Je,Ja,Jd,Jb,Jc,Jf],[0x00cc00fc00cc00fc,Je,Ja,Jd,Jb,Jc,Jf],[0x00cc00ff00cc00cc,Je,Ja,Jd,Jb,Jc,Jf],[XF,Jh,Je,Ja,Jd,Jb,Jc],[XF,Je,Ja,Jd,Jb,Jc,Jl],[0x00ccf0fc00ccf0fc,Je,Ja,Jd,Jb,Jc,Jf],[0x00ccffff00cc00cc,Je,Ja,Jd,Jb,Jc,Jf],[0x00cf00cc00cf00cc,Je,Ja,Jd,Jb,Jc,Jf],[YY,Jh,Je,Ja,Jd,Jb,Jc],[YY,Je,Ja,Jd,Jb,Jc,Jf],[Jz,JO,Je,Ja,Jb,Jc,Jf],[Jz,JO,Je,Ja,Jb,Jc,Jl],[Jz,Jg,Ja,Jd,Jb,Jc,Jj,Jf],[Jz,Jg,Ja,Jd,Jc,Jk,Jf],[Jz,Jg,Ja,Jb,Jc,Jl],[Jz,Je,JR,Ja,Jd,Jb,Jc,Jf],[Jz,Je,Kd,Ja,Jb,Jc,Jl],[Jz,Je,Ja,Jd,Jb,Jc,JD,Jf],[Jz,Je,Ja,Jb,Jm,Jc,Jl],[Jz,Je,Ja,Jb,Jc,Jj,Jf,Jl],[Jz,Je,Ja,Jb,Jc,Jj,Jl],[Jz,Je,Ja,Jb,Jc,Jk,Jl],[XG,Je,Ja,Jb,Jc,Jj,Jf],[QK,Je,Ja,Jd,KJ,Jb,Jc,Jf],[QK,Je,Ja,Jd,Jb,Jc,Jf],[KN,Jp,Je,Ja,Jd,Jb,Jc,Jf],[KN,Jg,Ja,Jd,Jc,Jf],[KN,Je,Jn,Ja,Jd,Jb,Jc,Jf],[KN,Je,Ja,Jd,Jb,Jc,Jj,Jf],[KN,Je,Ja,Jd,Jm,Jc,Jf],[Jw,Jh,Jg,Ja,Jd,Jb,Jc],[Jw,Jh,Je,JI,Ja,Jd,Jb,Jc],[Jw,Jh,Je,Ja,Jv,Jb,Jc],[Jw,Jh,Je,Ja,Jb,Jc,Jl],[Jw,Jg,Ja,Jd,Jb,Jc,Jl],[Jw,Je,JI,Ja,Jd,Jb,Jc,Jf],[Jw,Je,QB,Ja,Jd,Jb,Jc,Jf],[Jw,Je,Ja,Jd,Jb,JJ,Jc],[Jw,Je,Ja,Jd,Jb,JD,Jf],[Jw,Je,Ja,Jd,Jb,Qt,Jf],[Jw,Je,Ja,KU,Jb,Jc,Jf],[Jw,Je,Ja,Jb,Jy,Jc,Jl],[0x00ff000000ff00cc,Je,Ja,Jd,Jb,Jc,Jf],[0x00ff0000ccffcccc,Je,Ja,Jd,Jb,Jc,Jf],[0x00ff000c00ff000c,Je,Ja,Jd,Jb,Jc,Jf],[Vq,Jh,Je,Ja,Jd,Jb,Jc],[Vq,Je,Ja,Jd,Jb,Jc,Jf],[0x00ff003300ff0000,Je,Ja,Jd,Jb,Jc,Jf],[0x00ff00cc00cc00cc,Je,Ja,Jd,Jb,Jc,Jf],[Y2,Je,Ja,Jd,Jb,Jc,Jf],[Jq,Kq,Je,Ja,Jd,Jb,Jc,Jf],[Jq,KZ,Je,Ja,Jd,Jb,Jc,Jf],[Jq,Jh,Je,Ja,Jd,Jb,Jc],[Jq,Jh,Je,Ja,Jd,Jb,Jc,Jj],[Jq,JN,Je,Ja,Jd,Jc,Jf],[Jq,Jg,Ja,Jd,Jb,Jc,Jj,Jf],[Jq,Jg,Ja,Jd,Jb,Jc,Jf],[Jq,Jg,Ja,Jd,Jc,Jj,Jf],[Jq,Jg,Ja,Jd,Jc,Jf],[Jq,Je,Jn,Ja,Jd,Jb,Jj,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 847) (nx := stop_x_6) (decHints stop_P 1635 [0xb302014ab101059f,0x20bfc02df11b024a,0x4ab302024020613c,0x3df0c2ffc4dfbb02,0x7b27b17be9fb8ff3,0x40140101024027b1,0xfff1df2121ff1df2,0xc8f0fbeb2b01243d,0xdfc1f243dfc1fd8f,0xdf010210c8f7c443,0x43df13c202c8f602,0xdf12141010743df6,0x1b210121443dfdf1,0x4210410421042010,0x2013c1d8f202df10,0x3b23b12020420d4f,0x3161050843df2f4f,0x030f10514df10102,0x12101ab3101843df,0x10504216021b017b,0x43df810210814314,0xb0df6b43dfeb0df9,0x52a43dfeb0df252e,0x0df3d43dff70df52,0x2c43dff70df252f7,0x3df1217b27b17b35,0xd1df7b1038501a86,0x3015d1dfb33df103,0x3df5d1df1053df21,0x394df8210421a1f4,0x128d1153dfed1df3,0xf353df3953df2b30,0x34d40a7b308b7b70,0xf453df153df553df,0x38317b87b14df43d,0x53df0d1df8301038,0x127b8d1df1028313,0x6d1df830102753df,0x1df82753df1453df,0x27b320131553df3e,0x3253df23013253df,0xc01a0243232653df,0x1f1df5452540523e,0x55f0d4dfbb0361bf,0xdf5247fb53df1bf0,0x53df3202b53df4b1,0x5207d1df1b12605c,0x07380416b3202042,0x0a04046c4df625df,0x24d45df22b4040bb,0x1df8280101db7b14,0xf02b42b01e53dfe2,0x3bfa91df6e53df3b,0xdf1fd01020202bf1,0x52010123f5010573,0x063df211df102802,0x1f3d4dfbb01733f1,0xf0443f163df08b09,0xb5c4dfd2f4d4dff2,0xb063df65f263df08,0x163dfc70df21b808,0xdfc70df21b860502,0xf363df2560502263,0xf01b35050c45df03,0x775f363df210b01d,0x1013480e34df1210,0x1ac3131034ab14ab,0xfa141ab13ab101cb,0x403401240131c85d,0x10141083a85df012,0xb26fb2a5df303410,0x01024df35a40a631,0x3df3930232340636,0xdf34d63df0303027,0x3bc303d63df01973,0x30d02df63df32d30,0x0601324202302420,0x16c3df302cbc3df3,0x1ab14fd3df060136,0x4bf11bcc4d3df19f,0xcf3df3eba0840dfa,0xf302c234dfa0308b,0xe14df34063a1a14d,0xf11b4cfb14dfcc1b,0x524df30f434df330,0x540044df131a14df,0x4df1b324df3424df,0xa106f14df15b8c53,0x301b524df3534083,0x1c24df60624df640,0xdf0a02a404bf6060,0x234df3030f6a2e24,0x1c14ab304cf434df,0xf12431f34df34ab3,0x3b0664df3432d94d,0x0214bf2cb2d7e0df,0x35df3033b835df32,0x8e0df3032be15df9,0x6f4df3abc40df3cb,0xf0df03d63df0308b,0x1032d3bb3e15df0c,0xba835df935df3019,0x1f63dfcbfb3b393b,0x40141e55df34abec,0xfb5a5df40201061c,0x1ca4ab20202846dc,0x3631085dfa5a4014,0x24ab431485dfa4ab,0x403200c2c2023215,0x2c203200cfb20321,0xfb2032062c203206,0x020216143101c00c,0x5d95df340073df81,0xdc34212323212036,0x0cfb2032343ec3b1,0x1bcb21b202020320,0x23232fb2020c01c0,0x0101601054321403,0x1404241b63232301,0x301124df35a40a1c,0x4df4014070a12140,0x03032e0df1010198,0x3373df0f4df015df,0x5f8b032b8b09c0df,0x0df473df0a173df8,0xf373df8bd63df09f,0x210f6fdb473df0a0,0x1673df4010173df6,0x053f773dffdb73df,0x085df202130f3b01,0x010304973df273df,0x55b10415b05873df,0x3df3e0df695df101,0x73df1310773df137,0xfb0f510473df410a,0x13b13b101013673d,0xcc73df0fb6a5df5b,0x1c3dc430395f1c11,0xb02395f1c1d73dfa,0xdff73df0e73dffbc,0x0fbdbe73df67f083,0xb3b403f73df40213,0xa03023083dfdc13f,0xb940df8b144df034,0xf8b30308e3df0cf8,0x6e04df14344df063,0x40444df1b10c04df,0x8bbcf8b080840101,0x4df0300b4df5d4df,0xdf1408ba73f8b3fe,0xf1401b6e35df2045,0xc40ec4245df2355d,0x6341d85df4384abe,0x8401412130475df3,0x6455df3401b8401b,0xb8000f5595df0305,0xc80480803804838f,0xdf1bec301b212405,0x283df01b61340752,0x3401b21240a5f1b3,0x2df1214ab1bc0f5c,0x4ab641c24ab3aba5,0xdfec4a52df1b3010,0xc583df140141b383,0x783df683df14010e,0xbf3a0330f301430a,0xdf310fe8f1b83df5,0xf16bf08c634df843,0xcabf13b1f4f3b210,0xcb3bac3d1f3b33ba,0xd83df3b33ba7b3b3,0xc0a3dfa3b33b3d1f,0x3f2de83df33b33ba,0xf8bf683df793df39,0x93dfaa3f93f83f6b,0x93df3ac1a3df25fb,0xb33ba3b393df33b0,0x83df7bf3a3b33b33,0xa3f83fbcf83df2d5,0x693df3dd893dfa2d,0xbfac93df993df32d,0xdffb8a5dfa2d9bf5,7654473347]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[Jq,Je,Jn,Ja,Jd,Jb,Jf],[Jq,Je,Ja,J1,Jd,Jb,Jc,Jf],[Jq,Je,Ja,Jd,Jv,Jb,Jc,Jf],[Jq,Je,Ja,Jd,Jb,Jc,JD,Jf],[Jq,Je,Ja,Jd,Jb,Jc,Jj,Jl],[Jq,Je,Ja,Jd,Jb,Jc,Ki,Jf],[Jq,Je,Ja,Jd,Jb,Jc,Vf,Jf],[Jq,Je,Ja,Jd,Jb,Jc,Jf,JK],[Jq,Je,Ja,Jd,Jb,Jc,Jf,Jl],[Jq,Je,Ja,Jd,Jb,Jc,Jf,Kf],[Jq,Je,Ja,Jd,Jb,Jc,Jf,Vi],[Jq,Je,Ja,Jd,Jb,Jc,Jl],[Jq,Je,Ja,Jd,Jm,Jc,Jf],[Jq,Je,Ja,Jd,Jc,Jk,Jf],[Jq,Je,Ja,Jd,Jc,JS,Jf],[Jq,K0,Ja,Jd,Jb,Jc,Jj,Jf],[Jq,K0,Ja,Jd,Jb,Jc,Jf],[XH,Je,Ja,Jd,Jb,Jc,Jj,Jf],[XH,Je,Ja,Jd,Jb,Jc,Jf],[Y3,Je,Ja,Jd,Jb,Jc,Jj,Jf],[JV,Kb,Je,Ja,Jb,Jc,Jf],[JV,Jp,Jg,Ja,Jd,Jb,Jc,Jf],[JV,Jp,Je,Ja,Jd,Jb,Jc,JK],[JV,JA,Je,Ja,Jd,Jb,Jc,Jf],[JV,Jg,Jn,Ja,Jd,Jb,Jc,Jf],[JV,Jg,Ja,Jd,Jb,Jc,Jj,Jf],[JV,Je,Jn,Ja,Jd,Jb,Jk,Jf],[JV,Je,Ja,J1,Jd,Jb,Jc,Jf],[JV,Je,Ja,Jd,Jb,Jc,JD,Jf],[JV,Je,Ja,Jd,Jb,Jc,Jj,JK],[JV,Je,Ja,Jd,Jx,Jc,Jf],[V1,Jp,Je,Ja,Jd,Jb,Jc,Jf],[V1,Je,Ja,Jd,Jb,Jc,Jj,Jf],[V1,Je,Ja,Jd,Jm,Jc,Jf],[Ka,Jp,Je,Ja,Jd,Jb,Jc,Jf],[Ka,Jp,Je,Ja,Jd,Jb,Jc,Jl],[Ka,JO,Je,Ja,Jd,Jb,Jc],[Ka,Je,Jn,Ja,Jd,Jb,Jc,Jf],[Ka,Je,Jn,Ja,Jd,Jb,Jc,Jl],[Ka,Je,Ja,Jd,Jb,Jc,Jj,Jf],[Ka,Je,Ja,Jd,Jb,Jc,Jj,Jl],[Ka,Je,Ja,Jd,Jc,Jk,Jf],[Ka,Je,Ja,Jd,Jc,Jk,Jl],[Vr,JY,Je,Ja,Jd,Jb,Jc],[Vr,Je,Ja,Jd,Jb,Jc,Jj,Jf],[Vr,Je,Ja,Jd,Jc,Jk,Jf],[Y4,Je,Ja,Jd,Jb,Jc,Jj,Jf],[Kq,Js,Jg,Ja,Jb,Jc,Jf],[Kq,Jp,Jg,Ja,Jd,Jb,Jc,Jf],[Kq,Jg,Ja,Jd,Jb,Jc,Jj,Jf],[Y8,Jh,Je,Ja,Jd,Jb,Jc],[Y9,Jg,Ja,Jd,Jb,Jc,Jf],[0x0ccc0ccc00cc00cc,Jh,Je,Ja,Jd,Jb,Jc],[0x0cff0c0c0cff0c0c,Je,Ja,Jd,Jb,Jc,Jf],[Kx,Je,Ja,KS,Jb,Jc,Jj,Jf],[Kx,Je,Ja,Jd,Jx,Jc,Jf],[0x0f00cfcc0f00cfcc,Je,Ja,Jd,Jb,Jc,Jf],[0x0f0c0f000f0c0f00,Je,Ja,Jd,Jx,Jc,Jf],[0x0f0c0f0c00000000,Je,Ja,Jd,Jb,Jm,Jc],[0x0f0cffcc0f0cffcc,Je,Ja,Jd,Jb,Jc,Jf],[0x0f0f000c0f0f000c,Je,Ja,Jd,Jb,Jc,JD,Jf],[KZ,Jg,Ja,Jd,Jb,Jc,Jj,Jf],[KZ,Je,Ja,Jb,Jc,Jj,Jl],[Ky,Jh,Je,Ja,Jb,Jc,Jk],[Ky,JA,Je,Ja,Jd,Jb,Jc,Jf],[Ky,Je,Jn,Ja,Jd,Jb,Jk,Jf],[QL,Je,Ja,Jb,Jm,Jc,Jf],[QL,Je,Ja,Jb,Jc,Jj,Jf],[QL,Je,Ja,Jb,Jc,Jk,Jf],[QL,Je,Ja,Jb,Jc,JS,Jf],[Jh,QN,Je,Ja,Jd,Jb,Jc],[Jh,XK,Je,Ja,Jd,Jb,Jc],[Jh,KO,Je,Ja,Jd,Jb,Jc],[Jh,Js,JN,Je,Ja,Jb,Jc],[Jh,Js,Jg,Ja,Jb,Jc],[Jh,Js,Jg,Ja,Jb,Jc,Jf],[Jh,Js,Je,JI,Ja,Jb,Jc],[Jh,Js,Je,J9,Ja,Jb,Jc],[Jh,Js,Je,Ja,JL,Jb,Jc],[Jh,Js,Je,Ja,JH,Jb,Jc],[Jh,Js,Je,Ja,Jb,JB,Jc],[Jh,Js,Je,Ja,Jb,Jm,Jc],[Jh,Js,Je,Ja,Jb,Jc,JF],[Jh,Js,Je,Ja,Jb,Jc,Jj],[Jh,Js,Je,Ja,Jb,Jc,Jk],[Jh,Js,Je,Ja,Jb,Jc,Jk,Jf],[Jh,JN,Je,Ja,Jd,Jc,Jk],[Jh,XN,Je,Ja,Jd,Jc],[Jh,Jp,Jg,Ja,Jd,Jb,Jc],[Jh,Jp,Jg,Ja,Jd,Jb,Jc,Jf],[Jh,Jp,Je,JI,Ja,Jd,Jb,Jc],[Jh,Jp,Je,JI,Jd,Jb,Jc],[Jh,Jp,Je,J9,Ja,Jd,Jb,Jc],[Jh,Jp,Je,Ja,JH,Jd,Jb,Jc],[Jh,Jp,Je,Ja,Jd,Jb,JB,Jc],[Jh,Jp,Je,Ja,Jv,Jb,Jc],[Jh,Jp,Je,Ja,Jb,Jc,Jl],[Jh,Jp,Je,JL,Jd,Jb,Jc],[Jh,V5,Je,Ja,Jd,Jb,Jc],[Jh,JA,Je,Ja,Jd,Jb,Jc],[Jh,JA,Je,Ja,Jd,Jb,Jc,Jk],[Jh,JA,Je,Ja,Jd,Jb,Jc,Jf],[Jh,JO,Je,Ja,Jb,Jc],[Jh,0x3f3f000033330000,Je,JI,Ja,Jd,Jb,Jc],[Jh,QT,Je,Ja,Jd,Jb,Jc],[Jh,Qi,Je,Ja,Jb,Jc],[Jh,Jg,Qj,Ja,Jd,Jb,Jc],[Jh,Jg,QX,Ja,Jd,Jb,Jc],[Jh,Jg,JI,Ja,Jd,Jb,Jc],[Jh,Jg,Jn,Ja,Jd,Jb,Jc],[Jh,Jg,Jn,Ja,Jd,Jb,Jc,Jf],[Jh,Jg,Ja,JL,Jd,Jb,Jc],[Jh,Jg,Ja,Kk,Jd,Jb,Jc],[Jh,Jg,Ja,JH,Jd,Jc],[Jh,Jg,Ja,Q5,Jd,Jb,Jc],[Jh,Jg,Ja,Jd,Jb,Jm,Jc],[Jh,Jg,Ja,Jd,Jb,Jc,JF],[Jh,Jg,Ja,Jd,Jb,Jc,J8],[Jh,Jg,Ja,Jd,Jb,Jc,Jj],[Jh,Jg,Ja,Jd,Jb,Jc,Jj,Jf],[Jh,Jg,Ja,Jd,Jb,Jc,Jk],[Jh,Jg,Ja,Jd,JB,Jc],[Jh,Jg,Ja,Jv,Jb,Jc],[Jh,Jg,Ja,Jb,Jc,Jl],[Jh,Qx,Ja,Jd,Jb,Jc],[Jh,JQ,Ja,Jd,Jb,Jm,Jc],[Jh,JQ,Ja,Jd,Jb,Jc],[Jh,JG,Ja,Jd,Jb,Jc],[Jh,JG,Ja,Jd,Jb,Jc,Jk],[Jh,Je,JI,Jn,Jd,Jb,Jc],[Jh,Je,JI,Ja,Jd,Jb,VJ,Jc],[Jh,Je,JI,Ja,Jd,Jb,Jm,Jc],[Jh,Je,JI,Ja,Jd,Jb,Jc,Qu],[Jh,Je,JI,Ja,Jd,Jb,Jc,Jj],[Jh,Je,JI,Ja,Jd,Jb,Jc,Jk],[Jh,Je,J9,Ja,Jd,Jb,Jc,Jj],[Jh,Je,J9,Ja,Jd,Jm,Jc],[Jh,Je,QA,Ja,Jd,Jb,Jc],[Jh,Je,Jn,Ja,JH,Jd,Jb,Jc],[Jh,Je,Jn,Ja,Jd,Jb,JB,Jc],[Jh,Je,Jn,Ja,Jd,Jb,JF],[Jh,Je,Jn,Ja,Jd,Jb,Jj],[Jh,Je,Jn,Ja,Jd,Jb,Jk],[Jh,Je,Jn,Ja,Jd,Jb,Jk,Jf],[Jh,Je,Jn,Ja,Jv,Jb,Jc],[Jh,Je,Jn,Ja,Jb,Jc,Jl],[Jh,Je,Jn,JL,Jd,Jb,Jc],[Jh,Je,VB,Ja,Jd,Jb,Jc],[Jh,Je,Xa,Ja,Jd,Jb,Jc],[Jh,Je,JR,Ja,Jd,Jb,Jc],[Jh,Je,JR,Ja,Jd,Jb,Jc,Jk],[Jh,Je,Ja,Ql,Jd,Jb,Jc],[Jh,Je,Ja,Xc,Jd,Jb],[Jh,Je,Ja,J1,Jd,Jb,Jc],[Jh,Je,Ja,J1,Jd,Jb,Jc,Jf],[Jh,Je,Ja,J2,Jd,Jb,Jc],[Jh,Je,Ja,JL,Jd,Jb,Jc,Jk],[Jh,Je,Ja,JH,Jd,Jb,Jc,Jj],[Jh,Je,Ja,KB,Jd,Jb,Jc],[Jh,Je,Ja,KH,Jd,Jb,Jc],[Jh,Je,Ja,KH,Jd,Jb,Jc,Jj],[Jh,Je,Ja,Kl,Jb,Jc,Jk],[Jh,Je,Ja,K1,Jd,Jb,Jc],[Jh,Je,Ja,Jd,0xfcccfcccffccffcc,Jb,Jc],[Jh,Je,Ja,Jd,Jag,Jb,Jc],[Jh,Je,Ja,Jd,JX,Jb,Jc,Jj],[Jh,Je,Ja,Jd,Jb,Kv,Jc],[Jh,Je,Ja,Jd,Jb,JB,Jc,Jj],[Jh,Je,Ja,Jd,Jb,Kn,Jc],[Jh,Je,Ja,Jd,Jb,VJ,Jc],[Jh,Je,Ja,Jd,Jb,KL,Jc],[Jh,Je,Ja,Jd,Jb,Jx,Jc],[Jh,Je,Ja,Jd,Jb,Jm,Jc,JF],[Jh,Je,Ja,Jd,Jb,JaD,Jc],[Jh,Je,Ja,Jd,Jb,JaE,Jc],[Jh,Je,Ja,Jd,Jb,Jc,JD],[Jh,Je,Ja,Jd,Jb,Jc,JD,Jf],[Jh,Je,Ja,Jd,Jb,Jc,JF,Jj],[Jh,Je,Ja,Jd,Jb,Jc,JF,VO],[Jh,Je,Ja,Jd,Jb,Jc,JF,Jk],[Jh,Je,Ja,Jd,Jb,Jc,JF,QH],[Jh,Je,Ja,Jd,Jb,Jc,JT],[Jh,Je,Ja,Jd,Jb,Jc,Qu],[Jh,Je,Ja,Jd,Jb,Jc,QF],[Jh,Je,Ja,Jd,Jb,Jc,Jj,Jk],[Jh,Je,Ja,Jd,Jb,Jc,VO],[Jh,Je,Ja,Jd,Jb,Jc,VP],[Jh,Je,Ja,Jd,Jb,Jc,QH],[Jh,Je,Ja,Jd,Jb,Jc,JS],[Jh,Je,Ja,Jd,Jb,JT],[Jh,Je,Ja,Jd,Jx,Jc],[Jh,Je,Ja,Jd,Jx,Jc,Jf],[Jh,Je,Ja,Jd,Jm,Jc,Jk],[Jh,Je,Ja,Jv,Jb,Jm,Jc],[Jh,Je,Ja,Jv,Jb,Jc,Jj],[Jh,Je,Ja,Jv,Jb,Jc,Jk]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 847) (nx := stop_x_6) (decHints stop_P 2021 [0x11c360df8a3df59f,0x83dfd83df360df1c,0x3df4a3df3a3dfecf,0x93dfdcf4f3be8f2a,0xbf5d0302c0ec3b30,0xd4f1cb83df3a3df7,0x5df2393df02f4f3b,0x83df38bf05b1bd9a,0x0693df10cc0e1f17,0x40d4f793df775df4,0x1c4a3df893df4040,0xc75df034042c02bf,0xf4049c033ba993df,0x32bfb93dfab9c09b,0xdf03021035a01430,0xf2a3df1c93df3d75,0x1df1c135a3df2ae1,0x3033b231d93df3ae,0x93df3031c32e93df,0xbbcb5f3b3bcf4f1f,0xdf3b3bca7b3b3cb3,0xb13b61b3b3b5f8a3,0x5b1b61b63b5b23b5,0xba3df01bc3baa3df,0x3631b26fb754df32,0x674df2ec0df04042,0x3f101df04fccb021,0xf4030304045e0dfb,0xdf0fbdb30404ed0d,0x30f3b4014fb3bf91,0xa5df36875df04024,0xbcb02a631b036fba,0x02a0306dc14fb3bf,0xdfcc21f90df2fbcb,0x0201bf90df21b974,0xf20311dfab202702,0x30fbdb207d0fca3d,0x5df240306b0df021,0x6b0df021b130ccba,0x13fb3b26da3df030,0xdfca5df30ca0df10,0x3dfca0df0135b3e0,0x3042041303035bca,0x0a6b40c1b0302041,0x232341b01014fb3b,0xfeb03fa3df01bc3b,0x94df40744df3e94d,0x50106583df0bb8bf,0x512b3df401df6130,0x404b50df030eb030,0x1224dfa5a0eb2b2c,0x10b6365636101060,0x1ab4ecf036563014,0x9f03230141383103,0xdf255b1683dfbbfc,0x30783df202bbf142,0x3677f6b3df030450,0xfc3f02120355b3df,0x102046b3df015b3d,0x1017b3df071df107,0x071df35101020423,0xf1c34df601413101,0x3a0df13058013a0d,0xa5a044df0618b3df,0x0344df1a6a1324df,0x6301010d5f5061a5,0x3dfeb10105ac3df1,0x3df9b3dfab3df04e,0xeb8bcb3dfbb3dfeb,0x0302c3030ebf42df,0x0303e0fd6f8b0303,0x844df944df4bb3eb,0x4df6cb0df2404040,0x0309b3dfcb0df0a4,0x44df6b9f017c3df6,0x8c3df030624df67b,0x4df3a4df2c3df631,0x16ab3dfee1df41c4,0xfa44df0e70df0130,0x1bb3df0e70dfd44d,0xf4a4df3019c3df06,0xdf02ceb3df30c44d,0x7105e3df10303fb3,0xf32c3e44df3c3df1,0xf71d70df216031f8,0xb3dfd70df501d44d,0xdf15b2030301616c,0x2c3dfd6ffb0df4c3,0x3505c3df30213101,0xf511c3df32c914df,0x04040652035136e5,0xf0501ab814df4514,0x9fe6f2d3df8b1e3d,0xb8c8b03cbffc3df0,0x3f8b0d3dfcc8b038,0xdf374df2b00a4dfd,0x09f404cbf64dfb64,0x70df0b9f1b11b5b1,0x605b1b0474df1b11,0x4dfb9f1be6f170df,0x1a4df61f14df1b57,0x874dfcbf0a474df0,0xdfccfc3df03774df,0xa24df1002df1b3d3,0x4bf10d3df002df10,0xf2a8521df774df1b,0x4df1b11b209f521d,0xe90df101be90df87,0x031690df1b12d3df,0xdf15d3df690df101,0x390df29d3df103e3,0xf390df1010310151,0xdf65010387f138db,0x3df1e3f38d3df390,0xdf72f0f40452125b,0xc1df2120cc1dfa84,0x01fbd3df1210ebfc,0x0df1b681bd60df12,0x0270df1a4df1b127,0xe3df270df5031b01,0xa4df3a4df75651b1,0xfa63df207742df54,0x05e3df24e3df742d,0xdf3df3eba0305202,0xdf8b30ba4dfa308b,0xf0f1f8b06e3df7f3,0xb9b3dfda4df6cf6c,0x3df0a1fef3df8b0e,0xb6f3dfe6f7e3df9b,0xf3df8b08b06d4df8,0xdfee3dffbf7e3df1,0x734df8b3ae3df9e3,0x1d8bbe3dfcc308b0,0xb104df38beb8b08b,0xdfce3dffe3df8b08,0x2c4dfbb07d4dfde3,0x0a2b8b4dfdbeb4df,0xf6cf6cffbf404aeb,0xdfab3df9d4dfad4d,0x0ebab3df2d3df1f3,0xdf30233dfff3df8b,0x0633df38b3030bd4,0xfbb3df0e4dfda4df,0xbcbff3f8f3df9e3d,0xb3dfaf3df8b08b08,0x9f1e4df30fcf8b02,0x43df38b03ab3030a,0xf08b0e4df9d4df0f,0xf3df04fae3dfcb3d,0x035d3dfa1fff3df2,0x3f3df14fbe3df303,0x4dfbd29f0eb6d3df,0x3dfff3df08f3df00,0xd6f204df30308c9f,0x1cf03011f8bce3df,0xdf11f1d5bf6bf303,0x6e4df515df03ba15,0xf030fe0df340a29f,0xdbf34f3dff5fde3d,0xf425dfad4df030eb,0x6f004dfee3dfeb3d,0xe3df0f30dffc3df0,0xdf0d3df0af204dff,0xf09f02f29ffbf425,0x04df404dffb3dfeb,0x4c25df33d3df16f5,0xb1c3df01f8f01031,0x04df0304012f39f8,0xf8d3df3804df26f7,0xf6064b0df030904d,0xe3df4b0df060a35d,0xb04df1b0601b6067,0xc35df0b35dff55df,0x10c35df4630e60df,0x1b65b167c3df5b10,0xd35df41b65b1b15b,0xb04df02e3df36030,0x5df5bde1df9d3df6,0x161ab2c3df19f155,0x8e3df201df6fd3df,0xf0655df135130501,0xa9e3df4345dfa35d,0xdf1014df0ae70df0,0xf4745df945df0755,0x03030404dfccee3d,0xdf606b70df1114df,0x70df0501345dfa45,0xf1b61b0506ae3dfb,0x1ce3df3c1df6114d,0xdf5e8f414dfcd3df,0xdf114df2b04df314,0xde3df3b0df050f04,0xd3df50589f5704df,0xb45df6b3df512cfd,0x0955df6250445df2,0xf1fe3df902df0106,0xb610d24df3cfcc3d,0x60a55df2cf414df1,0xfbf9a1df020745df,0xbed3df2050249fa2,0x10a45df1945df601,0x101011f3df5b0df0,0x30f1069b640314df,0x90df06514df06013,0xdf790dfe45df6567,0x61b61b03056062f3,0xf3df490df60c55df,0x361013f0df656064,0x90df0d55df714df6,0x24f3105030804df4,0x40501010106614df,0xdf10c04df15ab501,0x13510cf471df8d04,0x35df80e35df10130,0xa55df6540df8104f,0x540df5655df755df,0x49cf50305066f3df,0x6333df5016314df0,0x1a18f3df165df013,0x3df01865df0c35df,0xb1770dfb33dfa13c,0xc65df165dfd65df5,0xf5b15b9f3df770df,0xb0305b1b61b64c3d,0x4df32ca26b9f1265,0x14df36f51924df90,0xdf03d35df0310136,0x04df5c3df01a6e65,0x65dfa8105a9c2dff,0xdf501df15b108a17,0x31cf10130155baf3,0x161034365dfa0a81,0x04df8c004df795df,0x15a24df034a23105,0xf55df0503c7f5130,0xab60304e60dfecf3,0x101b010e43df3103,0x34104df33f0dfa3a,0x5df4503613633cf0,0xb33df1053df1b086,0xf0101ab8c765df30,0xc2df51360304301d,0xb14df424df20350b,0xdf30fc14df324df0,0x1616c3dfc24dfcf3,0xdf201c2301301010,0x65b6c65df1b04a65,0x50e65df461bc65df,0x05101b50e65df41b,0x0df265df5b1d60df,0xb67c3df5bef3dfd6,0x0630305b1b5b1b61,0x9f8c01b31618c3df,0x3089f305b1714df3,0x01ff3dfaa0df15b0,0x7f014df9c3df0131,0xf308c39cf05a1a6d,0x20305313646f114d,0x30151034275dfa0a,0xdfd14df01ac3df01,0xf3f0df5a549f63f0,0xdf5136d24df5604d,0xa0ca49f0ca5a63f0,0x304965df10351313,0x204df402df5b1010,0x304b83df10414df1,0x24df0161634f2cf1,24268280]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[Jh,Je,Ja,Jb,Jm,Jc,Jl],[Jh,Je,Ja,Jb,Jc,Jj,Jl],[Jh,Je,Ja,Jb,Jc,Jk,Jl],[Jh,J4,Ja,Jd,Jb,Jc],[Jh,X3,Ja,Jd,Jb,Jc],[Jh,Ja,Ye,Jd,Jb,Jc],[0x0f0f0f0f0f0f0f00,Je,Ja,Jb,Jc,Jk,Jf],[Zb,Je,Ja,Jd,Jb,Jc,Jk],[Zd,Je,Ja,Jd,Jb,Jc,Jj],[QN,Je,Ja,Jd,Jb,Jc,Jf],[V3,Jg,Ja,Jd,Jb,Jc],[V3,Je,Ja,Jd,Jb,Jm,Jc],[0x0f3f0f3f00000000,Je,Ja,Jd,Jb,Jm,Jc],[0x0fcf00cc0fcf00cc,Je,Ja,Jd,Jb,Jc,Jf],[XK,Je,Ja,Jd,Jb,Jc,Jf],[0x0fff0ccc0fff0ccc,Je,Ja,Jd,Jb,Jc,Jf],[KO,Je,Ja,Jd,Jb,Jc],[KO,Je,Ja,Jd,Jb,Jc,Jf],[XL,Je,Ja,Jd,Jb,Jc,Jj],[Js,Jg,Ja,Jd,Jb,Jc,Jj,Jf],[Js,Jg,Ja,KI,Jb,Jc,Jf],[Js,Jg,Ja,Jb,Jy,Jc,Jf],[Js,Jg,Ja,Jb,Jc,Ki,Jf],[Js,JQ,Ja,Jd,Jb,Jc,Jf],[Js,JG,Ja,Jd,Jb,Jc,Jf],[Js,Je,J9,Jd,Jb,Jc,Jj,Jf],[Js,Je,Ja,Jd,Jb,Jc,JD,Jf],[Js,Je,Ja,Jd,Jb,Jc,QF,Jf],[Js,Je,Ja,Jd,Jb,JT,Jf],[Js,Je,Ja,Jb,Yq,Jc,Jf],[Js,Je,Ja,Jb,JB,Jc,Jf],[Js,Je,Ja,Jb,Jy,Jc,Jj,Jf],[Js,Je,Ja,Jb,Jc,Xr,Jf],[Js,Je,Ja,Jb,Jc,JF,Jf],[Js,J4,Ja,Jd,Jb,Jc,Jf],[Zg,Je,Ja,Jb,Jc,Jk,Jf],[Kb,JN,Je,Ja,Jb,Jc,Jf],[Kb,JY,Je,Ja,Jb,Jc,Jf],[Kb,Jg,Ja,Jb,Jc,Jf],[Kb,Je,Ja,Km,Jb,Jc,Jf],[Kb,Je,Ja,Jb,Jm,Jc,Jf],[Kb,Je,Ja,Jb,Jc,Jf,JK],[Kb,Je,Ja,Jb,Jc,Jf,Kj],[QP,Je,Ja,Jd,Jb,Jc,Jf],[0x3030ff303030ff30,Je,Ja,Jd,Jb,Jc,Jf],[Zh,Je,Ja,Jb,Jc,Jj,Jf],[XM,Jg,Ja,Jd,Jb,Jc,Jf],[JN,Je,Jn,Ja,Jd,Jk,Jf],[JN,Je,Ja,Jd,QD,Jc,Jf],[JN,Je,Ja,Jd,Kn,Jc,Jf],[JN,Je,Ja,Jd,Jx,Jc,Jf],[JN,Je,Ja,Jd,KF,Jc,Jf],[JN,Je,Ja,Jd,Jc,JD,Jf],[JN,Je,Ja,Jd,Jc,Jk,Jl],[V4,Je,Ja,Jd,Jb,J6,Jc,Jf],[V4,Je,Ja,Jd,Jb,Jc,Jf],[0x3300f3f03300f3f0,Je,Ja,Jd,Jb,Jc,Jf],[XN,Je,Ja,Jd,Jc,Jl],[Zl,Je,Ja,Jd,Jb,Jc,Jf],[Qh,Je,Ja,Jd,Jb,KF,Jc,Jf],[Qh,Je,Ja,Jd,Jb,Jc,Jf],[KP,Jg,Ja,Jd,Jb,Jc,Jf],[KP,Je,Ja,Jd,Jb,Jc,Jk,Jf],[KP,Je,Jd,Jb,Jm,Jc,Jf],[KP,Je,Jd,Jb,Jc,Jj,Jf],[QQ,Je,Ja,Jd,Jb,Jc,Jf],[Jp,JY,Jg,Ja,Jd,Jb,Jc,Jf],[Jp,XS,Je,Ja,Jd,Jb,Jc],[Jp,Jg,Qj,Ja,Jd,Jb,Jc,Jf],[Jp,Jg,VA,Ja,Jd,Jb,Jc,Jf],[Jp,Jg,KA,Ja,Jd,Jb,Jc,Jf],[Jp,Jg,Ja,Kk,Jd,Jb,Jc,Jf],[Jp,Jg,Ja,Jd,KI,Jb,Jc,Jf],[Jp,Jg,Ja,Jd,Jv,Jb,Jc,Jf],[Jp,Jg,Ja,Jd,Jb,Jm,Jc,Jf],[Jp,Jg,Ja,Jd,Jb,Jy,Jc,Jf],[Jp,Jg,Ja,Jd,Jb,Jc,Jf,VQ],[Jp,Jg,Ja,Jd,Jb,Jc,Jf,JK],[Jp,Jg,Ja,Jd,Jb,Jc,Jf,Jl],[Jp,Jg,Ja,Jd,Jb,Jc,Jf,Kj],[Jp,Jg,Ja,Jd,Jb,Jc,Jl],[Jp,JQ,Ja,Jd,Jb,Jc,Jf],[Jp,QV,Ja,Jd,Jb,Jc,Jf],[Jp,Qy,Ja,Jd,Jb,Jc,Jf],[Jp,Je,JI,Jd,Jb,Jc,Jf],[Jp,Je,Ja,Jd,J5,Jb,Jc,Jl],[Jp,Je,Ja,Jd,Jb,VH,Jc,Jf],[Jp,Je,Ja,Jd,Jb,JB,Jc,Jf],[Jp,Je,Ja,Jd,Jb,JJ,Jc],[Jp,Je,Ja,Jd,Jb,Jc,YB],[Jp,Je,Ja,Jd,Jb,JT,Jf],[Jp,Je,Ja,Jd,Jb,Qt,Jf],[Jp,Je,Ja,KU,Jb,Jc,Jf],[Jp,Je,Ja,Ym,Jb,Jc,Jf],[Jp,Je,Ja,Jb,Vc,Jc,Jf],[Jp,Je,Ja,Jb,Jy,Jc,Jl],[Jp,Je,JL,Jd,Jb,Jc,Jf],[Jp,Je,Jd,Jb,Vb,Jc,Jf],[Jp,J4,Ja,Jd,Jb,Jc,Jf],[Jp,Qz,Ja,Jd,Jb,Jc,Jf],[0x3333000033333300,Je,Ja,Jd,Jb,Jc,Jf],[0x33330000ff33ff00,Je,Ja,Jd,Jb,Jc,Jf],[Zm,Je,Ja,Jd,Jb,Jc,Jf],[0x3333003333330000,Je,Ja,Jd,Jb,Jc,Jf],[0x3333030033330300,Je,Ja,Jd,Jb,Jc,Jf],[V5,Je,Ja,Jd,Jb,Jc,Jf],[Kz,Jg,Ja,Jd,Jb,Jc,J8,Jf],[Kz,Jg,Ja,Jd,Jb,Jc,Jf],[Zn,Jg,Ja,Jd,Jb,Jc,Jf],[0x3333330033330000,Je,Ja,Jd,Jb,Jc,Jf],[JA,Jg,Ja,Jd,Jb,Jc,Jk,Jf],[JA,Jg,Ja,Jd,Jb,Jc,Jf],[JA,JG,Ja,Jd,Jb,Jc,Jf],[JA,Je,Jn,Ja,Jd,Jb,Jf],[JA,Je,Ja,Jd,Jb,Jy,Jc,Jf],[JA,Je,Ja,Jd,Jb,Jc,Jl],[JA,Je,Ja,Jd,Jb,JT,Jf],[JA,Je,Jd,Jb,Jm,Jc,Jf],[JA,Je,Jd,Jb,Jc,Jj,Jf],[JA,Je,Jd,Jb,Jc,JS,Jf],[JA,Je,Jd,Jm,Jc,Jk,Jf],[0x33333300ffffff00,Je,Ja,Jd,Jb,Jc,Jf],[JY,Jg,Jn,Ja,Jd,Jb,Jc,Jf],[JY,Jg,Ja,Jd,Jb,Jc,Jj,Jf],[JY,Jg,Ja,Jd,Jb,Jc,Kf],[JY,Je,Ja,Jd,Jb,VH,Jc],[JY,Je,Ja,Jd,Jb,Jc,VK],[JY,Je,Ja,Jd,Jx,Jc,Jf],[JO,Jg,Ja,Jd,Jb,Jc,Jf],[JO,Jg,Ja,Jd,Jb,Jc,Jl],[JO,Je,Kd,Ja,Jd,Jb,Jc],[JO,Je,Jd,Jb,Jc,Jj,Jf],[JO,Je,Jd,Jb,Jc,Jj,Jl],[QR,Jg,Ja,Jd,Jb,Jc,Jf],[QR,Je,Jd,Jb,Jc,Jj,Jf],[Zo,Je,Ja,Jd,Jb,Jc],[0x333333ff00000000,Je,Ja,Jd,Jb,Jc,Jk],[Kc,Je,Ja,Jd,Jb,Jj,Jf],[Kc,Je,Ja,Jd,Jb,Jf],[XQ,Je,Ja,Jd,Jb,Jk,Jf],[XR,Jg,Ja,Jd,Jb,Jc],[XR,Je,Ja,Jd,Jb,Jm,Jc],[Zp,Je,Ja,Jd,Jb,Jc,Jf],[J0,Je,Ja,Jd,Jb,Jc],[J0,Je,Ja,Jd,Jb,Jc,Jf],[J0,Je,Ja,Jd,Jb,Jc,Jl],[KQ,Je,Ja,Jd,Jm,Jc,Jf],[KQ,Je,Ja,Jd,Jc,Jf],[Zr,Je,Ja,Jd,Jb,Jc,Jf],[0x33ff333300ff0000,Je,Ja,Jd,Jb,Jc,Jf],[XS,Je,Ja,Jd,Jb,Jc,Jj],[0x33ff33ff30f030f0,Je,Ja,Jd,Jb,Jc],[XT,Je,Ja,Jb,Jc,Jf],[0x3f330f003f330f00,Je,Ja,Jd,Jb,Jc,Jf],[Zs,Je,Ja,Jd,Jb,Jc,Jf],[QT,Je,Ja,Jd,Jb,Jc,Jf],[0x3f3f3f003f3f3f00,Je,Ja,Jd,Jb,Jc,Jf],[QU,Jg,Ja,Jd,Jb,Jc],[QU,Je,Ja,Jd,Jb,Jm,Jc],[QU,Je,Ja,Jd,Jb,Jc,Jj],[QU,Je,Ja,Jd,Jb,Jc,Jk],[XU,Jg,Ja,Jd,Jb,Jc,Jf],[Jg,XW,Ja,Jd,Jb,Jc,Jf],[Jg,XX,Ja,Jd,Jb,Jc,Jf],[Jg,0x5500ffff00000000,Ja,Jd,Jb,Jc],[Jg,XZ,Ja,Jd,Jb,Jc],[Jg,0x7530753075307530,Ja,Jd,Jb,Jc,Jf],[Jg,0x7733000077330000,Qj,Ja,Jd,Jb,Jc,Jf],[Jg,ZC,Ja,Jd,Jb,Jc,Jf],[Jg,Qj,Ja,Jd,Jb,Jc,Vd,Jf],[Jg,Qj,Ja,Jd,Jb,Jc,Jj,Jf],[Jg,Qj,Ja,Jd,Jb,Jc,Jl],[Jg,QW,Ja,Jd,Jb,Jc,Jj,Jf],[Jg,QW,Ja,Jb,Jc,Jl],[Jg,QX,Ja,Jd,Jb,Jc,Jl],[Jg,V8,Ja,Jd,Jb,Jc,Jj,Jf],[Jg,V8,Ja,Jd,Jb,Jc,Jf],[Jg,VA,Jn,Ja,Jd,Jb,Jc,Jf],[Jg,VA,Ja,Jd,Jb,Jc,Jj,Jf],[Jg,Ku,Ja,Jd,Jb,Jc,Jj,Jf],[Jg,Ku,Ja,Jv,Jb,Jc,Jf],[Jg,JI,Ja,Jd,Jb,Jc,Jf],[Jg,ZI,Ja,Jd,Jb,Jc,Jf],[Jg,ZM,Ja,Jd,Jb,Jc,Jf],[Jg,QA,Ja,Jd,Jb,Jc,Jf],[Jg,QB,Ja,Jd,Jb,Jc,Jf],[Jg,Jn,Ja,Kk,Jd,Jb,Jc,Jf],[Jg,Jn,Ja,Jd,KI,Jb,Jc,Jf],[Jg,Jn,Ja,Jd,Jv,Jb,Jc,Jf],[Jg,Jn,Ja,Jd,Jb,Jm,Jc,Jf],[Jg,Jn,Ja,Jd,Jb,Jy,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 847) (nx := stop_x_6) (decHints stop_P 1585 [0x25b795df8080459f,0xdf229f971dfd65df,0x4df2502042a20bd3,0xdf534df6bc3df003,0x02040105010504d3,0x4136f7f51ab4041b,0x41a34df581df5b01,0x0df641363a0df131,0x342b41681b34df3a,0xecf4846abfb465df,0x1020101c01431ab4,0x3b10423b1040a412,0x752df5a5244df1a1,0xf5030444df5144df,0x40456f505021a064,0xb615df13b13b5b1b,0x038d4df115df0302,0x33df0bb40eb03d6f,0x8b1bf0bb2ceb0ebf,0xf0803ab101303bb0,0x3df0203ab308b3f8,0xf202162c3df5b61c,0xb06216c3df61e55d,0x2024010808c3df2a,0x4df3060723ac3df0,0xf44df24c07240294,0x5436744dfcf1df13,0x527302844dfd70df,0x0203ab30860df230,0x52054df32c3bc3df,0xd85654df10b3d123,0xc1df231ac1df10b3,0x3d3bbeb1b2154dfa,0xd3bb33d33d2b2cbb,0xb154df254dfbb2b3,0xf895df62b33d33d2,0xfb31b31b263dab0d,0x54df81c10b354df3,0x2254dfbc1df172f5,0x632454df3fb32316,0xdf601300b012df23,0xdf1b3c16854df012,0xb1021050954dfcc3,0xc2f8f4df2b023b13,0x2f85df166fb54df0,0xb125cbdc104612db,0xdb61f85395df121d,0x0512104505d0a10b,0xd90df0f75df21042,0x15d1d90df1be54df,0x1013d54dfd90df80,0x010b17b410101080,0x264df17b17b10141,0x8f3464df070df502,0x70df8015d1070df0,0xdf2b01af13364df0,0x276f564df055f9f4,0x3074f30c11df6215,0x5b564dfaf1df0101,0xb1df653d560640c3,0xa64df1b51b864dfc,0xbe64df40404964df,0x3b2cb1bcb1b201b2,0xdf2bcb3b405df304,0xfa4df0adc64df733,0xb0d3dfeb0eb174df,0x3b3243df2be73dfc,0xdf153df2b9e0dfcb,0xdfcc2b4df080fd64,0x53df8b4040404274,0x4009f1d4df42b40e,0x038bbd8b030fc0df,0xc8b174df2d4df08b,0xcb09f274df86f8bc,0xb1b3b1bcb1fb8cb1,0x235c235c61bfb1bc,0xf170df21b205c2fb,0x5df02125c1b2b64d,0x031b11b21421df25,0x64df031cbc21df03,0xdd1df5774dfcbfbf,0x8d64dfdd1df1b031,0xcb1b2cb2cb5c205c,0xdfa21df2a1cb2cb1,0x21b21b2d21df1e64,0xc1b282074dfd21df,0xbcb1b2cb2cb1b205,0x61bcb41b01bcb5b1,0x305b5721df1b5c1b,0x61b274df721df1b0,0x4dfe90df1b0201b5,0xcb1cb1b0201b8137,0x3df2fb2cb2032cb1,0xfb1bcb1b3b1bcb4d,0x2a1cb2cb1cb1b61b,0x1df235c20a2acb5c,0x1025b0b5ba74dfc9,0x90df1cb2cb1cb1b0,0xb74df690df202316,0xcb303cb22f3db301,0x74dfcb4042bc74df,0x8f2afbd2dfe74dfc,0xb08b06d3dfd74df1,0xfdb301cb2cb1cb08,0xfcb303cba6f3484d,0x084dfcb4042b084d,0xdf20f96f32f284df,0xf2cb2cb203dbf184,0x0a1df12808d3df28,0x20103121fc1084df,0x384df42fcba11df0,0xff01df20231f01df,0xb2384df38f13184d,0x02cb31fc1cb2cb1c,0x4df171df253df131,0x253df2301fc13128,0xdf0af4dfa2424231,0x0402b715df40a154,0xdf020204bb042b0a,0x5cff11df1026a021,0xb01b0ca1a0cdb6a1,0x784df4091fdf4df2,0xfef4df8b4ebf048f,0xb6f884df0684dfd2,0x1df063dfebf684df,0x5b5161680684df51,0xf215b784dfea0df1,0xea0df25b525bbd3d,0xfbd3df5b15b884df,0x84df02b42b01ca3d,0xb84dfc61df1b84fb,0x32df26207632df01,0x2ab412070bc84df6,0x28f84df350df21b4,0x50df2c83df194df1,0x0df8663df064df13,0x4df61610b094df35,0x2cb2cb262cd3df29,0xd45dfa42b45dd3df,0xb1360c1df142abfb,0x16821494df0c1df0,0x64df1b3df52640df,0x4df640df763df1b1,0x40df994df5121659,0xdf640df503062b26,0xf1b2ed3df6565694,0x0df2301029b2640d,0xed3df2565794df64,0x94df89da3df894df,0x1982fc94df8196ca,0x9abcd0b94df41210,0xb2fd3dfd94df010b,0x0c419f23b2350123,0x3b5b1b0c4a52df1a,0xf101042023b5b25b,0xbe94df252df7963d,0x010363231cb71200,0x0df1f94df312df23,0x4df270df5031b227,0xeb4323232321b20a,0xb46b148b2a4dfbb4,0x2a4df612df2140ba,0x37b21452ab413101,0xb3fba04b50df7b30,0x7b3bb6e3df5a4df2,0xdfabb0303434d3b3,0x2b478f6a4df30544,0xce2df8a4df8b0eb4,0x3cb33b0d9f32b030,0xf388f2bacb3e4f3b,0xdf303cb3b3cb2b5d,0xf215df030308bff4,0x4df8b039a4df8a4d,0xdffd4df8b3098f9a,0x94f8b7a4df0305a4,0xb33ba8f33bbc3b3a,0x4dfa7b3bbc3b3cb3,0x04040304043a8faa,0x2a4df315dff94df3,0x225dfe94df0bb030,0x005dfbb0bb0bb4bb,0x0b64dfbb0bb4bb2b,0x105dfbb0bb02b02b,0xb0bbea4df0bb402b,0xb3404b50df7b3037,0xb0bb08e3df0b4df2,0x4df0bb402b205dfb,0x030da5df7b30bb1b,0x36d4b4df2bbb4df4,0xc4df40c54df32b30,0xdfeb0ea5dfb8f2b0,0xf3c4df40de4df854,0x2bf73dfdbfe3df0b,0xdf407b30f6f03c8f,0xf7b4df2bdb4dffb4,0x64df02b030cc0381,0x00b53df2b1c4df48]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[Jg,Jn,Ja,Jd,Jb,Jc,Jf,VQ],[Jg,Jn,Ja,Jd,Jb,Jc,Jf,JK],[Jg,Jn,Ja,Jd,Jb,Jc,Jf,Jl],[Jg,Jn,Ja,Jd,Jb,Jc,Jf,Kj],[Jg,Jn,Ja,Jd,Jb,Jc,Jl],[Jg,Jn,Ja,Jd,Jb,J8,Jf],[Jg,Jn,Ja,Jd,Jb,Jj,Jf],[Jg,Jn,Ja,Jd,Jb,Jk,Jf],[Jg,Q0,Ja,Jd,Jb,Jc,Jf],[Jg,VC,Ja,Jd,Jb,Jc,Jf],[Jg,Q1,Ja,Jd,Jb,Jc,J8,Jf],[Jg,Q1,Ja,Jd,Jb,Jc,Jf],[Jg,ZQ,Ja,Jd,Jb,Jc,Jf],[Jg,JR,Ja,Jd,Jb,Jc,Jk,Jf],[Jg,JR,Ja,Jd,Jb,Jc,Jf],[Jg,KA,Ja,Jd,Jb,Jc,Jj,Jf],[Jg,KA,Ja,Jd,Jb,Jc,JK],[Jg,ZR,Ja,Jd,Jb,Jc,Jf],[Jg,Kd,Ja,Jd,Jb,Jc,Jf],[Jg,Kd,Ja,Jd,Jb,Jc,Jl],[Jg,Q2,Ja,Jd,Jb,Jc,Jf],[Jg,Ja,ZS,Jd,Jb,Jc,Jf],[Jg,Ja,Ks,Jd,Jb,Jc,Jf],[Jg,Ja,Qm,Jd,Jb,Jc,Jf],[Jg,Ja,J1,Jd,Jb,Jc,Jf],[Jg,Ja,Yb,Jd,Jb,Jc,Jf],[Jg,Ja,KR,Jd,Jb,Jc],[Jg,Ja,JL,Jd,Jb,Jc,Jf],[Jg,Ja,0xd5c0d5c0d5c0d5c0,Jd,Jb,Jc,Jf],[Jg,Ja,Yd,Kk,Jd,Jb,Jc,Jf],[Jg,Ja,K6,Jd,Jb,Jc,Jf],[Jg,Ja,Qn,Kk,Jd,Jb,Jc],[Jg,Ja,Qn,Jd,Jb,Jc],[Jg,Ja,Kk,Jd,Jb,Jc,Jj,Jf],[Jg,Ja,Kk,Jd,Jb,Jc,Jl],[Jg,Ja,VG,Jd,Jb,Jc,Jf],[Jg,Ja,KS,Jd,Jb,Jc,Jj,Jf],[Jg,Ja,KT,Jd,Jb,Jc,Jj,Jf],[Jg,Ja,Q7,Jb,Jc,Jf],[Jg,Ja,Jd,Z8,Jb,Jc,Jf],[Jg,Ja,Jd,KI,Jb,Jc,Jj,Jf],[Jg,Ja,Jd,Xh,Jb,Jf],[Jg,Ja,Jd,KJ,Jb,Jc,Jf],[Jg,Ja,Jd,Jv,Jb,Jc,Jj,Jf],[Jg,Ja,Jd,JX,Jc,Jj,Jf],[Jg,Ja,Jd,Jb,Kv,Jc,Jf],[Jg,Ja,Jd,Jb,J6,Jc,Jf],[Jg,Ja,Jd,Jb,Xj,Jc],[Jg,Ja,Jd,Jb,KV,Jc],[Jg,Ja,Jd,Jb,QD,Jc,Jf],[Jg,Ja,Jd,Jb,Kn,Jc,Jf],[Jg,Ja,Jd,Jb,Qs,Jc,Jf],[Jg,Ja,Jd,Jb,KD,Jm,Jc,Jf],[Jg,Ja,Jd,Jb,Jx,Jc,Jf],[Jg,Ja,Jd,Jb,JJ,Jm,Jc],[Jg,Ja,Jd,Jb,JJ,Jc],[Jg,Ja,Jd,Jb,Jm,Jc,Jj,Jf],[Jg,Ja,Jd,Jb,Jm,Jc,Jl],[Jg,Ja,Jd,Jb,KF,Jc,Jf],[Jg,Ja,Jd,Jb,Jy,Jc,Jj,Jf],[Jg,Ja,Jd,Jb,Xp,Jc,Jl],[Jg,Ja,Jd,Jb,Jc,VK,Jf],[Jg,Ja,Jd,Jb,Jc,JD,Jf],[Jg,Ja,Jd,Jb,Jc,Xr,Jf],[Jg,Ja,Jd,Jb,Jc,K9],[Jg,Ja,Jd,Jb,Jc,JF,Jf],[Jg,Ja,Jd,Jb,Jc,VM,Jf],[Jg,Ja,Jd,Jb,Jc,Qt,Jf],[Jg,Ja,Jd,Jb,Jc,J8,Jj,Jf],[Jg,Ja,Jd,Jb,Jc,J8,Jl],[Jg,Ja,Jd,Jb,Jc,Vd,Jf],[Jg,Ja,Jd,Jb,Jc,Xu,Jf],[Jg,Ja,Jd,Jb,Jc,Xv,Jj,Jf],[Jg,Ja,Jd,Jb,Jc,JaP,Jf],[Jg,Ja,Jd,Jb,Jc,VN,Jf],[Jg,Ja,Jd,Jb,Jc,Jj,Xw,Jf],[Jg,Ja,Jd,Jb,Jc,Jj,Ki,Jf],[Jg,Ja,Jd,Jb,Jc,Jj,Vf,Jf],[Jg,Ja,Jd,Jb,Jc,Jj,Jk,Jf],[Jg,Ja,Jd,Jb,Jc,Jj,JS,Jf],[Jg,Ja,Jd,Jb,Jc,Jj,Jf,VQ],[Jg,Ja,Jd,Jb,Jc,Jj,Jf,JK],[Jg,Ja,Jd,Jb,Jc,Jj,Jf,Jl],[Jg,Ja,Jd,Jb,Jc,Jj,Jf,Kj],[Jg,Ja,Jd,Jb,Jc,Jj,Jf,Kf],[Jg,Ja,Jd,Jb,Jc,Jj,Jf,Vi],[Jg,Ja,Jd,Jb,Jc,Jj,Jl],[Jg,Ja,Jd,Jb,Jc,Xw,Jf],[Jg,Ja,Jd,Jb,Jc,Jk,Jl],[Jg,Ja,Jd,Jb,Jc,JS,Jf],[Jg,Ja,Jd,Jb,Jc,Qb],[Jg,Ja,Jd,Jb,Jc,Qc],[Jg,Ja,Jd,Jb,Jc,Xz],[Jg,Ja,Jd,Jb,Jc,Qd],[Jg,Ja,Jd,Jb,Jc,YA],[Jg,Ja,Jd,Jb,Jc,0xffffffffaaff0000],[Jg,Ja,Jd,Jb,Jc,Vh],[Jg,Ja,Jd,Jb,Jc,YC],[Jg,Ja,Jd,Jb,Jc,XA],[Jg,Ja,Jd,Xk,Jc,Jf],[Jg,Ja,Jd,JB,Jc,Jf],[Jg,Ja,Jd,Jx,Jc,Jf],[Jg,Ja,Jd,Jm,Jc,Jk,Jf],[Jg,Ja,KU,Jb,Jc,Jf],[Jg,Ja,KI,Jb,Jc,Jl],[Jg,Ja,Yn,Jb,Jc,Jf],[Jg,Ja,Jb,Jy,Jc,Jl],[Zw,Ja,Jd,Jb,Kv,Jc,Jf],[V6,Ja,Jd,Jb,J6,Jc,Jf],[Zy,Ja,Jd,Jb,QD,Jc,Jf],[0x5511550055115500,Ja,Jd,Jb,Kn,Jc,Jf],[Zz,Ja,Jd,Jb,Qs,Jc,Jf],[K5,Ja,Jd,Jb,Jx,Jc,Jf],[K5,Ja,Jd,Jx,Jc,Jf],[JQ,Ku,Ja,Jd,Jb,Jc,Jf],[JQ,Jn,Ja,Jd,Jb,Jc,Jf],[JQ,Ja,Ke,Jd,Jb,Jc,Jf],[JQ,Ja,KC,Jd,Jb,Jc,Jf],[JQ,Ja,Jd,Jb,KD,Jc,Jf],[JQ,Ja,Jd,Jb,JJ,Jm,Jc],[JQ,Ja,Jd,Jb,JJ,Jc],[JQ,Ja,Jd,Jb,Jm,Jc,Jl],[JQ,Ja,Jd,Jb,Jc,Jj,Jf],[JQ,Ja,Jd,Jb,Jc,JS,Jf],[JQ,Ja,Jd,Jb,Jc,Jl],[JQ,Ja,Jd,Jm,Jc,Jk,Jf],[Vu,Ja,Jd,Jb,KF,Jc,Jf],[QV,Jn,Ja,Jd,Jb,Jc,Jf],[QV,Ja,Jd,Jb,Jc,Jj,Jf],[JG,Ku,Ja,Jd,Jb,Jc,Jf],[JG,Jn,Ja,Jd,Jb,Jk,Jf],[JG,JR,Ja,Jd,Jb,Jc,Jf],[JG,Ja,Kl,Jd,Jb,Jc,Jf],[JG,Ja,Jd,Jb,Jc,Jj,Jf],[JG,Ja,Jd,Jb,Jc,Jk,Jl],[JG,Ja,Jd,Jb,Jc,JS,Jf],[JG,Ja,Jd,Jb,Jc,Jl],[JG,Ja,Jd,Jm,Jc,Jk,Jf],[Vv,Ja,Jd,Jb,Jc,Jj,Jf],[Vv,Ja,Jd,Jb,Jc,JS,Jf],[Qy,Jn,Ja,Jd,Jb,Jc,Jf],[Qy,Ja,Jd,Jb,Jc,Jj,Jf],[Qj,Ja,Kk,Jd,Jb,Jc,Jf],[Je,Ku,Ja,Jd,Jb,JT,Jf],[Je,JI,Ja,JL,Jd,Jb,Jc],[Je,JI,Ja,JH,Jd,Jb,Jc],[Je,0xc0c0ffc0c0c0ffc0,Ja,Jd,Jb,Jc,Jf],[Je,J9,Ja,Jd,KJ,Jb,Jc,Jf],[Je,J9,Ja,Jd,JJ,Jm,Jc],[Je,J9,Ja,Jd,Jm,Jc,Jl],[Je,ZO,Ja,Jd,Jb,J6,Jc,Jf],[Je,QA,Ja,Jd,Jb,Jc,Jl],[Je,QA,Jd,Jb,Jm,Jc,Jf],[Je,0xcc00fcf0cc00fcf0,Ja,Jd,Jb,Jc,Jf],[Je,X7,Ja,Jd,Jb,KF,Jc,Jf],[Je,QB,Jd,Jb,Jm,Jc,Jf],[Je,QB,Jd,Jb,Jc,Jj,Jf],[Je,ZP,Ja,Jd,Jb,Jc,Jf],[Je,Jn,Ja,Ks,Jd,Jb,Jf],[Je,Jn,Ja,Jd,Jv,Jb,Jk,Jf],[Je,Jn,Ja,Jd,JX,Jb,Jj,Jf],[Je,Jn,Ja,Jd,J5,Jb,Jc,Jl],[Je,Jn,Ja,Jd,Jb,J6,Jf],[Je,Jn,Ja,Jd,Jb,JB,Jc,Jf],[Je,Jn,Ja,Jd,Jb,JJ,Jc],[Je,Jn,Ja,Jd,Jb,Jm,Jk,Jf],[Je,Jn,Ja,Jd,Jb,Jy,Jk,Jf],[Je,Jn,Ja,Jd,Jb,Yu,Jf],[Je,Jn,Ja,Jd,Jb,VL,Jf],[Je,Jn,Ja,Jd,Jb,JF,Jf],[Je,Jn,Ja,Jd,Jb,JT,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 847) (nx := stop_x_6) (decHints stop_P 1621 [0xfa5dfab04030359f,0x94df4b15df254df0,0x5dfeb0b5df4c4df4,0xfbf694df02b404c1,0x306e0df03163df2b,0x08b01b5df8b34040,0x8b9b4dfcc0c4df8b,0x5df38beb8b08b40f,0xf794df8b08b08bd1,0xbf1c4dfab4df594d,0xfdb2b263dfcb4dff,0xbcb2b02b7b2bda5d,0x4df8bc74dfbb4df2,0xbb4dffb2bbe3df9b,0x94dff84dfbbaa4df,0xbbb4c4df2b3c4df0,0x5b4dfce3dfab4df8,0xfe83dfd83dfdb4df,0x2b7b2bfbdb2bf83d,0xdfdbfb4df2bcb2b0,0xfcb4df8b084dfdb4,0xbcb02b4ebbb4de3d,0xf6f3034bb6c4df4b,0xbb4042b0db30ebbb,0xb30303ebbb7c4df3,0x2bbbdb2f2dfa0cbd,0xfbbebbb0bbdbbbdb,0x4df34bb0bb2bdb31,0xb03f3df8c4dfbb9c,0xb37a5df08b408b0b,0xb450df3f2dfa0cbd,0xbdb31fbbebbb0bbd,0xc4dfbb3bb4bb0bb2,0x3dfac4df173dfdbb,0xf0a0a74df450df4f,0x2b0bbc84df04805d,0xf402b905dfbb02b0,0x2fa05df8b4bbcc4d,0xf2dfdc4df0684dff,0xf0bb02b42b684df4,0x02b02b0bb0bbec4d,0x4df3f80df303032b,0x13df5f2df525df3b,0x3df03b4dfdb30eb6,0xf625df4eb4042b44,0xf3b33b4fb02b713d,0xdf3b3033af2bf63d,0xf404bb3af3bbc093,0x02b02b02b0cf5d4d,0x47f2df8d4df8b42b,0x5df2b0374df2c4df,0x3032ca404433df51,0x3037b303533dfa2b,0x31f3db3bb7dcd4df,0x43adb31f37bbba2b,0x833dfcd4df3dcf43,0x8f2dfdd4df4b4df4,0xcb3a33df2b3c64df,0xf38b030a52fdd4df,0xb32b3bed4df0933d,0xbc193df3b3034af2,0xffd4df404bb4af3b,0xdfa34df415df7f3d,0x7c2e4df3e4df34e4,0x08b8cfbb0308c040,0xdf2ba54df3bbfb03,0xdfb54dfea4df0bf2,0x02b03c2fbe4df125,0xeb5af2b2c303402b,0xc73df30ce4dfeb2b,0xdf4045af2b0d73df,0x3df3b204df0eb3c4,0xf3b7bf030d8f2b08,0xe4df6af450df5b4d,0xc3b1cfee4df37f02,0xba60df34046af7bb,0xcab03434d37b3dbb,0x7cfd54df3bb30302,0xdf8b0eb42b4ff2df,0xdfa8b032c07af0f4,0xaf2bcbaccb3fba43,0x2b030bb302ca2b38,0xb32d03a5dfc43dfa,0xb3bbfb07f1f4df37,0x44a5dfadba2b37bd,0x53df31f4df043ab3,0x03df2f4df7b4df43,0x2b33bae0dfd64df2,0x05f2f4df33b553df,0x453df38b03030ccf,0x4df3bb03fb3f4df0,0x0df0fb0303df2b36,0x25df564df1b4df4e,0xdf8b055f5f4df303,0xb08b0c6f133df705,0xf3b5cf02b42bbb08,0x73df3b2b3bbbe15d,0xbcf3df6f4df03032,0xf40abc393df3b2d3,0x8b4eb48b2bbb744d,0xdf844df49af7f4df,0xf515dfbbb03df8b4,0x03032c048b40b74d,0x03038b2b0615df8b,0x2be64df715df408b,0xe74df9c4df3402b0,0x9b4df03033b50f30,0xd74df38c4dfc03df,0x308b3bbb3b2b5df0,0x3df3bdf3dfff4df0,0xdf8b0302c40abc49,0x408b038b02bbb225,0xbb42b42b4305df0a,0xdf33b4805df2b02b,0x33b4b3df7e4dfe74,0xc05df0a33dfb4fbc,0x8b08b693df08b35f,0x3df3b793df04e4df,0x4dfbc4dffb3d8fba,0x284dfbc037b33b28,0xfbc33b7b3df8e4df,0xa2fd05df0553df21,0x2b893df4c4df4043,0x4dfcc4df404043bf,0xf40993df29f4eb78,0x0430fd0df91f505d,0xbf4b84dfec4df2b4,0xb93df0b84df40409,0x0305df3bffa3df3b,0x030bd9a4df125df4,0xdc4dfa4f8bab4df3,0xf373df325df884df,0x9f8cbbf030eb3e4d,0x3df8bf303ee4df02,0x2f0605dfa4f40fc9,0x3eb3cbb4fbb4df3d,0x0df303437bbc3030,0xc4dfc4fcb4df030f,0x3030473df184df3a,0x3eb3cb21fdb4dfbc,0xdf8b0303437bbc30,0xdf015df8b0aaff05,0xdf115df8b02b0703,0x903df215df8b0803,0x2b08b315dfbb02b0,0xb4df944df02b02b0,0xf64df213dfa15dfe,0x2bfb3db3bb425df4,0x2bdb3bb3de4dfbba,0xc15df8b3ab15dfbb,0x2ba2b104dfad15df,0x32b3bbbaffb4df03,0x074dff15dfbb032b,0x13df125df0c4df40,0xf06f0df02b174df4,0xdf513df325df1c4d,0x4101ab17b141f274,0xfe54df1b725dfeb0,0x43dfa8b641b0813d,0x30bb30290df2324b,0xbbfb31fd43dfa8b0,0xb3bbadba2b37bdb3,0x3825dfbba2b31f3d,0x3a925dfbb2bdb3bb,0x4dfab25dfa25df8b,0xf1ab101302ba2b60,0xdb354df108dbce1d,0x013db1ab101f25df,0xdb1ab108010ab101,0xe40df8dbf25df131,0x38ab1ab101ab1ab4,0x25df010314ab1ab0,0x1fb3d93df83b13be,0x1ab1d93df30d25df,0x0f25df31a1301010,0xb464df3035df03fb,0x6db4640fb0a13df2,0xb08b135dfdb6eb60,0xb1b61b63bdb1b648,0x2ab308b305b0c3b5,0xb704df28b202db23,0xb2b2054df3202db2,0x20804df232ab202d,0x30b13df8b03435df,0x02323b904df023ab,0x4bcfe93df23b39f2,0x35df32a60df30302,0x20403ab2e93df303,0x3b13b32b32b32030,0x30535df1acf93df2,0xb9c23201ab1f93df,0x35dfdb454df0c02d,0xb4c23bdb0c242026,0x010203bb2b5df023,0x55df676cf801df14,0xc35dfda4df01671f,0xfb35dfa44df765df,0xdfa44df0190f265d,0xb8315b52474dfa35,0x4df128c94df16165,0x25dff6f145df80d9,0xb4dfe01df1b01307,0x2017b13216138360,0x5df811df02024020,0x400bc13dfa013003,0x5b21b4df912df042,0x2522b4df821df0c3,0x121013b4df702df5,0x5df2cf28954df012,0xf01c194df5b4df54,0x385df1ab0df06a1d,0x26161894dfb75df0,0x7cf2b1df5363df21,0xeb4df405851b3c1b,0x2745df403030dbfb,0x87b4df7e1dfab101,0x641295df3554df14,0xf0645df1b84885df,0xf127bdbfb4df9e1d,0xdf5db5b1df02645d,0x20261fdb845df964,0x2052020261fdb0c0,0x202028b4dfb70df0,0x10261fdb5c1b2524,0x4101395dfdb654df,20955]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[Je,Jn,Ja,Jd,Jb,Jj,Jl],[Je,Jn,Ja,Jd,Jb,Yz,Jf],[Je,Jn,Ja,Jd,Jb,Jk,Jl],[Je,Jn,Ja,Jd,Jb,JS,Jf],[Je,Jn,Ja,Jd,Jm,Jk,Jf],[Je,Jn,Ja,Jb,Vc,Jc,Jf],[Je,Jn,Ja,Jb,Jy,Jc,Jl],[Je,Jn,JL,Jd,Jb,Jc,Jf],[Je,Jn,Jd,Jv,Jb,Jj,Jf],[Je,Jn,Jd,Jb,Vb,Jc,Jf],[Je,Jn,Jd,Jb,Jj,Jf,JK],[Je,V9,Ja,Jd,Jb,Jc,Jl],[Je,Q0,Jd,Jb,Jm,Jc,Jf],[Je,Q0,Jd,Jb,Jc,Jj,Jf],[Je,0xcccc0000ffccff00,Ja,Jd,Jb,Jc,Jf],[Je,VB,Ja,Jd,Jb,Jc,Jl],[Je,VB,Jd,Jb,Jc,Jj,Jf],[Je,VC,Jd,Jb,Jm,Jc,Jf],[Je,VC,Jd,Jb,Jc,Jj,Jf],[Je,JR,Ja,Kl,Jd,Jb,Jc,Jf],[Je,JR,Ja,Jd,Jb,Jc,Jl],[Je,JR,Jd,Jb,Jm,Jc,Jf],[Je,JR,Jd,Jb,Jc,Jj,Jf],[Je,JR,Jd,Jb,Jc,JS,Jf],[Je,JR,Jd,Jm,Jc,Jk,Jf],[Je,0xcccccc00ffffff00,Ja,Jd,Jb,Jc,Jf],[Je,KA,Ja,X8,Jd,Jb,Jc],[Je,Kd,Ja,Jd,J5,Jb,Jc],[Je,Kd,Jd,Jb,Jc,Jj,Jf],[Je,Kd,Jd,Jb,Jc,Jj,Jl],[Je,Q2,Ja,Jd,Km,Jb,Jc],[Je,Q2,Jd,Jb,Jc,Jj,Jf],[Je,Ja,0xccccccccff00ff00,Jd,Jb,Jc],[Je,Ja,Ql,Jd,Jb,Jc,Jl],[Je,Ja,ZT,Jd,Jb,Jc,Jf],[Je,Ja,VD,Jd,Jb,Jc,Jf],[Je,Ja,VD,Jd,Jb,Jc,Jl],[Je,Ja,Xb,Jd,Jb,Jc,Jf],[Je,Ja,Xb,Jd,Jb,Jc,Jl],[Je,Ja,0xccccffffccccffcc,Jd,Jb,Jc,Jf],[Je,Ja,Xc,Jd,Jb,Jl],[Je,Ja,Ya,Jd,Jc,Jk,Jf],[Je,Ja,0xccffcccc00ff0000,Jd,Jb,Jc,Jf],[Je,Ja,J1,Jd,Jb,Jy,Jc,Jf],[Je,Ja,J1,Jd,Jb,Jc,Jl],[Je,Ja,Xd,Jd,Jb,Jc],[Je,Ja,0xcfcc0f00cfcc0f00,Jd,Jb,Jc,Jf],[Je,Ja,J2,Jd,Jb,Jc],[Je,Ja,J2,Jd,Jb,Jc,Jf],[Je,Ja,ZU,Jd,Jb,Jc,Jf],[Je,Ja,KR,Jd,Jb,Jm,Jc],[Je,Ja,KR,Jd,Jb,Jc,Jj],[Je,Ja,KR,Jd,Jb,Jc,Jk],[Je,Ja,JL,Jd,Jb,JB,Jc],[Je,Ja,JL,Jd,Jb,Jc,JF],[Je,Ja,JL,Jd,Jb,Jc,Jk,Jf],[Je,Ja,JH,Jd,Jb,Jc,JF],[Je,Ja,0xf000fcccf000fccc,Jd,Jb,Jc,Jf],[Je,Ja,Q4,Jd,Jb,Jc,JD,Jf],[Je,Ja,Ke,Jd,Jb,JJ,Jc],[Je,Ja,Ke,Jb,JaH,Jc,Jf],[Je,Ja,KB,Jd,Jb,Jm,Jc],[Je,Ja,KB,Jd,Jb,Jc],[Je,Ja,KB,Jd,Jb,Jc,Jf],[Je,Ja,0xf0c0ffccf0c0ffcc,Jd,Jb,Jc,Jf],[Je,Ja,KC,Jd,Jb,JT,Jf],[Je,Ja,0xf0f000c0f0f000c0,Jd,Jb,Jc,JD,Jf],[Je,Ja,Z1,Jd,Jb,JT,Jf],[Je,Ja,0xf0f0c000f0f0c000,Jd,Jb,Jc,QF,Jf],[Je,Ja,KS,Jd,JX,Jb,Jc,Jf],[Je,Ja,KS,Jb,Jc,Jj,Jl],[Je,Ja,KS,Jb,Jc,Vf,Jf],[Je,Ja,Z2,Jb,Jc,Jj,Jf],[Je,Ja,KH,Jd,Jb,Jc,Jj,Jf],[Je,Ja,KH,Jd,Jb,Jc,Jf],[Je,Ja,Kl,Jb,Jc,Xy,Jf],[Je,Ja,K1,Jd,Jb,Jc,Jf],[Je,Ja,Kt,Jb,Jm,Jc,Jf],[Je,Ja,Kt,Jb,Jc,Jj,Jf],[Je,Ja,Kt,Jb,Jc,Jk,Jf],[Je,Ja,Kt,Jb,Jc,JS,Jf],[Je,Ja,KT,Jd,Jb,Jc,JD,Jf],[Je,Ja,Q7,Jb,Jm,Jc,Jf],[Je,Ja,Q7,Jb,Jc,Jj,Jf],[Je,Ja,Q7,Jb,Jc,Jk,Jf],[Je,Ja,0xf0f0f0f0f0f0f000,Jb,Jc,Jk,Jf],[Je,Ja,Jd,Z4,Jb,Jm,Jc],[Je,Ja,Jd,0xf0fc00ccf0fc00cc,Jb,Jc,Jf],[Je,Ja,Jd,Xf,Jb,Jc,JD,Jf],[Je,Ja,Jd,Z7,Jb,Jc,Jj,Jf],[Je,Ja,Jd,Z7,Jb,Jc,Jf],[Je,Ja,Jd,0xf3c0f3c0f3c0f3c0,Jb,Jc,Jf],[Je,Ja,Jd,0xf3f03300f3f03300,Jb,Jc,Jf],[Je,Ja,Jd,0xf3f3f300f3f3f300,Jb,Jc,Jf],[Je,Ja,Jd,Jae,KJ,Jb,Jc,Jf],[Je,Ja,Jd,0xfc00fcfcfc00fcfc,Jb,Jc,Jf],[Je,Ja,Jd,Jaf,Jb,Jc,Jf],[Je,Ja,Jd,0xfcf0cc00fcf0cc00,Jb,Jc,Jf],[Je,Ja,Jd,Xh,Jb,Jm,Jf],[Je,Ja,Jd,Qq,Jb,Jc,Jk,Jf],[Je,Ja,Jd,Qq,Jb,Jc,Jf],[Je,Ja,Jd,QC,Jb,Jc,Jk,Jf],[Je,Ja,Jd,Jv,Jb,Kn,Jc,Jf],[Je,Ja,Jd,Jv,Jb,Jx,Jc,Jf],[Je,Ja,Jd,Jv,Jb,Jc,JD,Jf],[Je,Ja,Jd,Jv,Jx,Jc,Jf],[Je,Ja,Jd,JX,Jb,Jc,Jj,Jl],[Je,Ja,Jd,JX,Jc,JS,Jf],[Je,Ja,Jd,0xff00cc00ffffcccc,Jb,Jc,Jj,Jf],[Je,Ja,Jd,Km,Jb,Jc,VK],[Je,Ja,Jd,Km,Jb,Jc,Jj,Kf],[Je,Ja,Jd,Km,Jx,Jc,Jf],[Je,Ja,Jd,Yo,Jb,Jc],[Je,Ja,Jd,J5,Jb,Jc,Jj,Jl],[Je,Ja,Jd,J5,Jc,Jk,Jl],[Je,Ja,Jd,Jb,VH,Jc,Jj,Jf],[Je,Ja,Jd,Jb,0xff00ff00ffffffcc,Jc,Jj,Jf],[Je,Ja,Jd,Jb,Jao,Jc,Jj,Jf],[Je,Ja,Jd,Jb,Jaq,Jc,Jj,Jf],[Je,Ja,Jd,Jb,Xi,Kv,Jc],[Je,Ja,Jd,Jb,0xff00ffcc0000cccc,Jc,Jf],[Je,Ja,Jd,Jb,Kv,Jc,Jl],[Je,Ja,Jd,Jb,0xff00ffccffccffcc,Jc,Jf],[Je,Ja,Jd,Jb,J6,Jc,Jj,Jf],[Je,Ja,Jd,Jb,Jas,Jc,Jf],[Je,Ja,Jd,Jb,Xj,Jm,Jc],[Je,Ja,Jd,Jb,0xff00ffffcc00cccc,Jc,Jf],[Je,Ja,Jd,Jb,Qr,Jc],[Je,Ja,Jd,Jb,Qr,Jc,Jf],[Je,Ja,Jd,Jb,Qr,Jc,Jl],[Je,Ja,Jd,Jb,Yp,Jc,JK],[Je,Ja,Jd,Jb,0xff00ffffff00ffcc,Jc,Jf],[Je,Ja,Jd,Jb,Jat,Jc,Jf],[Je,Ja,Jd,Jb,Jat,Jc,Jl],[Je,Ja,Jd,Jb,0xff0cffccff0cffcc,Jc,Jf],[Je,Ja,Jd,Jb,KV,Jm,Jc],[Je,Ja,Jd,Jb,KV,Jc,Jj],[Je,Ja,Jd,Jb,KV,Jc,Jk],[Je,Ja,Jd,Jb,JB,Jc,Jj,Jf],[Je,Ja,Jd,Jb,QD,Jc,Jj,Jf],[Je,Ja,Jd,Jb,Jav,Jc,Jf],[Je,Ja,Jd,Jb,0xff33ff0033330000,Jc,Jf],[Je,Ja,Jd,Jb,Kn,Jc,Jl],[Je,Ja,Jd,Jb,0xff33ff30ff33ff30,Jc,Jf],[Je,Ja,Jd,Jb,Yr,Jc,Jf],[Je,Ja,Jd,Jb,Yr,Jc,Jl],[Je,Ja,Jd,Jb,Jax,Jc,Jf],[Je,Ja,Jd,Jb,Jax,Jc,Jl],[Je,Ja,Jd,Jb,0xff33ff33ff330000,Jc,Jf],[Je,Ja,Jd,Jb,0xff33ff33ff33ff00,Jc,Jf],[Je,Ja,Jd,Jb,Qs,Jc,Jj,Jf],[Je,Ja,Jd,Jb,VJ,Jc,Jf],[Je,Ja,Jd,Jb,0xffc0ffccffc0ffcc,Jc,Jf],[Je,Ja,Jd,Jb,KD,JJ,Jc],[Je,Ja,Jd,Jb,KD,JS,Jf],[Je,Ja,Jd,Jb,0xffcc0000ffccffcc,Jc,Jf],[Je,Ja,Jd,Jb,0xffcc0f0cffcc0f0c,Jc,Jf],[Je,Ja,Jd,Jb,JaA,Jc,Jf],[Je,Ja,Jd,Jb,KL,Jc,Jl],[Je,Ja,Jd,Jb,0xffccff00cccc0000,Jc,Jf],[Je,Ja,Jd,Jb,Jx,Jc,Jf,JK],[Je,Ja,Jd,Jb,Jx,Jc,Jf,Jl],[Je,Ja,Jd,Jb,Jx,Jc,Jl],[Je,Ja,Jd,Jb,0xffccff00ffccffcc,Jc,Jf],[Je,Ja,Jd,Jb,0xffccff0cffccff0c,Jc,Jf],[Je,Ja,Jd,Jb,0xffccffc0ffccffc0,Jc,Jf],[Je,Ja,Jd,Jb,JJ,Jc,Jj],[Je,Ja,Jd,Jb,JJ,Jc,Jk],[Je,Ja,Jd,Jb,JJ,Jc,JS],[Je,Ja,Jd,Jb,JJ,Jc,Ja0],[Je,Ja,Jd,Jb,0xffccffcc0000ffcc,Jc,Jf],[Je,Ja,Jd,Jb,Vb,Jc,Kf],[Je,Ja,Jd,Jb,KE,Jm,Jc],[Je,Ja,Jd,Jb,KE,Jc],[Je,Ja,Jd,Jb,KE,Jc,Jf],[Je,Ja,Jd,Jb,KE,Jc,Jl]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 847) (nx := stop_x_6) (decHints stop_P 1512 [0xf1ab4df5c1df159f,0xfdb2a3df2156294d,0xa1df020562420261,0x25845df202cb4df7,0x4df8db4dfc80df21,0xe1df91011c151239,0xb121212264df1219,0x1b06e95dfdb661fd,0x1bdb65c6460764df,0xf361c4df8b1df050,0x0a64df1b0505f95d,0x0106845df5994df6,0x4101082c4df5b0df,0xdfe02df1b8b45df1,0xf82b414df65683c4,0xdb1410161fdb3a3d,0xa3df14c4df6c1df1,0x025c4df990df2624,0x573df62825203052,0xa424a4140bac45df,0x5ba5b26c4df861df,0x08db0c42631f0ca2,0xdf2023b202062024,0xb81df1610b320514,0xdf4010101317c4df,0xf614df6d13df2f45,0xdf25202ac4df111d,0xf623e84df2021d50,0x3230b30b00b3673d,0x714df2bc4df271df,0x3232323d84df2323,0x14040c4242a0c4db,0x08a85df080411df0,0x055df20103fa75df,0x4df970df207e13df,0xdc4df970df25b2cc,0x055df5b2773df5b2,0x5df1b140885df602,0xcec4dfd61df06b15,0x911df010148481b5,0x70df1b013010d4df,0x81b01b30581d4df3,0x1b30582d4df370df,0x4dfa90df255df1b5,0xa90df1b01301213d,0xb11b01301214d4df,0x92920508405c4841,0x1b484814dff54df2,0x5df33bfb41ba52df,0xdf455df0105d0124,0x5d089b835d4df871,0x44df081455df8013,0x5630574df555df6b,0x5df66d4df540df36,0xdf6b55df51616595,0xdf540df5644df855,0xca55df65030567d4,0xb4914df6565631b0,0x8d4df6f1df14046a,0x13df51ab413105b8,0x44dfad4df014136f,0x4df874df945df06c,0xdf601df9cf4606c4,0x011ba45df10179d4,0x5df0283df9cf4151,0xe4df4041262516b4,0x3df345dfd44df010,0x1b050190fe45df02,0x2011b617b87b17b0,0xf431a14df41f34df,0xdf101665df41a85d,0x3c25df1ecf350e34,0xc35df1e4dfecf130,0x1030e44df965df1a,0x48ab10310eafa1a0,0xf240801404012140,0x4d14df024080d34d,0x4575df015b2e4df1,0x4df0e0dfb65df15b,0x65df2101c95df23e,0x4e4df0b0df23c13b,0x1df23c199f934df1,0x211b231415e4df16,0x685b6e4df770df16,0x5b120305b4c1b61b,0x34df3205b4cd65df,0x123df445df1a2058,0xf1d25df32ca0ab04,0x65df653df8532199,0xf18e4df9a0df17ff,0x35df32c323c13199,0x35df19a0df323523,0x2f075df653df2305,0x0710202c330f021b,0xc32310128cf891df,0x9ca50202c2010202,0x10ecf0565dfa0310,0xdf03404232361dc3,0xb05b23613b623524,0xcce4df0208020100,0x200b08015b8315bd,0x612dc40121624df0,0xf204046105104020,0xf545df821240824d,0xc4724df02020323d,0xdf21f45df5435df2,0xa24df5d042020924,0x60de4df2c0df2502,0xdf503db3db3cf101,0x1c21cc24df016643,0xf616825df2c0df02,0xf1b2b63375dfd24d,0x65df15bee4df743d,0x40b3df13b13b130b,0xaa3df44c1b06b610,0x1b31b265e95df6a0,0xdf07674df875df60,0x0df5b15b055df771,0xf5a3df49a3df10ab,0xb791df231b02975d,0x303b461df1310303,0x13b815dfe61df430,0x433bfb915df3c319,0xb10861ab1c51df31,0x86a3103438417b17,0x17143abfb30e75df,0x43c01675df3bfb10,0x63df1438ab404380,0xe4df852df841080c,0x595df523df58301f,0x02080502080531b0,0x410804104025c845,0x0530308043438040,0x31ab401411c10343,0xdff81dfb63df1030,0x030415b3105b10f4,0xdf01050136623df5,0xf310795df3bfba15,0x212cb01dc13bf81d,0xb1b2cb2cbf14df20,0x452042323203432c,0x24df020202e24df0,0x432020304203042e,0x103023ba12df2030,0x30b40bab4e60df1b,0x1df07102046ba210,0x0295df1311f4df2d,0x863df11c15131b31,0x01413138084a5c14,0x80f85df1db0b1db1,0xdb56365606db8010,0xdf9b0df1b542df1b,0x50df306031620b15,0x432db326a0c15dfd,0xdf3d50dfa185df40,0x5df3032132034d15,0x532b75df5a5035f9,0xbab4df0df30285df,0x1416103430a01430,0x1df050b04711df10,0xb0df831012f4df2e,0x6723df645df1ab4b,0xf65df1ab3430a483,0x3df84ab41463dfa4,0xf8155df010841056,0xe25df1660df3885d,0x660df101073df303,0x3df3145df013f4df,0x10873df995df3807,0x3df0495df3038010,0x2080804802080894,128]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[Je,Ja,Jd,Jb,0xffccffccfcccfccc,Jc,Jl],[Je,Ja,Jd,Jb,Ys,Jc,JK],[Je,Ja,Jd,Jb,0xffccffccff00ffcc,Jc,Jf],[Je,Ja,Jd,Jb,JaC,Jc,Jf],[Je,Ja,Jd,Jb,JaC,Jc,Jl],[Je,Ja,Jd,Jb,0xffccffccffcc0000,Jc,Jf],[Je,Ja,Jd,Jb,0xffccffccffccff00,Jc,Jf],[Je,Ja,Jd,Jb,Jm,0xffccffff00000000,Jc],[Je,Ja,Jd,Jb,Jm,0xffcfffcf00000000,Jc],[Je,Ja,Jd,Jb,Jm,0xfffc0000fffc0000,Jf],[Je,Ja,Jd,Jb,Jm,0xfffcfffc00000000,Jc],[Je,Ja,Jd,Jb,Jm,JaG,Jc],[Je,Ja,Jd,Jb,Jm,Jc,JD,Jf],[Je,Ja,Jd,Jb,Jm,Jc,K9],[Je,Ja,Jd,Jb,Jm,Jc,JF,Jf],[Je,Ja,Jd,Jb,Jm,Jc,Vg],[Je,Ja,Jd,Jb,Jm,Jc,Qb],[Je,Ja,Jd,Jb,Jm,Jc,0xffffffff00300030],[Je,Ja,Jd,Jb,Jm,Jc,0xffffffff00330000],[Je,Ja,Jd,Jb,Jm,Jc,Qc],[Je,Ja,Jd,Jb,Jm,Jc,Xz],[Je,Ja,Jd,Jb,Jm,Jc,Qd],[Je,Ja,Jd,Jb,Jm,Jc,Vh],[Je,Ja,Jd,Jb,Jm,Jc,YC],[Je,Ja,Jd,Jb,Jm,Jc,0xfffffffff0c0f0c0],[Je,Ja,Jd,Jb,Jm,Jc,XA],[Je,Ja,Jd,Jb,0xffccffccffffffcc,Jc,Jf],[Je,Ja,Jd,Jb,0xffccfffcffccfffc,Jc,Jf],[Je,Ja,Jd,Jb,0xffccffffffccffcc,Jc,Jf],[Je,Ja,Jd,Jb,0xffcfffccffcfffcc,Jc,Jf],[Je,Ja,Jd,Jb,JaD,Jc,Jf],[Je,Ja,Jd,Jb,Yt,Jc,Jf],[Je,Ja,Jd,Jb,QE,Jc,Jj,Jf],[Je,Ja,Jd,Jb,QE,Jc,Jf],[Je,Ja,Jd,Jb,Xn,Jc,Jj,Jf],[Je,Ja,Jd,Jb,Jy,Jc,JD,Jf],[Je,Ja,Jd,Jb,0xfffcffccfffcffcc,Jc,Jf],[Je,Ja,Jd,Jb,Jc,0xffff00cc00cc00cc,Jf],[Je,Ja,Jd,Jb,Jc,JD,Jl],[Je,Ja,Jd,Jb,Jc,0xffff00ccffffcccc,Jf],[Je,Ja,Jd,Jb,Jc,0xffff0cccffff0ccc,Jf],[Je,Ja,Jd,Jb,Jc,K9,Jj],[Je,Ja,Jd,Jb,Jc,K9,Jk],[Je,Ja,Jd,Jb,Jc,JT,Jl],[Je,Ja,Jd,Jb,Jc,Yw,Jf],[Je,Ja,Jd,Jb,Jc,JaK,Jf],[Je,Ja,Jd,Jb,Jc,Qa,Jf],[Je,Ja,Jd,Jb,Jc,Qa,Jl],[Je,Ja,Jd,Jb,Jc,Xs,Jf],[Je,Ja,Jd,Jb,Jc,Xs,Jl],[Je,Ja,Jd,Jb,Jc,0xffff3333ffff3300,Jf],[Je,Ja,Jd,Jb,Jc,Qu,Jf],[Je,Ja,Jd,Jb,Jc,0xffffc0ccffffc0cc,Jf],[Je,Ja,Jd,Jb,Jc,QF,Jl],[Je,Ja,Jd,Jb,Jc,0xffffcc00ffffcccc,Jf],[Je,Ja,Jd,Jb,Jc,0xffffcc0cffffcc0c,Jf],[Je,Ja,Jd,Jb,Jc,JaN,Jf],[Je,Ja,Jd,Jb,Jc,Xv,Vi],[Je,Ja,Jd,Jb,Jc,0xffffcccc00ff00cc,Jf],[Je,Ja,Jd,Jb,Jc,JaO,Jf],[Je,Ja,Jd,Jb,Jc,QG,Jf],[Je,Ja,Jd,Jb,Jc,QG,Jl],[Je,Ja,Jd,Jb,Jc,JaQ,Jl],[Je,Ja,Jd,Jb,Jc,VN,JK],[Je,Ja,Jd,Jb,Jc,0xffffccccffff00cc,Jf],[Je,Ja,Jd,Jb,Jc,Ve,Jf],[Je,Ja,Jd,Jb,Jc,Ve,Jl],[Je,Ja,Jd,Jb,Jc,0xffffccccffffcc00,Jf],[Je,Ja,Jd,Jb,Jc,Jj,JaR],[Je,Ja,Jd,Jb,Jc,Jj,Vg],[Je,Ja,Jd,Jb,Jc,Jj,JaW],[Je,Ja,Jd,Jb,Jc,Jj,Qb],[Je,Ja,Jd,Jb,Jc,Jj,Qc],[Je,Ja,Jd,Jb,Jc,Jj,Qd],[Je,Ja,Jd,Jb,Jc,Jj,Vh],[Je,Ja,Jd,Jb,Jc,Jj,YB],[Je,Ja,Jd,Jb,Jc,Jj,YD],[Je,Ja,Jd,Jb,Jc,Jj,JaZ],[Je,Ja,Jd,Jb,Jc,0xffffccccffffffcc,Jf],[Je,Ja,Jd,Jb,Jc,0xffffcfccffffcfcc,Jf],[Je,Ja,Jd,Jb,Jc,VO,Jf],[Je,Ja,Jd,Jb,Jc,0xfffffcccfffffccc,Jf],[Je,Ja,Jd,Jb,Jc,JaS,Ja1],[Je,Ja,Jd,Jb,Jc,0xffffff0033333300,Jf],[Je,Ja,Jd,Jb,Jc,0xffffff00cccccc00,Jf],[Je,Ja,Jd,Jb,Jc,Yy,Jf],[Je,Ja,Jd,Jb,Jc,Yy,Jl],[Je,Ja,Jd,Jb,Jc,0xffffff00fff0ff00,Jl],[Je,Ja,Jd,Jb,Jc,0xffffff00fffff000,Jl],[Je,Ja,Jd,Jb,Jc,Jk,0xffffff0f00000000],[Je,Ja,Jd,Jb,Jc,Jk,Vg],[Je,Ja,Jd,Jb,Jc,Jk,0xffffffff000000f0],[Je,Ja,Jd,Jb,Jc,Jk,Qb],[Je,Ja,Jd,Jb,Jc,Jk,Qc],[Je,Ja,Jd,Jb,Jc,Jk,Qd],[Je,Ja,Jd,Jb,Jc,Jk,Vh],[Je,Ja,Jd,Jb,Jc,Jk,0xffffffffcccccc00],[Je,Ja,Jd,Jb,Jc,Jk,0xfffffffff0f0f000],[Je,Ja,Jd,Jb,Jc,0xffffff00ffffffcc,Jf],[Je,Ja,Jd,Jb,Jc,0xffffff0cffffff0c,Jf],[Je,Ja,Jd,Jb,Jc,QH,Jf],[Je,Ja,Jd,Jb,Jc,0xffffff30ffffff30,Jf],[Je,Ja,Jd,Jb,Jc,0xffffff33ffffff00,Jf],[Je,Ja,Jd,Jb,Jc,0xffffffc0ffffffc0,Jf],[Je,Ja,Jd,Jb,Jc,Vg,JS],[Je,Ja,Jd,Jb,Jc,0xffffffccffccffcc,Jf],[Je,Ja,Jd,Jb,Jc,0xffffffccffffcccc,Jf],[Je,Ja,Jd,Jb,Jc,0xffffffccffffff00,Jf],[Je,Ja,Jd,Jb,Jc,JS,Jl],[Je,Ja,Jd,Jb,JD,Jk,Jf],[Je,Ja,Jd,Jb,VM,Jj,Jf],[Je,Ja,Jd,Jb,VM,Jk,Jf],[Je,Ja,Jd,Jb,JT,Jj,Jf],[Je,Ja,Jd,Jb,JT,JS,Jf],[Je,Ja,Jd,Jb,JT,Jl],[Je,Ja,Jd,Jb,Qt,Jj,Jf],[Je,Ja,Jd,Jb,Qt,Jk,Jf],[Je,Ja,Jd,VH,Jc,Jk,Jf],[Je,Ja,Jd,Jan,Jm,Jc,Jf],[Je,Ja,Jd,Kv,Jc,Jk,Jf],[Je,Ja,Jd,J6,Jc,Jk,Jf],[Je,Ja,Jd,Yp,Jc,Jk,Jf],[Je,Ja,Jd,Yq,Jc,Jk,Jf],[Je,Ja,Jd,Xk,Jm,Jc,Jf],[Je,Ja,Jd,QD,Jm,Jc,Jf],[Je,Ja,Jd,Kn,Jm,Jc,Jf],[Je,Ja,Jd,Jaw,Jm,Jc,Jf],[Je,Ja,Jd,Qs,Jc,Jk,Jf],[Je,Ja,Jd,KD,Jm,Jk,Jf],[Je,Ja,Jd,0xffcc00ccffcc00cc,Jm,Jc,Jf],[Je,Ja,Jd,0xffccff0000000000,Jx,Jc,Jf],[Je,Ja,Jd,Jx,Jm,Jc,Jf],[Je,Ja,Jd,Jx,Jy,Jc,Jf],[Je,Ja,Jd,Jx,JaF,Jc,Jf],[Je,Ja,Jd,Jx,Jc,Jf,JK],[Je,Ja,Jd,Jx,Jc,Jf,Jl],[Je,Ja,Jd,Jx,Jc,Jf,Kj],[Je,Ja,Jd,Jx,Jc,Jf,0xffffffffffccff00],[Je,Ja,Jd,Jx,Jc,Jl],[Je,Ja,Jd,JJ,Jm,Jc,Jk],[Je,Ja,Jd,Ys,Jc,Jk,Jf],[Je,Ja,Jd,Jm,KF,Jc,Jf],[Je,Ja,Jd,Jm,Jc,JD,Jf],[Je,Ja,Jd,Jm,Jc,QF,Jf],[Je,Ja,Jd,Jm,Jc,JaT,Jf],[Je,Ja,Jd,Jm,Jc,Jk,Jl],[Je,Ja,KU,Jb,Jm,Jc,Jf],[Je,Ja,KU,Jb,Jc,Jj,Jf],[Je,Ja,KU,Jb,Jc,Jk,Jf],[Je,Ja,Z5,Jb,Jc,Jj,Jf],[Je,Ja,Ym,Jb,Jc,Jj,Jf],[Je,Ja,Yn,Jb,Jm,Jc,Jf],[Je,Ja,0xfcfcfcf0fcfcfcf0,Jb,Jc,Jk,Jf],[Je,Ja,Jv,Jb,J6,Jc,Jf],[Je,Ja,Jv,Jb,Qs,Jc,Jf],[Je,Ja,Jv,Jb,Jc,Xu,Jf],[Je,Ja,Jb,VI,Jc,Jl],[Je,Ja,Jb,JB,Jc,Jl],[Je,Ja,Jb,Jm,Jy,Jc,Jl],[Je,Ja,Jb,Vc,Jc,Jj,Jf],[Je,Ja,Jb,Jy,Jc,Jj,Jl],[Je,Ja,Jb,Jy,Jc,Jk,Jl],[Je,Ks,Jd,Jb,Jm,Jc,Jf],[Je,Ks,Jd,Jb,Jc,Jj,Jf],[Je,Ql,Jd,Jb,Jc,Jj,Jf],[Je,Qm,Jd,Jb,Jm,Jc,Jf],[Je,Qm,Jd,Jb,Jc,Jj,Jf],[Je,J1,Jd,Jb,Jm,Jc,Jf],[Vz,Ja,Jd,Jb,Jm,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 847) (nx := stop_x_6) (decHints stop_P 1267 [0x4a85df801010459f,0x041030410484200b,0x8320804378030b04,0x31b481b81b0660df,0x438abfba48030b04,0x0510410438ab410a,0x8031041043804071,0xf17a85df830665df,0x21c133be15dfae1d,0x1431ab42485df13b,0x401b21b250faf417,0x010202c30a7142ab,0xb10780202c1585df,0x5df010204048020f,0x1785df01020fb168,0x10202c10ab80202c,0x1885df01020fb107,0x0fb1a85df010202c,0x3041041985df0102,0x14ab401410138034,0xf051040710a04015,0x85df8614f4df551d,0xdf1b0df6a95df12b,0xb99f61f44df5b5f4,0x81df5b2130b95df5,0x3575dfc95df123b8,0x64df23b30f3c035b,0x0351034325d95df6,0xf4dfec1df24a0141,0x2521973dfd95df26,0x023b23013230f020,0xdf23b50b3b23b5b2,0xab4231017f4df981,0xf4dfd11df0141452,0xaf4dfeb1df821219,0xdf5a0df0b1b82121,0xf1682f24df816bf4,0x6cf4df5a0df2f51d,0xdfea3df82f24df81,0x0df82121df4dfc90,0x424821216ef4dfc9,0x05b202005dfd60df,0x02023b5b23b25b32,0xb2205dfe11df0202,0x1305df761df21305,0x91df2a4c23be2f24,0x0df21b21b2405df6,0x25b3205b2505df87,0x605df870df1681df,0xf3205b52a73df5b2,0x5705dfa01df2975d,0x21df25b3105b55b1,0xb14383df21805df3,0x05dff60df23b4c23,0xff60df25b3205b29,0x5b52b73df5b2a05d,0x81df4242a75df320,0xf61df23141b05df1,0xf281df23141d05df,0x1df23104c9b1e05d,0x23104c9b1f05dfa8,0xf23101015df091df,0x04c54c1115df8f1d,0x012315df712df231,0x4c13b23b4c23b231,0x415df681df23b4c5,0xc13b4c513b231012,0xdfaa0df4c4130134,0x19b13b2413101515,0x202045f24a2ab23b,0x2404034df0202020,0xb420102042034df0,0x02c32142ab41452a,0x0204210202c20102,0x0202c2010202c201,0x0202c2080209c201,0x7101046b23204201,0xa52034a42032ab40,0x323520343242abfb,0x34075df1ab1f61df,0x3b13b101714ab402,0x3432424532ab4241,0x30e85df23a015310,0x615df9f1df21c232,0x13b5052319f1df31,0xdf13bf4f20abf13b,0x14014abf13b10175,0x1dfa1715df491df0,0x30209c34a42ab249,0x10127b8020fb3235,0x51a1a805c2352323,0x1cb3253634108042,0x1352322c384231cb,0xa5df6a11c196c31a,0x5df3fb31b31b2650,0x92f295df81c10bf2,0x95df656135df3fb3,0x5df3fb3c53df1b5f,0xdf1b2b1a5dfa3623,0x60c925df9b0dfc53,0x6a2a25dfd50df231,0x3fb323095df6249f,0xf3fb3234a0c635df,0x5dfd50df8a0c735d,0xdf49f1a5df5836b2,0x38313bb0df232195,0xfba85832ab4295df,0x1ab4121212151313,0x804495df85831384,0xf15df991df078020,0x425b7a3df205b20b,0x25df261df041b020,0x5b25b3b4c41a1010,0x1b0204071020423b,0x2df62923df1b2304,0xdf812df0202304b1,0x3df695df54121225,0xf425df05984df0a2,0x74dfcaf795df745d,0xab604ad1dfa84df7,0xb995df0753df3503,0xb3b4c5b1b61b65b3,0x5df1e0df4c5b4c65,0xb56565b1e0df5b32,0x5dfa95df5b303015,0xdf0304ac0df5b6b9,0x435384df36daf845,0x1df853df13802313,0x3b131b51b525dfc8,0xf961df8424a20151,0x13bf4f2a5c01625d,0x5df930f6f9313b10,0x27f4a5df953dfa3a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[J4,Ja,Q4,Jd,Jb,Jc,Jf],[J4,Ja,KC,Jd,Jb,Jc,Jf],[J4,Ja,Jd,Jb,Q9,Jc,Jf],[J4,Ja,Jd,Jb,Jc,JD,Jf],[J4,Ja,Jd,Jb,Jc,Jj,Jf],[J4,Ja,Jd,Jb,Jc,Jl],[X2,Ja,Jd,Jb,Jc,Jj,Jf],[QY,Ja,Jd,Jb,Jc,Jk,Jf],[X3,Ja,Jd,Jb,Jc,Jl],[K0,Ja,Jd,Jb,Jc,Jj,Jf],[Qz,Jn,Ja,Jd,Jb,Jc,Jf],[Qz,Ja,Jd,Jb,Jc,Jj,Jf],[QZ,Ja,Jd,Jb,Jc,Jl],[Ja,K6,Jd,Jb,Jc,Jf],[Ja,Kk,Jd,Jb,Jc,J8,Jf],[Ja,Ye,Jd,Jb,Jc,Jl]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 847) (nx := stop_x_6) (decHints stop_P 161 [0xab30860df232059f,0x635a5df2234df023,0x232cb30ab30860df,0xf202323b2cb4cf20,0xdf202323b23b434d,0x413b13b02023b534,0xa5dfd23dffb930a0,0xb010a03fb484df37,0xe23df860df8a5df3,0x3b634df9a5df0303,0xb46dbab0ae23df7b,0xaa5dfdb754df606d,0x61b63bdb1b64601b,0xfba5df05b63b5b1b,0xbb974dff23dfca5d,0xdb3bb3ea5dfbbdb3,0x31f2b3afa5dfbb2b,0x1b5df0b5df8b3a2b,0xa5df02ba2b734dfa,0x032b32b3bb033dfd,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5) ++ stop_d_7_6) ++ stop_d_7_7)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6) stop_l_7_7)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1368 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[Kg,Jw,Je,Ja,Jd,Jb,Jc,Jf],[Kg,Jp,Je,Ja,Jd,Jb,Jc,Jf],[Kg,JY,Je,Ja,Jd,Jb,Jc],[Kg,Jg,Ja,Jd,Jb,Jc,Jf],[Kg,Je,Ja,Jd,Km,Jb,Jc],[Kg,Je,Ja,Jd,Jb,Jm,Jc,Jf],[Kg,Je,Ja,Jd,Jb,Jc,Jj,Jf],[Kg,Je,Ja,Jd,Jb,Jc,Jk,Jf],[K3,Ji,Je,Ja,Jd,Jb,Jc,Jf],[K3,Jr,Je,Ja,Jd,Jb,Jc,Jf],[K3,Jg,Ja,Jd,Jb,Jc,Jf],[K3,Je,Ja,Jd,Jb,Jm,Jc,Jf],[K3,Je,Ja,Jd,Jb,Jc,Jj,Jf],[K3,Je,Ja,Jd,Jb,Jc,Jk,Jf],[KM,Ji,Je,Ja,Jd,Jb,Jc,Jf],[KM,Kw,Je,Ja,Jd,Jb,Jc],[KM,Jp,Je,Ja,Jd,Jb,Jc,Jf],[KM,Je,Jn,Ja,Jd,Jb,Jc,Jf],[KM,Je,KA,Ja,Jd,Jb,Jc],[KM,Je,Ja,Jd,Jb,Jc,Jj,Jf],[JM,Je,Ja,Jd,Jb,Jm,Jc],[JM,Je,Ja,Jd,Jb,Jm,Jc,Jf],[JM,Je,Ja,Jd,Jb,Jc],[VR,Jr,Je,Ja,Jd,Jb,Jc,Jf],[VR,Jg,Ja,Jd,Jb,Jc,Jf],[VR,Je,Ja,Jd,Jb,Jm,Jc,Jf],[Qv,Je,Ja,Jd,Jb,Jc,Jj,Jf],[YE,Je,Ja,Jd,Jb,Jc,Jk,Jf],[Qw,Je,Ja,Jd,Jb,Jc,Jk,Jf],[Qw,Je,Ja,Jd,Jb,Jc,Jf],[Vj,Je,Ja,Jd,Jb,Jc,Jk,Jf],[YI,Je,Ja,Jd,Jb,Jc,Jk,Jf],[QJ,Je,Ja,Jd,Jb,Jc,Jj,Jf],[XD,Je,Ja,Jd,Jb,Jc,Jj,Jf],[VS,Je,Ja,Jd,Jb,Jc,Jj,Jf],[Ji,JP,Je,Ja,Jd,Jb,Jc,Jf],[Ji,JP,Je,Ja,Jd,Jb,Jf],[Ji,Jo,Je,Ja,Jd,Jb,Jc,Jf],[Ji,Kw,Je,Ja,Jd,Jb,Jc,Jf],[Ji,Jz,Je,Ja,Jd,Jb,Jc,Jf],[Ji,Jw,Je,Ja,Jd,Jb,Jf],[Ji,JV,Je,Ja,Jd,Jb,Jc,Jf],[Ji,Kx,Je,Ja,Jd,Jb,Jc,Jf],[Ji,Jh,Je,Ja,Jd,Jb,Jc],[Ji,Jh,Je,Ja,Jd,Jb,Jc,Jf],[Ji,Js,Je,Ja,Jd,Jb,Jc,Jf],[Ji,JN,Je,Ja,Jd,Jb,Jc,Jf],[Ji,Jp,Je,Ja,Jd,Jb,Jf],[Ji,JY,Je,Ja,Jd,Jb,Jc,Jf],[Ji,Jg,Ja,Jd,Jb,Jc,Jf],[Ji,Je,Ja,Qp,Jd,Jb,Jc,Jf],[Ji,Je,Ja,KC,Jd,Jb,Jf],[Ji,Je,Ja,Q6,Jd,Jb,Jc,Jf],[Ji,Je,Ja,KT,Jd,Jb,Jc,Jf],[Ji,Je,Ja,Jd,K7,Jb,Jc,Jf],[Ji,Je,Ja,Jd,Jv,Jb,Jc,Jf],[Ji,Je,Ja,Jd,Jaj,Jb,Jc,Jf],[Ji,Je,Ja,Jd,Km,Jb,Jc,Jf],[Ji,Je,Ja,Jd,Jb,Kv,Jc,Jf],[Ji,Je,Ja,Jd,Jb,Jm,Jc,Jf],[Ji,Je,Ja,Jd,Jb,Jy,Jc,Jf],[Ji,Je,Ja,Jd,Jb,Jc,JaJ,Jf],[Ji,Je,Ja,Jd,Jb,Jc,Jj,Jf],[Ji,Je,Ja,Jd,Jb,Jc,Ki,Jf],[Ji,Je,Ja,Jd,Jb,Jc,Jk,Jf],[Ji,Je,Ja,Jd,Jb,Jc,Jf,JaX],[Ji,Je,Ja,Jd,Jb,Jc,Jf,JK],[Ji,Je,Ja,Jd,Jb,Jc,Jf,Jl],[Ji,Je,Ja,Jd,Jb,Jc,Jf,Kj],[Ji,Je,Ja,Jd,Jb,Jc,Jf,Kf],[Ji,Je,Ja,Jd,Jb,Jc,Jl],[Ji,Je,Ja,Jd,Jb,Jj,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1368) (nx := stop_x_7) (decHints stop_P 1774 [0x049fb0414df80acf,0x05c89c80805114df,0x0dff45df205c8078,0x5df25545df5c1b0a,0xa0df2825c208cbf3,0x5df70bed5c282dd0,0x765df665df0b7007,0x9d032df1070032df,0xdff06df04012070b,0xdadbb02b5e5dfec5,0x0c6df3c6df079d0d,0x97df0406bed6d67d,0x20809c80845a6df5,0x7df4c5b2b0df0780,0xf23b6c6df6a6df69,0x4c20bad2b0dfe37d,0xf797df0496d60f20,0xdf20b29877df7a6d,0x09c20657df20b567,0xdf0b5410b0720802,0xd31df40f16161d31,0x1216171fd31df836,0x32140ccf2424040b,0xb0630df4042b4040,0xdf140408471f70f8,0x1571df0710204c40,0x1dfbd5b55b53b15b,0x483105b55b170f57,0xb010204bcf404542,0x60c7b0b7be43df17,0x27b0c7b84b933df2,0x3df427b0c27b2024,0x5df25424080f4569,0xc2081b5c2cb5cbe4,0xdb2cb5c2cb4202a5,0x6df260c5db166df2,0x72f0c0261fdb25f4,0x5cdb0c2420281fdb,0x82f40d66df376df4,0x57df2025b4c23b42,0x23b4c23bd37df201,0xfdacd9a6df08a4c4,0xf91fc2fdcf8e40df,0x1f38045f3e2f01d2,0x045fb2f31025fa0a,0xfb1f90f127f013f3,0x0809ca8408a35f15,0xfdcf6ba2f80fd80a,0xfd9f0b2fdcf06b55,0x9f03f06b37f92ff2,0x0430c00b09e3df2c,0xdf01c0101c00cfb2,0x02b02b049b5dfdb5,0x5d17df109977df08,0x071020fb10df6df1,0x3b7c6df4c2cd0df8,0x204c223fcd0df142,0x4a02ac1f8033f47f,0xc2943f202a0209ca,0xac077df2a77df326,0x3f20b257f3a60dfa,0x0ba60df90b231c35,0x0b51f0b41f0b50b0,0x230bb0fa60df40b0,0x6c292a27ba0f95f6,0xdfe57dfa0b77df32,0x267f35263f32cc57,0xb40c77df426c2921,0x1be0df43fa41b42a,0x7df13b8c6df6a7df,0xdf747df947df2017,0x93fd1f19b183fbe0,0x13b7a7df13b23c13,0x3f23b13b2ac377df,0x97df9a7df1342dfa,0xdf13b9c6dfb96df8,0x141b5f342df20677,0x0df506785c1f841a,0xf1e30df2030572e3,0xf27b923df10b643d,0x5fe30df333df433d,0x3c7f0f21214b258e,0x121287f3c4be30df,0x0dfa23df913df3c6,0xc21212e3f3cd3fe3,0x5027b0b24d206263,0x43df27b2173df7b2,0x27b250f7b3c610b7,0x0b6b140b4b01f24b,0xf416b8a6231df710,0x82860b843df2231d,0x5864b262f3f231df,0x130501ad0df50208,0xc61943dfad0df104,0xcaf61533df213c23,0xf11f57b104fad0df,0xbbd0dff7f4b14ff5,0x13df4b87bec17b12,0xfbd0df4b50f4b3ca,0x17b24f18ec17b126,0x02f87b16f12fb7f8,0x0361d0df71020142,0x1d0df64606fd0df6,0xf1d0df61286a43df,0x7b02fd7f61b6bc2d,0x67b67b0bd54df602,0xb6a33df27b67b63b,0x6067b67b61b67b64,0x96f151d077fb64df,0xc4df1069b76f1017,0x61d8c22f101a0f6b,0x86f08f74f640f20f,0xa6f656f1d1af12af,0x6564f22f1516154f,0x18fbd2df13c63c61,0x0b2f4df60216f01f,0x65b60a09b8061d01,0x67bdaf61d4106014,0x666f1d14b6b33df2,0x0c60c12f32f20f65,0x360b53f1df415df6,0x63c24b61613f1df8,0xf3f1dfb13df633df,0xf48f54f83c161638,0x217b80b7b17b325d,0xb6f17b17b84beaf1,0xb375df4b0b84f17b,0xd23df4b3c4b0b4b0,0x161b6f0b68f960df,0xdf775df6264f78f6,0x651df20b041a6651,0x8261a8f651df2121,0xbbb85df4f2df7b16,0xb05afebbb2b7bc5f,0xff2df7bebaf2df0b,0xfc6f7bb0fbb5d5df,0x0703df4bb230dfc4,0x8f2df7b4203df0bb,0xb69f5f2df6af7bbb,0x7b3af2bb4f303df7,0xf2dfbb7f2df803df,0x4fc6f2b7b7af38fe,0x7ba8f903dfbb68fc,0x5f9af4af2b04f8af,0x4fa03dfbf2dfd3fe,0x21faaf56f66f71fa,0xdfb03df7b26f2b7b,0x57bf3fc03df2bbc2,0xb40417b50bc86df1,0x733df214b0bf1617,0x5880df7b17b42f61,0x880df8616d13df3c,0x3c8616123df4b4af,0x501f32df686033df,0x61af2dff32df830b,0x28f833df63c24b61,0x41dfc13df76f83c1,0xf0c1305085020859,0x17b10c1bf2df941d,0x0bd42df1f13df61d,0x1685afd42df86105,0x84ba7f67b96f687f,0x80b112df023dff0f,0xef2df112df861050,0x0af67ba6f6e3f161,0x1f17b223dff0f84b,0x4beaf1217b80b7b4,0xdf6067b323df27b8,0xb406463b67b0bbc6,0x27b06f443df61b67,0x23df67b64b6f33df,0x2df41f87b0b141f5,0xdf1a60df113df1ff,0xdf84bd4f243df823,0x0b391be1df07f723,0xf17afbe1df0f6df8,0x8f1f23df617b213d,0xf92fe23df84bd4fc,0x10b60309b6068d0d,0xd0df64c227df6020,0xb558f60bbaf68af8,0x133df6ad0dfd8f67,0xc32df6f1f264b24f,0xdfc32df0b10b01a6,0xbb50df8682121203,0x4bc6fb50df821212,0x02c41df36f87b121,0x1df2500b08512105,0x63c121251569afc4,0x291a77df3230250f,0xaaf50f2910b2ac20,0xb88f20b24b413df2,0x27bbd2df26214b24,0x410b1216b32df24b,0x616821703dfb32df,0xdf101712161c1df8,0x212903df1c1df037,0x2014828640f86168,0x37df200b010b2410,0x2df60b2a03df40f1,0x27b6268220f11f1f,0x0c0d0dffcf84b46f,0x0df4106014642083,0x20c613df2b03df0d,0xc1a0df81d0df27b8,0xf710601467108280,0xdf0c0b2c03df1a0d,0x34f87b523df823f2,0xc6df10250101540f,0x0f2bdfaf10195f2c,0xa4f40f237df1020e,0xdf2578ffaf151216,0x5f1d8f612f2df813,0xf2120f1d63c63c6f,0xdfe7f623dfb7f8b8,0xb50df84b0b97f233,0x13c1616124b0bc4f,0xf1423df22ffaf63c,0x002626c7f9c2dfd4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[Ji,Je,Ja,Jd,Jb,Jk,Jf],[YN,Je,Ja,Jd,Jb,Jc,Jf],[JP,Jo,Je,Ja,Jd,Jb,Jc,Jf],[JP,Jr,Je,Ja,Jd,Jb,Jc,Jf],[JP,JN,Je,Ja,Jd,Jb,Jc,Jf],[JP,Jg,Ja,Jd,Jb,Jc,Jf],[JP,Je,J9,Ja,Jd,Jb,Jc,Jf],[JP,Je,Jn,Ja,Jd,Jb,Jf],[JP,Je,Ja,Jd,Jb,Jm,Jc,Jf],[JP,Je,Ja,Jd,Jb,Jc,Jj,Jf],[JP,Je,Ja,Jd,Jb,Jc,Jk,Jf],[JP,Je,Ja,Jv,Jb,Jc,Jf],[JU,Je,Ja,Jd,Jb,Jc,Jf],[JU,Je,Ja,Jd,Jb,Jf],[Jo,Jh,Je,Ja,Jd,Jb,Jc],[Jo,Js,Je,Ja,Jd,Jb,Jc,Jf],[Jo,Je,Ku,Ja,Jd,Jb,Jc,Jf],[Jo,Je,Ja,Jd,Jb,Jc,Jj,Jf],[Jo,Je,Ja,Jd,Jb,Jc,Jl],[Jo,Je,Ja,Jd,Jm,Jc,Jf],[JE,Je,Ja,Jd,Jb,Jm,Jc,Jf],[JE,Je,Ja,Jd,Jb,Jc,Jf],[Ko,Je,Ja,Jd,Jb,Jc,Jf],[Kw,Jr,Je,Ja,Jd,Jb,Jc,Jf],[Kw,Jg,Ja,Jd,Jb,Jc,Jf],[Kw,Je,Ja,Jd,Jb,Jm,Jc,Jf],[Kw,Je,Ja,Jd,Jb,Jc,Jj,Jf],[Kw,Je,Ja,Jd,Jb,Jc,Jk,Jf],[Kw,Je,Ja,Jd,Jb,Jc,JK],[KW,Je,Ja,Jd,Jb,Jc,Jf],[J3,Je,Ja,Jd,Jb,Jc,Jf],[J3,Je,Ja,Jd,Jb,Jc,Jl],[0x0000ffff0000ff00,Je,Ja,Jd,Jb,Jc,Jf],[Vn,Je,Ja,Jd,Jb,Jm,Jc,Jf],[Vo,Je,Ja,Jd,Jb,Jm,Jc,Jf],[YT,Je,Ja,Jd,Jb,Jm,Jc,Jf],[Jr,Jz,Je,Ja,Jd,Jb,Jc,Jf],[Jr,Jw,Je,Ja,Jd,Jb,Jc,Jf],[Jr,JV,Je,Ja,Jd,Jb,Jc,Jf],[Jr,Vt,Je,Ja,Jd,Jb,Jc,Jf],[Jr,Jh,Je,Ja,Jd,Jb,Jc],[Jr,Jh,Je,Ja,Jd,Jb,Jc,Jf],[Jr,Js,Je,Ja,Jd,Jb,Jc,Jf],[Jr,JN,Je,Ja,Jd,Jc,Jf],[Jr,Jp,Je,Ja,Jd,Jb,Jc,Jf],[Jr,JY,Je,Ja,Jd,Jb,Jc,Jf],[Jr,Jg,Ja,Jd,Jb,Jc,Jf],[Jr,Je,Ja,Q4,Jd,Jb,Jc,Jf],[Jr,Je,Ja,KC,Jd,Jb,Jc,Jf],[Jr,Je,Ja,KT,Jd,Jb,Jc,Jf],[Jr,Je,Ja,Jd,Xf,Jb,Jc,Jf],[Jr,Je,Ja,Jd,Jv,Jb,Jc,Jf],[Jr,Je,Ja,Jd,Jb,Q9,Jc,Jf],[Jr,Je,Ja,Jd,Jb,0xff33ff3300000000,Jc,Jf],[Jr,Je,Ja,Jd,Jb,Jm,Jc,Jf],[Jr,Je,Ja,Jd,Jb,Jy,Jc,Jf],[Jr,Je,Ja,Jd,Jb,Xo,Jc,Jf],[Jr,Je,Ja,Jd,Jb,Jc,JD,Jf],[Jr,Je,Ja,Jd,Jb,Jc,Jj,Jf],[Jr,Je,Ja,Jd,Jb,Jc,Ki,Jf],[Jr,Je,Ja,Jd,Jb,Jc,Jk,Jf],[Jr,Je,Ja,Jd,Jb,Jc,Jf,0xffffffff00cc00cc],[Jr,Je,Ja,Jd,Jb,Jc,Jf,JK],[Jr,Je,Ja,Jd,Jb,Jc,Jf,Jl],[Jr,Je,Ja,Jd,Jb,Jc,Jf,Kj],[Jr,Je,Ja,Jd,Jb,Jc,Jf,Kf],[Jr,Je,Ja,Jd,Jb,Jc,Jl]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1368) (nx := stop_x_7) (decHints stop_P 1604 [0xdf023df24b50facf,0xb2243df823df0c13,0xf29eafd4f2323df7,0x223df2513df21f50,0x84f7bc8ff23df48f,0x8fce2dfd4f713df2,0xdf14f133df7b94f9,0xf13df44f3c23ce13,0xf27b4b18f32fb8f2,0x0dc6df0b7e12dfd7,0x50bd43dfe12df74b,0x73df0520570574b7,0xe3df252020357242,0x30b2e3df230b1b5e,0xc3bf38d3df9d3df2,0x031c020232152722,0xdf12140105125df1,0x0c85dfeb10105e53,0xd5df1b5dfeb5dfeb,0x5df4eb206df0eb06,0xbfeb030302c3038e,0x953df853df2b0301,0x0eb2beb404d3fe5f,0x0205146df2404303,0x50232706b205d724,0xfb80dfa46df646df,0x122bf574b3c5853d,0xdf5a7df136265212,0x6df15e17df153466,0x3017df41317df0fe,0xf1532101b53df32c,0xf1d81df46b17753d,0x3bec6df566df6a7d,0x27dfa47df27155b5,0x719b1953dfd81dfc,0xb77df32323c13101,0x3d27dff57df29509,0xb2357252c53df32c,0x76bc97df9b79b0b9,0x2bf121051bfef1df,0xce0df712074b7e3f,0x2fc6df10759b14b1,0x1563dfce0df7000f,0x0fb63df763df1210,0x10c63df207463dff,0xdff0fce0df7363df,0x63df07763df3c863,0x7663dfce0df773f9,0x4df07263dfa63df0,0x4bf0940df8b4dfcb,0x5001ff63df5073df,0x357061050515df50,0x14bf020102405020,0xf05035259a36df20,0x7df23b102405373d,0xbac3b215b366df7a,0x3df202523b251f23,0x6df0d63df23b4bf6,0x0bcf09b07266df47,0x7df90b90502573df,0xf0120196c440df48,0xdf85151073df573d,0x8510b1914d27f473,0x17b383df1183df4d,0xb73dfe8fb83df832,0xb914b14d15f583df,0x1f17b51010151517,0x0142ace8f17b0b24,0x82121283df4d4102,0x7b683df1083df5bf,0x83df8753df483df1,0x16bf2e73dff73df7,0x2dfd73df87bc73df,0x0be1f576df20b2f5,0x3dff52df759b1b07,0x20193df2e83df7f8,0xf57bf207f1f093df,0x0b4fe3df20b7d83d,0x2a4ab040b3e3df24,0x5dffb5df4260246b,0xf4f3f493df2b400b,0xf56df8a7df842b8b,0xb4ee6df87f17dfa4,0xa61df86ba784a48a,0x8285b066df9a7df8,0xdfa61df16b25b4c4,0x6b2425ba205b2493,0x2ab49409c77df424,0x5d6df70b76b272a4,0x12168bf221df6b70,0x1932df6b56b41207,0xd6df106b5141714b,0x3df932df6b0a5f26,0x6b893df9bf121699,0xf6b793df1b93df20,0xb3f876df20b2280d,0x0c0f27d6df1b070b,0x807e93df280df56b,0x52076bfcf0a3df82,0xfe0f8280df6b56b7,0x1b07e56dfd0f976d,0x280df5010f28d6df,0xf1a3df82807f93df,0x520c93dfd93df797,0x0ba76df4752a3df7,0xdf306c19146b2404,0x3b07df417df80f77,0x3df351014a3df32c,0x86c1925f5a3df83a,0xdf8ac087df3aa7df,0x1abf3fb3a07df517,0x3dfb73df8511c1cb,0x187df406c1935f7a,0xfa7146ab4e40df10,0xaf3df35a405305a2,0xebf0230b3026c901,0xa3df03ea3df6d3df,0xc36c91c0b3bc31cf,0x0d3df36c9af04df1,0xfbd3dfa030b4e3df,0x0493ec90b3df5d3d,0xc9401b144df36cab,0x4df64030240b4026,0x01030601c1400b6f,0x9f0ca3dfc64df602,0xf3530ce4df1c3dfa,0xf39b7b3df307eb3d,0xdfab3df53840dfd6,0xa9f59b3dfa0f34d4,0x3dfbb3df0ccff8f6,0xfb3df66b3dfa9f8b,0xf64b3df0d6f30bbf,0x30303035b3dfcb3d,0xfa9ba400b7f4df60,0x46a1c20640455d4d,0xb2cb05df340f8f40,0x6230361305df3730,0xbbf6236309fcd3df,0xd15df0bc75df6c0b,0x3df4c3df010b90b9,0x5df9e0dfd75df24b,0x20329e0df211b2b4,0x3df6c3df9e0df230,0x14ab05b3df2cb27c,0xf324bb4a23640b42,0xb30eb30460dffc3d,0x5dfac3df2b3e6f9e,0x4042b9c3dfb0f36e,0xfbc3dfbbe6f93039,0x0303ea3df9a06c3d,0x0b3df96b3dfcc3df,0xb00b02cca7df3a04,0xdf6236361d86df30,0x7b3df6233c3dfdd3,0xa6df31c0fbda7df3,0xd3df34041c31c0ba,0x3ed3df01c3601323,0xf35a4040322c3df4,0xb40a9f0246014a6d,0x623605cba6df3530,0x6df600b4023eb3df,0xf0b0601bb6df603b,0xdf1cfb3df0207c3d,0x62df20263df202d3,0x1c51f211b2ea7df2,0xcb29c3df262df20b,0xab0a209b3df20232,0x36c92424a0b420a4,0x6f6ccf0dfa1f07df,0xb2fdbfa21ca2139e,0x27df39b30539ba40,0x3df60b606951f056,0x24ab021c1e3df05c,0x2424a1c0b827df24,0xfba6df0bfa7df51f,0x1c197dff07dfd86d,0x02323b2ac3df51f2,0xae0df23203ab3df2,0xffd6df215b20b7df,0x02323b2bc3dfae0d,0x2152402320cb3df2,0x36c9201c60205205,0x21c4b077df2440df,0x202951fa4b20b2ac,0x9c2029238c3df20b,0x69c202a60a40b206,0x4284020201040720,0x20203e6df200b240,0x36c021b3df09f8f0,0x0240403951f40402,0xf200b2720200c9c2,0x3dfccf2024207e6d,0x9f35305201b7df5e,0x5f927df252c40df1,0xf4e6df20da3df359,0xdf019f306cc3dfcc,0x2fa3df1e3df324c3,0x4d3df0320f8fa9f0,2274271]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[Jr,Je,Ja,Jd,Jm,Jc,Jf],[Jr,J4,Ja,Jd,Jb,Jc,Jf],[YX,Je,Ja,Jd,Jb,Jc,Jf],[XF,Je,Ja,Jd,Jb,Jc,Jf],[Jz,Jg,Ja,Jd,Jb,Jc,Jf],[Jz,Je,Ja,Jd,Jb,Jm,Jc,Jf],[Jz,Je,Ja,Jd,Jb,Jc,Jj,Jf],[Jz,Je,Ja,Jd,Jb,Jc,Jk,Jf],[Jz,Je,Ja,Jv,Jb,Jc,Jf],[Jz,Je,Ja,Jb,Jc,Jf,Jl],[Jz,Je,Ja,Jb,Jc,Jl],[XG,Je,Ja,Jb,Jc,Jf],[KN,Je,Ja,Jd,Jb,Jc,Jf],[Jw,JV,Je,Ja,Jd,Jb,Jc,Jf],[Jw,Kq,Je,Ja,Jd,Jb,Jc,Jf],[Jw,Jh,Je,Ja,Jd,Jb,Jc],[Jw,Jh,Je,Ja,Jd,Jb,Jc,Jf],[Jw,JY,Je,Ja,Jd,Jb,Jc,Jf],[Jw,Jg,Ja,Jd,Jb,Jc,Jf],[Jw,Je,KA,Ja,Jd,Jb,Jc,Jf],[Jw,Je,Ja,Jd,Jv,Jb,Jc,Jf],[Jw,Je,Ja,Jd,Jb,Jm,Jc,Jf],[Jw,Je,Ja,Jd,Jb,Jy,Jc,Jf],[Jw,Je,Ja,Jd,Jb,Jc,Jf,JK],[Jw,Je,Ja,Jd,Jb,Jc,Jf,Jl],[Jw,Je,Ja,Jd,Jb,Jc,Jf,Kj],[Jw,Je,Ja,Jd,Jb,Jc,Jl],[Jq,Je,Ja,Jd,Jb,Jc,Jj,Jf],[Jq,Je,Ja,Jd,Jb,Jc,Jf],[V0,Je,Ja,Jd,Jb,Jc,Jf],[JV,Jp,Je,Ja,Jd,Jb,Jc,Jf],[JV,Jg,Ja,Jd,Jb,Jc,Jf],[JV,Je,Jn,Ja,Jd,Jb,Jc,Jf],[JV,Je,Ja,Jd,Jb,Jm,Jc,Jf],[JV,Je,Ja,Jd,Jb,Jc,Jj,Jf],[JV,Je,Ja,Jd,Jb,Jc,Jk,Jf],[JV,Je,Ja,Jd,Jb,Jc,JK],[V1,Je,Ja,Jd,Jb,Jc,Jf],[Ka,Je,Ja,Jd,Jb,Jc,Jf],[Ka,Je,Ja,Jd,Jb,Jc,Jl],[Vr,Je,Ja,Jd,Jb,Jc,Jf],[Kq,Js,Je,Ja,Jb,Jc,Jf],[Kq,Jp,Je,Ja,Jd,Jb,Jc,Jf],[Kq,Jg,Ja,Jd,Jb,Jc,Jf],[Kq,Je,Ja,Jd,Jb,Jm,Jc,Jf],[Kq,Je,Ja,Jd,Jb,Jc,Jj,Jf],[Kq,Je,Ja,Jd,Jb,Jc,Jk,Jf],[Y9,Je,Ja,Jd,Jb,Jc,Jf],[0x0ccc0ccc0ccc0ccc,Je,Ja,Jd,Jb,Jc,Jf],[Kx,Jp,Je,Ja,Jd,Jb,Jc,Jf],[Kx,Je,Jn,Ja,Jd,Jb,Jc,Jf],[Kx,Je,Ja,Jd,Jb,Jc,Jj,Jf],[KY,Je,Ja,Jd,Jb,Jm,Jc,Jf],[Vt,Jg,Ja,Jd,Jb,Jc,Jf],[Vt,Je,Ja,Jd,Jb,Jm,Jc,Jf],[KZ,Je,Ja,Jd,Jb,Jc,Jj,Jf],[Ky,Je,Ja,Jd,Jb,Jc,Jk,Jf],[Jh,Js,Je,Ja,Jb,Jc],[Jh,Js,Je,Ja,Jb,Jc,Jf],[Jh,JN,Je,Ja,Jd,Jb,Jc],[Jh,Jp,Je,Ja,Jd,Jb,Jc],[Jh,Jp,Je,Ja,Jd,Jb,Jc,Jf],[Jh,Jg,Ja,Jd,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1368) (nx := stop_x_7) (decHints stop_P 1437 [0x0df197df0b90bacf,0xd6f19f61296cbfcf,0xb00b51f45ffd3df8,0xdffa7df0b9ca7df0,0xdf623200b9ab0ea7,0xf0b979291c3df5e3,0xe3df0b00b975a27d,0x9ab044b950597978,0xfde3df64b024b00b,0x0ebbf0dfeb29ce3d,0xdf306df0eb02b0eb,0x0cf8bea3df0eb8d5,0xc96f3df7f3df004f,0xdf4105100b0800b6,0xf0510319ad6df617,0x2b7df4e0df10711c,0xb47df210150155b1,0x0cf4e0dfbd6df5b1,0x10df3dfcf3df13b1,0x202b03026c910413,0xcd6df067df4502b0,0xf3df14f50306f3df,0x0b01ef3df09b3138,0xf3df5070105079b0,0x9b703f3df40411fc,0x3df6f0dff97df9b7,0xf3df5fa3df1cf07f,0xf4f3df09f3dff5fd,0xf59c93df7505ef3d,0x08c09079706fff3d,0x04df29f00f450509,0xdf0af504df404df6,0x1b6044df34ab0204,0x2f1b04010146c940,0x1402ba54df101b00,0xdfd64df501010340,0x5de4dffe0df579f4,0x0940dfea4dfeb4df,0xe0df5039f5804df1,0x5030904df5704dff,0x402baf4df1b5016f,0x04df140456fb4df5,0x439f1b0412f5050c,0xb1214ab5e75df140,0x141845014df14046,0xdf0c5df2be50df2b,0x2be50df2beb301a5,0x397d5df42b406df0,0x40426f2b0b3df930,0x92b704dfb04df02b,0x4845d76df1b4ab2b,0x840ab1b84046b1b2,0x01402b6df1059b80,0x363df1b2b904df08,0xf046dfaa7df16c90,0x841f151ac151440d,0x13896c0d6df717df,0x0c9fe04dfc73df85,0x57539ba06e76df34,0x51d04df309fb409b,0x83df1b532cf1b24f,0x6df105171019c10d,0x40793df15101801d,0x083d6df057540458,0xb40405c84050239f,0xf0f0df5ab045c89f,0xff36dff76df54b7d,0xf2d6df4d6df575bc,0x7f50301b04df0f0d,0xfbc505039f2cf58b,0x15b12125b7df434d,0xf024dfbc5b25b3b2,0xc2df1c424df1224d,0xf924dfc14df3cf39,0xf13b4cf133b2e14d,0xdfac7f9c2df36fa3,0xbc9534dfbc47ff24,0x3533b1c4b624df93,0x4df1cac4cf353030,0x030a433b0b351f82,0xf3324df124dfbc4a,0xb49f33bb14df724d,0xfbc524df1cf14df3,0x60fc24dfa1cc7f36,0xdfd24df31ca24df3,0x34df33bd14dfa034,0x1ce24dfad63df3b2,0x5076b505058c595a,0xb01b41b01b545710,0x1b212c45dffc0df1,0x031b5b1bfc0df1b2,0xb61ba34dffc0df1b,0x4ee0df02cbb34df1,0x4dfd34df0402b040,0xdf64a34dfbc2dfe3,0x064606466b7df6e0,0x34df6e0df0601b26,0x6344df3934df606d,0xbf34df61b64601b0,0x400b0100b6c92db1,0x3a06044d1df04010,0x0df5b07d73df31b0,0xb1285b2127b7dffd,0x0df3b0fb6df5b015,0x4df1b61b6e34dffd,0x5b623b5b30305b24,0xf0405020504026c9,0xd7ff34df0304001d,0x00b041b40c34df36,0x4df244df63c6df07,0x05070908c0905bb3,0xdf544df6644dfa5f,0xdf00b0b90df90444,0xb90df79bc0f058a3,0xc44dfa44df1b3df0,0xdfe44df4744df46f,0x9a3dfda3df0bd8b7,0xf0b90df10f05079b,0x7fd44dfb44df2b3d,0x4df07944df844dfe,0x5aa3df00b08c09f4,0x034f154df1b06b40,0x5df9b7254df054df,0xc7905df605df0b18,0x0b454dfb42df9b72,0x2121cb385df20120,0xf1df2121bf1df2cb,0xdf0eb010b1554dfb,0x4dfbb454df02b7e5,0xea6df1030554df65,0x1412df0710100b04,0x654df412df251212,0xdf039b14df2010b1,0xdf27667df2729d77,0xf0109b20202040b6,0x4b09d6df0b9b580d,0x854df580df40b00b,0x94b6264b9b250b9b,0x9ab045b27df0b99b,0xdf1b5299b250b99b,0xcb1b11b21cb50285,0xb51b65cb1bcb53b5,0x6df5db650186df6d,0xdb59b50661fdb605,0xbdb51b64505c54df,0x257df13b1215b213,0x563bda6dfca6df5b,0x5bb54df9b3b5b1b6,0x54df4153905b0c3b,0x7103a3df30310cdf,0xb06dff95df1c5df0,0x77df0802b02b0eb9,0x396df15027df109e,0x1242df0710805104,0xdf242df5b515b13b,0xf5bd1f25b25b1264,0x0305bc14df10364d,0x4f664df032045202,0xf067f202564df364,0x0dfe84df9b03464d,0x4df174df374df7f3,0x72c5774df474df57,0x74dff64dff30df9b,0xf5e64dfbbf674df2,0x74bf974df54f874d,0xa05df705df70b79b,0x4dff30df76b9b72c,0xa74df076b7868007,0xf0840df076b76b75,0x0db4df52e4dfad4d,0x74df014b3dfe64df,0x1b250df50d84df5b,0x084dff74df684df1,0x284df384df1b5cf5,0x50dc4df58c5250df,0x484df5d74df250df,0xb64f55b3df1184df,0x11b250df50485df1,0x1bd35df0b1b945df,0x5b5250df5cb045df,0x74df250df45050a5,0x5c5cf1b5c1b651be,0x4df194df494df01b,0x4dfe94df0630df0a,0x94df794df994df69,0xdfa94df08cf84df5,0x4dfebf94df0eb094,0x4df6b3df894df0f6,0xbd74df56fb94df29,0x0704dfd94df0eb0e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[Jh,Jg,Ja,Jd,Jb,Jc,Jf],[Jh,Je,JI,Ja,Jd,Jb,Jc],[Jh,Je,J9,Ja,Jd,Jb,Jc],[Jh,Je,Jn,Ja,Jd,Jb,Jc],[Jh,Je,Jn,Ja,Jd,Jb,Jc,Jf],[Jh,Je,Ja,JL,Jd,Jb,Jc],[Jh,Je,Ja,JH,Jd,Jb,Jc],[Jh,Je,Ja,Q5,Jd,Jb,Jc],[Jh,Je,Ja,Jd,JC,Jb,Jc],[Jh,Je,Ja,Jd,Jb,JB,Jc],[Jh,Je,Ja,Jd,Jb,Jm,Jc],[Jh,Je,Ja,Jd,Jb,Jm,Jc,Jf],[Jh,Je,Ja,Jd,Jb,Jc,JF],[Jh,Je,Ja,Jd,Jb,Jc,Jj],[Jh,Je,Ja,Jd,Jb,Jc,Jj,Jf],[Jh,Je,Ja,Jd,Jb,Jc,Jk],[Jh,Je,Ja,Jd,Jb,Jc,Jk,Jf],[Jh,Je,Ja,Jv,Jb,Jc],[Jh,Je,Ja,Jb,Jc,Jl],[V3,Je,Ja,Jd,Jb,Jc],[XL,Je,Ja,Jd,Jb,Jc],[Js,JN,Je,Ja,Jd,Jb,Jc,Jf],[Js,Jg,Ja,Jd,Jb,Jc,Jf],[Js,Je,J9,Ja,Jd,Jb,Jc,Jf],[Js,Je,Ja,Jd,Jb,Jm,Jc,Jf],[Js,Je,Ja,Jd,Jb,Jc,Jj,Jf],[Js,Je,Ja,Jd,Jb,Jc,Jk,Jf],[Js,Je,Ja,Jb,Jy,Jc,Jf],[Js,Je,Ja,Jb,Jc,Ki,Jf],[Kb,Je,Ja,Jb,Jc,Jf],[Zh,Je,Ja,Jb,Jc,Jf],[JN,Jp,Je,Ja,Jd,Jb,Jc,Jf],[JN,Je,Ku,Ja,Jd,Jb,Jc,Jf],[JN,Je,Jn,Ja,Jd,Jb,Jc,Jf],[JN,Je,Ja,KC,Jd,Jb,Jc,Jf],[JN,Je,Ja,Jd,Jb,Jc,Jj,Jf],[JN,Je,Ja,Jd,Jb,Jc,Jl],[JN,Je,Ja,Jd,Jc,Jk,Jf],[XN,Je,Ja,Jd,Jc,Jf],[KP,Je,Ja,Jd,Jb,Jc,Jf],[Jp,JY,Je,Ja,Jd,Jb,Jc,Jf],[Jp,Jg,Ja,Jd,Jb,Jc,Jf],[Jp,Je,J9,Ja,Jd,Jb,Jc,Jf],[Jp,Je,KA,Ja,Jd,Jb,Jc,Jf],[Jp,Je,Ja,Jd,Jv,Jb,Jc,Jf],[Jp,Je,Ja,Jd,Km,Jb,Jc,Jf],[Jp,Je,Ja,Jd,Jb,Jm,Jc,Jf],[Jp,Je,Ja,Jd,Jb,Jy,Jc,Jf],[Jp,Je,Ja,Jd,Jb,Jc,Jf,JK],[Jp,Je,Ja,Jd,Jb,Jc,Jf,Jl],[Jp,Je,Ja,Jd,Jb,Jc,Jf,Kj],[Jp,Je,Ja,Jd,Jb,Jc,Jl],[Zn,Je,Ja,Jd,Jb,Jc,Jf],[JA,Je,Ja,Jd,Jb,Jc,Jk,Jf],[JA,Je,Ja,Jd,Jb,Jc,Jf],[JY,Jg,Ja,Jd,Jb,Jc,Jf],[JY,Je,Jn,Ja,Jd,Jb,Jc,Jf],[JY,Je,Ja,Jd,Jb,Jm,Jc,Jf],[JY,Je,Ja,Jd,Jb,Jc,Jj,Jf],[JY,Je,Ja,Jd,Jb,Jc,Jk,Jf],[JY,Je,Ja,Jd,Jb,Jc,Kj],[JY,Je,Ja,Jd,Jb,Jc,Kf],[JO,Je,Ja,Jd,Jb,Jc,Jf],[JO,Je,Ja,Jd,Jb,Jc,Jl]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1368) (nx := stop_x_7) (decHints stop_P 1712 [0xdfe95df3c5df0acf,0x4df42b9e5df09c06,0xf66fc94df394df07,0x0df400a4df40e74d,0x6df836df836df718,0x4df7194df180df93,0x6ec4df7a4df09b17,0x4df9a4df560ca3df,0x4df75c84df77f6bd,0x6a4df6068a4df017,0x7084dff74dfaa4df,0x086df804dfba4df0,0x4df09bab7aba9f07,0xf6da4df274df05cd,0xdf5950df0184df6c,0x4df65750286df0c4,0xb4df657cf6a4df7b,0xdf501b4df5fa4df0,0x1d5294df950dfee4,0x3e4df0d4df59b575,0x16165b4df5c74df0,0x950df3b4df52b4df,0xba56df650386df65,0x156df56dbb46df60,0x506394df950df050,0x64505054e4dfa59b,0x0c4b4df7cf1b5c1b,0x6df836df836df71b,0x94df7c0df986df88,0xb4df10610374df74,0x109b374df7684df7,0xf15101f3df62d4df,0xc4df075353dfed4d,0x4dfb86df936df011,0x74df954df8c4df69,0xdf08f2c4dffa4df4,0xf7575705fd4df284,0xf9c4df5794df122d,0xaf58b3df1057754d,0x4df50105ab3d4df1,0x0fe0df010ce3dffc,0x94df0a7df886df05,0xdf574df1a4df08ce,0x4df0b4dfca3df2d4,0x50e4df384df74fcc,0xc40df8cf08a4df10,0xfa02d4df1f54df7a,0xdf196df096df3c4d,0xdf894df840df11d4,0xdf6e4df13a4df2a4,0x310d6f3da4df0674,0xf30d6fa9f3105105,0x4df151073df05e4d,0xdfa00b105e73df1e,0x8117df296dfa7127,0xa50a8cf404608ab4,0x7080dfa0404f73df,0x080df5b86df986df,0xd4df0774df7994df,0x4df1b4df1bbb3df1,0x4df9b4df2af86f6d,0x4df77fc3fed4df7d,0x9d4df058d4df0778,0xb8c0614df1b0e4df,0xbdae4df5baa4df15,0xd4df2c4dfcc4df5b,0x5c4df0ed4df15b16,0x4df1b94df8c4c4df,0xfcb3df6cf874df7e,0x55b15b522f152b4d,0xf63dfdd4df15b55b,0x4df01e4df10ac4df,0x28c22f1d1d14dfe1,0xb1213bdd6df5b0b1,0xdfc96df5b357df15,0xb56568c94df8cd96,0x5ba0a0ae4df5b4c5,0xf05b4c5b4c165b4c,0xcfbe4dfba4df1c4d,0x00e4df3058d4df0b,0xd94df940df7c4dfa,0xe4df034a4df5a4df,0xf05e4df30974df38,0xfdd4df3b4df5b74d,0xb4dfbb4df18fbd2d,0xf984dfa0f1e4df3a,0x73509b6c4df5884d,0x2a86df05050464df,0x96dfa7767dfa0520,0x4b4df0aa74df08cf,0x09ba40a84dfa632f,0x42df7304045be4df,0xdf6e4df09bf94dff,0xa6f7e4df5b4dffb3,0x04df8e4df07484df,0xa4dfaa1df0a7df79,0xae4df7cff8f8cf00,0xdfabb84df75cf20f,0xf4dfc22df739fbe4,0x44b2c3df4f4df473,0x742fbf4df597974b,0x01915df010517109,0x0105505df1658784,0xf85dfebe64df8101,0xae5dfeb09d5dfeb0,0x5df4eb506df0eb2b,0x302cebdf4df3032c,0xf8b030454dfeb030,0xbef4df40438fcf4d,0xf64df074dfff4dfe,0xdc03b6df64043030,0x405df05d70b40dc2,0x205df63670b6b0b1,0x77df303274df025d,0x6df817df8715109f,0x53031005df32c358,0x46b1716674df8171,0xdf13bed6df1db0df,0x47df84b55b54b177,0xcf4dfdb0df686dfc,0x715805df5b205df1,0xf53038310874df81,0x39b867df354b277d,0x6df43167df0486df,0xf5102105df32c378,0xfa74df5725313648,0x0302f1df6043974d,0xf4df2f1df76b579b,0xf670b60302f1df7e,0xe83df7303565805d,0x10ff4df842df572c,0xdf9b79b057570b12,0xf115df0bf05df550,0x5df215df0b4bd05d,0x2f315df015df4be0,0x615df0b99b934df7,0x5cbe4f1540494045,0xb1cb85345df121cb,0xb6f1cb1cb8a15dfc,0x05736df12ea6df10,0xdf1db2010140100b,0x1fdb85256df120f6,0x15dfdbd05df100b6,0x15df1db1db14101b,0xf102b0fa6df15108,0x4c15df010105496d,0xc3b4b377df1213b1,0xf83b13b13b84b3ba,0x09b070c40df0f14d,0xb76df5577dfe27df,0xdf9e15df014c3df0,0xf19c76df6c4b9440,0x2120b20b284f815d,0x50592b74dfe15df0,0x4df225df04b4044b,0x519b607062df4bc7,0xdf75e1ff27df1510,0x825df107625df062,0x758f925df15c3df6,0x1056b14571725df0,0x1df416b2a1b21df7,0x1df25445df2121b2,0xdf2b1b212b25dfb2,0x2b02b230df2b0195,0x42b02b0ad5df2beb,0x35dfd25df035dfcb,0x35dfcb2b140df8b1,0x4df235df8be25df5,0x2b6c3df335dfcb55,0xfdd635dff25df68f,0xf8bcb435df8bb25d,0xdfe74df935df735d,0x34df835dfcb2bd74,0xb20dcfd6df2cb2ba,0x2152645df1b2cb2c,0x0bdccbc25df245df,0x37df2031df184df2,0x8f25df031df2a1be,0x208102df21b8281b,0x1b09b6df19b5059b,0x7c3df1235df102df,0x4df1cb484df1b11b,0x3b1bcb463df82b20,0x01bcb50e6df1b01b,0x1b2a45df1b1cb41b,0x5745dfed1b68e3df,0x317e0df1bcb1b21b,0x9251ac1cb91087df,0x35df1335df7e0df8,0xf083df8511c18cba,0x55b5921df37f145d,0x21df546df1b50503,0xb25b35df1b435df9,0xf1b1845df1b56511,0x501457102121f21d,0xc21635dff21df710,0x85444df1cbb34df5,0x54505052520893df,0x5df850df676df250,0xcb1b25cf1b51b273,0x1024235c20744df8,0xdf2835dfec0df420,0xdf2fc0df2cb5cc35,0x50501e6df5bd5850,0x1935df850df776df,0xf845df5278f51212,0x2df844df2e35df5c,0x22df7502e6df5092,0xf757502105555df9,0x0b24b292529203e4,0x3955df2755dfe4f2,0x153f9cf98f2165df,0x212cb984df564df2,0x1010151ac9cf1e4f,0x5df151cb514b2cb5,0x02415a55df1cb9d5,0xf121855dfe4f4201,0xa55df88c3df2e55d,0x94f88fce2dff55df,0xfc55df81cbb55df1,0xdf2cb12884dfa84d,0xdf42bbe5df404c34,0xb25dfa8f465df365,0x7df1fb1df565df9d,0xdffb1dfab1021203,0x65dfae05df142365,0x041b8212416b1418,0x18ab419409187df4,0x121591df16b1714a,0x4b5b4c5b4b677df2,0x105b1465df591df2,0x7df24046b1415b2a,0x6dfa7967df244b77,0x46b2a42abb21dfc6,0xf46b40b42376df40,0x22df6b757070e22d,0x06b0b8210c565dfe,0x78c0df7054df6b12,0x5108a3df15e6df20,0x0df76b5b3f337df1,0x65df12107965df8c,0xdf3f3df6b71f2dfc,0xc0df76b76b120b84,0x09a3df16e6df2078,0x5df75d0f437df151,0x2107a65df8c0dfb6,0x65df72f2dfd65df1,0xf7120b84df4f3dfb,58315478093]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[0x3333333333003300,Je,Ja,Jd,Jb,Jc,Jf],[QR,Je,Ja,Jd,Jb,Jc,Jf],[XR,Je,Ja,Jd,Jb,Jc],[XS,Je,Ja,Jd,Jb,Jc],[QU,Je,Ja,Jd,Jb,Jc],[Jg,Qj,Ja,Jd,Jb,Jc,Jf],[Jg,QW,Ja,Jd,Jb,Jc,Jf],[Jg,QX,Ja,Jd,Jb,Jc,Jf],[Jg,VA,Ja,Jd,Jb,Jc,Jf],[Jg,Ku,Ja,Jd,Jb,Jc,Jf],[Jg,Jn,Ja,Jd,Jb,Jc,Jf],[Jg,KA,Ja,Jd,Jb,Jc,Jf],[Jg,Ja,Kk,Jd,Jb,Jc,Jf],[Jg,Ja,KC,Jd,Jb,Jc,Jf],[Jg,Ja,KT,Jd,Jb,Jc,Jf],[Jg,Ja,Jd,KI,Jb,Jc,Jf],[Jg,Ja,Jd,Jv,Jb,Jc,Jf],[Jg,Ja,Jd,Jb,Jm,Jc,Jf],[Jg,Ja,Jd,Jb,Jy,Jc,Jf],[Jg,Ja,Jd,Jb,Xo,Jc,Jf],[Jg,Ja,Jd,Jb,Jc,J8,Jf],[Jg,Ja,Jd,Jb,Jc,Jj,Jf],[Jg,Ja,Jd,Jb,Jc,Ki,Jf],[Jg,Ja,Jd,Jb,Jc,Jk,Jf],[Jg,Ja,Jd,Jb,Jc,Jf,VQ],[Jg,Ja,Jd,Jb,Jc,Jf,JK],[Jg,Ja,Jd,Jb,Jc,Jf,Jl],[Jg,Ja,Jd,Jb,Jc,Jf,Kj],[Jg,Ja,Jd,Jb,Jc,Jf,Kf],[Jg,Ja,Jd,Jb,Jc,Jl],[JQ,Ja,Jd,Jb,Jm,Jc,Jf],[JQ,Ja,Jd,Jb,Jc,Jf],[QV,Ja,Jd,Jb,Jc,Jf],[JG,Ja,Jd,Jb,Jc,Jk,Jf],[JG,Ja,Jd,Jb,Jc,Jf],[Qy,Ja,Jd,Jb,Jc,Jf],[Je,Ku,Ja,Jd,Jb,Jm,Jc,Jf],[Je,Ku,Ja,Jd,Jb,Jc,Jj,Jf],[Je,Ku,Ja,Jd,Jb,Jc,Jk,Jf],[Je,Ku,Ja,Jv,Jb,Jc,Jf],[Je,JI,Ja,Jd,Jb,Jc,Jf],[Je,ZI,Ja,Jd,Jb,Jc,Jf],[Je,0xc0ccc0ccc0ccc0cc,Ja,Jd,Jb,Jc,Jf],[Je,J9,Ja,KC,Jd,Jb,Jc,Jf],[Je,J9,Ja,Jd,Jb,Jc,Jj,Jf],[Je,J9,Ja,Jd,Jb,Jc,Jl],[Je,J9,Ja,Jd,Jm,Jc,Jf],[Je,0xcc00cc00cccccccc,Ja,Jd,Jb,Jc,Jf],[Je,QA,Ja,Jd,Jb,Jc,Jf],[Je,0xcc0ccc0ccc0ccc0c,Ja,Jd,Jb,Jc,Jf],[Je,QB,Ja,Jd,Jb,Jc,Jf],[Je,Jn,Ja,Jd,Jv,Jb,Jc,Jf],[Je,Jn,Ja,Jd,Km,Jb,Jc,Jf],[Je,Jn,Ja,Jd,Jb,Jm,Jc,Jf],[Je,Jn,Ja,Jd,Jb,Jy,Jc,Jf],[Je,Jn,Ja,Jd,Jb,Jc,Jf,JK],[Je,Jn,Ja,Jd,Jb,Jc,Jf,Jl],[Je,Jn,Ja,Jd,Jb,Jc,Jf,Kj],[Je,Jn,Ja,Jd,Jb,Jc,Jl],[Je,Jn,Ja,Jd,Jb,Jj,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 1368) (nx := stop_x_7) (decHints stop_P 1455 [0xf4145537df404acf,0xdf18e6df206b832d,0xdf6b514171510aa3,0x5df1210ce65df832,0xf76b1206b3f2dff6,0x75df0b7575df442d,0x5df0b97974b44b46,0xf452df797c25dff7,0xb4785df0b9b7685d,0x95985df475885df0,0xb30eb3636df636df,0x3ee5df295df2b39e,0x3034042b095dfc5f,0x3a0d25df395dfbb9,0x049f84df495df030,0x6df0eb02b0eb0eb4,0x95df8b0ebe85df60,0x92b9695df05f2df5,0x0a85dfbc5df2b92b,0xf42b706df02b9eb3,0x4043af2b9303d85d,0x2b9094df795df02b,0xdfa95df0402b0404,0xf34e25df7f2dfb95,0x0302c3030eb04c5d,0xe5dfeb0bd5dfeb03,0xfabeb806df0eb2bf,0xbb030d95dfeb685d,0x3030eb4048bc95df,0x09b7df6c5df2b404,0xdbbb3a5dfdb2b92b,0xa5df2b31f8b4a5df,0xf2ba95df8a5dfdbd,0xdfeb2b116df02b69,0x9d06dfdd5df2bf05,0x575df42b906df02b,0x6a5dfbb8b5a5dfbb,0x9a5dfbbea5df2bdb,0x2bdb7a5df8b365df,0xa5dfaa5df8b853df,0x5df2b294df394dfc,0x2bd34dfba5dfdbfa,0x5dfbb42b2f5df404,0xdf98b5df4f25df7b,0x303ab7df636df636,0x8f2df9c5df3a5df9,0x9eb30eb3404035df,0x3dfff5df32b5c5df,0xf7c5df42b653df55,0x303ab62f52f08c5d,0x34049594dfac5df0,0x2b2ceb0fc5df2b30,0x030854df2d5dfeb0,0x92e5dfeb4044af2b,0x3f4df42ba06df02b,0x8b0eb404042beb2b,0x9f0404bf2dfdc5df,0x15df0a5dfdf4df07,0xdf6af0d5df4a5df7,0x063df02b016df135,0x5a5df0650dfd95df,0xf235dfef2df3d5df,0xdf2b29f09f94df1b,0xf9663df563df01d5,0x6f93039160dfba7d,0xdf7af0e5df6a5dfe,0x030eb30eb3a04335,0xe6f9894df1e5df03,0x6df32bcd5dfe06df,0xf42b283df183df10,0x55fc2f0fd5dfed5d,0xdfef4df07f0df404,0x5df7a5df625df2a5,0xb216df435df8af3e,0x43df1f5dff83df42,0xf942b4c0df2b42bd,0x5df2b930302bab7d,0xfb4f303dfce5dfda,0xc5fff5dfa59f2b5d,0x0303a0455df355df,0x4dfde5df0eb30eb3,0xf9c5df3b404049a9,0x8c595df0d5df395d,0x3f5df3b2bce5df3b,0xf995df895dfff5df,0xdfc95dfb95df8f5d,0x5dfcf4df654df3d5,0x6fea5df2bbc3df0e,0xad9f5df7b5dfc4fc,0xb0cf3e5df3b465df,0xcc5df953df4f5df2,0x4dfeb83f05f5dfeb,0x5dfaf5dfdc5df026,0xbb94dfc94df70fef,0x94d5df3b2b6f5df3,0x24df3b106df7f5df,0x324df224df124df0,0x69fc6fe34dfbf5df,0xf493dfcf5df2bc4f,0x5f23f0df5df40f5d,0xaf4f5df2bff4df4b,0xf02b555df4b5df09,0x1f0df3b7df90150d,0xa5df2be06df93030,0xb5df21faaf6f5dff,0xfb0f106dfa6b5df5,0xf3df9a0855df755d,0x6df0eb30eb303036,0xab04042b9d94df00,0x803df8f5df8a5df0,0x9a5df040404535df,0xf635df903df9f5df,0x02b8bf0432df8b5d,0xfaf5dfaa5df993df,0xb5df404735dfa03d,0x02b400a4df965dfa,0xba5df0de0dfe93df,0x4835dfb03dfbf5df,0x03dfcf5df2b04040,0x65dfcb5df565df0c,0xfac5df04c0df02be,0xbd695df016df495d,0xeb0eb795dfde5df0,0xca5dfcc3df1e5df0,0x5df935dfa4fef5df,0xf3df216dfa65dfbb,0x40a4df79f0eb0eb7,0xf4e5dfb04df006df,0xf38cbf9196c9f93d,0xdf0104a3dfa0c16d,0x26dfcbf92a4df126,0x83df326dfe16df15,0x026dff16dfababf3,0xa16df98abd2f91f0,0x26dfb16df9005df0,0xab0aba35df213df2,0x426dfb53dfd16df0,0xdf979ab0ab93a4df,0xb35dfbaf826df726,0x136df930206c9797,0xb26df513dfa26df2,0x023955df57ff26df,0x26df063f20c26df3,0xb0ab0ab2b95a4dfe,0x2b9105df0926df9a,0x0ab0ab413dfd26df,0x4df036dfc53df02b,0x36df96b9ab02b94a,0xc35df613df536df4,0xa1a16df32c36b96b,0x1785df41917df010,0xdf512df46b171610,0x85df23b9e6df1c95,0xb125b885dfd47df3,0x0926df32c3231010,0x0ba67df259287df3,0x985df267df585df2,0x5df352df23572520,0x97df0b185df70bd9,0xf712070b57e97dfd,0xf0b50b7e95df180d,0x70b5637df0b0ae6d,0x4df207d35df0b00b,0x7f95df522df6b7c0,0x4b00b74b0be6df0b,0x75737df0b97974b7,0x04b6dfdc03029729,0xf2706b0dc05d702b,0xb5d40dc601dcb36d,0x615df12997df5b23,0xf75dfe47dfd75df2,0x6cf2025d23b205df,0x7df09b070ccf023b,0xd36df085df070583,0x75dfb75df0b96c02,0xfd36df0120297dfc,0xb70e2fc36df8da4d,0x00b0905937df09b0,0x50b00b1a5dfb52df,0x40b00b4b00b41f0b,0x616125046df0b50b,0x64bea4dff36df64b,0x5a37df09b0b04b62,0x2a5df162df0100b0,0x7df0b05d9b0b50b7,0x6df346df0b76b5b3,0x212df7d04df20744,0xb00b5a5df212df01,0xdfab6df415df19b0,0x56df1b6141010cb6,0xdf6db5b4df62bf1b,0x746df763df82b404,0xf60015df60661fdb,0xb2c6dfdb6db52f6d,0x61b60bc56df64601,0x5456df1b265856df,0xe1df91ce1df1bdb6,0x97dfb16df16a5dfc,0xf891687df3115dfa,0x0b675dfa17df325d,0xf756dfd46df11c18,0xdfd9fc46df85656d,0x67a5dfdb1df05db1,0x787df359b50726df,0x6450a25df1b50505,0xf5ce46df5956df65,0xa5df2c1df010093d,0xdf3f6df215df1029,0xf2775df171010987,0xdf0202616821d56d,0xdf29b202aa5dfa50,0x50545050a87df4f6,0x21b27cf656975df2,0xa3df22ba44df2db6,0xf2ba5df5e0df0200,0x7df3315df0c0436d,0x42010241420202b8,0xdf26e0df2db820c2,0xdfa50dfbb7df5a50,0x6df59b57540f5ca5,0x575225df0d87df5f,0xdf1212875dfa75df,0xdf7cf956df525356,0xf5b44df6946df556,0xea5dfb60df4b1a3d,0x56df375df275df0b,0x5656161d56df0b5b,0x846df2b4df356df6,0x524df424df656df1,9766]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[Je,Jn,Ja,Jd,Jb,Jk,Jf],[Je,Q0,Ja,Jd,Jb,Jc,Jf],[Je,VB,Ja,Jd,Jb,Jc,Jf],[Je,VC,Ja,Jd,Jb,Jc,Jf],[Je,ZQ,Ja,Jd,Jb,Jc,Jf],[Je,JR,Ja,Jd,Jb,Jc,Jk,Jf],[Je,JR,Ja,Jd,Jb,Jc,Jf],[Je,KA,Ja,Jd,Jb,Jm,Jc,Jf],[Je,KA,Ja,Jd,Jb,Jc,Jj,Jf],[Je,KA,Ja,Jd,Jb,Jc,Jk,Jf],[Je,KA,Ja,Jd,Jb,Jc,JK],[Je,ZR,Ja,Jd,Jb,Jc,Jf],[Je,0xcccccccc00cc00cc,Ja,Jd,Jb,Jc,Jf],[Je,Kd,Ja,Jd,Jb,Jc,Jf],[Je,Kd,Ja,Jd,Jb,Jc,Jl],[Je,0xcccccccccc00cc00,Ja,Jd,Jb,Jc,Jf],[Je,Q2,Ja,Jd,Jb,Jc,Jf],[Je,Ja,X8,Jd,Jb,Jc,Jf],[Je,Ja,ZS,Jd,Jb,Jc,Jf],[Je,Ja,Ks,Jd,Jb,Jc,Jf],[Je,Ja,Ql,Jd,Jb,Jc,Jf],[Je,Ja,Qm,Jd,Jb,Jc,Jf],[Je,Ja,0xccfcccfcccfcccfc,Jd,Jb,Jc,Jf],[Je,Ja,Xc,Jd,Jb,Jf],[Je,Ja,J1,Jd,Jb,Jc,Jf],[Je,Ja,0xccffccffcccccccc,Jd,Jb,Jc,Jf],[Je,Ja,VE,Jd,Jb,Jc,Jf],[Je,Ja,Yb,Jd,Jb,Jc,Jf],[Je,Ja,KR,Jd,Jb,Jc],[Je,Ja,JL,Jd,Jb,Jc,Jf],[Je,Ja,Qp,Jd,Jb,Jc,Jj,Jf],[Je,Ja,Ke,Jd,Jb,Jm,Jc,Jf],[Je,Ja,KC,Jd,Jb,Jm,Jc,Jf],[Je,Ja,KS,Jd,Jb,Jc,Jj,Jf],[Je,Ja,Kl,Jd,Jb,Jc,Jk,Jf],[Je,Ja,KT,Jd,Jb,Jm,Jc,Jf],[Je,Ja,KT,Jd,Jb,Jc,Jj,Jf],[Je,Ja,KT,Jd,Jb,Jc,Jk,Jf],[Je,Ja,Q7,Jb,Jc,Jf],[Je,Ja,Jd,0xfcccfcccfcccfccc,Jb,Jc,Jf],[Je,Ja,Jd,Xh,Jb,Jf],[Je,Ja,Jd,KJ,Jb,Jc,Jf],[Je,Ja,Jd,Jv,Jb,Jm,Jc,Jf],[Je,Ja,Jd,Jv,Jb,Jc,Jj,Jf],[Je,Ja,Jd,Jv,Jb,Jc,Jk,Jf],[Je,Ja,Jd,JC,Jb,Jc,Jl],[Je,Ja,Jd,JX,Jb,Jc,Jj,Jf],[Je,Ja,Jd,Km,Jb,Jc,Jj,Jf],[Je,Ja,Jd,Km,Jb,Jc,Kf],[Je,Ja,Jd,J5,Jb,Jc,Jl],[Je,Ja,Jd,Jb,VH,Jc,Jf],[Je,Ja,Jd,Jb,Jan,Jc,Jf],[Je,Ja,Jd,Jb,Kv,Jc,Jf],[Je,Ja,Jd,Jb,J6,Jc,Jf],[Je,Ja,Jd,Jb,Xj,Jc],[Je,Ja,Jd,Jb,Yp,Jc,Jf],[Je,Ja,Jd,Jb,Yq,Jc,Jf],[Je,Ja,Jd,Jb,Xk,Jc,Jf],[Je,Ja,Jd,Jb,KV,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 1368) (nx := stop_x_7) (decHints stop_P 1349 [0x5f0df94b5f0dfacf,0xb50f4ba26dffa5df,0x5746df2475df4b94,0x5dfdb756dfd46df2,0xdf5a55df656df281,0xdf2664df525dbe46,0xdb53b4df4b4df556,0x0b5df3c0dff34df2,0xb0b06f6df0b9b0b7,0xdff56df0b70b50b6,0x0b6c980f78247066,0x0450b51f0b90b560,0xc40366df0b00b024,0xf298b4df266df621,0xf0b9b0b1b5df480d,0x0b00b50b70b07f6d,0x566df466df0b50b4,0xdfa22df1b21b219b,0xb76b508f6df574b5,0x25b5df190df75750,0x5df32b97df0b26df,0xe4f2024b2924b2c0,0x66df3175df367df2,0xf20ba66df713df2b,0xdc2dbbb4df26666d,0x0b70b6b5df190df2,0xb50b90b00b4b0b9b,0x6df866df0b70b6b0,0xdf62dc8f3df6db96,0x626dc2dbab4df766,0xa784a4808040ab42,0x5b87b5dfd91df46b,0xa205b25bf45df828,0x729f87df40ab485b,0x1b4265df27e67df2,0x8b5df732df1b6b24,0xdf6b247df407df70,0x12df6b412070b075,0x0507df0b6b9b5dfc,0x6b96b4b6b50b6b4b,0x96b296b5347df0b9,0xf0b7ab5df380df6b,0x76b5447df0b0607d,0xdf6b78207f66df0b,0x707df807bb5df380,0xf547df2520da3df2,0x6df8280b65df75e0,0x3dfb65df7813df07,0xdf404e66df78209f,0xf5c0df40b46b5647,0x0b0907df0b6bcb5d,0x276df0b40b6b50b7,0x9176df6b8206b0b0,0xdf1519d66df6b191,0xd66df6b5b43df157,0x5dfd12df693df6b9,0xdf106b4b02106bdb,0x4b6b4b06e3df2d17,0x29beb5dff80df4b0,0x6df82e3df25a7df1,0x43df913df6a7df64,0xe3df2e17df1029b6,0x63df101646df501a,0xb219b41020142578,0xf7a7df2910291b21,0xac1519510510743d,0xf476df01404514d1,0xfb5df332df89cb4d,0xf13e3df28a7df127,0x17df147843df9a7d,0x16b101514be3df2f,0xdf04b01050712175,0x5054b6c9053dff43,0xb4dfb76df04b4049,0x3b5150c5dfc52dfd,0x4e3df0d3dfaa7df1,0x3b5010158a13df4b,0xdf4b3bbc624dfac1,0x76df141080148a13,0xffb4dff76df813be,0x40044df83b4beb4d,0x971979153df05010,0xb75253df257df151,0x71c5df622df79796,0xf6027df1074b0610,0x42df74b74b74b0fb,0x09f586df472c5df9,0x6df47b13df686df5,0x1073c5df7c0df578,0x6b7945dfa56df106,0x5102f3df6127df10,0x06b75453df357df1,0xb13b76b76b1a86df,0x28f4df10457df155,0x53bbf4df5b1f47df,0x6df32c340413b101,0xa1b17df010a101c1,0x41315f86df15f4df,0xdf3fb3a1f01e86df,0x1519097df3801d16,0x17df064df85727df,0x1511c171514f4dfc,0xf980df46b17483df,0x21013b527df1cc5d,0xdf11f4df5b1057df,0x1996df25a96dfb54,0xc314c5b3c13896df,0x12328b6dfc26df32,0x02313666dfe13df5,0x250f4dfa3467df03,0x04356c4dfa5e96df,0x10840df104043104,0x14c1dc5dff71df07,0x63105b8c4c54c53b,0x36f13df50340ab40,0xf0105940df040501,0x6df0b6bec5df132d,0xdf06b56a6df0b05a,0x9b851599b96b57a6,0x163df457df1599b9,0x1d5dfe42df894045,0xb72d3df5b6df04b7,0xb2d5df750df04b74,0xdf4b3d3df1b36df9,0x01b6df9b4b9b8123,0x104df004df727df1,0x4b5b4c5b123df4b0,0x9b10801044b5b85b,0x9604df096e4df810,0x0a63df5b6df10510,0xdf13d5df502df071,0xb7e4df5b9b15bb56,0xb63df14b504df5b3,0x4df805bbe0df5b4b,0x3df746df13020472,0x4df09b2020161622,0xb6df0c63df204b8e,0x6df01000f27b6df6,0xdf09b0701de3df1f,0x1214d5df3b0500f0,0x15b1423dfdc846df,0xdb6df93f0896df3b,0xb23bbc3b121ac4df,0xdf7b3beb6df13b25,0xb61b61213b404423,0xbff3df2a7df6d5b1,0x4df5bd67df13b123,0xc6df65b3b734df63,0x1bef6df06033f5b1,0xb176df523df1c6df,0x307df09c1df70506,0xf946df4d3df7e3df,0xdfe35df623df4c6d,0x45b57df079b07e66,0x0121df2a3df5c6df,0xc6df0b4900b0908c,0x77df665df0f35df6,0x0ef0df6b05567df8,0xbd17df977df0908c,0xdf41f04b6b504b00,0x10b141f9316df5d5,0x015387b0b914b10b,0xc4dfacc6df810151,0x73df7ba77df310bb,0x6dfa514d1ac17ba1,0xdf8416b05fa017ac,0xdf9416df6d5df8f0,0x6df030c97df9b8f0,0x15df0be17df30be3,0x6dfa46df1b025dff,0xb1b0a23df923dfec,0x03273df0b77df309,0xdf952df1b404571b,0x75d3df0d6df477d5,0xf17df4948c44b74b,0x0c77df45d6df840b,0x0b605df0908c4754,0x67dfd77df0100b90,0x0908cb06df06b756,0x04b00b027dfe77df,0x78d5dfd52df04b75,0xf576d3dfad6df09b,0x75cd6df07cafbd6d]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[Je,Ja,Jd,Jb,JB,Jc,Jf],[Je,Ja,Jd,Jb,QD,Jc,Jf],[Je,Ja,Jd,Jb,Kn,Jc,Jf],[Je,Ja,Jd,Jb,Jaw,Jc,Jf],[Je,Ja,Jd,Jb,Qs,Jc,Jf],[Je,Ja,Jd,Jb,KD,Jm,Jc,Jf],[Je,Ja,Jd,Jb,KL,Jc,Jf],[Je,Ja,Jd,Jb,Jx,Jc,Jf],[Je,Ja,Jd,Jb,JJ,Jm,Jc],[Je,Ja,Jd,Jb,JJ,Jm,Jc,Jf],[Je,Ja,Jd,Jb,JJ,Jc],[Je,Ja,Jd,Jb,Vb,Jc,Jf],[Je,Ja,Jd,Jb,Ys,Jc,Jf],[Je,Ja,Jd,Jb,Jm,Jy,Jc,Jf],[Je,Ja,Jd,Jb,Jm,JaH,Jc,Jf],[Je,Ja,Jd,Jb,Jm,Xo,Jc,Jf],[Je,Ja,Jd,Jb,Jm,Jc,Jj,Jf],[Je,Ja,Jd,Jb,Jm,Jc,Ki,Jf],[Je,Ja,Jd,Jb,Jm,Jc,Jk,Jf],[Je,Ja,Jd,Jb,Jm,Jc,JS,Jf],[Je,Ja,Jd,Jb,Jm,Jc,Jf,JK],[Je,Ja,Jd,Jb,Jm,Jc,Jf,Jl],[Je,Ja,Jd,Jb,Jm,Jc,Jf,Kj],[Je,Ja,Jd,Jb,Jm,Jc,Jf,Ja0],[Je,Ja,Jd,Jb,Jm,Jc,Jf,Kf],[Je,Ja,Jd,Jb,Jm,Jc,Jl],[Je,Ja,Jd,Jb,KF,Jc,Jf],[Je,Ja,Jd,Jb,Jy,Jc,Jj,Jf],[Je,Ja,Jd,Jb,Jy,Jc,Jk,Jf],[Je,Ja,Jd,Jb,Xp,Jc,Jl],[Je,Ja,Jd,Jb,Jc,VK,Jf],[Je,Ja,Jd,Jb,Jc,Yu,Jf],[Je,Ja,Jd,Jb,Jc,JD,Jf],[Je,Ja,Jd,Jb,Jc,Xq,Jf],[Je,Ja,Jd,Jb,Jc,0xffff00ffffff0000,Jf],[Je,Ja,Jd,Jb,Jc,Xr,Jf],[Je,Ja,Jd,Jb,Jc,VL,Jf],[Je,Ja,Jd,Jb,Jc,K9],[Je,Ja,Jd,Jb,Jc,JF,Jf],[Je,Ja,Jd,Jb,Jc,VM,Jf],[Je,Ja,Jd,Jb,Jc,JT,Jf],[Je,Ja,Jd,Jb,Jc,Qt,Jf],[Je,Ja,Jd,Jb,Jc,Xu,Jf],[Je,Ja,Jd,Jb,Jc,QF,Jf],[Je,Ja,Jd,Jb,Jc,Xv,Jj,Jf],[Je,Ja,Jd,Jb,Jc,JaP,Jf],[Je,Ja,Jd,Jb,Jc,VN,Jf],[Je,Ja,Jd,Jb,Jc,Jj,Ki,Jf],[Je,Ja,Jd,Jb,Jc,Jj,Vf,Jf],[Je,Ja,Jd,Jb,Jc,Jj,Jk,Jf],[Je,Ja,Jd,Jb,Jc,Jj,JS,Jf],[Je,Ja,Jd,Jb,Jc,Jj,Jf,JK],[Je,Ja,Jd,Jb,Jc,Jj,Jf,Jl],[Je,Ja,Jd,Jb,Jc,Jj,Jf,Kj],[Je,Ja,Jd,Jb,Jc,Jj,Jf,Kf],[Je,Ja,Jd,Jb,Jc,Jj,Jf,Vi],[Je,Ja,Jd,Jb,Jc,Jj,Jl],[Je,Ja,Jd,Jb,Jc,Xx,Jf],[Je,Ja,Jd,Jb,Jc,Ki,Jk,Jf],[Je,Ja,Jd,Jb,Jc,JaS,Jk,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 1368) (nx := stop_x_7) (decHints stop_P 1486 [0xdf0908cc06df0acf,0xb46df00b127df705,0xdf4045dfdafdd6df,0xaf0df075767df0a7,0xaf0df9516df9d5df,0x693915df0f77df36,0x5a0309b65ed6df67,0x773df673df867df3,0xad5df2f0df404045,0xb6df22f0df9616df,0xa15dfcb087df3239,0xd23df4be4f292ac2,0xa1e6df2503502532,0x0202424ba4bdc4df,0x0187df4948c44b42,0x90df75967df42492,0x90df9716dfbd5df2,0x0b00b30bd97df9b2,0x9ba0459e6df0b093,0x35a373df0287df30,0x5973df873dfa67df,0x1cd5df362df40404,0x0687df131dbe16df,0x84d387df1311c191,0x990fce6df85de6df,0x6df04b0505084b91,0x4044b04b9fc4df1f,0xfd06dfdd5df31f4b,0x3ab6df0b31f9816d,0x15dfdb0b687df30b,0x6df0b4bdb0b930bb,0x4dfdb5787df35a3f,0xdf4f6df5035035c5,0xc6dfa4b0d4dfa5f6,0x4b344df81fb87df2,0xfe40df4b430a034a,0x41026dff16dfed5d,0x48484fd3df3c36df,0xe86df1f54dfe07df,0x3dfdbfa145a3dfa4,0xa473df4e87df31fd,0xbf6dfce6df8dcffd,0xa48ab47a3df583df,0x40df87fdcf6df804,0xdbfe40df47fd5dfe,0x23df9f6dfc46df74,0x04dfaf6df4145dfe,0xa45dfc56df19197e,0x73dfd67df15197d7,0x4948c4ef6df7d75a,0x87df4407df80940b,0x4bd1dfab75e67dff,0x46df00b0603094d0,0x1a7df09b825df313,0x07683df35109b303,0xdf10906c0193df41,0x1604df37f86df825,0x4393dfc07df10715,0x97dfa1abe9fd07df,0x4c83dfc67df14a93,0x0e5df8e0df86b171,0x213b18e0df226df1,0x95bf14b49f131910,0xf2f9f6df8533bac3,0x4304530510210804,0x96c9e06df6c440df,0xf30bf23dfd46df92,0x34ba9e55df31866d,0xa510b3ac34b36bf2,0x6df3aca003faf6df,0xfe55df13b1936c32,0xf149f32764df0a6d,0x1fbf6df85e8fde6d,0x0809c1065f217dfb,0x4079071644df0901,0xf84048028cf08048,0x94d048a3df80107d,0xc3840407803ab048,0x644df03420906c09,0xc80dcf846bcf6df8,0x0807df8078020809,0x1e5dfc40dfaa3df8,0x36df01426df126df,0x1cf1a7df38019f3d,0x38cf840df0105105,0xdf0497df3019fccf,0x3dff67df15101573,0xdf207dfff6df8578,0x0df9a3df87cd0007,0x0df9626df2e5df68,0x15df0097df309b68,0x0b727df30b246dfc,0x33df4b525df425df,0x4b4044b04b9ba040,0x26df5b3e5df2e0df,0x5b2805df5b2e0df8,0x656925df5b1446df,0x1303013a7df5b3b5,0x1f1427df327df5b2,0x496c9c0df5b0c5be,0xfe46df725df02030,0xdf09bb55df36133d,0x504b07bf204b34a7,0x021014e5df322df0,0x233dfc43df147df5,0xf575050a57df5757,0xb02806b5e5dfdd0d,0xf6b520b4b2720b20,0x80567df20820765d,0x96b90c6df6b314df,0xdf20b933dff46df2,0xb96bd45df5c0b157,0xfbb6df26e5df51f6,0x3b197dff07df305d,0xb4b2920b20bd15df,0xaf3df627df3b21c3,0xf52025596df1c21c,0x927df24a6df0164d,0x7df23b4d4df5d4df,0xdf3bac2f04df1c07,0x20b144df23bbc824,0x09b0505054202024,0x42df707055df00b2,0x0210905df77e5dfc,0x120754b10b50b10b,0x7514df5c0667df10,0x0ba33df056df2979,0x7155df5c0b257df2,0x49b78e5df722df79,0xc27df58d3df017df,0xdf75d27df47333df,0xf2a05df79e5df080,0xb33df156df20117d,0x55df5c0b357df20b,0x0767df20502076b2,0xdf57576b7714df5c,0x77df1216ae5dfe80,0xdf277df5254b1051,0x1919750562650867,0x5dfeaf377df256df,0x802e4f14b1ac1534,0x0510e53df20496df,0x049ad4dfe27df051,0x0cbe5dff22dfab04,0x015445df677df121,0xf1777df2176b14b1,0x4df10967df20014d,0xdf5fe5df090df781,0x50b4b50b51212e97,0xc55b25b50a67df52,0x97df9405df0295b4,0xc0b4b20bdc0b20b2,0x5205796df02dc02d,0x40429cd4df837df0,0x5b25b20f5df042df,0xdf7c37df2025ba24,0xb74b42161f5dff12,0x4914df60c67df144,0x8272f5dfbc0df74b,0x20b4b20b20b20b42,0x7df201b24247df75,0xdf82f7a14df1b0e6,0x55b5655b4f5dfe81,0x255b512a24df105b,0x6df2515f5df381df,0x34df13b3cf105ba9,0x5df371df25b63df8,0x5df966dfd26df26f,0xbdd4df25b21023f5,0xf21234df23292023,0xfac23b0b2ac29250,0xff55df236df17f5d,0xb6df13b864df1a6d,0x05bfd4f1bc4cf13e,0xdfb91df75f847df2,0x24df201d56df29f5,0x4b544df13b244dfc,0xd25b4c74b4c79bf1,0x65dff66df2af5dfb,0x4df5b9b2cf3df5bc,0x3b5b25bd24df20ae,0x37df25b4c4c44df2,0xf5dfed0dfb3f25bf,0xf23b3204c536df2b,0x8a0df2414c42fd0d,0x5df276df24bcf5df,0x1c6dfe24df204cf6,0xb4c724c7154df23b,0x5df1df5df561df15,0x54df23bf24df10f6,0xfbd85b0c37df9bf3,0x15356df12121ef5d,0x1d65df076df25faf,0x15bdf3df13a7df5b,0x64df7155b996df9b,0x6df121ae4df8c5b3,0xf924df0f67df10db,0xfd44df24c6df034d,0x0f15b047df2faf40,0x50b457df0bf5919d,0x90525052040599b2,0x57df4302a42ab450,5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[Je,Ja,Jd,Jb,Jc,JaT,Jf],[Je,Ja,Jd,Jb,Jc,Yz,Jf],[Je,Ja,Jd,Jb,Jc,Jk,JS,Jf],[Je,Ja,Jd,Jb,Jc,Jk,Xy,Jf],[Je,Ja,Jd,Jb,Jc,Jk,Jf,JK],[Je,Ja,Jd,Jb,Jc,Jk,Jf,Jl],[Je,Ja,Jd,Jb,Jc,Jk,Jf,Kj],[Je,Ja,Jd,Jb,Jc,Jk,Jf,Kf],[Je,Ja,Jd,Jb,Jc,Jk,Jf,Ja1],[Je,Ja,Jd,Jb,Jc,Jk,Jl],[Je,Ja,Jd,Jb,Jc,JS,Jf],[Je,Ja,Jd,Jb,Jc,Qb],[Je,Ja,Jd,Jb,Jc,Qc],[Je,Ja,Jd,Jb,Jc,Xz],[Je,Ja,Jd,Jb,Jc,Qd],[Je,Ja,Jd,Jb,Jc,Vh],[Je,Ja,Jd,Jb,Jc,YB],[Je,Ja,Jd,Jb,Jc,YC],[Je,Ja,Jd,Jb,Jc,YD],[Je,Ja,Jd,Jb,Jc,XA],[Je,Ja,Jd,Jb,JT,Jf],[Je,Ja,Jd,Jx,Jc,Jf],[Je,Ja,Jd,Jm,Jc,Jk,Jf],[Je,Ja,KU,Jb,Jc,Jf],[Je,Ja,Ym,Jb,Jc,Jf],[Je,Ja,Yn,Jb,Jc,Jf],[Je,Ja,Jb,Vc,Jc,Jf],[Je,Ja,Jb,Jy,Jc,Jl],[J4,Ja,Jd,Jb,Jc,Jf],[X2,Ja,Jd,Jb,Jc,Jf],[X3,Ja,Jd,Jb,Jc,Jf],[Qz,Ja,Jd,Jb,Jc,Jf],[Ja,Ye,Jd,Jb,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 1368) (nx := stop_x_7) (decHints stop_P 571 [0x4b397df4948c4acf,0x7974b7540bc67df4,0xf20bf33df456df29,0x797655df1b0bd67d,0xdf2936cf26df3ac3,0x64df2a6df39cfa66,0xfa0b6bf2234df319,0x32906c09cf9fd57d,0x9c2057bf250e96df,0x20b93df24b201020,0x0204a5f20757df27,0x42e44df0905be4df,0xf0c0f430857df240,0xc204040404802950,0x072254df09050209,0xf02906c09c204079,0x4254df3fe4df8a6d,0x6dfbcf046b557df2,0x0302036dfe26df00,0x6df2e15df0497df3,0xff67df766dfb8f55,0x3df4a7df0c55df95,0xbe4df940df0505ef,0x2f44df5c6df05050,0x06dfac10f20957df,0x56df1321a9336df1,0xf9b1329cfe4fd4f6,0x1a64df7151013a6d,0xc3211e4dfaf67df2,0x67df2e8f4d1a4cfb,0x22df416b85f2017b,0xdf317df06b206df8,0x6b433dfa47df59d3,0xdfe52df6b5f57df0,0xf5ebf617df06b306,0x67df06b533dfb47d,0x6b406dfa52df6b50,0xb6b4bbd3df717df0,0x06b506dfa42df6b4,0xc47df5cd3df817df,0x67df06b9b6b633df,0x6b806df552df6b51,0x5d47df0b0917df0b,0xb96b96b5267df06b,0x6b96b245dfe47df0,0xdf0b6b906df542df,0x96b96b4b6b4b0a17,0x99b6b733dff47df5,0xf06ba06dfd22df6b,0xb4b6b4bed3dfc17d,0xdf9505df0736df96,0xd55dfeaf477df256,0x577dfd5f696df404,0x16df31f40492e4df,0x687df0b5cb6df0b9,0xdf987df0b4bb15df,0xdfe54df887df5865,0x4df4e4dfd87dfa87,0x7fc87df587df4b3e,0x526df440dfba3df1,0xc8f756df291136df,0x165df20b2b66df0b,0xf15e4dfa497df231,0x7df35b83df15387d,0xfe87dfa510b24b68,0xb7f06df232df2913,0xdf697df0b0597df0,0x14df797df076b545,0xdf997df0b9796b71,0x116df642df797645,0x974b74b0a97df0b7,0x443df2a7df856df7,0x9f0df76b96b745df,0xa7df09f0df7216df,0xa7df956df71e3df1,0xa7df09b845dfd8f3,0xb9b05df00b972cf4,0xf0ab0b45df0b7df0,0xe4df1b7df3bfda7d,0xb7df599b9ab0ab9c,0x40499bab04943df2,0x04b0ab0ab4b95059,0x9794b9de4df4b7df,0xfa43df7b7df6b7df,0x0b4b95059797c45d,0xe4dfbb7df04b9ab0,19358]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 478 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[Kg,Je,Ja,Jd,Jb,Jc,Jf],[K3,Je,Ja,Jd,Jb,Jc,Jf],[KM,Je,Ja,Jd,Jb,Jc,Jf],[VR,Je,Ja,Jd,Jb,Jc,Jf],[Ji,Je,Ja,Jd,Jb,Jc,Jf],[JP,Je,Ja,Jd,Jb,Jc,Jf],[Jo,Je,Ja,Jd,Jb,Jc,Jf],[Kw,Je,Ja,Jd,Jb,Jc,Jf],[Jr,Je,Ja,Jd,Jb,Jc,Jf],[Jz,Je,Ja,Jd,Jb,Jc,Jf],[Jw,Je,Ja,Jd,Jb,Jc,Jf],[JV,Je,Ja,Jd,Jb,Jc,Jf],[Kq,Je,Ja,Jd,Jb,Jc,Jf],[Kx,Je,Ja,Jd,Jb,Jc,Jf],[Vt,Je,Ja,Jd,Jb,Jc,Jf],[Jh,Je,Ja,Jd,Jb,Jc],[Jh,Je,Ja,Jd,Jb,Jc,Jf],[Js,Je,Ja,Jd,Jb,Jc,Jf],[JN,Je,Ja,Jd,Jb,Jc,Jf],[Jp,Je,Ja,Jd,Jb,Jc,Jf],[JY,Je,Ja,Jd,Jb,Jc,Jf],[Jg,Ja,Jd,Jb,Jc,Jf],[Je,Ku,Ja,Jd,Jb,Jc,Jf],[Je,J9,Ja,Jd,Jb,Jc,Jf],[Je,Jn,Ja,Jd,Jb,Jc,Jf],[Je,KA,Ja,Jd,Jb,Jc,Jf],[Je,Ja,Qp,Jd,Jb,Jc,Jf],[Je,Ja,KC,Jd,Jb,Jc,Jf],[Je,Ja,KT,Jd,Jb,Jc,Jf],[Je,Ja,Jd,Jv,Jb,Jc,Jf],[Je,Ja,Jd,JC,Jb,Jc,Jf],[Je,Ja,Jd,Km,Jb,Jc,Jf],[Je,Ja,Jd,Jb,Jm,Jc,Jf],[Je,Ja,Jd,Jb,Jy,Jc,Jf],[Je,Ja,Jd,Jb,Xo,Jc,Jf],[Je,Ja,Jd,Jb,Jc,Jj,Jf],[Je,Ja,Jd,Jb,Jc,Ki,Jf],[Je,Ja,Jd,Jb,Jc,Jk,Jf],[Je,Ja,Jd,Jb,Jc,Jf,JK],[Je,Ja,Jd,Jb,Jc,Jf,Jl],[Je,Ja,Jd,Jb,Jc,Jf,Kj],[Je,Ja,Jd,Jb,Jc,Jf,Kf],[Je,Ja,Jd,Jb,Jc,Jl]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 478) (nx := stop_x_8) (decHints stop_P 1492 [0x4df6b7cc0df244df,0xf6b9cd3df0d3df83,0xb6bedcc0df6b4b29,0x0dd6b60f6d0b0ad0,0x76b222df6b9dcd7d,0xdf76b74b76b7976b,0x70f0771f222df630,0xf079b752f72f562f,0xb6b3dfbb3df97580,0xf96b96b4b404df96,0x17f6b07f82f92f05,0x3df6bff0df81f6b9,0x6b79dd3df5b3dfcb,0x5fb2f06ba2fff0df,0x4b69f74b04b6b4b3,0x9ba0f70b7b0f9b0b,0xc2f0bed3df63f90b,0xb230dfd0fc0f995f,0xf7a5f6b0b6b83f70,0x73f23f57f0b75f69,0x0b43fd0fc0f4b33f,0xf03f00ff9f65f93f,0x90fa1f10f85f4be9,0xf47f52fb3fa3f53f,0x67fb1ffdc5fd1fc1,0xff2fb5f13f82fe1f,0xdfda3dfd6f9b150d,0xbc24df6b9b6b9fd3,0xf9be5f150df39f79,0xf5e0fd5fe3fd3ff1,0xb76b790fa1ff0f87,0x76b7c3f01f59b4b9,0x97ca3dfeb3df976b,0x4f9796b9e50df99b,0xfd11f4b06f904f01,0x997ff5fc3f04b404,0xfb3df74c0df4044b,0xdf76b91e3dfba3df,0x4b16f26f4712f4c0,0x4bb7f436f7f2f24f,0xfa8f160df74b81f7,0x70b718f9b0b9d34d,0x0df94f20f9bbd2df,0x0b504df38f4b0b46,0x6b58f70b4b96fc2f,0x86f160df7a6f6b0b,0xf94f20f908f32f0b,0x74f68f76f48f0b1a,0xd5fb6f2aff7f28f9,0xf62f98f78f22f64f,0xce2df44f84f56f66,0xb16f35f88f42f54f,0xf8f9be34df7f0df9,0xb4b604df9b7f93df,0x4e3df79bd24df6b9,0xf2df9b3f2df7f0df,0x5f2df5f7f4f2df07,0x8f2df9b99b70403f,0x0df4b40453af04af,0xdf2c3df4bf34df1f,0xbe50df4b9b4b7e93,0xdf19f74be24df6b4,0x96af303df58af1f0,0x203dfb1f4b44fc6f,0xdf599af57afcdaaf,0x2dfff2df903df703,0x5af803df94b94bef,0xdf7044dfde0df74b,0x704df76bd93df3c3,0x21f07b4fde0df74b,0x4f13f113dfc4f54f,0x975af213df0baf7a,0x792e3df79b652df7,0x3df652df74b804df,0x0b13df0b813df7a1,0xdf07913dfc13df0b,0x3df4c3df976afd13,0x74b904df9bf0df89,0xe9f223df123df979,0x7dc1df79797023df,0x93e3df793df5c3df,0xf07423dfdc1df79b,0x74b74b74b64f523d,0x8ff23df333df779f,0x33df733df7630dfb,0xdf79f533dfa33df4,0x3df9bf33df79bd23,0xf56f833df033df82,0x1fb33df133dfa23d,0xdf79b79b79b7cafc,0x9fef2df97ffaf633,0xe3df693df7c3df77,0xdf79f74bb04df795,0xf933df0923df7e23,0xdaf47feaf233df66,0xff2df0bf0b8f76b7,0xf9b7650df76b76b7,0x9b4bc04df9b96e3d,0xf6c3df79bf24df6b,0x813df9b443df650d,0xf5c8f08f643dfd8f,0x3df9b76b723f743d,0x23df923dfa43df94,0x6b76b704f843df58,0x4df99b979460df97,0xb91c3df4b534dfd0,0xaf9c8f0e43df9796,0xdf33f153dff43df1,0xdfe0f053df404d43,0x04353df9a23df253,0x74b230df4b140df4,0x6b4b97e3df4b9b4b,0xbf5753df140df74b,0xc53df853df913df1,0x3df43f4bd43df76f,0x5653df60fe53df95,0x163df3bf023df2bf,0x3dfb53df4bcafdaf,0x76b432dfa4f07f06,0xf74be04df798e3df,0x763df47563df432d,0x65f863df663df74f,0xaf963df4dd7653df,0x3df9b63df7a63df7,0x73dfd73df373dfa7,0xf573df283df969f4,0xdf773df673df683d,0x3df443dfa13dfe73,0xf383df873df86ff7,0x83df973df753df75,0x2df083df563dfed7,0xfe5f483dfb73df3f,0x83df5bfc73df423d,0xdfd23dfe23df71fb,0x83dfb4f6bf8af583,0xfc50df12fa2fe8f1,0xf9b99e3df9b7773d,0xb034df6b9b4bf04d,0xbf0b9b8bf273df79,0x76b75393dfe43df7,0xb76b714f493df59b,0x9934df79160df976,0x94b014df9c43df9b,0xf00b173df7949f6b,0x3df9bf0bc93df9d8,0x93dfd3f993df4085,0xbf40df4049033dfb,0x873dff40df144df4,0xb4ba34df74b69f4b,0x4dfce3df4bb43df9,0x34df6b4b453df963,0x1a3df0b073df74b2,0xf4bf43df3a3df0b5,0x663df5a3df0b9a3d,0x87f4b123df4a3df5,0xdf233df8a3dfabf5,0xf2a3dfaa3df4b133,0xfdc0dfc4f05f7a3d,0xdf791f3df76b973d,0x0b41b3df0b74b314,0x4b3df7953df2b3df,0x9f917f7203dfbbf4,0xf8c3df599bf13df0,0x94be14df99b704f9,0x99b9243df794cf6b,0xf9bb73dff50df404,0xdf993dfe13df3d3d,0x85f4b053df2afac3,0x6b4b9ff3df9b76b7,0xb4b9bd4f74b434df,0xdf422df4b76b74b9,0x22fe6f09b76b7c73,0xb4b6b76b753fcbf5,0x75fc3df0779f6b76,0x9b8bf7e73df152df,0xdf1a3df32f4d3df0,0xf7f2df71bf57f5d3,0x4bbf2df79f33dff1,0x3df0fcff3f72d3df,0x3df950597303df6d,0xb0794044b2f2dfbe,0x4b9633dfdbf04b99,0xffbf794b04b9796b,0xf9d3df2a3df91f2d,0xfb34df9d7b53df67,0xf7974b224df9af2d,0x83dff73df460dfeb,0xdf4d3df7bfd83dfc,0x0fc93df9643dfb13,0xf73f0cf3a3df94f2,0xad9f3df1b3dfc53d,0xf4f2df2f3df763df,0xb46f73f3df9b9c3d,0xf3dfac3df7323df9,0xf3dfe6f523dfe3f6,0xdf933df70fef3dfa,0xf994f160df20f833,0xfc6f06f734df7f3d,0xf3df4bae3df21f1c,0x3dfe7f0afa7f3cf8,0x3dffe3df7de3dfee,0x34f25f27f15f6bcf,0x6fb2fdf3df4f3df7,0x83df7083dfbf0df2,0x3df0943df7bf0dfe,0x553df0a3df728f2f,0x2bf00f004df4a3df,0xf104df99bc34df79,0xdf022df02f74b79a,0xf4b42f4f3df47183,0xb44b9124df777f2c,0xdf230df74b4c0df4,0x3df5d3df393df383,0x48f0cf9bf743dfc1,0xfc0f9a3df4b153df,0xdf6d814df2b3dfd0,0x2df004df8c3df863,0xff0f414df223df5f,0xbd2f7514df9bbc3d,0xf914dfcbf7623df9,0xbb33dfeaf72fd14d,0xf98d3df11f614df4,0xfa03dfe2f3cf714d,0x2fa14df9d3dfb03d,0xbd0f69fc0f113df9,0xf7114df24fb14df4,0x2df7d9f45f6bc14d,0xdf0a43df7483dfb2,0x10f414df4bb6f6f3,0xf074b263dfea3df7,0x50dfc03df795f14d,0x83df583dfe50df71,0x6d3df493df093dff,0x7f3df9843dfd13df,0xf4b353df84f734df,0xfc5fd1f614dfaa3d,0xcf324df0b3dffa3d,0x63df363dfc2f37f3,0x963df7d524dfbbf4,0xf14df4b3af104df9,0x7424df9bcc3df01f,0xfc3df7723df9b55f,0x0bf80fa24df624df,0xf724df94b94b9faf,0xdfb7f824df4b213d,0x1fc9f6b924df7024,0xf06b783df532df79,0x14df5a3df68f9f3d,0x4b3df6be53df93f8,0xaaf524df06b432df,0x36f413df6b9baf6b,0xbf630df9c2df6b4b,0xdfabf78faf3df075,0x3df76b73bfa3f914,0x0b8f8f2dfc63df7b,0x7976b7703df624df,0xdfc7f74b76b513df,0xcf0193df6b6bfee0,0xa14df7a3dfce2df1,0xfa63df6b063dfe1f,0x3df724df94bf9b3d,0xf6b4b6bde0df6b80,0x3df06be8f6c0dfd7,0xbb5fb14df4b88fdf,0xf63dfab3dfb63df6,0x6b9ebf6b4b824df0,0x30df4b76b4b713df,0xb93df9b79bb83df6,0x3df253df98fef3df,0xf163dfb3fd14df8a,0x4df79bd63df78b3d,0x9f79b79b74af9bc3,0xff5fa24dfdbfb8f7,0xf613df7bd3df903d,50514042957]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 43 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[Je,Ja,Jd,Jb,Jc,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 43) (nx := stop_x_9) (decHints stop_P 45 [0x2f25f15f930dfc1f,0x52fd2f35f05f72fc,0x2f92f9da1fa2f17f,0xfe2f45f27fcdf2fb,0x82fad90fc9f80f62,0xf07f60fe9f03f37f,0xf91f71f6dfd55f81,0xded13fd9f70fddb1,7]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 1238584180920571084
def wit : Circuit := ⟨[⟨.and, [2,4]⟩,⟨.or, [1,6]⟩,⟨.or, [2,5]⟩,⟨.and, [3,8]⟩,⟨.not, [5]⟩,⟨.or, [2,10]⟩,⟨.and, [11,7]⟩,⟨.or, [12,9]⟩,⟨.and, [0,3]⟩,⟨.and, [1,4]⟩,⟨.or, [14,15]⟩,⟨.not, [16]⟩,⟨.and, [17,13]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 2) (p1 := 34) (p2 := 38) (p3 := 47) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_132987__k13

theorem PEqualNP.Outside.V_meta_132987__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1238584180920571084 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1238584180920571084 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132987__k13.upper, PEqualNP.Outside.V_meta_132987__k13.lower⟩
