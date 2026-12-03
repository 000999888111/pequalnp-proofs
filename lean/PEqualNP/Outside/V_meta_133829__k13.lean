import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_133829__k13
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
def Ja : Nat := 0xffff0000ffff0000
def Jb : Nat := 0xff00ff00ff00ff00
def Jc : Nat := 0xaaaaaaaaaaaaaaaa
def Jd : Nat := 0xf0f0f0f0f0f0f0f0
def Je : Nat := 0xcccccccccccccccc
def Jf : Nat := 0xffffffff00000000
def Jg : Nat := 0x00aa00aa00aa00aa
def Jh : Nat := 0xa0a0a0a0a0a0a0a0
def Ji : Nat := 0xffccffccffccffcc
def Jj : Nat := 0xfff0fff0fff0fff0
def Jk : Nat := 0x00f000f000f000f0
def Jl : Nat := 0xfffff0f0fffff0f0
def Jm : Nat := 0x0a0a0a0a0a0a0a0a
def Jn : Nat := 0xffffff00ffffff00
def Jo : Nat := 0x00cc00cc00cc00cc
def Jp : Nat := 0x0000aaaa0000aaaa
def Jq : Nat := 0xffffccccffffcccc
def Jr : Nat := 0xaaaaa0a0aaaaa0a0
def Js : Nat := 0xffaaffaaffaaffaa
def Jt : Nat := 0x5050505050505050
def Ju : Nat := 0x0000f0f00000f0f0
def Jv : Nat := 0x0000ffcc0000ffcc
def Jw : Nat := 0xf050f050f050f050
def Jx : Nat := 0x00ff00cc00ff00cc
def Jy : Nat := 0xaaaa0000aaaa0000
def Jz : Nat := 0xffa0ffa0ffa0ffa0
def JA : Nat := 0x0000cccc0000cccc
def JB : Nat := 0x00a000a000a000a0
def JC : Nat := 0xaaaaaaaa00000000
def JD : Nat := 0xaa0aaa0aaa0aaa0a
def JE : Nat := 0xf0f0f0f000000000
def JF : Nat := 0xff50ff50ff50ff50
def JG : Nat := 0x0f0f0f000f0f0f00
def JH : Nat := 0xaa00aa00aa00aa00
def JI : Nat := 0xaaaaaa00aaaaaa00
def JJ : Nat := 0x00ff00ff00000000
def JK : Nat := 0x0f0f00000f0f0000
def JL : Nat := 0x5555555500000000
def JM : Nat := 0xfffffff0fffffff0
def JN : Nat := 0x0050005000500050
def JO : Nat := 0x0c0c0c0c0c0c0c0c
def JP : Nat := 0xa0f0a0f0a0f0a0f0
def JQ : Nat := 0xffffffccffffffcc
def JR : Nat := 0x00ff00f000ff00f0
def JS : Nat := 0xff00ffccff00ffcc
def JT : Nat := 0xffff0a0affff0a0a
def JU : Nat := 0x0a0aaaaa0a0aaaaa
def JV : Nat := 0x5500550055005500
def JW : Nat := 0xf0faf0faf0faf0fa
def JX : Nat := 0xaafaaafaaafaaafa
def JY : Nat := 0xf0f0f000f0f0f000
def JZ : Nat := 0xff0aff0aff0aff0a
def J0 : Nat := 0x000a000a000a000a
def J1 : Nat := 0xf000f000f000f000
def J2 : Nat := 0xf0f00000f0f00000
def J3 : Nat := 0xffff00f0ffff00f0
def J4 : Nat := 0x0f0f0f0f00000000
def J5 : Nat := 0xa0a0a0a0aaaaaaaa
def J6 : Nat := 0xc0c0c0c0c0c0c0c0
def J7 : Nat := 0x00000a0a00000a0a
def J8 : Nat := 0x00ff000000ff0000
def J9 : Nat := 0x50505050f0f0f0f0
def Ka : Nat := 0x5555505055555050
def Kb : Nat := 0xffffa0a0ffffa0a0
def Kc : Nat := 876173328588
def Kd : Nat := 0xaaa0aaa0aaa0aaa0
def Ke : Nat := 0xaaaa0a0aaaaa0a0a
def Kf : Nat := 0xf0a0f0a0f0a0f0a0
def Kg : Nat := 0xffc0ffc0ffc0ffc0
def Kh : Nat := 0x8888888888888888
def Ki : Nat := 0xaaaaaaa0aaaaaaa0
def Kj : Nat := 0xaaff0000aaff0000
def Kk : Nat := 0xafafafafaaaaaaaa
def Kl : Nat := 0xf050f050f0f0f0f0
def Km : Nat := 730144440490
def Kn : Nat := 0xaaff0000aaaa0000
def Ko : Nat := 0xaaffaaff00000000
def Kp : Nat := 0xfafafafafafafafa
def Kq : Nat := 0xff000000ff000000
def Kr : Nat := 0xfff0ff00fff0ff00
def Ks : Nat := 0x55aa55aa55aa55aa
def Kt : Nat := 0xafafafaf00000000
def Ku : Nat := 0xff00fff0ff00fff0
def Kv : Nat := 0xff55ff55ff00ff00
def Kw : Nat := 1030792151280
def Kx : Nat := 0x50f050f050f050f0
def Ky : Nat := 0xf0f0f050f0f0f050
def Kz : Nat := 0xfafaf0f0fafaf0f0
def KA : Nat := 0xff55ff5500000000
def KB : Nat := 0xaa00aa00aaaaaaaa
def KC : Nat := 0xaa5aaa5aaa5aaa5a
def KD : Nat := 0xaaffaaffaaaaaaaa
def KE : Nat := 0xcccccccc00000000
def KF : Nat := 0xf0f0f0faf0f0f0fa
def KG : Nat := 0xf0fff0f0f0fff0f0
def KH : Nat := 0xf5f5f5f500000000
def KI : Nat := 0xfcfcfcfcfcfcfcfc
def KJ : Nat := 0xff0fff00ff0fff00
def KK : Nat := 0xff0fff0fff00ff00
def KL : Nat := 0x00aa00aa00000000
def KM : Nat := 0x00f000f000000000
def KN : Nat := 0x0f000f000f000f00
def KO : Nat := 0xff0fff0f00000000
def KP : Nat := 0xffaaffaaff00ff00
def KQ : Nat := 0x0000a0a00000a0a0
def KR : Nat := 0x0000fff00000fff0
def KS : Nat := 0x0f0ff0f00f0ff0f0
def KT : Nat := 0x5f005f005f005f00
def KU : Nat := 0xa0f0a0f0a0a0a0a0
def KV : Nat := 0xff0cff0cff0cff0c
def KW : Nat := 0x0000ff000000ff00
def KX : Nat := 0x000a00aa000a00aa
def KY : Nat := 0x0050005000f000f0
def KZ : Nat := 0x00af00af00aa00aa
def K0 : Nat := 0x0aaa0aaa0aaa0aaa
def K1 : Nat := 0x50fa50fa50fa50fa
def K2 : Nat := 0x5a5a5a5a5a5a5a5a
def K3 : Nat := 0xa0a0aaaaa0a0aaaa
def K4 : Nat := 0xaa00aaaaaa00aaaa
def K5 : Nat := 0xf000f000f0f0f0f0
def K6 : Nat := 0xf050f050f000f000
def K7 : Nat := 0xf5f50000f5f50000
def K8 : Nat := 0xffaaff00ffaaff00
def K9 : Nat := 0xffaaffaa00000000
def Qa : Nat := 0xffff00ccffff00cc
def Qb : Nat := 0x0055005500000000
def Qc : Nat := 0x00aa00a000aa00a0
def Qd : Nat := 0x00f000f0f0f0f0f0
def Qe : Nat := 0x00fa00fa00fa00fa
def Qf : Nat := 0x0faf0faf00aa00aa
def Qg : Nat := 0x4444444444444444
def Qh : Nat := 0x5544ffcc5544ffcc
def Qi : Nat := 0x5f5f5f5f00000000
def Qj : Nat := 0xa0a0a0a0f0f0f0f0
def Qk : Nat := 0xafaaafaaafaaafaa
def Ql : Nat := 0xc0eac0eac0eac0ea
def Qm : Nat := 0xcc44cc44cc44cc44
def Qn : Nat := 0xf0c0ffccf0c0ffcc
def Qo : Nat := 0xfff0f0f0fff0f0f0
def Qp : Nat := 0xffff00aaffff00aa
def Qq : Nat := 0x000f0000000f0000
def Qr : Nat := 0x00a000a000aa00aa
def Qs : Nat := 0x00aa00aaaaaaaaaa
def Qt : Nat := 0x5550555055505550
def Qu : Nat := 0x5555f0f05555f0f0
def Qv : Nat := 0x5f0a5f0a5f0a5f0a
def Qw : Nat := 0xa0a0a0a000000000
def Qx : Nat := 0xa0aaa0a0a0aaa0a0
def Qy : Nat := 0xa0aaa0aaa0aaa0aa
def Qz : Nat := 0xa2a2a2a2a2a2a2a2
def QA : Nat := 0xaa80aa80aa80aa80
def QB : Nat := 0xaf00af00af00af00
def QC : Nat := 0xf0f0fafaf0f0fafa
def QD : Nat := 0xf0ff0000f0ff0000
def QE : Nat := 0xff00ff0000000000
def QF : Nat := 0xff0ff000ff0ff000
def QG : Nat := 0xff88ff88ff88ff88
def QH : Nat := 0xffccffccff00ff00
def QI : Nat := 0x00000f0c00000f0c
def QJ : Nat := 0x0000f0c00000f0c0
def QK : Nat := 0x000af0fa000af0fa
def QL : Nat := 0x00500050f0f0f0f0
def QN : Nat := 0x00a000a000f000f0
def QO : Nat := 0x00a000a0a0a0a0a0
def QP : Nat := 0x00a000a0aaaaaaaa
def QQ : Nat := 0x00a200a200a200a2
def QR : Nat := 0x00ee00cc00ee00cc
def QS : Nat := 0x00f0f0f000f0f0f0
def QT : Nat := 0x0a0a00000a0a0000
def QU : Nat := 0x0a0a0a000a0a0a00
def QV : Nat := 0x0a0aa0a00a0aa0a0
def QW : Nat := 0x0a5a0a5a0a5a0a5a
def QX : Nat := 0x0cae0cae0cae0cae
def QY : Nat := 0x0f000f0c0f000f0c
def QZ : Nat := 0x0faf0faf00000000
def Q0 : Nat := 0x2a2a2a2a2a2a2a2a
def Q1 : Nat := 0x3030303030303030
def Q2 : Nat := 0x4c4c4c4c4c4c4c4c
def Q3 : Nat := 0x50005000f0f0f0f0
def Q4 : Nat := 0x5050505000000000
def Q5 : Nat := 0x5540554055405540
def Q6 : Nat := 0xa000a000a000a000
def Q7 : Nat := 0xa050a050a050a050
def Q8 : Nat := 0xa0aaa0a2a0aaa0a2
def Q9 : Nat := 0xaa0aaa00aa0aaa00
def Va : Nat := 0xaa22aa22aa22aa22
def Vb : Nat := 0xaaaaa0a2aaaaa0a2
def Vc : Nat := 0xaaeeaaeeaaeeaaee
def Vd : Nat := 0xaeaeaeaeaeaeaeae
def Ve : Nat := 0xafff00000f0f0000
def Vf : Nat := 0xcc00cc00cc00cc00
def Vg : Nat := 0xcccc0000cccc0000
def Vh : Nat := 0xeac0eac0eac0eac0
def Vi : Nat := 0xeaeaeaeaeaeaeaea
def Vj : Nat := 0xeeeeeecceeeeeecc
def Vk : Nat := 0xeeeeeeeeeeeeeeee
def Vl : Nat := 0xf000f0c0f000f0c0
def Vm : Nat := 0xf000f0f0f000f0f0
def Vn : Nat := 0xf050f05000000000
def Vo : Nat := 0xf05af05af05af05a
def Vp : Nat := 0xf0f0f0ccf0f0f0cc
def Vq : Nat := 0xfa00fa00fa00fa00
def Vr : Nat := 0xfa50fa50fa50fa50
def Vs : Nat := 0xfaaafaaafaaafaaa
def Vt : Nat := 0xff003300ff003300
def Vu : Nat := 0xff0f0000ff0f0000
def Vv : Nat := 0xff50ff50ff00ff00
def Vw : Nat := 0xff50ff50fff0fff0
def Vx : Nat := 0xffa0ffa0ff00ff00
def Vy : Nat := 0xffa0ffa0ffaaffaa
def Vz : Nat := 0xffaaffa0ffaaffa0
def VA : Nat := 0xffaaffaaaaaaaaaa
def VB : Nat := 0xffafffafaaaaaaaa
def VC : Nat := 0xffafffafff00ff00
def VD : Nat := 0xffafffafffaaffaa
def VE : Nat := 0xfff5ff00fff5ff00
def VF : Nat := 0xffff000affff000a
def VG : Nat := 0xffff0f0cffff0f0c
def VH : Nat := 0xffffff00ffaaff00

def s0_T : Nat := 0x8e8e8e8e8e8e8e8e
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,128]
def s0_QM : List Nat := [1,16,32,64]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_3 : List (List Nat) := [[Jc,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 2) rfl rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 1 = s0_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 0xacacacacacacacac
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32,128]
def s1_QM : List Nat := [1,2,16,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[Jc,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_2 : 1 = s1_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 0x2e2e2e2e2e2e2e2e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32]
def s2_QM : List Nat := [1,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[Jc,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 1 = s2_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 0x08ac08ac08ac08ac
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (52428,4,[2,3,0],true) := mkSlice (w := 2) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (255,3,[0,1,2],false) := mkSlice (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(52428,4,[2,3,0],true),(255,3,[0,1,2],false),(43690,3,[1,2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_s_0,s3_s_1,s3_s_2,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,7,11],[0,1,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128,2048]
def s3_QM : List Nat := [1,2,16,64,256,512,1024,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 3 3 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[3,4,0,1,5,2,6,7,8,9,10,11]]
def s3_d_2 : List (List Nat) := [[JO,Kd,Jb],[JO,Jc,JZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[Jk,JO,Jc,Jb],[Jm,JO,Jc,Jb],[JO,Jh,Jc,Jb],[JO,Jc,Jb,Jj],[Q2,Jc,Jd,Jb],[Kd,Je,Jd,Jb],[Jc,0xcc0ccc0ccc0ccc0c,Jd,Jb],[Jc,Je,Jd,JZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 5 [65556]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 8 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[Jg,Jc,Je,Jd,Jb],[Jk,Jc,Je,Jd,Jb],[Jm,Jc,Je,Jd,Jb],[JO,Jc,Jd,Jb],[Jh,Jc,Je,Jd,Jb],[Jc,Je,Jd,Jb,Jj]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 8) (nx := s3_x_3) (decHints s3_P 18 [0x470614213a09230b,1624]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_4 : 6 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[Jc,Je,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 6) (nx := s3_x_4) (decHints s3_P 13 [0x0001836205345729]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_5 : 1 = s3_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 0x1818181818181818
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,16]
def s4_QM : List Nat := [1,2,4,32,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 63 2 6 64 (ofL [65]) (ofL [4095]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,6,2,3,4,5,7,8,9,10,11,12,13,14,15]]
def s4_d_2 : List (List Nat) := [[Jm,Jt,Je],[JO,Q1,Jc],[Q0,Je,Jd],[0x3232323232323232,Jc,Jd],[Q2,Jc,Jd],[0x5454545454545454,Je,Jd],[Kh,Vk,Jd],[0xa8a8a8a8a8a8a8a8,Je,Jd],[Jc,0xb0b0b0b0b0b0b0b0,Je],[Jc,0xc8c8c8c8c8c8c8c8,Jd],[Jc,Je,0xd0d0d0d0d0d0d0d0],[Jc,Je,0xf2f2f2f2f2f2f2f2],[Jc,Je,0xf4f4f4f4f4f4f4f4],[Jc,0xecececececececec,Jd],[Je,Vi,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_2 : 15 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[Jm,Jc,Je,Jd],[JO,Jc,Je,Jd],[0x2222222222222222,Jc,Je,Jd],[Q1,Jc,Je,Jd],[Qg,Jc,Je,Jd],[Jt,Jc,Je,Jd],[Kh,Jc,Je,Jd],[Jh,Jc,Je,Jd],[Jc,J6,Je,Jd],[Jc,Je,Vk,Jd],[Jc,Je,Jd,Kp],[Jc,Je,Jd,KI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 15) (nx := s4_x_2) (decHints s4_P 19 [0x52b2081b1a0b104b,1732846395]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 12 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[Jc,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 12) (nx := s4_x_3) (decHints s4_P 13 [0x0410b860a753921b]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 1 = s4_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 0x0280028002800280
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (43690,5,[1,2,3],false) := mkSlice (w := 1) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(43690,5,[1,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_s_0,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[7,9],[0,1,2,3,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [128,512]
def s5_QM : List Nat := [1,2,4,8,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 16383 2 14 16384 (ofL [16385]) (ofL [268435455]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1]]
def s5_d_5 : List (List Nat) := [[Jc,Je,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [1]) s5_cfg (LevelN_nil true s5_T 4) rfl rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_5 : 1 = s5_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 0xacfeacfeacfeacfe
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s6_B s1_B s1_L (by decide +kernel)
def s6_Z : List SliceD := [(13107,4,[0,2,3],false),(21845,3,[1,2,3],false),(65280,3,[0,1,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_s_0,s6_s_1,s6_s_2,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,4,5,6,7,10,11,13,15],[0,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16,32,64,128,1024,2048,8192,32768]
def s6_QM : List Nat := [1,256,512,4096,16384]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 3 3 31 11 5 32 (ofL [1162219258676257]) (ofL [36028797018963967]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,3,4,1,5,7,9,2,6,8,10,11]]
def s6_d_2 : List (List Nat) := [[Jc,Vq,KI],[Qk,KI,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[KN,Jc,KI,Jb],[Jt,Jc,KI,Jb],[Jc,Je,Jd,Vq],[Jc,0xdcdcdcdcdcdcdcdc,Jd,Jb],[Jc,J1,KI,Jb],[Jc,Jd,0xfcccfcccfcccfccc,Jb],[Jc,Kp,KI,Jb],[Qk,Je,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 5 [135460]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 8 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[KN,Jc,Je,Jd,Jb],[Jt,Jc,Je,Jd,Jb],[JV,Jc,Je,Jd,Jb],[Jc,Je,J1,Jd,Jb],[Jc,Je,Jd,Kp,Jb],[Jc,Jd,KI,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 8) (nx := s6_x_3) (decHints s6_P 19 [0x6346509320817a0b,5378]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 6 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[Jc,Je,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 6) (nx := s6_x_4) (decHints s6_P 12 [0x0000138904325706]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 1 = s6_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 0x88b088b088b088b0
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s7_B s2_B s2_L (by decide +kernel)
def s7_Z : List SliceD := [(43690,3,[1,2,3],false),(61680,3,[3,1,0],true)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_s_0,s7_s_1,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [16,32,128,2048,32768]
def s7_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 2 2 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3,4]]
def s7_d_3 : List (List Nat) := [[Jk,Jc,Je,Jb],[Kh,Je,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 2 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[Jc,Je,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 2) (nx := s7_x_3) (decHints s7_P 5 [131380]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 1 = s7_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 0x000aa08c000aa08c
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (16711935,6,[0,1,4,2],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (3435973836,6,[4,3,2,0],true) := mkSlice (w := 2) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (65535,5,[0,2,1,3],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SliceProp true s8_R s8_T (572662306,5,[2,3,4],false) := mkSlice (w := 1) s8_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_5 : SliceProp true s8_R s8_T (13369548,4,[2,4,0],true) := mkSlice (w := 2) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_6 : SliceProp true s8_R s8_T (43690,3,[2,1,3],false) := mkSlice (w := 1) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_7 : SliceProp true s8_R s8_T (52428,3,[3,2,0],true) := mkSlice (w := 2) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_8 : SliceProp true s8_R s8_T (983055,3,[0,1,4],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_9 : SliceProp true s8_R s8_T (11141290,3,[1,4,2],false) := mkSlice (w := 1) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_10 : SliceProp true s8_R s8_T (2290649224,3,[4,3,2],true) := mkSlice (w := 3) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(16711935,6,[0,1,4,2],false),(858993459,6,[0,2,3,4],false),(3435973836,6,[4,3,2,0],true),(65535,5,[0,2,1,3],false),(572662306,5,[2,3,4],false),(13369548,4,[2,4,0],true),(43690,3,[2,1,3],false),(52428,3,[3,2,0],true),(983055,3,[0,1,4],false),(11141290,3,[1,4,2],false),(2290649224,3,[4,3,2],true)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_s_0,s8_s_1,s8_s_2,s8_s_3,s8_s_4,s8_s_5,s8_s_6,s8_s_7,s8_s_8,s8_s_9,s8_s_10,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(8,[]),(4,[]),(3,[]),(5,[]),(4,[(1,0,2)]),(7,[]),(6,[]),(4,[(1,1,2)]),(4,[(1,0,1)]),(0,[(1,2,3)]),(3,[(0,0,1)]),(4,[(2,0,2)]),(0,[(1,2,3),(0,4,0)]),(9,[]),(4,[(2,0,1)]),(0,[]),(3,[(2,2,3)]),(0,[(2,1,2)]),(0,[(2,0,2)]),(0,[(2,0,3)]),(0,[(2,2,3)]),(4,[(1,1,2),(2,3,0)]),(0,[(2,1,2),(1,2,3)]),(4,[(1,0,2),(2,3,1)]),(2,[(1,0,2),(0,4,3)]),(2,[]),(2,[(3,2,3)]),(2,[(1,0,2)]),(4,[(3,0,2)]),(4,[(2,0,1),(1,3,2)]),(4,[(0,0,2)]),(0,[(0,0,2)]),(2,[(0,2,3)]),(2,[(1,1,2),(1,0,2),(0,5,3)]),(4,[(2,1,2)]),(2,[(3,0,2)]),(2,[(1,1,2)]),(4,[(1,1,2),(0,3,0)]),(4,[(3,1,2)]),(2,[(1,1,2),(1,0,2)]),(2,[(3,0,3)]),(4,[(0,0,2),(1,3,1)]),(2,[(3,2,3),(1,4,0)]),(0,[(2,1,2),(2,2,3)]),(2,[(3,0,2),(1,1,2)]),(2,[(3,2,3),(1,1,2)]),(0,[(2,1,2),(1,2,3),(0,5,0)]),(2,[(3,0,2),(1,4,1)]),(0,[(2,1,2),(0,0,2)]),(0,[(2,1,2),(2,0,2)]),(0,[(2,0,2),(1,4,3)]),(2,[(0,2,3),(1,1,2)]),(2,[(0,2,3),(1,4,1)]),(0,[(2,2,3),(3,4,1)]),(2,[(1,1,2),(3,2,3),(1,5,0)]),(0,[(2,1,2),(2,0,2),(1,5,3)]),(0,[(0,0,2),(3,4,1)]),(4,[(3,0,1)]),(10,[]),(1,[(2,1,3),(3,1,3)]),(4,[(0,0,1)]),(4,[(3,0,1),(1,3,2)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,7,13,15,17,19],[0,1,4,5,6,8,9,10,11,12,14,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,128,8192,32768,131072,524288]
def s8_QM : List Nat := [1,2,16,32,64,256,512,1024,2048,4096,16384,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 62 62 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,2,3,1,4,5,6,8,9,11,7,10,14,12,13,16],[15,19,30,17,18,20,21,62,28,22,25,23,24,27,76,67],[149,31,63,75,77,79,80,81,84,26,35,65,68,70,74,82],[38,41,64,69,78,85,158,29,34,37,71,73,83,91,97,103],[109,139,175,32,86,87,92,102,105,106,115,118,143,150,164,186],[36,66,72,89,94,98,99,100,101,104,112,114,122,123,125,131],[144,160,170,171,176,199,203,204,206,218,222,225,237,90,93,95],[108,111,113,117,119,121,132,135,136,138,142,148,153,155,156,157],[159,165,166,172,173,178,179,182,184,200,201,202,209,212,213,214],[215,216,219,223,224,229,234,39,42,43,44,88,96,107,110,116],[120,124,126,128,129,134,137,140,141,145,147,151,152,161,163,167],[168,177,180,183,185,187,194,196,198,205,207,208,226,227,228,231],[232,411,40,45,47,48,57,61,127,130,133,146,169,174,181,188],[189,190,193,195,197,210,211,217,220,221,233,236,238,240,242,243],[244,245,249,263,264,289,290,291,361,33,46,50,51,52,154,162],[191,192,235,239,241,246,283,304,338,366,391,413,496,49,54,60],[230,247,250,252,253,254,265,275,281,282,286]]
def s8_d_3 : List (List Nat) := [[J7,Jv,Jc,Jj],[Jp,Jv,Jm,Jj],[Jv,Ka,Jj,Jl],[Jv,Jh,Jy,Jj],[Jv,Jr,Jc,Jj],[Jv,Jr,Jd,Jj],[Jv,Jr,Jj],[Jv,Jr,Jj,Ja],[Jv,Jr,Jj,Jl],[Jv,Vb,Jj,Ja],[Jv,Ki,Jd,Jj],[Jv,Jc,Kz,Jj],[Jv,Jc,Jz,Jl],[Jv,Jc,Jj,Kb],[QK,Jc,Je,Jn],[Jk,Jx,Jr,Ja],[Jk,Jx,Jc,JT],[Jx,Jc,Ky,Ja],[JU,Je,JW,Jn],[Qh,Jc,Jj,Jl],[Q8,JS,Jj,Ja],[Jr,JS,Jj,Ja],[Jc,Vp,Jj,Ja],[Jc,JS,Jj,VG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [962507]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 24 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[Km,Jx,Jc,Jd,Ja],[Kc,Ju,JG,Jc,Jb],[Kc,Ju,Jc,Jj,Jn],[Kc,JU,Jd,Jb,Jn],[Kc,Ki,Jd,Jb,Ja],[Kc,Jc,JY,Jj,Ja],[Kw,Jx,Jc,Jd,Ja],[J7,Jv,Jc,Jd,Jb],[J7,Jc,Ji,Jj,Ja],[QI,Jv,Jc,Jj,Ja],[KQ,JA,Jr,Jd,Jb],[Jp,Jv,Jm,Jd,Jb],[Jp,Jv,Jc,Jd,Jj],[Jp,J0,Je,Jd,Jn],[Jp,J0,Je,Jb,Jl],[Jp,Jg,Jx,Jd,Ja],[Jp,Jg,JG,Je,Jd],[Jp,Jg,Je,Jd,KJ],[Jp,Jg,Je,Jd,JM],[Jp,Jg,Je,Jj,Jl],[Jp,Jg,Jd,Jq,Jn],[Jp,Jg,Jd,Jn,JQ],[Jp,Jx,Jc,Jd,Jn],[Jp,JR,Jm,Je,Jb],[Jp,Jm,Je,Jd,VE],[Jp,Jm,Je,KG,Jb],[Jp,Jm,Je,Jb,J3],[Jp,Jm,Je,Jb,JM],[Jp,Jm,Je,Jj,Jn],[Jp,Jm,Jb,Ji,Jl],[Jp,Jm,Jb,Jq,Jl],[Jp,Jm,Ji,Jj,Ja],[Jp,JK,Je,JW,Jb],[Jp,JD,Je,Jb,Jl],[Jp,Jc,Qn,Jd,Jb],[Jp,Jc,Ji,Jj,Jl],[Jp,Je,Jd,JW,Jn],[Jp,Je,Jb,JZ,Jl],[JA,Ju,JG,Jc,Jb],[JA,Ju,Jr,Jd,Jb],[JA,Ju,Jc,Jj,Jn],[JA,Jk,Jr,Jb,Ja],[JA,Jr,Jb,Jj,Ja],[JA,Ki,Jd,Jb,Ja],[JA,Jc,Jd,Jj,J3],[QJ,Jv,Jc,Jj,Ja],[Ju,Jv,Jc,Jj,Ja],[Ju,J0,Jc,Je,Jn],[Ju,Jk,Jx,Jc,Ja],[Ju,Jx,Jc,Jd,Jn],[Ju,Jc,Jd,JS,Jn],[Ju,Jc,JS,Jj,Ja],[Ju,Jc,Jj,Jq,Jn],[Ju,Jc,Jj,Jn,JQ],[Jv,Qq,Jc,Jd,Jj],[Jv,Jm,Jc,Jb,Jl],[Jv,Jm,Jc,Jj,Ja],[Jv,JK,Jc,Jd,Jj],[Jv,Ka,Jd,Jb,Jl],[Jv,Jh,Jy,Jd,Jb],[Jv,Jh,Jc,Jb,Jl],[Jv,Jh,Jc,Jj,Ja],[Jv,K3,Jc,Jd,Jb],[Jv,Jy,Jc,Jd,Jj],[Jv,Jr,Jc,Jd,Jb],[Jv,Jr,Jd,Jb],[Jv,Jr,Jd,Jb,Ja],[Jv,Jr,Jd,Jb,Jl],[Jv,Vb,Jd,Jb,Ja],[Jv,Jc,Jd,QC,Jb],[Jv,Jc,Jd,Kz,Jb],[Jv,Jc,Jd,Jb,Kb],[Jv,Jc,Jd,Ku,Ja],[Jv,Jc,Jd,Jz,Ja],[Jv,Jc,Jd,Jj,Jl],[Jv,Jc,Jd,Jj,JM],[Jv,Jc,Jj,Ja,Jl],[Jv,Jc,Jj,Jl],[KR,Jc,Jd,JS,Ja],[KX,Jo,JU,Jd,Ja],[KX,JU,Je,Jd,Jn],[QK,Jc,Je,Jb,Ja],[JB,Jx,Jc,Jd,Ja],[Qc,Jo,Jr,Jd,Ja],[Qc,Jr,Je,Jj,Ja],[Jg,Jx,Jh,Jd,Ja],[Jg,JU,Je,Jd,Jn],[Jg,Jh,Je,Ja,JM],[Jg,Jh,Jj,Ja,Jq],[Jg,Jr,Je,Jj,Ja],[Jg,Je,Jj,Ja,Kb],[Jo,JR,Jr,Jd,Ja],[QR,JI,Jc,Jd,Ja],[Jk,Jx,Jm,Jc,Ja],[Jk,Jx,Jh,Jc,Ja],[Jk,Jx,Jc,Ja,Jl],[Jk,Jr,Je,Jj,Ja],[Jk,Jr,Jb,Ja,Jq],[Jk,Jc,Jb,JT,Jq],[Jx,JR,Jc,Jd,Ja],[Jx,JD,Jc,Jd,Ja],[Jx,Jr,Jd,Jb,Ja],[Jx,JI,Jc,Jd,Ja],[Jx,Jc,Jw,Jd,Ja],[Jx,Jc,JY,Jd,Ja],[Jx,Jc,Jd,Jb,JT],[Jx,Jc,Jd,JZ,Ja],[Jx,Jc,Jd,Ja,Qp],[Jx,Jc,Jd,Ja,J3],[JR,Jh,Jy,Je,Jb],[JR,Jr,Je,Jj,Ja],[JR,Jc,Jd,Ja,Qa],[0x0505505005055050,KS,Je,Jd,Jb],[Jm,JU,Je,Jb,Jl],[Jm,Jc,Ku,Ji,Ja],[QV,KS,Je,Jd,Jb],[QV,Je,Jd,Jb,Jl],[JU,Je,JW,Jb,Ja],[JU,Jd,Jb,Jn,JQ],[QY,Jc,JS,Jj,Ja],[JG,Jc,Jd,JS,Ja],[JG,Jc,Jd,0xffc0ffccffc0ffcc,Ja],[JG,Jc,Jj,Ja,JQ],[0x0f0f0fcc0f0f0fcc,Jc,Jd,Jb,Ja],[0x0f0f0ff00f0f0ff0,Jc,Je,Jb,Ja],[KS,Ka,Je,Jd,Jb],[KS,Jr,Je,Jd,Jb],[0x0f0fffcc0f0fffcc,Jc,Jd,Jb,Jn],[0x0faf0c8c0faf0c8c,Jc,Jd,Jb,Ja],[Qh,Jc,Jd,Jb,Jl],[Qh,Jc,Jd,Jj,Ja],[Ka,Je,Jb,QF,Ja],[Ka,Ji,Jj,Ja,Jl],[Qu,Jh,Je,Jb,Jl],[Qu,Jr,Je,Jd,Jb],[0x5555ffcc5555ffcc,Jc,Jd,Jb,Jn],[Jh,Jy,Je,Jb,J3],[Jh,Jy,Je,Jb,JM],[Jh,Jy,Je,Jj,Jn],[Jh,Jy,Jb,Ji,Jl],[Jh,Jy,Ji,Jj,Ja],[Jh,JI,Je,Jj,Ja],[Jh,Je,K8,Jj,Ja],[Q8,Jd,Jb,JS,Ja],[Kd,Jy,Je,Jd,Jn],[Kd,Jy,Je,Jb,Jl],[Jy,Jc,Ji,Jj,Jl],[Ke,Jc,Je,Jj,Jn],[Ke,Jc,Ji,Jj,Ja],[Jr,Jc,Ji,Jj,Ja],[Jr,Je,Jj,Ja,Jn],[Jr,Jd,Jb,JS,Ja],[Jr,Jd,Jb,Ja,Qa],[Jr,Jd,Ji,Jj,Ja],[Jr,Jb,Jj,Ja,Jq],[Jr,Ji,Jj,Ja],[Jr,Ji,Jj,Ja,Jl],[JI,Je,Ky,Jb,Ja],[Ki,Jd,Jb,Ja,Jq],[Ki,Jd,Jb,Ja,JQ],[Ki,Jd,Ji,Jj,Ja],[Jc,Je,J2,JW,Jn],[Jc,Je,Jd,0xf5f50a0af5f50a0a,Jb],[Jc,Je,JW,Kr,Ja],[Jc,Je,Jb,0xff5ff050ff5ff050,Ja],[Jc,Je,Jj,JT,Jn],[Jc,Vl,JS,Jj,Ja],[Jc,Qn,Jd,Jj,Ja],[Jc,0xf0f000ccf0f000cc,Jd,Jb,Jn],[Jc,Ky,Jb,Ja,Jq],[Jc,Ky,Jb,Ja,JQ],[Jc,Vp,Jd,Jb,Ja],[Jc,Jd,Jb,JS,VG],[Jc,Jd,Jb,VF,Jq],[Jc,Jd,JS,Ku,Ja],[Jc,Jd,JS,Ja,JM],[Jc,KF,Jb,Ja,Jq],[Jc,KF,Jb,Ja,JQ],[Jc,Kz,Ji,Jj,Ja],[Jc,Jb,Jj,JT,Jq],[Jc,JS,Jj,Ja,Jl],[Jc,Jz,Ji,Ja,Jl],[Jc,Ji,Jj,Ja,JT],[Jc,Ji,Jj,Ja,Kb],[Je,Jd,0xf5f55050f5f55050,Jb,Jl]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 24) (nx := s8_x_3) (decHints s8_P 112 [0xcb2bcb1cdc5ac90f,0xc30ca7ccb7cf5ffd,0xb23cc5ffaf10f607,0x8c3d0d7dfaf7ccbe,0x8d1d4c61f0d00f0d,0x8c00f1c730dffd2d,0xd61f8de5f71f4c3d,0x9d3bc3cbc7dcb1d2,0xbbc0c9d29c9d9c9c,0xcce5fdc2c8fad4d4,0xc4d0deafbb7d2bcc,0x8deaf4c1c10f61fc,0xcf3cbc71ffaf2d1d,0x730dfaddcacbbac3,0xf3deb10f3cf00f2b,9186108]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 185 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[42949672970,Jc,Je,Jd,Jb,Ja],[Km,JI,Je,Jd,Jb,Ja],[Km,Jc,Je,Ky,Jb,Ja],[Km,Jc,Je,Jd,Jj,Ja],[Km,Jc,Je,KF,Jb,Ja],[Km,Jc,Jd,Jb,Ja,Jq],[Km,Jc,Jd,Jb,Ja,JQ],[Kc,Kw,Jc,Jd,Jb,Ja],[Kc,Ju,Jc,Jd,Jb,Jn],[Kc,JG,Jc,Jd,Jb,Ja],[Kc,Jc,J2,Jd,Jb,Jn],[Kc,Jc,JY,Jd,Jb,Ja],[Kc,Jc,Jd,Jb,Ja,JM],[Kc,Jc,Jd,Jj,Ja,Jn],[Kw,JA,Jc,Jd,Jb,Ja],[Kw,Jm,Jc,Je,Jb,Ja],[Kw,JG,Jc,Je,Jb,Ja],[Kw,Jc,Jd,Jb,Ja,Jq],[Kw,Jc,Jd,Jb,Ja,JQ],[J7,Jk,Jc,Je,Jb,Ja],[J7,Jr,Je,Jd,Jb,Ja],[J7,Jc,Je,Jd,K7,Jb],[J7,Jc,Je,Jd,Jb,JT],[J7,Jc,Je,Jb,Jj,Ja],[J7,Jc,Jd,Jb,Ji,Ja],[J7,Jc,Jd,Jb,Ja,Jq],[QI,Jv,Jc,Jd,Jb,Ja],[KQ,Jr,Je,Jd,Jb,Ja],[KQ,Jr,Je,Jd,Jb,Jl],[KQ,Jc,Jd,Jb,Ja,Jq],[0x0000aa0a0000aa0a,Jc,Je,Jd,Jb,Ja],[0x0000aa880000aa88,Jv,Jc,Jd,Jb,Ja],[Jp,Ju,Jm,Je,Jb,Ja],[Jp,Jv,Jc,Jd,Jb],[Jp,Jv,Jc,Jd,Jb,Ja],[Jp,J0,Je,Jd,Jb,Ja],[Jp,Jg,JK,Je,Jd,Jb],[Jp,Jg,Je,Jd,Jb,Jl],[Jp,Jg,Je,Jd,Jj,Ja],[Jp,Jg,Je,Jd,Ja,Jn],[Jp,Jg,Je,Jd,Jn],[Jp,Jg,Jd,Jb,Ja,Jq],[Jp,Jk,Jm,Je,Jb,Ja],[Jp,Jk,Jc,Je,Jb,Jl],[Jp,J8,Jm,Je,Jd,Jb],[Jp,Jx,Jc,Jd,Jb,Ja],[Jp,JR,Jc,Je,Jd,Jb],[Jp,Jm,JK,Je,Jd,Jb],[Jp,Jm,Je,Jd,K7,Jb],[Jp,Jm,Je,Jd,Jb,JT],[Jp,Jm,Je,Jd,Jb,Jl],[Jp,Jm,Je,Jd,Jb,Jn],[Jp,Jm,Je,Jb,Jj,Ja],[Jp,Jm,Je,Jb,Ja,Jl],[Jp,Jm,Je,Jb,Jl],[Jp,Jm,Jd,Jb,Ji,Ja],[Jp,Jm,Jd,Jb,Ja,Jq],[Jp,JK,Jc,Jd,Jb,Ji],[Jp,JG,Jc,Je,Jd,Jb],[Jp,JD,Je,Jd,Jb,Ja],[Jp,Ke,Je,Jd,Jb,Ja],[Jp,Jr,Je,Jd,Jb,Ja],[Jp,Jr,Je,Jd,Jb,Jl],[Jp,JI,Je,Jd,Jb,Ja],[Jp,JI,Je,Jd,Jb,Jn],[Jp,Jc,Je,Ky,Jb,Ja],[Jp,Jc,Je,Jd,KG,Jb],[Jp,Jc,Je,Jd,Jb,KJ],[Jp,Jc,Je,Jd,Jb,J3],[Jp,Jc,Je,Jd,Jb,JM],[Jp,Jc,Je,Jd,Jj,Jn],[Jp,Jc,Je,KF,Jb,Ja],[Jp,Jc,Je,Jb,Jj,Jl],[Jp,Jc,Jd,Jb,Ji,Jl],[Jp,Jc,Jd,Jb,Jq,Jl],[Jp,Jc,Jd,Jb,Jq,Jn],[Jp,Jc,Jd,Jb,Jn,JQ],[Jp,Jc,Jd,Ji,Jj,Ja],[Jp,Je,Jd,JW,Jb,Ja],[Jp,Je,Jd,Jb,JZ,Ja],[JA,Ju,Jk,Jc,Jb,Ja],[JA,Ju,Jc,Jd,Jb,Jl],[JA,Ju,Jc,Jd,Jb,Jn],[JA,Ju,Jc,Jb,Jj,Ja],[JA,KR,Jc,Jd,Jb,Ja],[JA,Jk,Jc,Jd,Jb,Vu],[JA,Jk,Jc,Jd,Jb,J3],[JA,Jk,Jc,Jd,Jj,Ja],[JA,Jk,Jc,Jb,Ja,Jl],[JA,JR,Jc,Jd,Jb,Ja],[JA,JG,Jc,Jd,Jb,Ja],[JA,Jr,Jd,Jb,Ja],[JA,Jr,Jd,Jb,Ja,Jl],[JA,Jc,JY,Jd,Jb,Ja],[JA,Jc,Jd,Jb,Ku,Ja],[JA,Jc,Jd,Jb,Ja,J3],[JA,Jc,Jd,Jb,Ja,JM],[JA,Jc,Jd,Jb,J3],[JA,Jc,Jd,Jj,Ja,Jn],[JA,Jc,Jb,Jj,Ja,Jl],[QJ,Jv,Jc,Jd,Jb,Ja],[Ju,Jv,Jc,Jd,Jb,Ja],[Ju,J0,Jc,Je,Jb,Ja],[Ju,Jg,Jc,Je,Jd,Jn],[Ju,Jg,Jc,Je,Jj,Ja],[Ju,Jk,Jc,Jb,Ja,Jq],[Ju,J8,Jm,Jc,Je,Jb],[Ju,Jx,Jc,Jd,Jb,Ja],[Ju,Jm,Jc,Je,Jb,Jl],[Ju,Jm,Jc,Je,Jb,Jn],[Ju,Jm,Jc,Jb,Ji,Ja],[Ju,Jm,Jc,Jb,Ja,Jq],[Ju,JG,Jc,Je,Jb,Ja],[Ju,JG,Jc,Je,Jb,Jn],[Ju,Ka,Je,Jd,Jb,Jl],[Ju,Jh,Jc,Jb,Ja,Jq],[Ju,JD,Jc,Je,Jb,Ja],[Ju,Jr,Je,Jd,Jb,Ja],[Ju,Jr,Je,Jd,Jb,Jl],[Ju,Jc,Je,Jb,JZ,Ja],[Ju,Jc,Je,Jj,Ja,Jn],[Ju,Jc,Je,Jj,Jn],[Ju,Jc,Jd,Jb,JS,Ja],[Ju,Jc,Jd,Jb,Ja,Qa],[Ju,Jc,Jd,Jb,Jq,Jl],[Ju,Jc,Jd,Jb,Jq,Jn],[Ju,Jc,Jd,Jb,Jn,JQ],[Ju,Jc,Jb,Jj,Ja,Jq],[Ju,Jc,Ji,Jj,Ja],[0x0000f0fa0000f0fa,Jc,Je,Jd,Jb,Ja],[0x0000ff0a0000ff0a,Jc,Je,Jd,Jb,Ja],[Jv,Jm,Jc,Jd,Jb,Ja],[Jv,JK,Jc,Jd,Jb],[Jv,Jh,Jc,Jd,Jb,Ja],[Jv,Jy,Jc,Jd,Jb],[Jv,Jc,Jd,Jb,Ja,Jl],[Jv,Jc,Jd,Jb,Jl],[Jv,Jc,Jd,Jj,Ja],[KR,Jg,Jc,Je,Jd,Ja],[KR,Jm,Jc,Je,Jb,Ja],[KR,Jc,Jd,Jb,Ja,Jq],[J0,Jc,Je,Jd,JZ,Ja],[J0,Jc,Je,Jd,Ja,Jn],[J0,Jc,Je,Jb,Ja,Jl],[J0,Jc,Jd,Jb,Ja,Jq],[J0,Jc,Jd,Ji,Jj,Ja],[KX,JU,Je,Jd,Jb,Ja],[KX,Jc,Je,Jd,Jb,Ja],[KX,Jc,Je,Jd,Kr,Ja],[0x000c00cc000c00cc,Jc,Jd,Kr,Ja],[Qq,Jc,Jd,Ji,Jj,Ja],[JB,Jc,Je,Jb,Ja,Jl],[JB,Jc,Jd,Jb,Ja,Jq],[0x00a000aa00a000aa,Jc,Je,Jd,Jb,Ja],[0x00aa000a00aa000a,Jc,Je,Jd,Jb,Ja],[Qc,Jr,Je,Jd,Jb,Ja],[Qc,Jc,Je,Jd,Jb,Ja],[Jg,Jx,Jc,Jd,Ja],[Jg,JU,Je,Jd,Jb,Ja],[Jg,JG,Jc,Je,Jd,Ja],[Jg,Jh,Je,Jd,Ja,Jn],[Jg,Jh,Je,Jb,Ja,Jl],[Jg,Jh,Je,Jj,Ja],[Jg,Jh,Jd,Jb,Ja,Jq],[Jg,K3,Je,Jd,Jb,Ja],[Jg,Jr,Je,Jd,Jb,Ja],[Jg,JI,Je,Jd,Ja,Jn],[Jg,Jc,Je,J2,Jd,Jn],[Jg,Jc,Je,Ky,Jb,Ja],[Jg,Jc,Je,Jd,Ku,Ja],[Jg,Jc,Je,Jd,KJ,Ja],[Jg,Jc,Je,Jd,Kr,Ja],[Jg,Jc,Je,Jd,Ja,JM],[Jg,Jc,Je,KF,Jb,Ja],[Jg,Jc,Je,Jj,Ja,Jl],[Jg,Jc,Jd,Jj,Ja,Jq],[Jg,Jc,Jd,Ja,Jq,Jn],[Jg,Jc,Jd,Ja,Jn,JQ],[Jg,Je,Jd,Jb,Ja,Kb],[0x00c000cc00c000cc,Jc,Jd,Jb,KJ,Ja],[Jo,JR,Jc,Jd,Ja],[Jo,JR,Jc,Jd,Ja,Jl],[Jo,JU,Jd,Jb,Ja],[Jo,Jr,Jd,Jb,Ja],[Jo,Jr,Jd,Jb,Ja,Jl],[Jo,Jc,Jd,Kr,Ja],[Jk,Jx,Jc,Jd,Ja],[Jk,Jm,Jc,Je,Jj,Ja],[Jk,Jm,Jc,Jb,Ja,Jq],[Jk,Ka,Je,Jb,Ja,Jl],[Jk,Jh,Jy,Je,Jb,Ja],[Jk,Jh,Jc,Jb,Ja,Jq],[Jk,Jy,Jc,Je,Jb,Jl],[Jk,Ke,Jc,Je,Jb,Ja],[Jk,Jr,Jc,Je,Jb,Ja],[Jk,Jr,Je,Jd,Jb,Ja],[Jk,Jr,Je,Jb,Ja],[Jk,Jr,Je,Jb,Ja,Jl],[Jk,Jc,Je,Kz,Jb,Ja],[Jk,Jc,Je,Jb,Ja,JT],[Jk,Jc,Je,Jb,Ja,Kb],[Jk,Jc,Je,Jj,Ja,Jl],[Jk,Jc,Jd,Jj,Ja,Jq],[Jk,Jc,Jb,Ja,Jq,Jl],[0x00f000fa00f000fa,Jc,Je,Jd,Jb,Ja],[0x00fa00f000fa00f0,Jc,Je,Jd,Jb,Ja],[J8,Ke,Jc,Je,Jd,Jb],[J8,Jc,Je,Jd,Jb,JT],[0x00ff000a00ff000a,Jc,Je,Jd,Jb,Ja],[0x00ff00a000ff00a0,Jc,Je,Jd,Jb,Ja],[Jx,Jm,Jc,Jd,Jb,Ja],[Jx,Jh,Jc,Jd,Jb,Ja],[Jx,Jc,Jd,Jb,Ja,Jl],[Jx,Jc,Jd,Ja,Jn],[JR,Jm,Jc,Je,Jb,Ja],[JR,Ka,Je,Jd,Jb,Ja],[JR,Jh,Jc,Je,Jb,Ja],[JR,Jy,Jc,Je,Jd,Jb],[JR,Jr,Je,Jd,Jb,Ja],[JR,Jc,Je,Jd,Jj,Ja],[JR,Jc,Je,Jd,Ja,Jn],[JR,Jc,Je,Jd,Ja,JM],[JR,Jc,Je,Jj,Ja,Jl],[JR,Jc,Jd,Jb,Ja,Jq],[0x0a000a0a0a000a0a,Jc,Je,Jd,Jb,Ja],[QT,Jc,Je,Jd,Jb,JT],[QU,Jc,Je,Jd,Jb,Ja],[Jm,JU,Je,Jd,Jb,Ja],[Jm,Jh,Je,Jb,Ja,Jl],[Jm,Jh,Jd,Jb,Ja,Jq],[Jm,K3,Je,Jd,Jb,Ja],[Jm,K4,Je,Jd,Jb,Ja],[Jm,Jr,Je,Jd,Jb,Ja],[Jm,Jr,Je,Jb,Ja,Jl],[Jm,Jc,Je,Vm,Jb,Ja],[Jm,Jc,Je,J2,Jb,Jl],[Jm,Jc,Je,Jd,Kr,Ja],[Jm,Jc,Je,Jd,VE,Ja],[Jm,Jc,Je,KG,Jb,Ja],[Jm,Jc,Je,K7,Jb,Jl],[Jm,Jc,Je,Jb,Ku,Ja],[Jm,Jc,Je,Jb,Ja,J3],[Jm,Jc,Je,Jb,Ja,JM],[Jm,Jc,Je,Jb,JT,Jl],[Jm,Jc,Je,JZ,Jj,Ja],[Jm,Jc,Je,Jj,Ja,Jn],[Jm,Jc,Jd,K7,Jb,Jq],[Jm,Jc,Jd,Jb,JT,Jq],[Jm,Jc,Jd,Ji,Jj,Ja],[Jm,Jc,Jb,Ji,Ja,Jl],[Jm,Jc,Jb,Jj,Ja,Jq],[Jm,Jc,Jb,Ja,Jq,Jl],[Jm,Jc,Ji,Jj,Ja],[Jm,Je,Jd,Jb,Ja,Kb],[0x0a0a0aaa0a0a0aaa,Jc,Je,Jd,Jb,Ja],[JU,Jc,Je,Jd,Jb,Jl],[JU,Jc,Je,Jd,Jb,Jn],[JU,Jc,Jd,Jb,Ji,Ja],[JU,Je,Jd,Jb,Jl],[JU,Je,Jd,Jb,Jn],[JU,Jd,Jb,Ji,Ja],[0x0aaa0a0a0aaa0a0a,Jc,Je,Jd,Jb,Ja],[0x0aff0a0a0aff0a0a,Jc,Je,Jd,Jb,Ja],[0x0f000f0a0f000f0a,Jc,Je,Jd,Jb,Ja],[QY,Jc,Jd,Jb,JS,Ja],[0x0f0a0f000f0a0f00,Jc,Je,Jd,Jb,Ja],[0x0f0cffcc0f0cffcc,Jc,Jd,Jb,Ja],[JK,Ke,Jc,Je,Jd,Jb],[JK,Jc,Je,Jw,Jb,Ja],[JK,Jc,Je,Jd,Jb,JT],[JK,Jc,Je,JW,Jb,Ja],[JK,Jc,Jd,Ji,Jj,Ja],[0x0f0f000a0f0f000a,Jc,Je,Jd,Jb,Ja],[JG,Jy,Jc,Je,Jd,Jb],[JG,Jc,0xc0c0c0ccc0c0c0cc,Jd,Jb,Ja],[JG,Jc,Je,Jb,Ja,Jl],[JG,Jc,Je,Jb,Ja,JM],[JG,Jc,Je,Jj,Ja,Jn],[JG,Jc,0xcfcfcfcccfcfcfcc,Jd,Jb,Ja],[JG,Jc,Jd,Jb,Ja,Jq],[JG,Jc,Jd,Jb,Ja,JQ],[KS,Jc,Je,Jd,Jb],[KS,Jc,Je,Jd,Jb,Jl],[0x5055505050555050,Je,Jd,KG,Jb,Ja],[Qh,Jc,Jd,Jb,Ja],[Ka,Je,J2,Jd,Jb,Jl],[Ka,Je,Jd,Jb,Ja,JM],[Ka,Je,Jb,Jj,Ja,Jl],[Ka,Jd,Jb,Ji,Ja,Jl],[Ka,Jd,Jb,Ja,Jq,Jl],[0x5555555055555550,Je,Jd,Jb,Ja,JM],[Qu,Jc,Je,Jd,Jb,Jl],[0x5f5f5f005f5f5f00,Jc,Je,Jd,Jb,Ja],[Jh,Jy,Je,Jd,Jb,Kb],[Jh,Jy,Je,Jd,Jb,Jl],[Jh,Jy,Je,Jd,Jb,Jn],[Jh,Jy,Je,Jb,Jj,Ja],[Jh,Jy,Je,Jb,Jl],[Jh,Jy,Jd,Jb,Ji,Ja],[Jh,Jr,Je,Jd,Jb,Ja],[Jh,Jr,Je,Jb,Ja,Jl],[Jh,JI,Je,Jd,Jb,Ja],[Jh,Jc,Je,KG,Jb,Ja],[Jh,Jc,Je,Jb,Ja,J3],[Jh,Jc,Je,Jb,Ja,JM],[Jh,Jc,Je,Jj,Ja,Jn],[Jh,Jc,Jb,Ji,Ja,Jl],[Jh,Jc,Jb,Jj,Ja,Jq],[Jh,Jc,Jb,Ja,Jq,Jl],[Jh,Jc,Ji,Jj,Ja],[Jh,Je,Jd,Kz,Jb,Ja],[Jh,Je,Jd,Jb,K8,Ja],[0xa0a0a0aaa0a0a0aa,Jc,Je,Jd,Jb,Ja],[K3,Jc,Jd,Jb,Ji,Ja],[Qx,Jc,Je,Jd,Jb,Ja],[Qx,Je,Jd,KG,Jb,Ja],[Qx,Je,Jd,Jb,Ja],[0xa0ffa0a0a0ffa0a0,Jc,Je,Jd,Jb,Ja],[0xaa00aa0aaa00aa0a,Jc,Je,Jd,Jb,Ja],[Q9,Jc,Je,Jd,Jb,Ja],[JD,Jc,Je,Jd,Jj,Ja],[JD,Jc,Je,Jb,Ja,Jl],[JD,Jc,Jd,Jb,Ja,Jq],[Kd,Jy,Je,Jd,Jb,Ja],[Kd,Jc,Je,Jd,Ja,Jn],[Kd,Jc,Je,Jb,Ja,Jl],[Kd,Jc,Jd,Jb,Ja,Jq],[Jy,Jr,Je,Jd,Jb,Jl],[Jy,Jc,Je,Jd,Jb,J3],[Jy,Jc,Je,Jd,Jb,JM],[Jy,Jc,Je,Jd,Jj,Jn],[Jy,Jc,Je,Jb,Jj,Jl],[Jy,Jc,Jd,Jb,Ji,Jl],[Jy,Jc,Jd,Jb,Jn,JQ],[Jy,Jc,Jd,Ji,Jj,Ja],[0xaaaa000aaaaa000a,Jc,Je,Jd,Jb,Ja],[0xaaaa00a0aaaa00a0,Jc,Je,Jd,Jb,Ja],[Ke,Jc,Je,Jd,Jb,Jl],[Ke,Jc,Je,Jd,Jb,Jn],[Ke,Jc,Je,Jb,Jj,Ja],[Ke,Jc,Jd,Jb,Ji,Ja],[Ke,Jc,Jd,Jb,Ja,Jq],[Jr,Jc,Je,Jb,Jj,Ja],[Jr,Jc,Jd,Jb,Ji,Ja],[Jr,Jc,Jd,Jb,Ja,Jq],[Jr,Je,J2,Jd,Jb,Jl],[Jr,Je,Jd,Kz,Jb,Ja],[Jr,Je,Jd,Jb,Vz,Ja],[Jr,Je,Jd,Jb,Jj,Ja],[Jr,Je,Jd,Jb,Ja],[Jr,Je,Jd,Jb,Ja,Kb],[Jr,Je,Jd,Jb,Ja,Jl],[Jr,Je,Jd,Jb,Ja,Jn],[Jr,Je,Jd,Jb,Ja,JM],[Jr,Je,Jb,Jj,Ja],[Jr,Je,Jb,Jj,Ja,Jl],[Jr,Jd,Jb,Ji,Ja],[Jr,Jd,Jb,Ji,Ja,Jl],[Jr,Jd,Jb,Ja,Jq],[Jr,Jd,Jb,Ja,Jq,Jl],[JI,Jc,Je,Jd,Jj,Ja],[JI,Jc,Vj,Jd,Jb,Ja],[JI,Jc,Jd,Jb,Ja,Jq],[JI,Jc,Jd,Jb,Ja,JQ],[0xaaaaaa0aaaaaaa0a,Jc,Je,Jd,Jb,Ja],[Ki,Jc,Je,Jd,Jb,Ja],[Ki,Je,Jd,Jb,Jj,Ja],[Ki,Je,Jd,Jb,Ja],[Ki,Je,Jd,Jb,Ja,Jl],[Ki,Je,Jd,Jb,Ja,Jn],[Ki,Je,Jd,Jb,Ja,JM],[Jc,0xaafa00f0aafa00f0,Je,Jd,Jb,Ja],[Jc,Je,J2,JW,Jb,Ja],[Jc,Je,JY,Jb,Ja,Jl],[Jc,Je,JY,Jb,Ja,JM],[Jc,Je,JY,Jj,Ja,Jn],[Jc,Je,Ky,Jb,Ja],[Jc,Je,Ky,Jb,Ja,Jn],[Jc,Je,Jd,KF,Jb,Ja],[Jc,Je,Jd,JW,Ja,Jn],[Jc,Je,Jd,0xf5f5f500f5f5f500,Jb,Ja],[Jc,Je,Jd,0xfafafaf0fafafaf0,Jb,Ja],[Jc,Je,Jd,Jb,0xff00ff0aff00ff0a,Ja],[Jc,Je,Jd,Jb,0xffaaff0affaaff0a,Ja],[Jc,Je,Jd,Jb,Vz,Ja],[Jc,Je,Jd,Jb,0xfffafff0fffafff0,Ja],[Jc,Je,Jd,Jb,Ja,VF],[Jc,Je,Jd,Jb,Ja,0xffff00a0ffff00a0],[Jc,Je,Jd,Jb,Ja,0xffffaa0affffaa0a],[Jc,Je,Jd,Jb,Ja,0xffffaaa0ffffaaa0],[Jc,Je,Jd,Jb,Ja,0xfffff050fffff050],[Jc,Je,Jd,Jb,Ja,0xffffff0affffff0a],[Jc,Je,Jd,Jb,Ja,0xffffffa0ffffffa0],[Jc,Je,Jd,Jb,JT,Jl],[Jc,Je,Jd,Jb,JT,Jn],[Jc,Je,Jd,Ku,Ja,Jn],[Jc,Je,Jd,JZ,Jj,Ja],[Jc,Je,Jd,KJ,Jj,Ja],[Jc,Je,Jd,Jz,Ja,Jn],[Jc,Je,Jd,K8,Jj,Ja],[Jc,Je,Jd,0xfff0ff50fff0ff50,Ja],[Jc,Je,Jd,Jj,Ja,Qp],[Jc,Je,Jd,Jj,Ja,J3],[Jc,Je,KF,Jb,Ja],[Jc,Je,KF,Jb,Ja,Jn],[Jc,Je,Kz,Jb,Jj,Ja],[Jc,Je,Jb,JZ,Ja,Jl],[Jc,Je,Jb,QF,Ja,Jl],[Jc,Je,Jb,Jz,Ja,Jl],[Jc,Je,Jb,Jj,Ja,JT],[Jc,Je,Jb,Jj,Ja,Kb],[Jc,Je,Jj,Ja,Jl,Jn],[Jc,Vl,Jd,Jb,JS,Ja],[Jc,Jw,Jd,Jb,Ja,Jq],[Jc,Qn,Jd,Jb,Ja],[Jc,J2,Jd,Jb,Jn,JQ],[Jc,JY,Jd,Jb,Ja,Jq],[Jc,JY,Jd,Jb,Ja,JQ],[Jc,Jd,QC,Jb,Ji,Ja],[Jc,Jd,JW,Jb,Ja,Jq],[Jc,Jd,Kz,Jb,Ji,Ja],[Jc,Jd,Jb,JS,Ja,Jl],[Jc,Jd,Jb,Ku,Ja,Jq],[Jc,Jd,Jb,JZ,Ja,Jq],[Jc,Jd,Jb,KJ,0xffcfffccffcfffcc,Ja],[Jc,Jd,Jb,Jz,Ja,Jq],[Jc,Jd,Jb,K8,0xffeeffccffeeffcc,Ja],[Jc,Jd,Jb,Ji,Ja,JT],[Jc,Jd,Jb,Ji,Ja,Kb],[Jc,Jd,Jb,Ja,Qp,Jq],[Jc,Jd,Jb,Ja,Qa,Jl],[Jc,Jd,Jb,Ja,J3,Jq],[Jc,Jd,Jb,Ja,JT,Jq],[Jc,Jd,Jb,Ja,Kb,Jq],[Jc,Jd,Jb,Ja,Jq,JM],[Jc,Jd,Jb,Ja,JQ,JM],[Jc,Jd,Jb,JT,Jq],[Jc,Jd,JS,Jj,Ja],[Jc,Jd,JS,Ja,Jn],[Jc,Jd,Ku,Ji,Ja],[Jc,Jd,Jz,Ji,Ja],[Jc,Jd,Ji,Kr,Ja],[Jc,Jd,Ji,Jj,Ja,Jl],[Jc,Jd,Ji,Jj,Ja,JM],[Jc,Jd,Kr,0xfffcffccfffcffcc,Ja],[Jc,Jd,Jj,Ja,Jq,Jn],[Jc,Jd,Jj,Ja,Jn,JQ],[Jc,Jb,Jj,Ja,Jq,Jl],[Jc,Ji,Jj,Ja,Jl]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 185) (nx := s8_x_4) (decHints s8_P 1027 [0xaf075f75fbb2b6cf,0xcfcb58f8bfcb48f1,0xc4f97f7c7df1feb2,0x4bf9fe5f0d55cf7c,0xb4c7d20c61f13f4c,0xf1d98f1d41fedeb4,0xd2d2d2b95f0b2b0b,0xf65fdfce8fdd90b8,0x5945a30dfcd0b471,0xcf00fdd52cf8d42f,0xdbac91f8c3c753d2,0x4d1bccc70bccc43c,0x10fa18ca1fa019ba,0x3f06f1b9c4d19dbc,0xddc9c5dcb2a0f304,0xf23f38c090f400ca,0x0f181f23f733f081,0x13cb1f401070f14b,0x20f33f5ad81f20f4,0x09dbb016f3b0f00f,0xf0eda1a146943f1b,0x3f0bc81f06f3aca0,0x20fa30f3cccbb8c2,0x0dc10fdc4db0f30f,0x1fb8f63d30f33f2d,0xf1fd1f1b1f1ba1f9,0x6f1c0f73fc1fc0f2,0xb0c40fe0f1e0febc,0xf0b435fc1fc4f25e,0xf3fafd1f40fe1f71,0xebd0f13f0af6d5d1,0xf3af1c0f2ebe0fcd,0xa6f526f2c2ddebe1,0x0f2050f11f553feb,0xf063f36f1d36f205,0xf0b7c6c1f9192f50,0x15f01f5fc0f02fd1,0xf20af17df0f50f02,0x0f63f02f29f1f573,0x5fa9f0f5f02f63ff,0xdc8fbb053ff5f80f,0x66f83f01f00f8d5c,0xf5f8fc3f93fe5feb,0x5b3fdd5312f22fa3,0x6fa8f32fdda3fa8f,0x76f83f12f5e3fdd8,0xebd3f56f8dd8f96f,0xf22f2fd26feb560f,0x60fe3fd3f3d32f01,0x8c1046fb6f93f53f,0x6fb4f03b7bf3c50f,0xd4b06d003f6df3fd,0x52f18f46f07284b6,0x4f52f20c09fe6fbb,0x4f09cf6f5dcb19f6,0xb5c03039d204f7bb,0x5c21f7017f3b5c43,0x007f40dbf6f21f20,0xfac30ed04f85f3ba,0xfa07fccbc5cbb003,0x0c517f48b10f4d21,0x6f04b500c14f094f,0x3e6f2b445f1c04bd,0x52f24b6d4b514f2b,0x4f24f34f1d72f4bf,0xf2b79f24f62f36f4,0x54f2bbdbd34f1bd7,0xb44f54f3bd62f40f,0xb47f257f0cd5f0cb,0x7f34ff6f52f224f4,0x1fdc4b27f244f5d3,0x0cad21d74f63fcb3,0xc084f14f2b82f82f,0x95fd5f0b27f084f0,0x0b70f00b0370fc8f,0x6f92fcd70fa0f90f,0x0b88f23f28f081f0,0x88f9bf83f20f3019,0x8f2d5af088f0b0f3,0xf00b01f88f33f708,0x01abfa4f70f04f70,0x07b505010d77ff3f,0x39f2b5fe7fb8f2b5,0xbd5f18f0205bbc8f,0xbb93f0a5fc5f91fb,0x3d4f2bb87f530df2,0x67fe5fd4ff9f27b2,0x60ba7f49fa4f029f,0xdf55bf830df6bf23,0xf2bbb2ba7fabf830,0xbb2b956fb7f1c6b7,0xe4fdb4c8f2c7f89f,0xfe4f705fc2f2ba2f,0xfa2f4f4f89f0b6a2,0xb46a3ff4f05f2b82,0x5cbbcdd7f0b3b2f2,0x4af1bfb2fe4f0a2f,0x30b1bf21f12f3f4f,0x1bf705f6af01bf70,0x0b2b66fbbc2f622f,0xb4bf43f0320c0b2b,0xff7f0d2fd2ff7f72,0xe4f0a2fd7fcd0bc7,0x3f4f5bf08ff7fd2f,0x6bf202af4b99f08f,0xf15f0cd32f08f05f,0x9f07f2b9a9f15fa9,0x55f49fa4f76fb9fb,0xb3b25f41c32b0bbd,0xf65fc9f2beaf09f2,0x55f84fe2f25fbde1,0xfe2f3d8f86f1cc9f,0xf2437f1c54f65f96,0x31f31faa8f3bf3b2,0xcdd0fd9f2bf2fa8f,0xf03f11fb4f61fe9f,0x48f04c41fed1ed85,0xfa1f258fed75f0ed,0xcd7bf2b0c2b6d585,0x8fd5f2beda30df2b,0x2c2f02bf02098f02,0xb1af0bf0e0f60606,0xf79fb1f2af2b8bfb,0xaf17f28f9bf5af4a,0x538fb8f01c5f25f6,0xdfa5f2316f64f69f,0xfdb24b59f277f530,0x42f0bf74f97f2574,0x3af335fb3f2af2b2,0xe5f4b57f98feb13f,0x2bd5f5afa8f4b2bf,0x24b345f19ff8f6af,0x9fad9f0beb72f94f,0x747fd5f62f9bfebe,0x1f373f3af239f38f,0xf13ff1f5ac6f13f5,0xbf2a6f98f92f02c4,0x50505c3f2bf04af2,0xfab07f2fd3f0755f,0xd4ff0f202f5052b6,0x30f08f1c5f65f8b5,0x5fb7f2dc9fe2fb9f,101704700]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 449 = s8_d_5.length := rfl
def s8_d_6 : List (List Nat) := [[Km,Jp,Jc,Je,Jd,Jb,Ja],[Km,Jg,Jc,Je,Jd,Jb,Ja],[Km,Jc,Je,Jd,Jb,Ja],[Km,Jc,Je,Jd,Jb,Ja,Jn],[Kc,Jc,Jd,Jb,Ja,Jn],[Kw,Jc,Je,Jd,Jb,Ja],[Kw,Jc,Je,Jd,Jb,Ja,Jn],[J7,Jp,Jc,Je,Jd,Jb,Ja],[J7,Jm,Jc,Je,Jd,Jb,Ja],[J7,Jc,Je,Jd,Jb,Ja],[J7,Jc,Je,Jd,Jb,Ja,Jl],[KQ,Jp,Jc,Je,Jd,Jb,Ja],[KQ,Jc,Je,Jd,Jb,Ja],[Jp,Ju,Jc,Je,Jd,Jb,Ja],[Jp,Jg,Je,Jd,Jb,Ja],[Jp,Jk,Jc,Je,Jd,Jb,Ja],[Jp,J8,Jc,Je,Jd,Jb],[Jp,Jm,Je,Jd,Jb,Ja],[Jp,JK,Jc,Je,Jd,Jb],[Jp,Jc,Je,Jd,Jb,Jj,Ja],[Jp,Jc,Je,Jd,Jb,Ja,Jl],[Jp,Jc,Je,Jd,Jb,Ja,Jn],[Jp,Jc,Je,Jd,Jb,Jl],[Jp,Jc,Je,Jd,Jb,Jn],[Jp,Jc,Jd,Jb,Ji,Ja],[Jp,Jc,Jd,Jb,Ja,Jq],[JA,Ju,Jc,Jd,Jb,Ja],[JA,Jk,Jc,Jd,Jb,Ja],[JA,Jc,Jd,Jb,Jj,Ja],[JA,Jc,Jd,Jb,Ja,Jl],[JA,Jc,Jd,Jb,Ja,Jn],[Ju,Jg,Jc,Je,Jd,Jb,Ja],[Ju,Jo,Jc,Jd,Jb,Ja],[Ju,Jk,Jc,Je,Jb,Ja],[Ju,J8,Jc,Je,Jd,Jb],[Ju,Jm,Jc,Je,Jd,Jb,Ja],[Ju,Jm,Jc,Je,Jb,Ja],[Ju,JK,Jc,Je,Jd,Jb],[Ju,Jh,Jc,Je,Jb,Ja],[Ju,Ke,Jc,Je,Jd,Jb,Ja],[Ju,Jc,Je,Jd,Jb,Ja],[Ju,Jc,Je,Jd,Jb,Ja,Jl],[Ju,Jc,Je,Jd,Jb,Ja,Jn],[Ju,Jc,Je,Jd,Jb,Jl],[Ju,Jc,Je,Jd,Jb,Jn],[Ju,Jc,Je,Jb,Jj,Ja],[Ju,Jc,Jd,Jb,Ji,Ja],[Ju,Jc,Jd,Jb,Ja,Jq],[Jv,Jc,Jd,Jb,Ja],[KR,Jc,Je,Jd,Jb,Ja],[J0,Jg,Jc,Je,Jd,Jb,Ja],[J0,Jm,Jc,Je,Jd,Jb,Ja],[J0,Jc,Je,Jd,Jb,Jj,Ja],[J0,Jc,Je,Jd,Jb,Ja],[Qq,Jc,Je,Jd,Jb,Jj,Ja],[JB,Jg,Jc,Je,Jd,Jb,Ja],[JB,Jc,Je,Jd,Jb,Ja],[0x00aa000000aa0000,Jg,Jc,Je,Jd,Jb,Ja],[Jg,JK,Jc,Je,Jd,Jb,Ja],[Jg,Jh,Je,Jd,Jb,Ja],[Jg,Jc,Je,J2,Jd,Jb,Ja],[Jg,Jc,Je,Jd,Jb,Ja,Jl],[Jg,Jc,Je,Jd,Jj,Ja],[Jg,Jc,Je,Jd,Ja,Jn],[Jg,Jc,Jd,Jb,Ja,Jq],[Jo,JK,Jc,Jd,Jb,Ja],[Jo,Jc,J2,Jd,Jb,Ja],[Jo,Jc,Jd,Jb,Ja,Jl],[Jk,Jm,Jc,Je,Jd,Jb,Ja],[Jk,Jm,Jc,Je,Jb,Ja],[Jk,JK,Jc,Je,Jd,Jb,Ja],[Jk,Jh,Jc,Je,Jb,Ja],[Jk,JD,Jc,Je,Jd,Jb,Ja],[Jk,Jy,Jc,Je,Jd,Jb,Ja],[Jk,Jc,Je,Jd,Jb,Vu,Ja],[Jk,Jc,Je,Jd,Jb,Ja,J3],[Jk,Jc,Je,Jd,Jb,Ja,Jl],[Jk,Jc,Je,Jd,Jj,Ja],[Jk,Jc,Je,Jb,Ja,Jl],[Jk,Jc,Jd,Jb,Ja,Jq],[J8,Jm,Jc,Je,Jd,Jb,Ja],[J8,Jh,Jc,Je,Jd,Jb,Ja],[Jx,Jc,Jd,Jb,Ja],[JR,Jc,Je,Jd,Jb,Ja],[JR,Jc,Je,Jd,Jb,Ja,Jl],[QT,Jm,Jc,Je,Jd,Jb,Ja],[Jm,JK,Jc,Je,Jd,Jb,Ja],[Jm,Jh,Je,Jd,Jb,Ja],[Jm,Jc,Je,J2,Jd,Jb,Ja],[Jm,Jc,Je,Jd,K7,Jb,Ja],[Jm,Jc,Je,Jd,Jb,JZ,Ja],[Jm,Jc,Je,Jd,Jb,Jj,Ja],[Jm,Jc,Je,Jd,Jb,Ja,JT],[Jm,Jc,Je,Jd,Jb,Ja,Jl],[Jm,Jc,Je,Jd,Jb,Ja,Jn],[Jm,Jc,Je,Jb,Jj,Ja],[Jm,Jc,Je,Jb,Ja,Jl],[Jm,Jc,Jd,Jb,Ji,Ja],[Jm,Jc,Jd,Jb,Ja,Jq],[JU,Jc,Je,Jd,Jb,Ja],[JU,Je,Jd,Jb,Ja],[JK,Jh,Jc,Je,Jd,Jb,Ja],[JK,Jc,Je,Jd,Jb,Jj,Ja],[JK,Jc,Jd,Jb,Ji,Ja],[JG,Jc,Je,Jd,Jb,Ja],[JG,Jc,Je,Jd,Jb,Ja,Jn],[0x5050f0f05050f0f0,Jc,Je,Jd,Jb,Ja],[Ka,Je,Jd,Jb,Ja,Jl],[0x5f5f00005f5f0000,Jh,Jc,Je,Jd,Jb,Ja],[Jh,Jy,Je,Jd,Jb,Ja],[Jh,Jc,Je,Jd,Jb,Ja,Kb],[Jh,Jc,Je,Jd,Jb,Ja,Jl],[Jh,Jc,Je,Jd,Jb,Ja,Jn],[Jh,Jc,Je,Jb,Jj,Ja],[Jh,Jc,Je,Jb,Ja,Jl],[Jh,Jc,Jd,Jb,Ji,Ja],[Jh,Jc,Jd,Jb,Ja,Jq],[K3,Jc,Je,Jd,Jb,Ja],[K4,Jc,Je,Jd,Jb,Ja],[JD,Jc,Je,Jd,Jb,Ja],[Kd,Jc,Je,Jd,Jb,Ja],[Jy,Jc,Je,Jd,Jb,Jj,Ja],[Jy,Jc,Je,Jd,Jb,Jl],[Jy,Jc,Je,Jd,Jb,Jn],[Jy,Jc,Jd,Jb,Ji,Ja],[Ke,Jc,Je,Jd,Jb,Ja],[Jr,Jc,Je,Jd,Jb,Ja],[Jr,Jc,Je,Jd,Jb,Ja,Jl],[Jr,Je,Jd,Jb,Ja],[Jr,Je,Jd,Jb,Ja,Jl],[JI,Jc,Je,Jd,Jb,Ja],[JI,Jc,Je,Jd,Jb,Ja,Jn],[Jc,Je,Vm,Jd,Jb,Ja],[Jc,Je,Jw,Jd,Jb,Ja],[Jc,Je,J2,Jd,Jb,Jl],[Jc,Je,J2,Jd,Jb,Jn],[Jc,Je,0xf0f05050f0f05050,Jd,Jb,Ja],[Jc,Je,JY,Jd,Jb,Ja],[Jc,Je,JY,Jd,Jb,Ja,Jn],[Jc,Je,Jd,QC,Jb,Ja],[Jc,Je,Jd,JW,Jb,Ja],[Jc,Je,Jd,KG,Jb,Ja],[Jc,Je,Jd,Kz,Jb,Ja],[Jc,Je,Jd,Jb,0xff00ffaaff00ffaa,Ja],[Jc,Je,Jd,Jb,Ku,Ja],[Jc,Je,Jd,Jb,JZ,Ja],[Jc,Je,Jd,Jb,KJ,Ja],[Jc,Je,Jd,Jb,Jz,Ja],[Jc,Je,Jd,Jb,K8,Ja],[Jc,Je,Jd,Jb,Kr,Ja],[Jc,Je,Jd,Jb,Jj,Ja,Jl],[Jc,Je,Jd,Jb,Jj,Ja,JM],[Jc,Je,Jd,Jb,Ja,Qp],[Jc,Je,Jd,Jb,Ja,J3],[Jc,Je,Jd,Jb,Ja,JT],[Jc,Je,Jd,Jb,Ja,Kb],[Jc,Je,Jd,Jb,Ja,Jl],[Jc,Je,Jd,Jb,Ja,Jl,Jn],[Jc,Je,Jd,Jb,Ja,Jl,JM],[Jc,Je,Jd,Jb,Ja,Jn,JM],[Jc,Je,Jd,Jb,Ja,JM],[Jc,Je,Jd,Kr,Ja],[Jc,Je,Jd,Jj,Ja,Jn],[Jc,Je,Jb,Jj,Ja,Jl],[Jc,J2,Jd,Jb,Ji,Ja],[Jc,Jd,Jb,JS,Ja],[Jc,Jd,Jb,Ji,Ja,Jl],[Jc,Jd,Jb,Jj,Ja,Jq],[Jc,Jd,Jb,Ja,Qa],[Jc,Jd,Jb,Ja,Jq,Jl],[Jc,Jd,Jb,Ja,Jq,Jn],[Jc,Jd,Jb,Ja,Jn,JQ],[Jc,Jd,Ji,Jj,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 449) (nx := s8_x_5) (decHints s8_P 2320 [0xd8ff8f32f3bff1df,0x7ca3b65cf7bf6ca6,0xcb1d1df8b1df61f0,0xda4c9b3b66b1df7d,0x3b67b1df2d1df9b0,0x8ca24f1df8b1da7c,0xfd8d3d00f2d71f8b,0xc08032aa1df3024b,0x08dbc89c1df3cac9,0xdc621df646922f9d,0xcb1df0668f44d10f,0xccada0f490f9dccb,0xb12f44d7c1df60cf,0x0920f00b04090960,0xb6019b991f412f64,0x0f39b13b630fc6f3,0xfd1fa1fb1f9bc1f4,0x8fa3f6cc0b0f60c0,0x86f3606d0f1be1fe,0x6010aaf19be0f6a1,0x336f63f130fd6f30,0xff1fe1f02f01f83f,0x0f73f50f91f46ff0,0x50fdb196f413606e,0x2fcb60dad093fa1f,0x3fa6f760f30fc1f0,0xf422f1f0f40642fb,0xb6fa32f1d1fa06d3,0xf46ff1f40601378f,0xf1d0fa6fc3f66fb1,0x0f9b73fa06053f42,0x9bb3fe3fa9ba76fc,0x0f0e1df05156f42f,0x0f359b83f378f9b9,0xf78f9b393fc3f9b6,0x4c62a0f20f643f16,0x1d3f78f3140f01f3,0x191d4f926f78fb6f,0x3fe6f9111f3c34f2,0xb1b28b1b52f11f1f,0xf3c54f44f04f15c8,0xb7f3f21f5c8b1bf6,0x27f5c8b7273f1df8,0xf409fbd162f5ce6f,0xf27f14f3bf413e1d,0x1f107fbdeb11f121,0x8b62fa24f1df8b51,0x5217f3cbd24f52f1,0x31f0248f065f3b02,0x0997ffc4064f74f9,0x1a4f08ff0df0104b,0x01c01df01f3f47f0,0x1df90672f0657f01,0x131f39f0472f9ce2,0x57f82f94f84f91f9,0xf01941df0751df10,0x109040303010b30d,0xf81df030967f00b0,0x9b4f101010910909,0xf2089c1df111f41f,0x29f01c4f9fc52fa7,0xf77f72f01f81df01,0x4f82f02091df0192,0xdf0170f87f2d49f6,0xf0f5f31f74f08191,0x0187fc4fe6f59f69,0x0fc25f1df0291df3,0x37ffc09569f84f08,0xc4e1df2391df620f,0x9f994f67ffc141fa,0xfc1a7ffc41f147f5,0x06f4bf5dd33f919f,0x7f58b79fdd89f28b,0xf5a2f8b43f16fddc,0xf308bb7f37fd7f99,0xfe4ff4f08032d81d,0x2f03b073b1b09f05,0xb7f7f0ac1df3b6bb,0x70cb0c1df11bb2f3,0xf31fe7f7d2f6b30f,0x025fbc1df8726bc2,0x1c1df01b01b3b76b,0xba29b35f01b45f01,0xdfc41df55f3b15d3,0xba1f258f3218fa41,0x32af00b303b0202d,0xbf2f85f95f003f30,0xb2d9f302b1df15f3,0xfe7f35fa5f3bf9f7,0xaf428fb1f85fcbe2,0xdfc1df703b02b5f0,0xf213fc1f70795f00,0x9b1dfe4fb5f74f0a,0x0fd1ff2fa13b1c2f,0x64fa5f8bf1af38fc,0xf1e1df45f2e9fb5f,0x24cbe1df6bd1dfd2,0x1af213f40f32303f,0xbdb4b5db24bdb75f,0xb2024b04bdb0ab44,0xcf07b5af4b7b4b07,0x4ce1df2c04b04b26,0xaf84b04b086afabf,0xaf73b7af03b03af4,0xcc501df09cf21df7,0x1b281b7cf6be1f1b,0x01bd61df03030208,0x1b9cf01b8cf601df,0xf11b1df01be71df0,0x8cf0401df1b2681d,0xf08f6f1b208acf1b,0x01dfab8004f10d1d,0x1df2e71df08af1b1,0x5f8af5c9af7af00d,0x1dfab188aff71df3,0x1df001dfd0facf5d,0xf8bf0dfcc201df30,0x2081df345f021fbc,0xf9cf2acde1df19af,0x8f0df47fbcf9af7c,0x21df3fcf441df11b,0xdf821dfc21df3ec5,0x0b71df57fe0f1d01,0x200b0c61df380f0b,0xf2011df5d111df23,0xb8f0df226f5d4b75,0xe2fccf219f211df4,0xf0bbf811b2c71df3,0x3f711df411df611d,0x07fd11df3af80c85,0xf811df818ecf0dcf,0x0bbfc11df4af511d,0xf11df0b4ec421df4,0x4ec421df31b41df4,0xaf03b31df00b050f,0x1df9ecaaf9baf03c,0x10f190b921df6ba2,0xf431df9ec36faaf3,0x2f6b06bb21dfd21d,0x070ac1df1b231dfb,0xcf11df7af6b631df,0x31df531df063f7bd,0xff1fbaf417c1df91,0xc2f272f921df621d,0x5c1df021df18c1df,0x1df3ec73fab1dfcb,0x231df09ccbf82f33,0xb02f70ad7d1df76b,0xaf6b831df7a31df6,0x4baff4fcbf331df7,0xdf131df1e7f4d1df,0xf721df46ff0f4d21,0x11dfcbf931df731d,0xe1df5ec6b3072f94,0x31df83f3ec3090f9,0xf731dfeca31df6b6,0xdf23caf79fec6b84,0xe1df531df1d2f5e1,0xec431dfa0f2f1dfe,0xf7cf831df01f3caf,0x03011dfec94f931d,0x0aaf607b15f6097b,0x31df17bf31dfd9f6,0xaaf7b0657be31dfd,0x241df507b5008f60,0xdf041df10105af7b,0x8720b0480f0b4141,0xdf35d41df01bc1df,0xcd1df525ab2c5771,0x54b505abd41df93f,0xdf671df3021dfb7f,0xab8dbf3051df2451,0x56ff41dfe9fabbb0,0x1df017f551dfabbb,0x651df0212a229f15,0x99ddbf70f351dffd,0xf68f0cf401010940,0xdfd51dff51dfe51d,0xdf3b92f6b51dfbf0,0xf0b492f9511dfc51,0x368f0bdaf00b0480,0x71df471df0b361df,0xf661df30b861df35,0xdf761df0b461df8c,0x361df0b0b31df561,0x461dfbafdb040daf,0x6c1df02cc1df0daf,0x1df561dff2f261df,0xebf0f61df380f3b6,0xdf0395f078d1df07,0x171df7371df07661,0x1df4bafebff61df0,0xf0b85f4601035f6d,0xf071dfa61df4761d,0x06b0611dfebf271d,0x5ae1df080f26f1df,0x0f371df03861df04,0xcaf89f80f0071df8,0xfe1df145f7e1df23,0xf0b03fcaf380f20f,0xf271df9cf171df80,0x5f604db13111df67,0xdb771df18f421df5,0x521df69bfcf605d1,0xdf16b3b1b019b19b,0xa3f1b6b01bb0f2c1,0x6be71df1b081df6b,0x3c1df070a4ff71df,0xf7481df07181df01,0xd1df72281df0381d,0xdf01fb1dfdc1df03,0xdfc81df7181df661,0x10141fbf881df981,0x761df461df4161df,0xf981dfa81df581df,0xb101a711dffbf1ac,0xfb81dfa6ca561df3,0x35f41dffbf6c881d,0x51df5256c02e1df5,0xcc81df5453861dfa,0x90c7f56c35a81df6,0xf904965fdb1df07b,0x91df391df291df12,0x941dff81dfff0df1,0xf0144dc01df091df,0x1dfdaf404e2feb1d,0xdf22f40b28f42b62,0x1df491df691df591,0xf721dfa61df40100,0xfdaf41c4d66f581d,0x9f991df2b40b891d,0xc41c481fc91df0bc,0x42b6af42a1df1c41,0xf2b0b14f44a1df1c,0xdf101df0a1dfa91d,0xe91dfb4f0cf0b201,0x3f581dfa61df0b2b,0xf5a1dfabf3a1df42,0x01df1a1df1c41c3b,0x1df2b77f0b791df3,0xa7c77fb4f811dff9,0x1dfbb1df0a27a1df,0x32fa6cb61dfa6c02,0x26c6a1dfa8a1df6c,0xa1df7c76f38fa01a,0x32821df0341df309,0xf04cf204cf101010,0x14c1df0304cfbd1d,0x041dfd31dfa41df0,0xfb51df791df921df,0xe31df01751df851d,0x71fdd1dfa5f141df,0x07b202606160ab02,0xed06067b2ec1df06,0xf0ed2303202c31df,0xb1df0ab0124fed1d,0xab12100ffd1dfa23,0x1dfdb4b1df05b1df,0xa01df6060bf6460e,0xdf3bc6fb8f23b03b,0xdf2b1df3b7b8f1e1,0xdf9b1df5bf3b1c41,0x1df871dfc21dfc61,0x3951dffcfa71df97,0x08101818232386f1,0x168f891df471df41,0x01df3d1df12e1df4,0x9b61b01dffb1df04,0x1df06a541df6065d,0x1df098f65f348fe2,0x1df34f4e1df0325f,0xf1b6bd6f1b01089c,0x1df1b6bac1df5e1d,0xf5c1df1b2f739f4d,0x55f3d71df58fab6b,0xbf36e1df23ab96f1,0x101ab8abbc1df129,0xdf07e1df76f1df07,0xdf16c1dfcc1df6d1,0x1a8e1df236c1a571,0x1dffb1df06cdc1df,0x0515f6d0f9f60174,0x032026cf06d7f1df,0x8f1df7a91df10103,0x7ca1df18dcf08af8,0xf3b10dcfab09f1df,0x3b03bfc1dfddbe1d,0x1dfd61df3bae41df,0xfe81dfe8f681dff2,0x54f44fde1dfcd8b0,0xf90818080d1df232,0xdf2f1dfee1df9e1d,0x1df7c1df501df7d1,0xf0d01df8c1df90b4,0x31dfdc4e01df5c1d,0xf68fc91df40b2afb,0xdf8d1dffe1dfae1d,0x01df6c1df0140601,0x101842c868f0cf4f,0x9d1df42cae91df08,0x80ecf2151df3b1df,0xea1dfc51dff91df0,0xfa1df0bbf8151df4,0xdbf4b1df3d1f1dfa,0xbfb5f8cbfebf0ecf,0xdf0b1dfba1df42ff,0xd1cf8061dfcb3da1,0x0bbf8dbfab02323b,0x50a9f60a21df606d,0x10b9f6daf1df506d,0x81df331dff61df10,0xa1dfb3f881dfc2f2,0xdf51f62fbf1df0d6,0xfc4f9d1df028ccf1,0x0101351df5b1df87,0xfe7f381df0af8101,0xa1df491dfa6f981d,0xc5fd51dfad0a1df1,0xaf27fdf1dfef1df8,0x81010c11df9d1df8,0x241df0f31df30301,0x50841df52027f1df,0xdf3f1df8b3507b50,0x4f3e1df641df5ad1,0x71df8b24f1df8b3d,0xdfc3fa81df731df0,0x0f32a1df3a1df591,0xf1df88f1dfe51df9,0x0d7f99f2c845050e,0xdf13f2831df171df,0xdf1df9af2d2f3481,0x1251fbf1df9af59f,0xe1df4b237205f1cf,0x931df271df3297fc,0xdf5a1df691dfd3f1,0xf1dff51dfa0f34a1,0x1df2c12c41f1bcfd,0x41f14d11df1cf221,0x38a1dfb6f11af22c,0xd1dfa7f12bf1df4c,0xcf212551dfac1cfe,0xe3fb81df8bf2a21c,0xdfcf1df21da9a1df,0x1f1dffd1df49fdd1,0xb28bccf25651dfbc,0xdf631df7371df0a8,0xc81dff7f7051fa31,0x1df8f1df0251f60f,0xa2f51fd41df69fef,10194198000]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_x_6 := toC16 s8_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_6 : 173 = s8_d_6.length := rfl
def s8_d_7 : List (List Nat) := [[Jp,Jc,Je,Jd,Jb,Ja],[JA,Jc,Jd,Jb,Ja],[Ju,Jc,Je,Jd,Jb,Ja],[Jg,Jc,Je,Jd,Jb,Ja],[Jo,Jc,Jd,Jb,Ja],[Jk,Jc,Je,Jd,Jb,Ja],[J8,Jc,Je,Jd,Jb,Ja],[Jm,Jc,Je,Jd,Jb,Ja],[JK,Jc,Je,Jd,Jb,Ja],[Jh,Jc,Je,Jd,Jb,Ja],[Jy,Jc,Je,Jd,Jb,Ja],[Jc,Je,J2,Jd,Jb,Ja],[Jc,Je,Jd,Jb,Jj,Ja],[Jc,Je,Jd,Jb,Ja,Jl],[Jc,Je,Jd,Jb,Ja,Jn],[Jc,Jd,Jb,Ji,Ja],[Jc,Jd,Jb,Ja,Jq]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7 : LevelN true s8_T 7 s8_d_7 := levelStep_fast (nl := 173) (nx := s8_x_6) (decHints s8_P 582 [0x8df4f63d00f317bf,0x27dcbe7f69bd7ffd,0xc9ba0f90f313cac3,0xd10fbc8cdc4d19cc,0xf8b3fb28f39d19ba,0xbb0f06f20f181f23,0x19fca7fd1f93d018,0xfd0f40f24cd2f020,0x90a1f30f9c1f09e2,0x53ffc09fc8c9133f,0x106f950ffc1091f9,0x1fd0f40f143f26f0,0x3f3216f10e0fe1fb,0xff0ff1f05f3b01f8,0x7d7c45f3b193f389,0xb76f35b3c32a3f31,0x56f33f22f12f66f5,0xf86f5b5cf35b332f,0x6f1b01f0d8f91f96,0x6f1060f5b1b239fa,0x8f01b1d3f4c055fb,0x1bc3f5b42fe8f1bf,0x1bd6f21b5b01b29c,0xc6fe3f060f5b281f,0xfb77f1315bb3f43f,0x11f5d5bb7fb2f131,0x5b55d25d9d15bf3f,0x7f6b5c35b16f15b1,0xbf1f6ff0f73ff7f1,0xac5c307ffd2d65f3,0x8f44f14f6b62f54f,0xf30fbd24f21f42fe,0x4f131f3f34f04fa1,0xdb1208fe2f131fbb,0xbc156fdbab04f37f,0x8fdb64f5ab5db5db,0xb1f1b3f31fab1abd,0xf10201f15f0205c3,0xf5c3172f3d0c9f84,0xf70f0a4f67f82fa3,0x9f37fc1f92f94ff8,0x7fc2f13fb13111f2,0x3141f3182f32a9f5,0xb97fd4f1c3f87f6c,0x1f604bf27f131317,0x317bfb12112f7b02,0x086f7b18f507b501,0xf1015b85fb9fc0f1,0x4f14f770f0799fc7,0x0f02f7c4f066f5b4,0x5f5b51f072cc87ff,0x1f23f7a5f272727b,0x26f03f25f060f5b5,0x35f1095f60f5b31f,0xf94f4146f63f0f2f,0xd4f122f48bd24f92,0x9f5bf49f59fdc4d4,0x2c42c4319ffd71f6,0x8f2c1896f438f2c4,0x25f82c42c4120f44,0x40fc7f1c6fe3f03f,0xff2fd9f81875fd0f,0xfad0fc0f40fe6f09,0xfa97f132f5b34f29,0xa27d0d6bf79fad10,0xf2a1b0fa58f215b2,0x195f5b2361fafbf9,0xfe4fe0fe1f75f99f,0xf47f4c1df2fe9fa2,0xb5b54f367f215b74,0xffbb5f5b90f341ff,0xfb5b364f53f38f18,0x176f3262f3a4f36f,0x8f1d6fa5f2fba0f3,0x52ffb158f2fb50f4,3]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_x_7 := toC16 s8_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_7 : 17 = s8_d_7.length := rfl
def s8_d_8 : List (List Nat) := [[Jc,Je,Jd,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_8 : LevelN true s8_T 8 s8_d_8 := levelStep_fast (nl := 17) (nx := s8_x_7) (decHints s8_P 33 [0xb71f0d35b8dfd3ac,0xb61f39cfb3fb3fbc,0xc3d5bfb7c39dfb35,0x001d3c2d7d8c00f4]) s8_cfg s8_l_7 s8_n_7 rfl (by decide +kernel)
def s8_x_8 := toC16 s8_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_8 : 1 = s8_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 9 := lowSearch s8_B s8_l_8 (by decide +kernel)

def s9_T : Nat := 0xaceeaceeaceeacee
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(65280,3,[0,1,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_s_0,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,5,6,7,10,11,13,15],[0,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,32,64,128,1024,2048,8192,32768]
def s9_QM : List Nat := [1,16,256,512,4096,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 63 10 6 64 (ofL [18300341342965825]) (ofL [1152921504606846975]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1]]
def s9_d_4 : List (List Nat) := [[Jc,Je,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [1]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 1 = s9_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 0x88fa88fa88fa88fa
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s10_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 : List (List Nat) := [[Jc,Je,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_3 : 1 = s10_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 0x88f0faf888f0faf8
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s11_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (3435973836,5,[0,2,3,4],false) := mkSlice (w := 2) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (4278255360,4,[0,1,2,4],false) := mkSlice (w := 8) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (168430090,4,[1,3,4],false) := mkSlice (w := 1) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (572662306,3,[2,3,4],false) := mkSlice (w := 1) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (2863267840,3,[1,2,3],false) := mkSlice (w := 17) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_6 : SliceProp true s11_R s11_T (3435921408,3,[0,2,3],false) := mkSlice (w := 18) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(2863311530,6,[1,2,3,4],false),(3435973836,5,[0,2,3,4],false),(4278255360,4,[0,1,2,4],false),(168430090,4,[1,3,4],false),(572662306,3,[2,3,4],false),(2863267840,3,[1,2,3],false),(3435921408,3,[0,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨s11_s_0,s11_s_1,s11_s_2,s11_s_3,s11_s_4,s11_s_5,s11_s_6,by simp⟩
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(3,[]),(4,[]),(2,[]),(1,[]),(0,[(0,2,3)]),(0,[(0,2,3),(1,4,1)]),(0,[]),(5,[]),(0,[(3,2,3)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,4,5,6,7,9,11,12,13,14,15,20,21,22,23,27,31],[0,1,2,8,10,16,17,18,19,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,16,32,64,128,512,2048,4096,8192,16384,32768,1048576,2097152,4194304,8388608,134217728,2147483648]
def s11_QM : List Nat := [1,2,4,256,1024,65536,131072,262144,524288,16777216,33554432,67108864,268435456,536870912,1073741824]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 10 10 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,2,3,1,4,13,14,9,10,11,5,6,8,12,15,16],[21,17,18,19,20,22,23,32,33,43,7,24,25,26,27,28],[29,30,31,34,35,36,37,38,39,40,41,42,44]]
def s11_d_4 : List (List Nat) := [[0x2200222222002222,K4,Jd,Jb,Ja],[0x8800888888008888,K4,Jd,Jb,Ja],[0x8800aaaa8800aaaa,Je,Jd,Jb,Ja],[Jc,Je,Kq,Jj,Jl]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 4 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[JA,Jc,Je,Jd,Kq,Jb],[KW,JK,Jc,Je,Jd,Jb],[QS,Jc,Je,Kq,Jb,Ja],[J8,KN,Jc,Je,Jd,Ja],[0x0f0000000f000000,Jc,Je,Jd,Jb,Ja],[KN,Jc,Je,Jd,Kq,Ja],[JK,Jc,Je,Jd,Kq,Jb],[JG,Jc,Je,Jd,Jb,Ja],[0x33ff000033ff0000,Jc,Je,Jd,Jb,Ja],[K4,Je,Jd,Jb,Ja],[Jc,0xcc00cccccc00cccc,Jd,Jb,Ja],[Jc,Vg,Je,Jd,Kq,Jb],[Jc,0xcccc00cccccc00cc,Jd,Jb,Ja],[Jc,Je,0xf000ff00f000ff00,Jd,Jb,Ja],[Jc,Je,Jd,0xf0f0fcfcf0f0fcfc,Jb,Ja],[Jc,Je,Jd,0xf0f0fff0f0f0fff0,Jb,Ja],[Jc,Je,Jd,0xf0fcf0fcf0fcf0fc,Jb,Ja],[Jc,Je,Jd,QD,Jb,Ja],[Jc,Je,Jd,KG,Jb,Ja],[Jc,Je,Jd,0xf300f300f300f300,Jb,Ja],[Jc,Je,Jd,0xf3f30000f3f30000,Jb,Ja],[Jc,Je,Jd,0xfcf0fcf0fcf0fcf0,Jb,Ja],[Jc,Je,Jd,Kq,Jb,Jl],[Jc,Je,Jd,Kq,Jj,Ja],[Jc,Je,Jd,Vt,Jb,Ja],[Jc,Je,Jd,Vt,Ja],[Jc,Je,Jd,0xff00f000ff00f000,Jb,Ja],[Jc,Je,Jd,Jb,0xff330000ff330000,Ja],[Jc,Je,Jd,Jb,0xfff00000fff00000,Ja],[Jc,Je,Jd,Jb,Qo,Ja],[Jc,Je,Jd,JS,Ja],[Jc,Je,Kq,Jb,Qo,Ja],[Jc,Je,Jb,Qo,Ja],[Jc,Je,Jb,Jj,Ja,Jl]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 4) (nx := s11_x_4) (decHints s11_P 25 [0x310218922b30b026,0x00050b320210b155]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_5 : 34 = s11_d_5.length := rfl
def s11_d_6 : List (List Nat) := [[JA,Jc,Je,Jd,Jb,Ja],[KW,Jc,Je,Jd,Jb,Ja],[Jo,Jc,Je,Jd,Jb,Ja],[J8,Jc,Je,Jd,Jb,Ja],[JO,Jc,Je,Jd,Jb,Ja],[KN,Jc,Je,Jd,Jb,Ja],[JK,Jc,Je,Jd,Jb,Ja],[Jc,Vf,Je,Jd,Jb,Ja],[Jc,Vg,Je,Jd,Jb,Ja],[Jc,Je,Jd,Kq,Jb,Ja],[Jc,Je,Jd,Jb,Jj,Ja],[Jc,Je,Jd,Jb,Ja,Jl],[Jc,Je,Jd,Jb,Ja,Jn]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 34) (nx := s11_x_5) (decHints s11_P 172 [0x19c8c0ec2030c11d,0x01ba031cab041b80,0x74121bc0232c1029,0xa234c29b12428b72,0x16c015c210305207,0x33c0632101341413,0x303bb26010153b32,0x42147b01037c194b,0x01a5b01010210101,0xb62b0dfcdc385b01,0x3021320204bcb3bd,0xb0320cc2db3eb232,0xb2301b2accb0303e,1798]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_x_6 := toC16 s11_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_6 : 13 = s11_d_6.length := rfl
def s11_d_7 : List (List Nat) := [[Jc,Je,Jd,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_7 : LevelN true s11_T 7 s11_d_7 := levelStep_fast (nl := 13) (nx := s11_x_6) (decHints s11_P 18 [0xb387b2b6b643fbbb,0x00059ab8b4b5b3b9]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_x_7 := toC16 s11_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_7 : 1 = s11_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 8 := lowSearch s11_B s11_l_7 (by decide +kernel)

def s12_T : Nat := 0x03ca03ca03ca03ca
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (21845,5,[1,2,3],false) := mkSlice (w := 0) s12_B s4_B s4_L (by decide +kernel)
def s12_Z : List SliceD := [(21845,5,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_s_0,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,6,7,8,9],[0,2,4,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,64,128,256,512]
def s12_QM : List Nat := [1,4,16,32,1024,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1]]
def s12_d_5 : List (List Nat) := [[Jc,Je,Jd,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [1]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 1 = s12_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 0x000aa0cc000aa0cc
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (2863311530,6,[1,2,3,4],false) := mkSlice (w := 1) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (3435973836,5,[4,3,2,0],true) := mkSlice (w := 2) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (572662306,5,[2,3,4],false) := mkSlice (w := 1) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (43690,3,[2,1,3],false) := mkSlice (w := 1) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (983055,3,[0,1,4],false) := mkSlice (w := 0) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (11141290,3,[1,4,2],false) := mkSlice (w := 1) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SliceProp true s13_R s13_T (2290649224,3,[4,3,2],true) := mkSlice (w := 3) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(858993459,6,[0,2,3,4],false),(2863311530,6,[1,2,3,4],false),(3435973836,5,[4,3,2,0],true),(572662306,5,[2,3,4],false),(43690,3,[2,1,3],false),(61680,3,[0,1,3],false),(983055,3,[0,1,4],false),(11141290,3,[1,4,2],false),(2290649224,3,[4,3,2],true)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨s13_s_0,s13_s_1,s13_s_2,s13_s_3,s13_s_4,s13_s_5,s13_s_6,s13_s_7,s13_s_8,by simp⟩
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(6,[]),(3,[]),(2,[]),(1,[(1,2,3)]),(7,[]),(4,[]),(0,[(1,2,3),(0,4,0)]),(1,[(1,0,3),(2,4,2)]),(1,[(1,0,2),(2,4,3)]),(0,[(1,2,3),(2,4,1)]),(1,[(1,1,3)]),(1,[(2,1,2)]),(0,[(1,2,3),(0,4,1)]),(0,[(1,2,3)]),(1,[(1,2,3),(2,4,1)]),(1,[(1,2,3),(0,4,1)]),(8,[]),(0,[(3,2,3)]),(0,[(2,2,3)]),(0,[(3,1,3)]),(0,[(1,1,3),(2,4,2)]),(0,[(1,1,3)]),(0,[(1,1,3),(0,4,0)]),(0,[(2,1,2),(1,4,3)]),(0,[(2,1,2),(3,4,0)]),(0,[(2,1,2)]),(0,[(0,1,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,6,7,13,15,17,19],[0,1,4,5,8,9,10,11,12,14,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,64,128,8192,32768,131072,524288]
def s13_QM : List Nat := [1,2,16,32,256,512,1024,2048,4096,16384,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 28 28 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,3,2,5,6,31,34,36,29,32,35,28,30,33,12],[14,39,40,10,13,37,38,4,11,17,19,41,42,44,45,47],[48,50,51,52,53,55,56,57,7,15,16,18,20,22,26,27],[43,46,49,54,58,59,60,8,9,21,23,24,25,61,62]]
def s13_d_3 : List (List Nat) := [[0x0000eecc0000eecc,JI,Jd,Jb],[Jv,JG,Jc,Jb],[Jv,Jr,Jd,Jb],[Jv,JI,Jd,Jb],[QR,JI,Jd,Ja],[Jx,JD,Jd,Ja],[Jx,JI,Jd,Ja],[Jx,Jc,JY,Ja],[0xaa0aa000aa0aa000,Je,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_3 : 9 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[KW,Jx,Jc,Jd,Ja],[Jv,J8,Jc,Jd,Jb],[Jv,JK,Jc,Jd,Jb],[Jv,Jc,Jd,Jb,Jl],[Jv,Jc,Jd,Jb,Jn],[Jk,Jx,Jc,Jd,Ja],[Jk,Jr,Je,Jb,Ja],[Jx,Jc,J1,Jd,Ja],[Jx,Jc,Jd,Ja,Jn],[QU,JI,Je,Jb,Ja],[JG,JI,Je,Jb,Ja],[JG,Jc,Jb,Ji,Ja],[JG,Jc,Jb,Ja,JQ],[0x0fff0ccc0fff0ccc,Jc,Jd,Jb,Ja],[0xa0a0a000a0a0a000,JI,Je,Jb,Ja],[Q9,Je,Jd,Jb,Ja],[JD,Je,Jb,Ja,Jl],[JD,Jd,Jb,Ja,Jq],[0xaaaaa000aaaaa000,Je,Jd,Jb,Ja],[Jr,Jd,Jb,Ji,Ja],[JI,Je,JY,Jb,Ja],[JI,Vj,Jd,Jb,Ja],[JI,Jd,Jb,Ji,Ja],[JI,Jd,Jb,Ja,Jq],[JI,Jd,Jb,Ja,JQ],[Jc,Je,Jb,QF,Ja],[Jc,Qn,Jd,Jb,Ja],[Jc,JY,Jb,Ja,Jq],[Jc,JY,Jb,Ja,JQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 9) (nx := s13_x_3) (decHints s13_P 25 [0x99b90b783b962bab,0x0b8673761ba2b3b8,2955]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 29 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[KW,Jc,Jd,Jb,Ja,Jq],[Jv,Jc,Jd,Jb,Ja],[0x00aaaaaa00aaaaaa,Je,Jd,Jb,Ja],[Jk,Jc,Je,Jb,Ja,Jl],[Jk,Jc,Jd,Jb,Ja,Jq],[QS,Jc,Je,Jb,Ja],[J8,Jc,Jd,Jb,Ji,Ja],[Jx,Jc,Jd,Jb,Ja],[JR,Jc,Je,Jd,Jb,Ja],[JU,Je,Jd,Jb,Ja],[0x0f00ff000f00ff00,Jc,Je,Jd,Ja],[JK,Jc,Je,J1,Jb,Ja],[JK,Jc,Jd,Jb,Ji,Ja],[JG,Jc,Je,Jb,Ja],[JG,Jc,Je,Jb,Ja,Jn],[Qy,Je,Jd,Jb,Ja],[JD,Je,Jd,Jb,Ja],[Jr,Je,Jd,Jb,Ja],[JI,Je,Jd,Jb,Ja],[JI,Je,Jd,Jb,Ja,Jn],[Jc,Je,JY,Jb,Ja],[Jc,Je,JY,Jb,Ja,Jn],[Jc,Je,Jd,QD,Jb],[Jc,Je,Jd,Jb,KJ,Ja],[Jc,Je,Jd,Jb,Ja,J3],[Jc,Je,Jd,Jb,Ja,0xfffff000fffff000],[Jc,Je,Jd,Jb,0xffff0f00ffff0f00],[Jc,Je,Jd,Kr,Ja],[Jc,Je,Jb,Qo,Ja],[Jc,J1,Jd,Jb,Ja,Jq],[Jc,Jd,Jb,Ji,Ja,Jl],[Jc,Jd,Jb,Ji,Ja,Jn],[Jc,Jd,Jb,Ja,Jq,Jn],[Jc,Jd,Jb,Ja,Jn,JQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 29) (nx := s13_x_4) (decHints s13_P 134 [0x049a2b6dd21b5bcc,0x5b1013b3c79c2c51,0x15ed1b83b0bcd329,0xb0ec2b8d29c01010,0x4048b7becbb108b6,0x0db2c110f3c14b10,0x6cab1cdc7d70fd4c,0xac1fcbb5cdc8c37c,0xd51509bbcfc5c19b,0x4049beb6d00f8b25,0x4c0b0ceb01510150,0xb80ac7c32a6b16c6,0x00003a87bbceb8c5]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 34 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[Ju,Jc,Je,Jd,Jb,Ja],[KW,Jc,Je,Jd,Jb,Ja],[Jk,Jc,Je,Jd,Jb,Ja],[J8,Jc,Je,Jd,Jb,Ja],[KN,Jc,Je,Jd,Jb,Ja],[JK,Jc,Je,Jd,Jb,Ja],[Jc,Je,J1,Jd,Jb,Ja],[Jc,Je,J2,Jd,Jb,Ja],[Jc,Je,Jd,Kq,Jb,Ja],[Jc,Je,Jd,Jb,Jj,Ja],[Jc,Je,Jd,Jb,Ja,Jl],[Jc,Je,Jd,Jb,Ja,Jn],[Jc,Jd,Jb,Ji,Ja],[Jc,Jd,Jb,Ja,Jq]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 34) (nx := s13_x_5) (decHints s13_P 197 [0x101010132103130f,0x01fb1b4cb1fb2410,0x14b08c13d2c4b14b,0x0d75cb00d25613da,0x6c8d013025d43010,0xd7b547c01d250404,0x14dcc14d21246b01,0x03202ab5356b159c,0xb4341010bbac1513,0x0fb3bbc013032022,0xb04b040101010101,0x1602d02d9ddb3c0d,0x0fbd5bad6d4ccb80,0xc1c0105c7d105b22,0x137b9d1213401010,0x1bbd02a0cc3927ad,12466]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_6 : 14 = s13_d_6.length := rfl
def s13_d_7 : List (List Nat) := [[Jc,Je,Jd,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := levelStep_fast (nl := 14) (nx := s13_x_6) (decHints s13_P 16 [0xb0ba2bab70c7b31c,452775358907]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_x_7 := toC16 s13_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_7 : 1 = s13_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 8 := lowSearch s13_B s13_l_7 (by decide +kernel)

def s14_T : Nat := 0x08aacaaa08aacaaa
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,9,13),(3,5,13),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (4278255360,6,[1,0,2,4],false) := mkSlice (w := 8) s14_B s3_B s3_L (by decide +kernel)
def s14_Z : List SliceD := [(4278255360,6,[1,0,2,4],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_s_0,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,5,7,9,11,14,15,17,19,21,23,27],[0,2,4,6,8,10,12,13,16,18,20,22,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,32,128,512,2048,16384,32768,131072,524288,2097152,8388608,134217728]
def s14_QM : List Nat := [1,4,16,64,256,1024,4096,8192,65536,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1]]
def s14_d_6 : List (List Nat) := [[Jc,Je,Jd,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [1]) s14_cfg (LevelN_nil true s14_T 5) rfl rfl (by decide +kernel)
def s14_x_6 := toC16 s14_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_6 : 1 = s14_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := lowSearch s14_B s14_l_6 (by decide +kernel)

def s15_T : Nat := 0x8888b0f08888b0f0
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,14,15),(1,12,14),(2,0,4),(3,6,14),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (4278255360,5,[0,1,2,4],false) := mkSlice (w := 8) s15_B s7_B s7_L (by decide +kernel)
def s15_Z : List SliceD := [(4278255360,5,[0,1,2,4],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨s15_s_0,by simp⟩
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[4,5,6,7,12,13,15,19,23,27,31],[0,1,2,3,8,9,10,11,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [16,32,64,128,4096,8192,32768,524288,8388608,134217728,2147483648]
def s15_QM : List Nat := [1,2,4,8,256,512,1024,2048,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1]]
def s15_d_5 : List (List Nat) := [[Jc,Je,Jd,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [1]) s15_cfg (LevelN_nil true s15_T 4) rfl rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 1 = s15_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 0x00a8acac00a8acac
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,19,27),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3435973836,4,[4,3,2,0],true) := mkSlice (w := 2) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (255,3,[0,1,2],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceD := [(3435973836,4,[4,3,2,0],true),(255,3,[0,1,2],false),(65280,3,[0,1,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨s16_s_0,s16_s_1,s16_s_2,by simp⟩
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,5,7,10,11,13,15,19,21,23],[0,1,4,6,8,9,12,14,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,32,128,1024,2048,8192,32768,524288,2097152,8388608]
def s16_QM : List Nat := [1,2,16,64,256,512,4096,16384,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 3 3 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2,3,4]]
def s16_d_4 : List (List Nat) := [[JO,Jc,Jd,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 1 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[Jc,Je,Jd,Jb,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 1) (nx := s16_x_4) (decHints s16_P 6 [204820]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 1 = s16_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def stop_T : Nat := 0x0050a0cca0c4a0cc
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,2,10),(4,3,19),(5,18,50)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18446462603027742720,9,[2,1,0,3,5],false) := mkSlice (w := 16) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (14757395258967641292,8,[4,5,3,0,2],true) := mkSlice (w := 2) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18446744069414584320,8,[2,1,0,3,4],false) := mkSlice (w := 32) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (71777214294589695,7,[1,2,5,4,0],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (4294967295,6,[2,0,1,4,3],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (12297829382473034410,6,[2,1,3,5,4],false) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (71776119077928960,6,[2,1,5,0],false) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (4294901760,5,[2,0,1,3],false) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (14757395255531667456,5,[4,3,0,2],true) := mkSlice (w := 34) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (3472275313511104512,5,[0,3,5],false) := mkSlice (w := 20) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (3472328295419215872,5,[0,3,4],false) := mkSlice (w := 36) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (9838263505978427528,4,[4,5,3,2],true) := mkSlice (w := 3) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (57420895262343168,4,[0,5,2],true) := mkSlice (w := 18) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (43690,3,[2,1,3],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (61680,3,[0,1,3],false) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (3435921408,3,[3,0,2],true) := mkSlice (w := 18) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (187647121162240,3,[2,1,3],false) := mkSlice (w := 33) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (23925373025976320,3,[2,1,5],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (23925738092625920,3,[2,1,4],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (67553994426286080,3,[1,5,0],false) := mkSlice (w := 20) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (67555025202708480,3,[1,4,0],false) := mkSlice (w := 36) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (13889101254044418048,3,[5,3,0],true) := mkSlice (w := 22) stop_B s1_B s1_L (by decide +kernel)
def stop_Z : List SliceD := [(18446462603027742720,9,[2,1,0,3,5],false),(14757395258967641292,8,[4,5,3,0,2],true),(18446744069414584320,8,[2,1,0,3,4],false),(71777214294589695,7,[1,2,5,4,0],false),(4294967295,6,[2,0,1,4,3],false),(12297829382473034410,6,[2,1,3,5,4],false),(71776119077928960,6,[2,1,5,0],false),(4294901760,5,[2,0,1,3],false),(14757395255531667456,5,[4,3,0,2],true),(3472275313511104512,5,[0,3,5],false),(3472328295419215872,5,[0,3,4],false),(9838263505978427528,4,[4,5,3,2],true),(57420895262343168,4,[0,5,2],true),(43690,3,[2,1,3],false),(61680,3,[0,1,3],false),(3435921408,3,[3,0,2],true),(187647121162240,3,[2,1,3],false),(23925373025976320,3,[2,1,5],false),(23925738092625920,3,[2,1,4],false),(67553994426286080,3,[1,5,0],false),(67555025202708480,3,[1,4,0],false),(13889101254044418048,3,[5,3,0],true)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,stop_s_1,stop_s_2,stop_s_3,stop_s_4,stop_s_5,stop_s_6,stop_s_7,stop_s_8,stop_s_9,stop_s_10,stop_s_11,stop_s_12,stop_s_13,stop_s_14,stop_s_15,stop_s_16,stop_s_17,stop_s_18,stop_s_19,stop_s_20,stop_s_21,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(18,[]),(10,[]),(12,[]),(13,[]),(20,[]),(10,[(2,0,1)]),(6,[]),(17,[]),(5,[]),(9,[]),(10,[(1,0,1)]),(7,[]),(11,[]),(3,[(2,1,4)]),(15,[]),(1,[]),(19,[]),(10,[(0,0,1)]),(16,[]),(1,[(0,3,4),(1,5,2)]),(10,[(3,0,1)]),(0,[(2,0,3),(0,5,2)]),(0,[(2,2,3),(3,5,0)]),(1,[(3,2,3)]),(5,[(2,1,2)]),(0,[(2,2,3),(2,0,2)]),(14,[]),(0,[(2,0,2),(1,5,3)]),(0,[(0,0,2)]),(1,[(0,3,4)]),(2,[(2,2,3)]),(2,[(1,1,3)]),(1,[(1,2,3)]),(2,[]),(1,[(3,3,4)]),(0,[(2,0,3),(2,5,2)]),(0,[(0,0,2),(1,2,3)]),(1,[(3,2,3),(3,5,4)]),(1,[(0,1,3)]),(2,[(1,2,3)]),(8,[]),(0,[(2,2,3)]),(1,[(3,2,4)]),(1,[(2,1,3)]),(0,[(1,2,3),(0,5,0)]),(2,[(3,2,3)]),(0,[(2,2,3),(0,0,2)]),(0,[(2,0,3),(3,5,2)]),(0,[(2,0,3),(0,0,2)]),(0,[(2,0,2)]),(2,[(0,2,3)]),(6,[(1,2,3)]),(0,[(1,2,3)]),(0,[(0,0,2),(1,5,3)]),(0,[(2,0,3)]),(10,[(3,0,1),(3,3,2)]),(1,[(3,2,3),(3,3,4)]),(1,[(3,3,4),(1,5,2)]),(2,[(2,2,3),(3,5,0)]),(0,[(2,0,2),(1,1,3)]),(0,[]),(0,[(0,0,2),(1,1,3)]),(0,[(0,2,4)]),(1,[(2,1,2)]),(2,[(3,2,3),(3,5,0)]),(1,[(3,2,3),(0,5,4)]),(21,[]),(0,[(3,2,4)]),(0,[(3,2,4),(1,5,3)]),(1,[(2,1,4),(3,5,3)]),(1,[(0,1,4)]),(1,[(3,2,4),(0,3,4)]),(0,[(2,1,3)]),(0,[(1,1,3)]),(2,[(3,2,3),(3,5,4)]),(0,[(3,3,4)]),(0,[(3,3,4),(1,5,2),(0,6,0)]),(0,[(0,0,4)]),(1,[(1,2,4)]),(1,[(1,2,3),(1,2,4)]),(1,[(2,1,4)]),(1,[(0,1,3),(3,5,4)]),(0,[(2,0,2),(1,2,3),(1,1,3)]),(0,[(1,1,3),(2,2,3),(3,6,0)]),(9,[(1,0,1),(0,0,1)]),(0,[(0,0,4),(1,1,3)]),(0,[(2,1,3),(3,2,4)]),(0,[(3,2,4),(1,1,3)]),(1,[(3,2,4),(3,5,3)]),(0,[(3,3,4),(3,5,2)]),(0,[(2,1,3),(2,0,3),(2,6,2)]),(1,[(2,3,4)]),(1,[(3,2,3),(0,3,4)]),(0,[(2,1,3),(2,0,3),(0,6,2)]),(0,[(2,1,3),(2,2,3),(3,6,0)]),(0,[(3,3,4),(3,5,0)]),(1,[(2,1,3),(1,5,2)]),(0,[(2,0,3),(2,2,3),(3,6,0)]),(0,[(2,2,3),(3,5,1)]),(0,[(0,2,3),(0,0,4)]),(0,[(2,2,3),(0,0,1)]),(0,[(2,2,3),(2,1,3),(2,0,2)]),(0,[(0,2,3),(2,0,2)]),(0,[(0,2,4),(1,1,3)]),(0,[(3,2,4),(3,5,0)]),(0,[(2,0,2),(3,5,3)]),(0,[(2,1,3),(2,0,2),(1,6,3)]),(0,[(1,1,3),(2,0,2),(1,6,3)]),(0,[(2,0,3),(1,5,2)]),(1,[(1,3,4)]),(0,[(0,0,2),(0,0,4)]),(0,[(2,2,3),(2,0,2),(1,1,3)]),(1,[(0,3,4),(3,5,2)]),(0,[(0,0,2),(1,5,3),(1,1,3)]),(0,[(2,0,2),(0,0,2)]),(0,[(1,1,3),(3,3,4),(3,6,0)]),(0,[(2,0,3),(3,2,4)]),(0,[(3,2,4),(0,0,3)]),(1,[(2,1,3),(3,5,4)]),(0,[(2,0,3),(0,2,4)]),(0,[(2,1,3),(0,2,4)]),(0,[(2,1,3),(2,0,3),(2,2,3),(3,7,0)]),(0,[(0,2,4),(1,5,3)]),(0,[(2,1,3),(3,2,4),(1,6,3)]),(1,[(1,2,3),(0,5,4)]),(0,[(0,0,1),(1,2,3)]),(0,[(2,2,3),(1,5,0)]),(1,[(2,1,4),(1,5,3)]),(0,[(1,1,3),(3,2,4),(3,6,0)]),(1,[(2,3,4),(3,5,1)]),(0,[(3,3,4),(1,5,2)]),(0,[(0,0,2),(0,0,4),(1,1,3)]),(1,[(0,3,4),(0,1,4)]),(1,[(0,3,4),(1,2,4)]),(1,[(0,3,4),(1,2,3)]),(0,[(1,1,3),(0,2,4),(3,6,0)]),(0,[(0,2,4),(3,5,0)]),(4,[(2,2,4)]),(0,[(1,1,3),(1,2,3),(3,6,0)]),(0,[(2,0,2),(1,2,3)]),(0,[(3,0,4),(1,5,2),(2,6,3)]),(0,[(2,0,3),(0,5,4)]),(1,[(2,1,2),(3,5,3)]),(0,[(3,2,4),(2,0,3),(3,6,2)]),(0,[(3,2,4),(0,0,3),(1,5,6)]),(0,[(3,2,4),(1,5,3),(0,0,6)]),(0,[(1,1,3),(3,2,4),(1,6,3)]),(1,[(0,1,3),(1,5,2)]),(0,[(2,2,3),(3,5,4)]),(0,[(3,0,1),(2,2,3),(3,6,0)]),(0,[(0,0,1),(2,2,3),(3,6,0)]),(0,[(2,2,3),(3,0,4)]),(0,[(2,2,3),(0,0,4)]),(0,[(2,2,3),(0,1,4)]),(0,[(2,2,3),(3,0,1)]),(1,[(1,2,4),(0,5,3)]),(0,[(2,2,3),(1,2,3)]),(0,[(2,1,3),(2,0,2),(1,2,3)]),(0,[(1,0,3),(2,2,3),(3,6,0)]),(1,[(1,3,4),(2,5,2)]),(0,[(2,2,3),(1,0,2)]),(0,[(3,3,4),(0,0,2)]),(1,[(2,1,4),(0,3,4)]),(0,[(3,0,4),(0,0,2),(2,2,3)]),(0,[(0,0,2),(0,0,4),(2,2,3)]),(1,[(0,3,4),(1,2,3),(1,2,4)]),(0,[(0,0,2),(3,5,4)]),(0,[(2,2,3),(2,1,2)]),(0,[(2,0,3),(3,3,4),(3,6,0)]),(0,[(0,1,4),(1,5,2),(2,6,3)]),(0,[(2,1,3),(3,3,4),(1,6,2),(0,7,0)]),(1,[(2,1,2),(3,5,4)]),(0,[(1,1,3),(3,3,4),(1,6,2),(0,7,0)]),(1,[(2,1,4),(1,5,2)]),(0,[(3,0,1),(1,5,2),(2,6,3)]),(0,[(0,0,1),(1,5,2),(2,6,3)]),(0,[(2,0,3),(3,2,4),(3,6,0)]),(0,[(3,2,4),(3,5,0),(2,6,3)]),(0,[(2,2,3),(3,3,4),(1,6,2),(0,7,0)]),(0,[(2,2,3),(3,0,4),(1,5,6)]),(0,[(2,2,3),(3,0,1),(1,6,2)]),(0,[(2,2,3),(3,0,1),(1,5,6)]),(0,[(3,2,4),(2,2,3)]),(0,[(3,0,1),(1,2,3)]),(0,[(1,2,3),(0,0,1),(1,6,3)]),(0,[(3,2,4),(0,2,3)]),(0,[(2,2,3),(3,0,4),(1,6,2)]),(0,[(2,0,2),(0,0,3),(3,6,2)]),(0,[(0,0,3),(2,0,2),(1,6,3)]),(0,[(2,0,3),(2,0,2),(1,6,3)]),(0,[(2,2,3),(1,0,3),(2,6,2)]),(1,[(3,2,4),(2,3,4)]),(0,[(2,2,3),(1,0,2),(3,5,6)]),(0,[(0,0,2),(3,3,4),(1,6,2)]),(0,[(3,3,4),(0,0,2),(1,5,6)]),(0,[(0,0,2),(3,0,4),(1,6,2),(2,7,3)]),(0,[(3,2,4),(0,0,2)]),(0,[(0,0,2),(2,2,3),(3,0,4),(1,6,7)]),(0,[(2,0,3),(0,0,2),(1,6,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,6,7,13,15,18,22,23,29,31,34,35,38,39,45,47,52,54],[0,1,4,5,8,9,10,11,12,14,16,17,19,20,21,24,25,26,27,28,30,32,33,36,37,40,41,42,43,44,46,48,49,50,51,53,55,56,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,64,128,8192,32768,262144,4194304,8388608,536870912,2147483648,17179869184,34359738368,274877906944,549755813888,35184372088832,140737488355328,4503599627370496,18014398509481984]
def stop_QM : List Nat := [1,2,16,32,256,512,1024,2048,4096,16384,65536,131072,524288,1048576,2097152,16777216,33554432,67108864,134217728,268435456,1073741824,4294967296,8589934592,68719476736,137438953472,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,70368744177664,281474976710656,562949953421312,1125899906842624,2251799813685248,9007199254740992,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 199 199 35184372088831 19 45 35184372088832 (ofL [35184372088833,1073741824,32768,35184372088833,1073741824,32768,35184372088833,1073741824,32768,35184372088833,1073741824,32768,35184372088833,1073741824]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,5,7,2,4,3,8,10,6,9,11,17,13,20,12],[16,14,18,26,15,23,21,30,24,19,32,39,33,55,22,29],[31,25,35,45,34,36,40,50,27,51,37,53,232,38,44,199],[201,202,220,43,46,200,241,277,28,42,47,48,57,58,66,203],[207,217,222,236,258,259,64,65,76,205,209,215,221,223,234,267],[269,275,279,280,289,313,69,96,122,124,147,204,227,235,237,243],[251,261,262,282,285,290,301,302,309,41,49,52,56,68,72,113],[206,210,212,213,218,219,224,225,226,228,230,231,249,250,253,256],[264,270,273,276,278,284,299,300,306,315,316,317,318,342,350,373],[54,62,63,67,70,71,74,79,80,84,89,91,95,114,211,216],[238,239,242,244,246,247,248,263,265,268,271,274,286,291,292,295],[297,305,310,311,314,325,356,376,398,403,60,61,75,78,87,88],[92,104,108,109,110,130,134,139,142,214,229,245,252,255,257,260],[266,272,281,283,288,293,294,296,303,308,312,322,326,327,330,336],[340,347,348,349,372,393,394,395,414,419,420,421,481,483,484,492],[518,548,549,59,77,81,85,86,90,93,94,99,103,112,117,119],[126,127,137,140,156,185,208,233,240,254,287]]
def stop_d_5 : List (List Nat) := [[JN,Jo,KC,Jd,Ja,Jf],[KY,Jo,Jc,Kl,Ja,Jf],[Jo,KC,Jc,Jd,Ja,Jf],[Q7,KC,Je,Jb,Ja,Jf],[Jh,Kn,Je,JE,Jb],[KC,Je,Jw,Jb,Ja,Jf],[Jc,Kn,Je,0xf0f0f000f0a0f000,Jb,Jf],[Jc,Kn,Jd,Ji,VH,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 4 [15468109]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 8 = stop_d_5.length := rfl
def stop_d_6 : List (List Nat) := [[JN,JB,Jo,Jc,Jd,Ja,Jf],[JN,Jo,Jk,Jh,Jc,Ja,Jf],[JN,Jo,Jk,Jc,Kf,Ja,Jf],[JN,Jo,JD,Jc,Jd,Ja,Jf],[JN,Jo,JD,Jd,Ja,Jf],[JN,Jo,Jc,Jw,Jd,Ja,Jf],[JN,JD,Je,Jd,JF,Ja,Jf],[JN,KC,Je,Jd,Jb,Ja,Jf],[JN,Jc,Jd,Jz,Ji,Ja,Jf],[KY,Jc,Je,Kl,Jb,Ja,Jf],[KY,Jc,Jd,Jb,Ji,Ja,Jf],[QL,Jc,Jd,Jb,Ji,Ja,Jf],[0x005a005a005a005a,K2,Jc,Je,Jb,Ja,Jf],[JB,Jo,Jk,Jc,Jw,Ja,Jf],[JB,Jo,Jc,JX,Jd,Ja,Jf],[JB,KC,Je,Jd,Jb,Ja,Jf],[JB,JX,Je,Jw,Jb,Ja,Jf],[JB,JX,Je,Jd,Jz,Ja,Jf],[Jg,Jo,Jk,Jh,Ja,Jf],[Jg,Jo,Jk,Jc,Jw,Ja,Jf],[Jg,Jt,Je,Kl,Jb,Ja,Jf],[Jg,Jt,Je,Jd,Jz,Ja,Jf],[Jg,KU,Je,Jb,Ja,Jf],[Jg,Kk,Jd,Jb,Ji,Ja,Jf],[KZ,Jh,Je,Jb,Ja,Jf],[KZ,Jc,Jd,Jb,Ji,Ja,Jf],[KZ,Kk,Jd,Jb,Ji,Ja,Jf],[Jo,Jk,Jh,JP,Jc,Ja,Jf],[Jo,Jk,Jh,JD,Ja,Jf],[Jo,Jk,Jh,Jc,JX,Ja,Jf],[Jo,Jk,Jh,JX,Ja,Jf],[Jo,Jk,Jh,Js,Ja,Jf],[Jo,Jk,Jc,Jw,Ja,Jf],[Jo,Jk,Jc,Kf,Ja,Jf],[Jo,KU,Jc,Jb,Ja,Jf],[Jo,JD,Jd,Js,Ja,Jf],[Jo,Jc,Kn,Jd,Jb,Jf],[Jo,Jc,Jw,Jd,Js,Ja,Jf],[Jo,Jc,Kl,Jb,Ja,Jf],[Jk,QW,Jh,Je,Jb,Ja,Jf],[Jk,QW,Jc,Je,Jb,Ja,Jf],[Jk,0x5ff05ff05ff05ff0,Jh,Jc,Je,Ja,Jf],[Jk,Jh,Jc,Je,JF,Ja,Jf],[Jk,Jh,JX,Je,Jz,Ja,Jf],[Jk,Jh,Je,Jb,VB,Ja,Jf],[Jk,JP,Jc,Je,Jz,Ja,Jf],[Jk,Jc,Je,K6,Jb,Ja,Jf],[Jk,Jc,Je,Jw,JF,Ja,Jf],[Jk,Jc,Je,Jw,Jz,Ja,Jf],[Jk,Jc,Je,Kl,Jb,Ja,Jf],[Jk,Jc,Je,Kf,JF,Ja,Jf],[Jk,Jc,Jd,JF,Ji,Ja,Jf],[Jk,Jc,Jd,Jz,Ji,Ja,Jf],[JJ,J9,Jc,Jd,Jb,Ji,Ja],[JO,Ks,Jc,Je,Jd,Ja,Jf],[0x0f500f500f500f50,Jc,Je,Jd,JF,Ja,Jf],[Qf,Jh,Je,Jb,Ja,Jf],[Qf,Jc,Jd,Jb,Ji,Ja,Jf],[0x20302030a0f0a0f0,JP,Jc,Je,Jb,Ja,Jf],[Jt,Jc,Jd,Jz,Ji,Ja,Jf],[J9,JL,Jc,Jd,Jb,Ji,Ja],[J9,Jc,Je,Jw,Jb,Ja,Jf],[J9,Jc,Je,Jd,Jb,Kv,Ja],[Kx,Jc,Je,Jd,Jz,Ja,Jf],[JV,Jc,Ql,Je,Jd,Ja,Jf],[Q5,Je,Jd,Js,Kg,Ja,Jf],[Ks,0x8844884488448844,Jc,Je,Jd,Ja,Jf],[Ks,Q7,Jc,Je,Jd,Ja,Jf],[Ks,Jc,J6,Je,Jd,Ja,Jf],[Ks,Jc,Qm,Je,Jd,Ja,Jf],[Ks,Jc,Je,Jw,Jd,Ja,Jf],[Ks,Jc,Je,Jd,JW,Ja,Jf],[Ks,Jc,Je,Jd,0xf5faf5faf5faf5fa,Ja,Jf],[K2,Jc,Je,Jb,0xff5aff5aff5aff5a,Ja,Jf],[K2,Jc,Jb,Ji,Ja,Jf],[0x5fa05fa05fa05fa0,Jc,Je,Jd,Ja,Jf],[Jh,Kn,Je,Jd,Jb,Jf],[Jh,KD,Je,JE,Jb,Ja],[Jh,Kk,Jb,Ji,Ja,Jf],[Jh,Je,Jb,KK,VD,Ja,Jf],[Jh,Js,Ji,Jj,Ja,Jf],[J5,JP,Je,Jb,Ja,Jf],[J5,0xa0ff0000aaff0000,Je,Jd,Jb,Jf],[J5,Kj,Je,Jd,Jb,Jf],[KU,Jc,Jb,Ji,Ja,Jf],[JP,Jc,Je,KH,Jb,Ja],[JP,Jc,Je,Kg,Ja,Jf],[JD,Je,Jw,Jb,Ja,Jf],[KC,Jc,Je,Jd,Jb,Ja,Jf],[KC,Je,Jd,Jb,Ja,Jf],[QA,Je,Jd,Js,Kg,Ja,Jf],[Jc,0xaabf0000aabf0000,Je,Jd,Jb,Kg,Jf],[Jc,0xaabfaabf00000000,Je,Jd,Jb,Kg,Ja],[Jc,0xaaff000000000000,Kn,Je,Jd,Jb],[Jc,Kn,Je,JE,Jd,Jb],[Jc,Kn,Je,Jd,Jb,VH,Jf],[Jc,Kn,Jd,Jb,Ji,Jf],[Jc,Kj,Je,Jd,KH,Jb],[Jc,Ko,Ve,Je,Jd,Jb],[Jc,Ve,Je,Jd,Jb,Jf],[Jc,Ql,Je,Jd,Js,Ja,Jf],[Jc,Je,Vh,Jd,Js,Ja,Jf],[Jc,Je,Jw,Vo,Jb,Ja,Jf],[Jc,Je,Jw,Jd,Jz,Ja,Jf],[Jc,Je,Jw,0xfa5afa5afa5afa5a,Jb,Ja,Jf],[Jc,Je,Jw,0xfc5cfc5cfc5cfc5c,Jb,Ja,Jf],[Jc,Je,Jw,Jb,KV,Ja,Jf],[Jc,Je,Jw,Jb,Kg,Ja,Jf],[Jc,Je,Kl,Jb,JF,Ja,Jf],[Jc,Je,Vo,Jb,Ja,Jf],[Jc,Je,Jd,JF,Jz,Ja,Jf],[Jc,K6,Jd,Jb,Ji,Ja,Jf],[Jc,Kl,Jd,Jb,Ji,Ja,Jf],[Jc,Kl,Jb,Ji,Ja,Jf],[Jc,JE,Jd,Jb,Kv,Ji,Ja],[Jc,Jd,Jb,Vv,Ji,Ja,Jf],[Jc,Jd,Jb,Vw,Ji,Ja,Jf],[Jc,Jd,Jb,VC,Ji,Ja,Jf],[Jc,Jd,Vx,Ji,Ja,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 8) (nx := stop_x_5) (decHints stop_P 182 [0x55b054d5d050550f,0xd5ad20f54d05be5f,0x5303403202f02f05,0x3c0df0602b0df062,0x5b80830355b03b01,0x0970df54303585b0,0xa0df053b354970df,0x2cec02c4b305b04a,0x25208648085ad320,0x5a0df015c0df0605,0x8b51040f58b0631b,0xdf528a04b016040f,0xf4b0ca0df53805a0,0xc6d5d5b4545bca0d,0xb0ec2c8b04b3b4b2,0xbe0f53fec60540f8,0x0b5634b5ec53f358,0x06b06b32020202c0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 119 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[J0,Jc,Je,Jw,Jb,Ja,Jf],[0x002a002a002a002a,Jc,Je,Jd,Jb,Ja,Jf],[0x0050005000000000,Jk,Jc,Je,Jd,Jb,Ja,Jf],[JN,JB,Jc,Je,Jd,Jb,Ja,Jf],[JN,Jo,Jk,Jc,Jd,Jb,Ja,Jf],[JN,Jo,Jk,Jc,Jd,Ja,Jf],[JN,Jo,Jc,Jd,Jb,Ja,Jf],[JN,Jk,Jm,Jc,Je,Jb,Ja,Jf],[JN,Jk,Jh,Jc,Je,Jb,Ja,Jf],[JN,Jk,Jc,Je,Kf,Jb,Ja,Jf],[JN,Jk,Jc,Je,Jd,JF,Ja,Jf],[JN,Jk,Jc,Jd,Jb,Ji,Ja,Jf],[JN,JD,Jc,Je,Jd,Jb,Ja,Jf],[JN,JD,Je,Jd,Jb,Ja,Jf],[JN,Jc,Je,Jw,Jd,Jb,Ja,Jf],[JN,Jc,Je,Jd,Jb,Jz,Ja,Jf],[JN,Jc,Jd,Jb,Ji,Ja,Jf],[KY,Jk,Jc,Je,Jd,Jb,Ja,Jf],[KY,Jc,Je,Jd,Jb,Ja,Jf],[0x0050005050505050,Qd,Jc,Je,Jd,Jb,Ja,Jf],[QL,Jc,Je,Jd,Jb,Ja,Jf],[Qb,Jo,Jc,Jd,Jb,Ja,Jf],[Qb,Jk,Jc,Je,Jd,Jb,Ja,Jf],[Qb,Jc,Jd,Jb,Ji,Ja,Jf],[0x00a000a000000000,Jk,Jc,Je,Jd,Jb,Ja,Jf],[JB,Jg,Jt,Je,Jd,Jb,Ja,Jf],[JB,Jo,Jk,Jc,Jd,Jb,Ja,Jf],[JB,Jo,Jk,Jc,Jd,Ja,Jf],[JB,Jo,Jc,Jd,Jb,Ja,Jf],[JB,KM,Jc,Je,Jd,Jb,Ja,Jf],[JB,Jk,Jc,Je,Jw,Jb,Ja,Jf],[JB,Jk,Jc,Je,Jd,Jz,Ja,Jf],[JB,Jk,Jc,Jd,Jb,Ji,Ja,Jf],[JB,Jt,Jc,Je,Jd,Jb,Ja,Jf],[JB,Kx,Jc,Je,Jd,Jb,Ja,Jf],[JB,KT,Jc,Je,Jd,Ja,Jf],[JB,JD,Je,Jd,Jb,Ja,Jf],[JB,Jc,JX,Je,Jd,Jb,Ja,Jf],[JB,Jc,Je,Jw,Jd,Jb,Ja,Jf],[JB,Jc,Je,Jw,Jb,Ja,Jf],[JB,Jc,Je,Jd,Jb,KO,Ja,Jf],[JB,Jc,Je,Jd,Jb,JF,Ja,Jf],[JB,Jc,Je,Jd,Jz,Ja,Jf],[JB,Jc,Je,JW,Jb,Ja,Jf],[JB,Jc,Jd,Jb,Ji,Ja,Jf],[JB,JX,Je,Jd,Jb,Ja,Jf],[Qr,J5,Je,Jd,Jb,Ja,Jf],[Qr,Jc,Je,Jd,Jb,KK,Ja,Jf],[Qr,Jc,Je,Jd,Jb,Ja,Jf],[QN,Jk,Jc,Je,Jd,Jb,Ja,Jf],[QN,Jc,Je,Jd,Jb,Ja,Jf],[QO,Qd,Jc,Je,Jd,Jb,Ja,Jf],[QO,Jc,Je,Jd,Jb,Ja,Jf],[QP,Jk,Jc,Je,Jd,Jb,Ja,Jf],[QP,Jc,Je,Jd,Jb,Ja,Jf],[0x00a000a0f0f0f0f0,Jc,Je,Jd,Jb,Ja,Jf],[QQ,Jc,Je,Jd,Jb,KV,Ja,Jf],[QQ,Jc,Je,Jd,Jb,Ja,Jf],[KL,Jg,Jt,Je,Jd,Jb,Ja,Jf],[KL,Jo,Jc,Jd,Jb,Ja,Jf],[KL,Jk,Jc,Je,Jd,Jb,Ja,Jf],[KL,Jc,Je,Jw,Jd,Jb,Ja,Jf],[KL,Jc,Jd,Jb,Ji,Ja,Jf],[Jg,Jo,Jk,Jc,Jd,Ja,Jf],[Jg,Jo,JJ,Jc,Jd,Ja,Jf],[Jg,Jo,Jt,Jc,Jd,Jb,Ja,Jf],[Jg,Jo,Jt,Jd,Jb,Ja,Jf],[Jg,Jo,Jh,Jd,Jb,Ja,Jf],[Jg,Jo,Jc,Je,Jd,Js,Ja,Jf],[Jg,Jo,Jc,Jw,Jd,Jb,Ja,Jf],[Jg,Jo,Jc,Jd,Js,Ja,Jf],[Jg,KM,Jc,Je,Jd,Jb,Ja,Jf],[Jg,Jk,Jt,Je,Jd,Jb,Ja,Jf],[Jg,Jk,Jh,Je,Jd,Jb,Ja,Jf],[Jg,Jk,Jh,Je,Jb,Ja,Jf],[Jg,Jk,Jc,Je,Jw,Jb,Ja,Jf],[Jg,Jk,Jc,Je,Jd,Js,Ja,Jf],[Jg,Jk,Jc,Je,JW,Jb,Ja,Jf],[Jg,Qe,Jc,Je,Jd,Jb,Ja,Jf],[Jg,JJ,Jt,Je,Jd,Jb,Ja,Jf],[Jg,JJ,Jc,Je,JE,Jd,Jb,Ja],[Jg,JO,JV,Jc,Je,Jd,Ja,Jf],[Jg,JO,Jc,Je,Jw,Jb,Ja,Jf],[Jg,JO,Jc,Je,Jd,Js,Ja,Jf],[Jg,QX,Jc,Je,Jd,Jb,Ja,Jf],[Jg,J4,Jh,Je,Jb,Ja,Jf],[Jg,J4,Jc,Jd,Jb,Ji,Ja,Jf],[Jg,QZ,Jc,Je,Jd,Jb,Ja,Jf],[Jg,Qf,Jc,Je,Jd,Jb,Ja,Jf],[Jg,Jt,K1,Je,Jd,Jb,Ja,Jf],[Jg,Jt,Jh,Je,Jd,Jb,Ja,Jf],[Jg,Jt,Jh,Je,Jb,Ja,Jf],[Jg,Jt,JC,Je,Jd,Jb,Ja,Jf],[Jg,Jt,Jc,Jd,Jb,Ji,Ja,Jf],[Jg,Jt,Kt,Je,Jd,Jb,Ja,Jf],[Jg,Jt,Je,Jw,Jd,Jb,Ja,Jf],[Jg,Jt,Je,Jd,Jb,JF,Ja,Jf],[Jg,Jt,Je,Jd,Jb,KA,Ja,Jf],[Jg,Jt,Jd,Jb,Ji,Ja,Jf],[Jg,J9,Jc,Je,Jd,Jb,Ja,Jf],[Jg,K1,Jc,Je,Jd,Jb,Ja,Jf],[Jg,K1,Je,Jd,Jb,Ja,Jf],[Jg,JV,Jc,J6,Je,Jd,Ja,Jf],[Jg,JV,Jc,Qm,Je,Jd,Ja,Jf],[Jg,JV,Jc,Je,Jw,Jd,Ja,Jf],[Jg,JV,Jc,Je,Jd,JW,Ja,Jf],[Jg,Qt,Je,Jd,Jb,Ja,Jf],[Jg,JL,Jc,Je,JE,Jd,Jb,Ja],[Jg,Ks,Jc,Je,Jd,Ja,Jf],[Jg,KT,Jh,Je,Jd,Ja,Jf],[Jg,Jh,Je,Jw,Jd,Jb,Ja,Jf],[Jg,Jh,Je,Jw,Jb,Ja,Jf],[Jg,Jh,Je,JE,Jb,Ja,Jf],[Jg,Jh,Je,Jd,Jz,Ja,Jf],[Jg,Jh,Je,Jd,Js,Ja,Jf],[Jg,Jh,Je,JW,Jb,Ja,Jf],[Jg,Jh,Je,Kp,Jb,Ja,Jf],[Jg,Jh,Je,Jb,Jj,Ja,Jf],[Jg,Jh,Jd,Jb,Ji,Ja,Jf],[Jg,J5,Je,Jd,Jb,Ja,Jf],[Jg,Qz,Je,Jd,Jb,Ja,Jf],[Jg,KB,Je,Jd,Jb,Ja,Jf],[Jg,JD,Je,Jd,Jb,Ja,Jf],[Jg,Kd,Je,Jd,Jb,Ja,Jf],[Jg,Jc,Kt,Je,Jd,Jb,Ja,Jf],[Jg,Jc,J6,Je,Jw,Jb,Ja,Jf],[Jg,Jc,J6,Je,Jd,Js,Ja,Jf],[Jg,Jc,Ql,Je,Jd,Jb,Ja,Jf],[Jg,Jc,Qm,Je,Jd,Js,Ja,Jf],[Jg,Jc,KE,Je,Jd,Jb,KA,Ja],[Jg,Jc,Je,0xcceeccee00aa00aa,Jd,Jb,Ja,Jf],[Jg,Jc,Je,Vn,Jd,Jb,Ja,Jf],[Jg,Jc,Je,Jw,Jd,Js,Ja,Jf],[Jg,Jc,Je,Jw,Jb,Jj,Ja,Jf],[Jg,Jc,Je,Kl,Jd,Jb,Ja,Jf],[Jg,Jc,Je,Kl,Jb,Ja,Jf],[Jg,Jc,Je,JE,Jd,Jb,KA,Ja],[Jg,Jc,Je,Jd,JW,Js,Ja,Jf],[Jg,Jc,Je,Jd,KH,Jb,Ja],[Jg,Jc,Je,Jd,Vr,Jb,Ja,Jf],[Jg,Jc,Je,Jd,Jb,KV,Ja,Jf],[Jg,Jc,Je,Jd,Jb,KO,Ja,Jf],[Jg,Jc,Je,Jd,Jb,KK,Ja,Jf],[Jg,Jc,Je,Jd,Jb,JF,Ja,Jf],[Jg,Jc,Je,Jd,Jb,Kg,Ja,Jf],[Jg,Jc,Je,Jd,Jb,QH,Ja,Jf],[Jg,Jc,Je,Jd,Jb,0xfff5fff500000000,Ja],[Jg,Jc,Je,Jd,JZ,Ja,Jf],[Jg,Jc,Je,Jd,QG,Ja,Jf],[Jg,Jc,Je,Jd,Jz,Ja,Jf],[Jg,Jc,Je,Jd,KP,Ja,Jf],[Jg,Jc,Je,Jd,Js,Jj,Ja,Jf],[Jg,Jc,Je,0xf0faf0faf0f0f0f0,Jb,Ja,Jf],[Jg,Jc,Jw,Jd,Jb,Ji,Ja,Jf],[Jg,Jc,JE,Jd,Jb,Ji,Ja,Jf],[Jg,Jc,Jd,JW,Jb,Ji,Ja,Jf],[Jg,Jc,Jd,Kp,Jb,Ji,Ja,Jf],[Jg,Jc,Jd,Js,Ji,Ja,Jf],[Jg,JX,Je,Jd,Jb,Ja,Jf],[Jg,KD,Je,Jd,Jb,Ja,Jf],[Jg,Vd,Je,Jd,Jb,Ja,Jf],[Jg,Kk,Je,Jd,Jb,Ja,Jf],[Qs,Jt,Je,Jd,Jb,Ja,Jf],[Qs,Jh,Je,Jd,Jb,Ja,Jf],[0x00ae00ae00ae00ae,Jc,Je,Jd,Jb,Ja,Jf],[0x00af00af00000000,Jc,Je,Jd,Jb,JF,Ja,Jf],[KZ,Jc,Je,Jd,Jb,Ja,Jf],[KZ,Kk,Je,Jd,Jb,Ja,Jf],[Jo,Jk,Jh,Jc,Jb,Ja,Jf],[Jo,Jk,Jh,Jc,Ja,Jf],[Jo,Jk,JD,Jc,Jd,Ja,Jf],[Jo,Jk,Jc,JX,Jd,Ja,Jf],[Jo,Jk,Jc,Jd,Js,Ja,Jf],[Jo,JJ,JC,Jc,Jd,Jb,Ja],[Jo,Jt,Jh,Jc,Jb,Ja,Jf],[Jo,Jt,Jc,Jd,Jb,JF,Ja,Jf],[Jo,Jt,Jd,Jb,Js,Ja,Jf],[Jo,JL,JC,Jc,Jd,Jb,Ja],[Jo,Jh,Jd,Jb,Js,Ja,Jf],[Jo,KB,Jc,Jd,Jb,Ja,Jf],[Jo,JD,Jc,Jd,Jb,Ja,Jf],[Jo,Jc,JX,Jd,Jb,Ja,Jf],[Jo,Jc,KD,Jd,Jb,Ja,Jf],[Jo,Jc,Jw,Jd,Jb,Ja,Jf],[Jo,Jc,Kf,Jd,Jb,Ja,Jf],[Jo,Jc,Jd,Jb,JF,Ja,Jf],[Jo,Jc,Jd,Jb,KA,Ja,Jf],[Jo,Jc,Jd,Jb,Kv,Ja,Jf],[Jo,Jc,Jd,Jb,Jz,Ja,Jf],[Jo,Jc,Jd,Jb,K9,Ja,Jf],[Jo,Jc,Jd,Jb,KP,Ja,Jf],[0x00ea00ea00ea00ea,Jc,Je,Jd,Jb,Ja,Jf],[0x00ee00ee00aa00aa,Jc,Je,Jd,Jb,Ja,Jf],[KM,Jk,Jh,Jc,Je,Jb,Ja,Jf],[KM,Jh,Jc,Je,Jb,Ja,Jf],[KM,Jc,Jd,Jb,Ji,Ja,Jf],[Jk,JJ,JC,Jc,Je,Jd,Jb,Ja],[Jk,Jm,Jc,Jb,Ji,Ja,Jf],[Jk,0x0afa0afa0afa0afa,Jc,Je,Jb,Ja,Jf],[Jk,Jt,Jh,Jc,Je,Jb,Ja,Jf],[Jk,Jt,Jc,QB,Je,Jd,Ja,Jf],[Jk,Jt,Jc,Je,Jd,JF,Ja,Jf],[Jk,Jt,Jc,Jd,Jb,Ji,Ja,Jf],[Jk,Jt,Je,Jd,Jb,Js,Ja,Jf],[Jk,JL,JC,Jc,Je,Jd,Jb,Ja],[Jk,JL,Jc,Jd,Jb,Ji,Ja,Jf],[Jk,KT,Jh,Jc,Je,Jd,Ja,Jf],[Jk,KT,Jh,Jc,Je,Ja,Jf],[Jk,Jh,JP,Jc,Je,Jb,Ja,Jf],[Jk,Jh,JD,Je,Jb,Ja,Jf],[Jk,Jh,Jc,JX,Je,Jb,Ja,Jf],[Jk,Jh,Jc,Je,Jd,Jz,Ja,Jf],[Jk,Jh,Jc,Je,Jb,KO,Ja,Jf],[Jk,Jh,Jc,Je,Jz,Ja,Jf],[Jk,Jh,Jc,Jd,Jb,Ji,Ja,Jf],[Jk,Jh,Jc,Jb,Ji,Ja,Jf],[Jk,Jh,JX,Je,Jb,Ja,Jf],[Jk,Jh,Je,Jd,Jb,Js,Ja,Jf],[Jk,Jh,Je,Jb,Js,Ja,Jf],[Jk,Qj,Jc,Je,Jb,Ja,Jf],[Jk,JC,Jc,Jd,Jb,Ji,Ja,Jf],[Jk,Jc,Je,K5,Jb,Ja,Jf],[Jk,Jc,Je,Jw,Jd,Jb,Ja,Jf],[Jk,Jc,Je,Jw,Jb,Ja,Jf],[Jk,Jc,Je,Kf,Jd,Jb,Ja,Jf],[Jk,Jc,Je,Kf,Jb,Ja,Jf],[Jk,Jc,Je,Jd,Jb,JF,Ja,Jf],[Jk,Jc,Je,Jd,Jb,KA,Ja,Jf],[Jk,Jc,Je,Jd,Jb,Kv,Ja,Jf],[Jk,Jc,Je,Jd,Jb,0xff5fff5f00000000,Ja,Jf],[Jk,Jc,Je,Jd,Jb,Jz,Ja,Jf],[Jk,Jc,Je,Jd,Jb,K9,Ja,Jf],[Jk,Jc,Je,Jd,Jb,KP,Ja,Jf],[Jk,Jc,Je,Jd,Jb,0xffafffaf00000000,Ja,Jf],[Jk,Jc,Je,Jd,Jb,VB,Ja,Jf],[Jk,Jc,Je,Jd,JF,Ja,Jf],[Jk,Jc,Je,Jd,Jz,Ja,Jf],[Qd,Jh,Jc,Je,Jb,Ja,Jf],[Qe,Jh,Jc,Je,Jb,Ja,Jf],[Qe,Jc,Jd,Jb,Ji,Ja,Jf],[JJ,Jt,Jc,Jd,Jb,Ji,Ja,Jf],[JJ,J9,Jc,Je,Jd,Jb,Ja],[JJ,Jh,Jc,Je,JE,Jb,Ja],[JJ,KU,Jc,Je,Jb,Ja,Jf],[JJ,JC,Jc,Jd,Jb,Ji,Ja],[JJ,Jc,Kn,Je,Jd,Jb,Jf],[JJ,Jc,Je,Jw,Jd,Jb,Ja,Jf],[JJ,Jc,Je,Jd,Jb,JF,Ja,Jf],[JJ,Jc,JE,Jd,Jb,Ji,Ja],[Jm,Jt,JH,Je,Jb,Ja,Jf],[Jm,Jt,Jc,Jb,Ji,Ja,Jf],[Jm,Kx,Jc,Je,Jb,Ja,Jf],[Jm,JP,Jc,Je,Jb,Ja,Jf],[Jm,Jc,Kj,Je,Jd,Jb,Jf],[Jm,Jc,Ko,Je,Jd,Jb,Ja],[Jm,Jc,Je,Jw,Jb,Ja,Jf],[Jm,Jc,Je,Jb,JF,Ja,Jf],[0x0aaa0aaa0a0a0a0a,Jc,Je,Jd,Jb,Ja,Jf],[K0,Jt,Jc,Je,Jd,Jb,Ja,Jf],[K0,Jt,Je,Jd,Jb,Ja,Jf],[K0,Jh,Je,Jd,Jb,Ja,Jf],[K0,Jc,Je,Jw,Jd,Jb,Ja,Jf],[JO,JP,Jc,Je,Jb,Ja,Jf],[JO,JH,Jc,Je,Jd,Js,Ja,Jf],[JO,Jc,Kj,Je,Jd,Jb,Jf],[JO,Jc,Ko,Je,Jd,Jb,Ja],[JO,Jc,Je,Jw,Jb,Ja,Jf],[QX,Jc,Je,Jd,Jb,Ja,Jf],[J4,Jh,Jc,Jb,Ji,Ja,Jf],[J4,Jh,Je,Jb,Js,Ja,Jf],[J4,JP,Jc,Je,Jb,Ja,Jf],[J4,Jc,Kj,Je,Jd,Jb,Jf],[J4,Jc,Je,Kf,Jb,Ja,Jf],[J4,Jc,Jd,Jb,Js,Ji,Ja,Jf],[QZ,Jc,Je,Jw,Jd,Jb,Ja,Jf],[Qf,Jc,Je,Jd,Jb,Ja,Jf],[0x3f2a3f2a3f2a3f2a,Jc,Je,Jd,Jb,Ja,Jf],[0x44004400cccccccc,Jc,Ko,Je,Jd,Jb,Ja],[0x4c0c4c0c4c0c4c0c,JP,Jc,Je,Jb,Ja,Jf],[Q3,Jc,Ko,Je,Jd,Jb,Ja],[Q3,Jc,Je,Jd,Jb,Ja,Jf],[Q4,Jc,Jd,Jb,Ji,Ja,Jf],[Jt,Kx,Jc,Je,Jd,Jb,Ja,Jf],[Jt,K1,Je,Jd,Jb,Ja,Jf],[Jt,Jh,Jc,Jd,Jb,Ji,Ja,Jf],[Jt,Jh,Jc,Jb,Ji,Ja,Jf],[Jt,KB,Je,Jd,Jb,Ja,Jf],[Jt,JD,Jc,Je,Jd,Jb,Ja,Jf],[Jt,JD,Je,Jd,Jb,Ja,Jf],[Jt,JC,Jc,Jd,Jb,Ji,Ja,Jf],[Jt,Jc,Kt,Jd,Jb,Ji,Ja,Jf],[Jt,Jc,Je,J1,Jd,JF,Ja,Jf],[Jt,Jc,Je,K5,Jb,Ja,Jf],[Jt,Jc,Je,Jw,Jd,Jb,Ja,Jf],[Jt,Jc,Je,Jd,Jb,Jz,Ja,Jf],[Jt,Jc,Jd,Jb,JF,Ji,Ja,Jf],[Jt,Jd,Jb,Js,Ji,Ja,Jf],[J9,JL,Jc,Je,Jd,Jb,Ja],[J9,Jh,Jc,Je,Jb,Ja,Jf],[J9,JH,Jc,Je,Jd,Jb,Ja,Jf],[J9,JC,Jc,Jd,Jb,Ji,Ja,Jf],[J9,Jc,Je,J1,Jb,Ja,Jf],[J9,Jc,Jd,Jb,Ji,Ja,Jf],[0x50f050f000f000f0,JL,Jc,Je,Jd,Jb,Ja,Jf],[0x50f050f050505050,Jc,Je,Jd,Jb,Ja,Jf],[Kx,JL,Jc,Je,Jd,Jb,Ja,Jf],[Kx,Jh,Jc,Je,Jd,Jb,Ja,Jf],[Kx,Jh,Jc,Je,Jb,Ja,Jf],[Kx,JC,Jc,Je,Jd,Jb,Ja,Jf],[K1,Jc,Je,Jd,Jb,Ja,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 119) (nx := stop_x_6) (decHints stop_P 1987 [0x020f3e9fb2f2015f,0x520320b313430f32,0x5d524d82b5204d58,0xb40f6d54d8dbf1d8,0xdbf2db058dbf8ad2,0x85266fdbf2bdb4b8,0x5d60614f5ad06bd5,0xcf8524f0e0f614f5,0xbe0f099f553f6d0f,0x5602f040f5be5f55,0xf4b2b4b04b50fd2f,0xf84b84b6b04ba80d,0xb8b085805202a80d,0x7b8268507b08f0f7,0x4db01db80b83863f,0x14b85087cf8db4b0,0x525b6f86b06b06b0,0x73f584d20582b27d,0xf04d83f52ebf04f2,0xebf023202ebf02eb,0x3f001fa6f5256830,0x2552f2b046fa6f57,0x132b0407f072f2b5,0xf583ffcf30317f50,0xd2f528323217f0c2,0x3e9f20131c2f0eb0,0x2c0f03c0feb02b32,0xb646f01f99f5e8f3,0xf832325250632325,0xf01b0df020252509,0x6206130362561b0d,0xb200b0620605b232,0x2532320202567f80,0x0332f2010257ba3f,0x020f2525b6f8326b,0x8db2326bf9f87f01,0x295db52904f93f24,0x0292040202960f20,0x60dfdb51db0db592,0x560df20db2b02b25,0x3202023102560df2,0xb0280f014303260f,0xdb0db0480f0493fd,0x1024240420768309,0x0f32032040531410,0x207202b06893f016,0x06101034f2056820,0x023a0df02629f202,0x62070f144f03a0df,0x1702b7d1b0602502,0x01b4b057b530377b,0x1f60df14b5065025,0xb49f25f60df213f0,0x41f5b55b75707020,0xb1564f51fe6f0c6f,0xe6f405eb0df2b277,0xb23032b3051f64f3,0xf020260230323202,0x307d34a0df024a0d,0x3032323032323036,0x1043032020310141,0x4320358f013f0310,0x3535132324132325,0xb32324135317f501,0x0b4fe5fb4f010261,0x20f20201062b0101,0xf320f26ba3f0200b,0x2560101a3f30b320,0x284250667f206323,0x02d4f87062502620,0x230202700b1bc027,0x0eb324b46132a023,0x0617b0d1f7d31c2f,0xb16b102b01323206,0x34b482b02b082b06,0x57b505b47652b94b,0xdf213f02615ec11f,0xf0272ab0df7254b0,0xb607b286ab0df270,0xf727360461324162,0x2ea0df210f62ea0d,0xcf725267b331df05,0x8cf2b3f7521f2028,0x3f7521f2728cf725,0x0a05db404018cf2c,0xd3f0a0a160ff3f34,0x2fadf8fe3f040ad9,0x0f6d5b1ba1a1a1a1,0x12f5b055b1b40254,0xfe3f5b883f53b5b5,0xf05085b55b3b95f8,0x81d084f3f8080231,0xb031013130401989,0x4db014b42db0db3d,0x90df1d90dfdb2808,0x0db1b8f4131314bd,0x01b303831f3f0804,0x3531b01b3531b31b,0xb3bdb53b3031b31f,0xb03b5b55b15455bd,0x2fec010ccf3b0ecd,0xb02b80f022b2ec52,0xfbf04f2b2fbf02f2,0x1d383808fbf2fbf0,0x0dfdb20db0210f30,0x6ba60df2a60df2a6,0x02027cf047cf0202,0xf0b70df0b70dfdb2,0x086b303808ebb70d,0x0383808f1f07cf38,0xf90df62fa0df7273,0x629a0df727fa0df2,0x676165159a0df2bc,0xb06b54b0608b0160,0xafb0df0a05156b56,0xbd626bd1060a50a0,0x84051424f05c0f2b,0xdcf580104b04b106,0x186f563033b01050,0x12f31b03205bd3f0,0x042f6584e3f66f06,0x2b38380276f086f1,0xf031054b404152f5,0xf56f5b7313a5f0a5,0x748f8f5b3b55b276,0x5743031f3f080380,0x1f0f500b0df108b0,0x02658a0df105b610,0x2b2160df20217f05,0x07160df96f04f2b2,0xf2651d3803808058,0x509f265260652b24,0x7b806052f8052606,0x042f835867b65080,0xb0df96fbd262b565,0x6c0df8010808050d,0xa370373131413574,0xf90df14b101a04b0,0xb0b7b56b056b04ba,0x16184f03119f0607,0x08b5d0f04b656060,0x654b616b19f30406,0x46b5626050620685,0x31b32071b6b106b5,0x05a4b0314b174f4b,0x60a4f5b0f33b75b6,0x08bc9f0b5f32c373,0xf3d9f23533b0b38c,0x30b0236023032020,0x2b07b285058b0201,0x01303203241bb0df,0x06034f43b4506502,0xf20454506048b45b,0x2fc0590df67f031d,0x25b0df07202590df,0x0acd01015b0df2fc,0x06a5a2a0df02a0df,0x653b81f675620678,0x8565b2c82f675b3b,0x0f5204b04b606067,0x23b0df0725220f62,0x03b0df244f529f20,0x0406b8c3b038330f,0xf7b408b4043b4506,0xdf7b453b00b50b57,0x7f4b14b0b3b04a21,0x752506bdb6b06b09,0x0312b90f5b7b1b5b,0x58b516563134b04b,0x15b15b1b5b052026,0xb01600b6260616b0,0x090f7d80d2f20608,0x84b2b54b02b4b04b,0x250df84b2b4b1010,0xf7b0250df1250df1,0x23131360131a0f62,0x0ba0f050b101abf0,0x4f0a3631038b00b0,0xbf01780dfabff0fe,0xdf19f13abf0a0f1a,0x06565651b021b780,0x3531b035172f5101,0xb1b5b65055b1b051,5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[0x50ff50ff50505050,Jc,Je,Jd,Jb,Ja,Jf],[JV,J5,Je,Jd,Jb,Ja,Jf],[JV,Jc,Je,Jd,KH,Jb,Ja],[JV,Jc,Je,Jd,Kg,Ja,Jf],[Q5,Jc,Je,Jd,Jb,Kg,Ja,Jf],[Qt,Jc,Jd,Jb,Ji,Ja,Jf],[JL,Jh,Jc,Je,JE,Jb,Ja],[JL,JH,Jc,Je,JE,Jd,Jb,Ja],[JL,JD,Je,Jd,Jb,Ja,Jf],[JL,JC,Jc,Jd,Jb,Ji,Ja],[JL,Jc,Je,K6,Jd,Jb,Ja,Jf],[JL,Jc,Je,Jw,Jd,Jb,Ja,Jf],[JL,Jc,JE,Jd,Jb,Ji,Ja],[Ks,Jc,Je,Jd,Ja,Jf],[0x55f555f500f000f0,Jc,Je,Jd,Jb,Ja,Jf],[K2,Jh,Jc,Je,Jb,Ja,Jf],[K2,Jc,Je,Jb,Ja,Jf],[0x5d0c5d0c5d0c5d0c,Jc,Je,Jd,Jb,Ja,Jf],[0x5f005f0055005500,J5,Je,Jd,Jb,Ja,Jf],[KT,Jh,Jc,Jd,Ji,Ja,Jf],[Qv,Jh,Je,Jd,Jb,Ja,Jf],[Qv,Jc,Je,Jd,Jb,Ja,Jf],[Qv,Je,Jd,Jb,Js,Ja,Jf],[0x5f0f5f0f00000000,JP,Jc,Je,Jb,Ja,Jf],[0x5f0f5f0f55005500,Jc,Je,Jd,Jb,Ja,Jf],[0x5f505f505f505f50,Jh,Jc,Je,Jb,Ja,Jf],[Qi,Jh,Jc,Je,JE,Jb,Ja],[Qi,Jc,Jd,Jb,Ji,Ja,Jf],[0x80c080c080c080c0,JP,Jc,Je,Jb,Ja,Jf],[Kh,JP,Jc,Je,Jb,Ja,Jf],[Kh,JH,Je,Jd,Js,Ja,Jf],[Kh,Jc,Kj,Je,Jd,Jb,Jf],[Kh,Jc,Ko,Je,Jd,Jb,Ja],[Q6,Jc,Je,Jd,Jz,Ja,Jf],[0xa000a000a0a0a0a0,Jc,Je,Jd,Jb,Ja,Jf],[0xa000a000aa00aa00,J5,Je,Jd,Jb,Ja,Jf],[0xa000a000aaaaaaaa,Jc,Je,Jd,Jb,Ja,Jf],[0xa000a000f0f0f0f0,Jc,Je,Jd,Jb,Ja,Jf],[Qw,Jc,Jd,Jb,Ji,Ja,Jf],[Jh,JP,Jc,Je,Jd,Jb,Ja,Jf],[Jh,JP,Jc,Je,Jb,Ja,Jf],[Jh,0xa0ff0000a0ff0000,Jc,Je,Jd,Jb,Jf],[Jh,0xa0ffa0ff00000000,Jc,Je,Jd,Jb,Ja],[Jh,KB,Je,Jd,Jb,Ja,Jf],[Jh,JD,Je,Jd,Jb,Ja,Jf],[Jh,Jc,Kj,Je,Jd,Jb,Jf],[Jh,Jc,Ko,Je,Jd,Jb,Ja],[Jh,Jc,Kt,Je,Jb,Ja,Jf],[Jh,Jc,0xafafafafa0a0a0a0,Je,Jb,Ja,Jf],[Jh,Jc,Je,Jw,Jd,Jb,Ja,Jf],[Jh,Jc,Je,Jw,Jb,Ja,Jf],[Jh,Jc,Je,Jd,Jb,JF,Ja,Jf],[Jh,Jc,Je,Jb,KO,Ja,Jf],[Jh,Jc,Je,Jb,KK,Ja,Jf],[Jh,Jc,Je,Jb,JF,Ja,Jf],[Jh,Jc,JE,Jb,Ji,Ja,Jf],[Jh,Jc,Jd,Jz,Ji,Ja,Jf],[Jh,Jc,Kp,Jb,Ji,Ja,Jf],[Jh,Jc,Jb,Ji,Jj,Ja,Jf],[Jh,JX,Je,Jd,Jb,Ja,Jf],[Jh,KD,Je,Jd,Jb,Ja,Jf],[Jh,Kk,Je,Jb,Ja,Jf],[Jh,Je,JE,Jb,Js,Ja,Jf],[Jh,Je,Jd,Vs,Jb,Ja,Jf],[Jh,Je,Jd,Jb,VA,Ja,Jf],[Jh,Je,Jb,Js,Jj,Ja,Jf],[Jh,Jd,Jb,Js,Ji,Ja,Jf],[J5,JH,Je,Jd,Jb,Ja,Jf],[J5,Jc,Jd,Jb,Ji,Ja,Jf],[J5,Je,Jd,Jb,Vy,Ja,Jf],[J5,Je,Jd,Jb,Js,Ja,Jf],[J5,Jd,Jb,Ji,Ja,Jf],[Qj,Jc,Jd,Jb,Ji,Ja,Jf],[0xa0f0a0f000000000,JP,Jc,Je,Jb,Ja,Jf],[0xa0f0a0f000f000f0,JC,Jc,Je,Jd,Jb,Ja,Jf],[KU,Jc,Je,Jd,Jb,Ja,Jf],[KU,Jc,Je,Jb,Ja,Jf],[JP,JC,Jc,Je,Jd,Jb,Ja,Jf],[JP,JC,Jc,Je,Jb,Ja,Jf],[JP,Jc,J6,Je,Jb,Ja,Jf],[JP,Jc,KE,Je,Jb,Ja,Jf],[JP,Jc,Je,JE,Jb,Ja,Jf],[0xa0ffa0ffa0a0a0a0,Jc,Je,Jd,Jb,Ja,Jf],[Qz,Je,Jd,Jb,Js,Ja,Jf],[JH,Jc,Kt,Je,Jd,Jb,Ja,Jf],[JH,Jc,J6,Je,Jd,Js,Ja,Jf],[JH,Jc,Je,Jd,KH,Jb,Ja],[JH,Jc,Je,Jd,JZ,Ja,Jf],[JH,Jc,Je,Jd,QG,Ja,Jf],[JH,Jc,Je,Jd,Jz,Ja,Jf],[JH,Jc,Je,Jd,KP,Ja,Jf],[JH,Kk,Je,Jd,Jb,Ja,Jf],[KB,Jc,Jd,Jb,Ji,Ja,Jf],[KB,Je,Jd,Jb,Js,Ja,Jf],[0xaa08aa08aa08aa08,Jc,Je,Jd,Jb,Ja,Jf],[0xaa0aaa0a0a0a0a0a,Jc,Je,Jd,Jb,Ja,Jf],[0xaa0aaa0aaa00aa00,Jc,Je,Jd,Jb,Ja,Jf],[JD,JC,Je,Jd,Jb,Ja,Jf],[JD,Jc,Jd,Jb,Ji,Ja,Jf],[JD,Je,Jd,Jb,Js,Ja,Jf],[0xaa0aaa0aaaaaaaaa,Jc,Je,Jd,Jb,Ja,Jf],[QA,Jc,Je,Jd,Jb,Kg,Ja,Jf],[QA,Jc,Je,Jd,Jb,Ja,Jf],[0xaa88aa88aa00aa00,Jc,Je,Jd,Jb,Ja,Jf],[Kd,Jc,Jd,Jb,Ji,Ja,Jf],[Kd,Je,Jd,Jb,Js,Ja,Jf],[JC,Jc,0xaaff000000ff0000,Je,Jd,Jb,Jf],[JC,Jc,Kj,Je,Jd,Jb,Jf],[JC,Jc,Je,Jw,Jd,Jb,Ja,Jf],[JC,Jc,Je,Jd,Jb,JF,Ja,Jf],[JC,Jc,Je,Jd,Jb,Kv,Ja],[JC,JX,Je,Jd,Jb,Ja,Jf],[Jc,0xaafaaafa00f000f0,Je,Jd,Jb,Ja,Jf],[Jc,JX,Jd,Jb,Ji,Ja,Jf],[Jc,Kn,Je,Jd,Jb,Jf],[Jc,Kj,J6,Je,Jd,Jb,Jf],[Jc,Kj,KE,Je,Jd,Jb,Jf],[Jc,Kj,Je,JE,Jd,Jb,Jf],[Jc,Ko,J6,Je,Jd,Jb,Ja],[Jc,Ko,Je,Jd,0xfafffafff0f0f0f0,Jb,Ja],[Jc,KD,Je,JE,Jd,Jb,Ja],[Jc,KD,Jd,Jb,Ji,Ja,Jf],[Jc,0xae0cae0cae0cae0c,Je,Jd,Jb,Ja,Jf],[Jc,QB,Kt,Je,Jd,Jb,Ja,Jf],[Jc,0xaf0faf0faa00aa00,Je,Jd,Jb,Ja,Jf],[Jc,Kt,Je,Jd,Jb,JF,Ja,Jf],[Jc,Kt,Jd,Jb,Ji,Ja,Jf],[Jc,Kk,Jd,Jb,Ji,Ja,Jf],[Jc,J6,Je,Jw,Jb,Ja,Jf],[Jc,Ql,Je,Jd,Jb,Ja,Jf],[Jc,Je,0xd5c0d5c0d5c0d5c0,Jd,Jb,Ja,Jf],[Jc,Je,Vh,Jd,Jb,Ja,Jf],[Jc,Je,J1,Jd,JF,Ja,Jf],[Jc,Je,J1,Jd,Jz,Ja,Jf],[Jc,Je,Vn,Jw,Jd,Jb,Ja,Jf],[Jc,Je,0xf050f05050505050,Jd,Jb,Ja,Jf],[Jc,Je,K6,Jd,Jb,Kv,Ja,Jf],[Jc,Je,K6,Jd,Jb,Ja,Jf],[Jc,Je,Jw,Jd,Jb,JF,Ja,Jf],[Jc,Je,Jw,Jd,Jb,KA,Ja,Jf],[Jc,Je,Jw,Jd,Jb,Js,Ja,Jf],[Jc,Je,Jw,Jb,Jj,Ja,Jf],[Jc,Je,Kl,Jd,Jb,Ja,Jf],[Jc,Je,Kl,Jb,Ja,Jf],[Jc,Je,0xf0a0f0a0a0a0a0a0,Jd,Jb,Ja,Jf],[Jc,Je,0xf0a0f0a0f000f000,Jd,Jb,Ja,Jf],[Jc,Je,Kf,JE,Jb,Ja,Jf],[Jc,Je,Kf,Jb,Jj,Ja,Jf],[Jc,Je,0xf0a0f0a0f0f0f0f0,Jd,Jb,Ja,Jf],[Jc,Je,0xf0a0f0a0ffaaffaa,Jd,Jb,Ja,Jf],[Jc,Je,JE,Jd,Jb,Kv,Ja],[Jc,Je,Jd,0xf0f5f0f500000000,Jb,Js,Ja],[Jc,Je,Jd,0xf3a2f3a2f3a2f3a2,Jb,Ja,Jf],[Jc,Je,Jd,0xf555f555f000f000,Jb,Ja,Jf],[Jc,Je,Jd,0xf5a0f5a0f5a0f5a0,Jb,Ja,Jf],[Jc,Je,Jd,KH,Jb,Js,Ja],[Jc,Je,Jd,Vr,Jb,Ja,Jf],[Jc,Je,Jd,0xfaaafaaaf000f000,Jb,Ja,Jf],[Jc,Je,Jd,Jb,KV,Js,Ja,Jf],[Jc,Je,Jd,Jb,KV,0xffaeffaeffaeffae,Ja,Jf],[Jc,Je,Jd,Jb,KK,Js,Ja,Jf],[Jc,Je,Jd,Jb,KK,VD,Ja,Jf],[Jc,Je,Jd,Jb,0xff22ff22ffaaffaa,Ja,Jf],[Jc,Je,Jd,Jb,0xff2aff2aff2aff2a,Ja,Jf],[Jc,Je,Jd,Jb,0xff50ff5000000000,JF,Ja,Jf],[Jc,Je,Jd,Jb,0xff50ff5050505050,Ja,Jf],[Jc,Je,Jd,Jb,Vv,Ja,Jf],[Jc,Je,Jd,Jb,Vw,Ja,Jf],[Jc,Je,Jd,Jb,0xff5fff5fff00ff00,Ja,Jf],[Jc,Je,Jd,Jb,0xffa0ffa0a0a0a0a0,Ja,Jf],[Jc,Je,Jd,Jb,Vx,Ja,Jf],[Jc,Je,Jd,Jb,Vy,Ja,Jf],[Jc,Je,Jd,Jb,0xffa0ffa0fff0fff0,Ja,Jf],[Jc,Je,Jd,Jb,0xffa2ffa2ffa2ffa2,Ja,Jf],[Jc,Je,Jd,Jb,Js,Kg,Ja,Jf],[Jc,Je,Jd,Jb,Js,QH,Ja,Jf],[Jc,Je,Jd,Jb,VC,Ja,Jf],[Jc,Je,Jd,Js,Kg,Ja,Jf],[Jc,K5,Jd,Jb,Ji,Ja,Jf],[Jc,Jw,Jd,Jb,Ji,Ja,Jf],[Jc,Kf,Jd,Jb,Ji,Ja,Jf],[Jc,JE,Jd,Jb,Js,Ji,Ja,Jf],[Jc,Jd,KH,Jb,Ji,Ja],[Jc,Jd,Jb,JZ,Ji,Ja,Jf],[Jc,Jd,Jb,KO,Ji,Ja,Jf],[Jc,Jd,Jb,KK,Ji,Ja,Jf],[Jc,Jd,Jb,JF,Ji,Ja,Jf],[Jc,Jd,Jb,KA,Ji,Ja,Jf],[Jc,Jd,Jb,Kv,Ji,Ja,Jf],[Jc,Jd,Jb,Jz,Ji,Ja,Jf],[Jc,Jd,Jb,K9,Ji,Ja,Jf],[Jc,Jd,Jb,KP,Ji,Ja,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 119) (nx := stop_x_6) (decHints stop_P 1540 [0xbb1f6565601b315f,0xf30b3182f3a81f53,0x00b31a4f5b3b180d,0x2f3b414c5f4c9f3a,0x80df145454041b49,0xf54f27f1a2f403b5,0x101a4b2b014b3b30,0x0601601a4b1a4b2b,0x53f80df521b6b026,0x20216ba0f31f80df,0x6b06b01a1f6b1310,0xf7059ff6f3d6f401,0xb39606460634f441,0xf013131315b1b5b1,0x06a074fa71a36f69,0xf53bb1f045b3b454,0xf0eb30b3179f3a81,0x32cf05032cf2b02c,0x033b5b75133b3030,0x3605b750b31373b3,0x3b481f675b036707,0x15bb0f3b85bb0f65,0x16013131313265b6,0xb06046b16b016060,0x044b504543b92f43,0x33b042c02c364737,0x3e5f07f72f0eb33b,0x3531bb1f3035361b,0x00b00b51b036531b,0x406563206b405f01,0x62c43703b605033b,0x3b30363b40502c30,0x0136031b3610b350,0x73062c4303131b35,0x01030370363b4030,0xa0a0a01a0161067b,0xd2f3603232c2f2b0,0x106067601bd0722b,0x32070a6a0a0794f0,0x0df010480df01360,0x0a380df01380df48,0xb490f0380df480df,0x1310383eb08043fe,0x0580df43134b074f,0x0a0131580df71f01,0x06505b05b3b5b783,0xf84f56061f8b0a01,0xda6a21f70a011c0d,0x0310156160680a0c,0xf08370310105b637,0x8f5404b360380171,0x130313803171f08b,0xb1f015b1b31bb1f3,0x0762808a0ab1f01a,0xab1f0a0ab1f01628,0xdf0080df670df010,0xf670df0080df0670,0xb0f656565465080d,0x575d0f53b77b57b6,0xb3b7d0f5d0f53b8b,0x4b0d0f11f75d0f54,0x0f3bd0f0ccf3b89f,0x67b07b567b0d0f0d,0x063b46033b607b40,0x39f5643b92f43b46,0x6565b3b64646b0f6,0xf5703b063b65653b,0xc0df5608b0402c0d,0x4f07616b13031072,0x313131b180df41fc,0x5757b03e5f72f0eb,0x8f56b5b055b1b6cf,0xb40656531b6b353d,0x1b35131b31b5b031,0x0348f531b35131b3,0x331f5e5f05b1b05b,0x0f91f3b436531b30,0xb31b431b31b401b3,0xf01ab90df0eb0131,0x7b4303106313b90d,0xb49f2308b7b4308b,0x3b7b567b662f3207,0xb4b5455b4b5b7b1b,0xc4b661f75b3b4b55,0xb2c37fb5f0b9f8b2,0xa9f52c022f2c47f4,0x2c642c4547060b5f,0x06060605652c62c4,0x4f565b3b8b045454,0xec4b065a9f616168,0xb547fec4b0189f53,0x16b1b41b45420ec4,0x1b5b1b5b0501b7b6,0x14b16b016247b25b,0x5cd106b16b0f4f6b,0xb3f4b014b1a70f4b,0x0dfd4f2fc20a4b1a,0x02690df2fc2fc069,0x230f230f7c6fb4f2,0x4f2043b43b46830f,0xf822b12b641b454c,0x0808eb080cb0dfec,0x016262b02b262031,0xf2190df07077f202,0x262190df0190df09,0xb08680f06062096f,0x90df0e90df22b022,0x00b82687f262020e,0x20368b066b0b6f8b,0x6b32f2f9f6b06b8b,0x360360870bbcf8b0,0x80687b0803837b08,0x88b00b2808b03680,0x0b2a1f6062806060,0x0203038e1f38088b,0x90df048b2090df02,0x2738083036080870,0x00c0df20c0df702b,0x4b85060857b6807b,0x08208594f0608602,0x2b22b62303808628,0x8b0e4f200b297f76,0x8303800b208b820b,0x8062801080b805f0,0xc5f6043038eb08b2,0x4f7bbc0860130f08,0x5f854f91f0480b8f,0x370df108b0df108c,0x70dfba0df0370df0,0x50dffc2b0fc02b53,0x0350dffc2b6b06b3,0x0eb04be1f0350df2,0x04b0803803803e1f,0x0a0a13180df0a6b1,0x504b06b16b504b03,0xb54b0a1a6b1da0df,0xb4b10f024f2b10f2,0xdf6b06bb60df10f2,0x0206b06b06becb60,0x20a1f177f0c1f06b,0x0dfc1f0290dfc1f0,0xf802b052f80eb029,0x3f206b3043feb043,0xf0f108f1f06b0806,0x00000303f1f6b86b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[Jc,Jd,Jz,Ji,Ja,Jf],[Jc,Jd,Js,Ji,Jj,Ja,Jf],[0xaf00af00aa00aa00,Kk,Je,Jd,Jb,Ja,Jf],[Kk,Jd,Jb,Ji,Ja,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 119) (nx := stop_x_6) (decHints stop_P 56 [0x8043feb090f8015f,0xb043feb843feb50f,0x080c5f471f8043fe,0x759c5f8eb808c5f8,0x5cd15b755b1b6cf5,0xa6cf1a6cf1ac3f4b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 506 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[J0,Jg,Jc,Je,Jd,Jb,Ja,Jf],[JN,Jk,Jc,Je,Jd,Jb,Ja,Jf],[JN,Jc,Je,Jd,Jb,Ja,Jf],[Qb,Jc,Je,Jd,Jb,Ja,Jf],[0x0088008800880088,Jg,Jc,Je,Jd,Jb,Ja,Jf],[JB,Jg,Jc,Je,Jd,Jb,Ja,Jf],[JB,Jk,Jc,Je,Jd,Jb,Ja,Jf],[JB,Jh,Jc,Je,Jd,Jb,Ja,Jf],[JB,Jc,Je,Jd,Jb,Ja,Jf],[KL,Jg,Jc,Je,Jd,Jb,Ja,Jf],[KL,Jc,Je,Jd,Jb,Ja,Jf],[Jg,Jo,Jc,Je,Jd,Jb,Ja,Jf],[Jg,Jo,Jc,Jd,Jb,Ja,Jf],[Jg,Jk,Jc,Je,Jd,Jb,Ja,Jf],[Jg,JJ,Jc,Je,Jd,Jb,Ja,Jf],[Jg,Jm,Jc,Je,Jd,Jb,Ja,Jf],[Jg,JO,Jc,Je,Jd,Jb,Ja,Jf],[Jg,J4,Jc,Je,Jd,Jb,Ja,Jf],[Jg,Qg,Jc,Je,Jd,Jb,Ja,Jf],[Jg,Jt,Jc,Je,Jd,Jb,Ja,Jf],[Jg,Jt,Je,Jd,Jb,Ja,Jf],[Jg,JV,Jc,Je,Jd,Ja,Jf],[Jg,JL,Jc,Je,Jd,Jb,Ja,Jf],[Jg,Kh,Jc,Je,Jd,Jb,Ja,Jf],[Jg,Jh,Jc,Je,Jd,Jb,Ja,Jf],[Jg,Jh,Je,Jd,Jb,Ja,Jf],[Jg,JC,Jc,Je,Jd,Jb,Ja,Jf],[Jg,Jc,J6,Je,Jd,Jb,Ja,Jf],[Jg,Jc,Qm,Je,Jd,Jb,Ja,Jf],[Jg,Jc,KE,Je,Jd,Jb,Ja,Jf],[Jg,Jc,Je,Jw,Jd,Jb,Ja,Jf],[Jg,Jc,Je,JE,Jd,Jb,Ja,Jf],[Jg,Jc,Je,Jd,JW,Jb,Ja,Jf],[Jg,Jc,Je,Jd,Kp,Jb,Ja,Jf],[Jg,Jc,Je,Jd,Jb,KA,Ja,Jf],[Jg,Jc,Je,Jd,Jb,Js,Ja,Jf],[Jg,Jc,Je,Jd,Jb,Jj,Ja,Jf],[Jg,Jc,Je,Jd,Js,Ja,Jf],[Jg,Jc,Jd,Jb,Ji,Ja,Jf],[Qs,Jc,Je,Jd,Jb,Ja,Jf],[Jo,Jk,Jc,Jd,Jb,Ja,Jf],[Jo,Jk,Jc,Jd,Ja,Jf],[Jo,JJ,Jc,Jd,Jb,Ja,Jf],[Jo,Jt,Jc,Jd,Jb,Ja,Jf],[Jo,JL,Jc,Jd,Jb,Ja,Jf],[Jo,Jh,Jc,Jd,Jb,Ja,Jf],[Jo,Va,Jc,Jd,Jb,Ja,Jf],[Jo,JC,Jc,Jd,Jb,Ja,Jf],[Jo,Jc,Vc,Jd,Jb,Ja,Jf],[Jo,Jc,Je,Jd,Jb,Js,Ja,Jf],[Jo,Jc,J1,Jd,Ja,Jf],[Jo,Jc,Jd,Jb,Js,Ja,Jf],[0x00cc00cccccccccc,Jc,Jd,Jb,Ja,Jf],[KM,Jk,Jc,Je,Jd,Jb,Ja,Jf],[KM,Jc,Je,Jd,Jb,Ja,Jf],[Jk,JJ,Jc,Je,Jd,Jb,Ja,Jf],[Jk,Jm,Jc,Je,Jb,Ja,Jf],[Jk,Jt,Jc,Je,Jd,Jb,Ja,Jf],[Jk,JL,Jc,Je,Jd,Jb,Ja,Jf],[Jk,Jh,Jc,Je,Jd,Jb,Ja,Jf],[Jk,Jh,Jc,Je,Jb,Ja,Jf],[Jk,JD,Jc,Je,Jd,Jb,Ja,Jf],[Jk,JC,Jc,Je,Jd,Jb,Ja,Jf],[Jk,Jc,JX,Je,Jd,Jb,Ja,Jf],[Jk,Jc,Je,Jd,Jb,KO,Ja,Jf],[Jk,Jc,Je,Jd,Jb,Js,Ja,Jf],[Jk,Jc,Jd,Jb,Ji,Ja,Jf],[Qd,Jc,Je,Jd,Jb,Ja,Jf],[Qe,Jc,Je,Jd,Jb,Ja,Jf],[JJ,Jt,Jc,Je,Jd,Jb,Ja,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 506) (nx := stop_x_7) (decHints stop_P 1944 [0xdf320af0bb01c2df,0x4d202951df0cba51,0xdfbcf1415bb6d323,0x9a1dff0f8a1df7a1,0xd0b1df55d7c2b1df,0x82b84b873f36f576,0xf63f853f50f6867c,0x17477c2b82b02f40,0xb870b6877cdc73d7,0x82b87c4be0f801f4,0x7477c6867c87c87c,0xb870bcb192df7171,0x0b11f806b7d870f4,0x032ab06af3240b0c,0xf33c024141df0132,0x32f376f202c0f07a,0x14157c6d3b3f056f,0xdff3f6a1df0bff8f,0xdf521fbb3b1dfda1,0x222f06d86f80fca1,0x266f0e3fbb202c0f,0x40bb020d3fc3f04f,0xfe22df31eb922df0,0x1fbd1d32c0f0f22d,0x2fd22f3032320203,0xdbd03c56f32f2c0f,0x02c0f00b020b0bb0,0x12f242fc0f2031d2,0xb0bb2bb0bb202bb0,0x51df2024041df02b,0x08afe41dfd41df3f,0xf30b3cb349f2026b,0xb10b10b40bcc0b39,0x00b0cc82dfb82df0,0xf262f6b20362066b,0x242ab0ba0f206b90,0x4242424742441f24,0x0424242424ab241f,0x51f9e71dfe6f212f,0xb2424181df0290f3,0xf9d6f54f259f024a,0xdbb0c6f9272f9051,0x184fbb14147c721c,0xf961f6a1df0bf07f,0x561df750aa1df1a0,0x64f920242141df05,0x1f9f6f74f69f5af0,0x014070cb9272f926,0xdf00b0cb90db1df1,0x9064f242041df661,0x902971fc6f0294f0,0xd236c1df20252bb0,0x1df0cb39a51df029,0x02d1df89f2303215,0x2f1d1df79f2444f2,0x02761df72a90df88,0x90df0351df2f31df,0x0df2ab281f82f42a,0xa6f20ad1dffcf2a9,0x2861df72790df625,0x790df0551df215f0,0x0df292f565a4f202,0x2427a0df72ab2479,0xab742027a0df02ab,0xbcf1df7b4f7a0df2,0x2616a64bf1d14b12,0x41df276c0725f024,0xc72b2a2f91f713f3,0x9f6c54f37f7227f6,0x3f213f22e1dfc4f9,0x3fc9f239f6c7b9fb,0x747f2b9da2f91f21,0x257f13fa9f276c2b,0x6cf6f22b26c2bd6f,0x31df96c94f22b6c2,0x31df3c2f40a02df3,0x60681f4b2f70d9f0,0xdf1014b0cc096064,0x02704206b0df7802,0x6b0dfd4f0706b0df,0x0396af02032ab4ab,0x3101eb040219bb32,0xf07240f22dfe22df,0x3e4f20258f09d97a,0x2193030a1fa2f91f,0xfd2f97f20258f240,0x58f0239daca1f077,0xff9f0406ca2f91f2,0x9f205f58f209d4e9,0x74f69ff4f2029d05,0xcb9d09da4f87f29d,0x313962df1016b040,0x8af0a21df202400b,0x72df1af24327f039,0xfd72df441dfad20e,0xa7f42072460df8a7,0x2460df0751df2b2f,0x2af2ab24460df2ab,0xf2af420ab2260df8,0x2ab2260df02ab2c2,0xc0bc941df24260df,0x0b841df2990df62b,0xdf0851df24642070,0xfc22b990df2ab990,0x1df4d20256f32f02,0x2df249f3c982dfb4,0xfd2f0b9f6c022b88,0x2d9fb41df2bb9f77,0x061df79f441df424,0xf03af3c0725f0e6f,0x53c03c07fc41df17,0x90df620b3af20b02,0x7f207200bf41df28,0xf20161dfd4f25658,0x890df71f2890df64,0x84af3c23c76f2025,0xc27292097f2025cf,0x261df2031df4af56,0xcf25cfcd205cf84f,0xdf7992df251df255,0xf2756c7e4f2020a0,0xdf20a0dfcd20361d,0x10882df2026b00a0,0x02c9f0cb0b3490df,0xf41df23af0841df4,0x8404490df0490df0,0x7f04b9709982df80,0x761f35f0751f41fb,0xa82dfc41df290903,0x29dc25f2bb20935f,0x270af2035f9f4f20,0xf4b092929202967f,0x709cfb41df4af02a,0x069cf82f4ba7fa1f,0x42f049cf6069cf76,0x2df061df101261df,0x10162f09abb7f90b,0x7f361df05f8b2df0,0x9ab909abb7f957f3,0x9ab9ab992f0161df,0xb9482df6252f0242,0x61df62a61df0640c,0x3f1ed1929292cb99,0xe0f40fc71df512fc,0xdf9f61df1a4b71df,0xdfd3fa1a9172f371,0xdf1a9171df02f271,0xdf90f015c1a1a071,0x6f9191a71df7dd71,0xb45f19c19249af1c,0xe0fdb081df671df2,0x771dfdb2b45f1a2b,0x015c1a1a1ad6f54f,0x7f1cbf47d281df04,0xcbf0cbfc7f1cbf0c,0xf381df04045f14c1,0x9f971df045f1a412,0xa1a071dff61df1a5,0x015c1414141414a0,0x870df490f581df04,0xf1870dfc7f13c7f1,0x841414141870df9a,0x841f48484fb89847,0x1914841f484848fb,0x48fb84840a1a91a9,0x71dfdb8971df0848,0x1df0371df9051f97,0x351f9898e0fdb8f7,0x1919b197d08481df,0xdf1faf515d521f19,0x80df5156e3f5bd80,0xdf515881df0b5b1d,0x0b1162df0b70bd80,0xbaf164f65aaf10b1,0x0f0b5b195106010b,0x5caf09faf5111f5a,0x053f750d81df1951,0xc81dfa0314100f1a,0xd2b1dbb1bf977ca0,0xb17e1df6e1df5751,0xf091df400fd7f1a2,0xf81df7c2b1df9a1d,0x1af6f291dfd7f1a9,0x2df0575da2b191df,0xf057507514fb6fb0,0xf101470df101502d,0x0df11fba1df42a1d,0x491df1e7f01e7f47,0x6bf9bb0bb470df10,0x05832df75040477c,0x1df4d7f1a01922df,0xdfbb3b1dfda1dfa9,0x9f0a1dfd7f1a9591,0x1df0a1a0d91df1a6,0x1df040750f7bf979,0x91df050f7f91df99,0xaf881df00f1a5f18,0x1a5f132dfb91df1a,0x0f4691dfc91df040,0x74f1a1df01a5f100,0xdf1dafa5f101300f,0x00f100f0071dff61,0xf36f522f057500f0,0x0141bb55b48f1b73,0xb5891df5b055b154,0x7b50b21f171df5b1,0x500b560f46fd62df,0x101e52df05c62df6,0x4cfa0ffa1df414cf,0xaf10eafe7f101e7f,0xbfd5786f80f54cfc,0xf991df5b7c55b4b3,0x3b55b1595415f91d,0xb1515666f271df5b,0xf1b1df5b91df10b5,0x2df057505b15b119,0x77c8bb0bb8084806,0x1df0a1df06069101,0x1df9861f9291df1a,0x1df7a1df08414137,0xa1df61f91017c18a,0x2df542f04f911f1e,0xd14f52df01f63fe6,0x1df5b2df51baf59e,0x9191dfc81dfdafd9,0xd414491df1eaf9ed,0xf7552f24f9ed919e,0x4b1df191c52df593,0xdf1a457cd9192919,0x5a6b1df1acd755b1,0x76700bdf1df670ba,0x16be1df1015e1df6,0x1010b61606eb1df0,0x0062b67b1df194f6]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[JJ,Jh,Jc,Je,Jd,Jb,Ja,Jf],[JJ,KB,Jc,Je,Jd,Jb,Ja,Jf],[JJ,JC,Jc,Je,Jd,Jb,Ja],[JJ,Jc,KD,Je,Jd,Jb,Ja,Jf],[JJ,Jc,Je,K5,Jd,Jb,Ja,Jf],[JJ,Jc,Je,JE,Jd,Jb,Ja],[JJ,Jc,Je,Jd,Jb,Js,Ja,Jf],[JJ,Jc,Jd,Jb,Ji,Ja,Jf],[Jm,Jt,Jc,Je,Jb,Ja,Jf],[Jm,JV,Jc,Je,Jd,Jb,Ja,Jf],[Jm,JH,Jc,Je,Jd,Jb,Ja,Jf],[Jm,Jc,Je,Jd,Jb,Js,Ja,Jf],[Jm,Jc,Jd,Jb,Ji,Ja,Jf],[K0,Jc,Je,Jd,Jb,Ja,Jf],[JO,JV,Jc,Je,Jd,Jb,Ja,Jf],[JO,JH,Jc,Je,Jd,Jb,Ja,Jf],[JO,Jc,Je,Jd,Jb,Js,Ja,Jf],[0x0ccc0ccc0ccc0ccc,Jc,Jd,Jb,Ja,Jf],[0x0f0a0f0a0f0a0f0a,Jc,Je,Jd,Jb,Js,Ja,Jf],[J4,JV,Jc,Je,Jd,Jb,Ja,Jf],[J4,Jh,Jc,Je,Jb,Ja,Jf],[J4,JH,Jc,Je,Jd,Jb,Ja,Jf],[J4,Jc,Je,Jd,Jb,Js,Ja,Jf],[J4,Jc,Jd,Jb,Ji,Ja,Jf],[0x0fff0fff00000000,Jc,Je,Jd,Jb,Ja,Jf],[0x22222222aaaaaaaa,Jc,Je,Jd,Jb,Ja,Jf],[0x22aa22aa22aa22aa,Jc,Je,Jd,Jb,Ja,Jf],[Q0,Jc,Je,Jd,Jb,Ja,Jf],[Qg,JH,Jc,Je,Jd,Jb,Ja,Jf],[0x44cc44cc44cc44cc,Jc,Jd,Jb,Ja,Jf],[Q4,Jc,Je,Jd,Jb,Ja,Jf],[Jt,Jh,Jc,Je,Jd,Jb,Ja,Jf],[Jt,Jh,Jc,Je,Jb,Ja,Jf],[Jt,JH,Jc,Je,Jd,Jb,Ja,Jf],[Jt,JC,Jc,Je,Jd,Jb,Ja,Jf],[Jt,Jc,QB,Je,Jd,Jb,Ja,Jf],[Jt,Jc,Kt,Je,Jd,Jb,Ja,Jf],[Jt,Jc,Je,J1,Jd,Jb,Ja,Jf],[Jt,Jc,Je,Jd,QE,Jb,Ja,Jf],[Jt,Jc,Je,Jd,Jb,JF,Ja,Jf],[Jt,Jc,Jd,Jb,Ji,Ja,Jf],[Jt,Je,Jd,Jb,Js,Ja,Jf],[J9,JC,Jc,Je,Jd,Jb,Ja,Jf],[J9,Jc,Je,Jd,Jb,Ja,Jf],[Kx,Jc,Je,Jd,Jb,Ja,Jf],[JV,Kh,Jc,Je,Jd,Jb,Ja,Jf],[JV,Jh,Jc,Je,Jd,Jb,Ja,Jf],[JV,JC,Jc,Je,Jd,Jb,Ja,Jf],[JV,Jc,J6,Je,Jd,Jb,Ja,Jf],[JV,Jc,KE,Je,Jd,Jb,Ja,Jf],[JV,Jc,Je,JE,Jd,Jb,Ja,Jf],[0x55005500ff00ff00,JC,Jc,Je,Jd,Jb,Ja,Jf],[Qt,Jc,Je,Jd,Jb,Ja,Jf],[JL,Jh,Jc,Je,Jd,Jb,Ja,Jf],[JL,Qj,Jc,Je,Jd,Jb,Ja,Jf],[JL,JH,Jc,Je,Jd,Jb,Ja,Jf],[JL,0xaa00aa00ff00ff00,Jc,Je,Jd,Jb,Ja,Jf],[JL,JC,Jc,Je,Jd,Jb,Ja],[JL,Jc,Je,J1,Jd,Jb,Ja,Jf],[JL,Jc,Je,JE,Jd,Jb,Ja],[JL,Jc,Je,Jd,Jb,Kv,Ja,Jf],[JL,Jc,Jd,Jb,Ji,Ja,Jf],[0x55ff55ff00000000,Jc,Je,Jd,Jb,Ja,Jf],[KT,Jh,Jc,Je,Jd,Jb,Ja,Jf],[Qi,Jh,Jc,Je,Jd,Jb,Ja,Jf],[Qi,Jc,Je,Jd,Jb,Ja,Jf],[Kh,JH,Jc,Je,Jd,Jb,Ja,Jf],[Kh,Jc,Je,Jd,Jb,Js,Ja,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 506) (nx := stop_x_7) (decHints stop_P 1575 [0x0bf42df00b01c2df,0x822df932dff12df0,0xf06131a0dfaaf101,0x160138b010b31a0d,0x50b701a0df09b1df,0xc0b5140f5f5d8f0b,0x0b10b70b90b50b5c,0x16b00b48b1df0bcb,0x9af1bb1df6b13610,0x54b6cc00bcaf106b,0xb01ab1df54100b56,0xf10b10658ccb1df0,0xf0b00b010b58b016,0x0b10b10ba0b1572d,0xb1df171f659b1df1,0x52df6700b50b40bf,0x0606060c0b08604a,0xdf62f060c0b60606,0xbaf6b952df70f672,0x1df1095c1fa2df01,0xf5bb1df5c975f97b,0x5f5c41fb1df5c975,0x1df7171d02df7197,0x1c1dfa0c1df71a7c,0xdf08c33b212df0a0,0x3a3c1df53b06fff1,0x05b75c1df514c1df,0x2df01b041bfd0136,0xb06f352df0cc3445,0x30c1df502c1df5b1,0x0c792df38ac3031b,0x3036070708892df0,0x5ca06f44b2df14c1,0xa06f01c1df3b2df1,0x24a06f0a1c81dfa0,0xb093ccc1df2bb024,0xf2bc1df02400b020,0x2929209ac1df9c1d,0x54506041e02df549,0xf4adc1df53b9b5fb,0x5b81f0d1df51fc1d,0xb54507041772df54,0x5bec1df1b41b9b5a,0xb92df8052df08784,0x87b0df592df08780,0x2f28fb882f4ec1df,0x19b17b0df87b0df8,0xf80c33d08ac87919,0x63b303670707492d,0xef1df67543b512df,0xa5d1df53bd5f653b,0x65b60b5b16d1df5b,0x2dfaa32df7d22df1,0xaa4f4d1df01a0123,0x972df54a0a3d1df1,0x42df05852df7541b,0x5b1bd5f5cb55b1b0,0x342df6785b05b605,0x292df68780d92df8,0x088d1df6564d1df8,0xdfc72df16287d1df,0x2df442df142df0c2,0xdf53d1df1ad5f46b,0xa1d5f1ad5f92f8d1,0x1122df0b70bad5f1,0x92dfbc191910b019,0xab0919a0abc31a4f,0x1a4ad0a2df040191,0x41b4ab47a0a06f03,0x71b01b41b9b4741b,0xf717191919b141b4,0x0b0e1df170b43a2d,0xe1df2b1a0032df71,0xa02bf1a91f71a1dd,0x26f332df726f1d7f,0x2f710314b1c22df7,0x45f13bf4b01326fa,0xf2b726f026f126f0,0x660df2b01b47992d,0xb9c2b6c2b152df07,0x71b616a61bf12b12,0xb5660df2b60c1df5,0x606a62df01660df2,0x6727f61017b67b61,0x1b47dc2b7618e1df,0x872df07960df72b0,0x60df2b7571b6c2b7,0x61bf12b12b9c2b59,0x960dff81df2b616a,0xdfa72df6c22df161,0xb6171a9f61617872,0xbf2b1619e1df7b67,0xbae1df02b72b63c4,0xdf72b62b1a182df2,0x1a2b10ac1df2b9c1,0x0a2b1a2b12b19c2b,0x162b72a2df62b01a,0x618b2b961df67610,0x7210f262b612b19c,0x27dc2b332df032df,0x6c47f47f727a72df,0x4b671dfee1df2dc1,0x4bf091dfae1df4b1,0xbf2bf1dc616a61d1,0xb7b2dfee1df2b4c3,0x1df4b8bf9c2b01f4,0x2bfb72df9e1df10e,0xe1df4b2b1c1df3bf,0xe1df8bf9c57f37ff,0x1a9c191df12b4b18,0x8bf9c7b1df12b8bf,0xfe1df4b861747ac7,0x2b8c8f714b771df8,0xc78c8f1717291df8,0x8f717c8f686c8f76,0xb0b20b18b7b8b01c,0x13f1df0f1df7b0b7,0xa2df8b47b0b10b13,0xf1880df48b60f7b4,0xa21df7b2f1df1f1d,0x4f1df5f1df0f1df1,0xdf8b1df1880df10b,0xfd51bf15bbccf880,0x1b0b51b0b591b41b,0x1dfaf1df9f1df1b4,0x1df1bbf1df91bf2c,0xb9b0fb491b91b98f,0x12df4a0a12df3b03,0x733b043bd12df01c,0x010104c0ac792df3,0xf01a22df3a7bf6bf,0xc360370363b4b22d,0xdfa42df010102d00,0x00b31862df30bb42,0x4846036037b507b4,0xb43b9b414f72df3b,0x41072df4a4c42df3,0x3bb2f4606372df3b,0x0b4bc4843b002df4,0x4a4d42df3b43b9b6,0x3b43b460b41172df,0x53b0b63b463b95f6,0x0b61272df6ae42df,0xd1f063b65653b656,0xf30b742df10102d0,0x47b507b400b1762d,0x7dc71710b7b00b7b,0x202df1a67f7171a4,0x06174c0df0171a1a,0xf1608b010b34c0df,0x10b01714c0df302d,0x047cb08b0b010b06,0x1df10108d0acf057,0x2df0acf070acf78f,0x04057047cb0acf40,0x0b6f1df10108d00b,0x7b62df0bcb0b00b0,0xf15bf4b170f1df0b,0xf04613e7f8b06bc7,0xd0103cf01407692d,0xf13cf013cf101018,0x0b1392df0ba0b13c,0x1d4f6402df302df1,0x70c1f20b10b902df,0x01b62df023f40702,0x10bcb0b10702df4b,0x04542df010e1df4b,0x5c38f8d470f9b2df,0xf5c38f8d04b105bf,0x5c38f8d491df105b,0xb38f8d038f1902df,0x2df01b0b1b41bcc0,0x1bcc0b0650640922,0x0ac00d09cc0b50b9,0xa7bf6bf010104c01,0x3b4722df01622df3,0xf3503b031f3402b0,0x91df012df32cf0e9,0x0df0170130691df5,0x010b36a0df06136a,0xa0df712df160138b,0x0b010b45a2df0b16,0xb41b9b040b812df1,0x1b041b9b0552df41,0x080340841bb12df3,0x000003038fbb12df]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[0x88cc88cc88cc88cc,Jc,Jd,Jb,Ja,Jf],[Q6,Jh,Jc,Je,Jd,Jb,Ja,Jf],[Qw,Jh,Jc,Je,Jd,Jb,Ja,Jf],[Qw,Jc,Je,Jd,Jb,Ja,Jf],[Jh,JH,Jc,Je,Jd,Jb,Ja,Jf],[Jh,JC,Jc,Je,Jd,Jb,Ja,Jf],[Jh,Jc,Je,J1,Jd,Jb,Ja,Jf],[Jh,Jc,Je,JE,Jb,Ja,Jf],[Jh,Jc,Je,Jd,QE,Jb,Ja,Jf],[Jh,Jc,Je,Jd,Jb,Jz,Ja,Jf],[Jh,Jc,Je,Jd,Jb,Js,Ja,Jf],[Jh,Jc,Je,Kp,Jb,Ja,Jf],[Jh,Jc,Je,Jb,Jj,Ja,Jf],[Jh,Jc,Jd,Jb,Ji,Ja,Jf],[Jh,Je,Jd,Jb,Js,Ja,Jf],[J5,Jc,Je,Jd,Jb,Ja,Jf],[J5,Je,Jd,Jb,Ja,Jf],[Qj,Jc,Je,Jd,Jb,Ja,Jf],[Qy,Jc,Je,Jd,Jb,Ja,Jf],[Qy,Je,Jd,Jb,Ja,Jf],[JP,Jc,Je,Jd,Jb,Ja,Jf],[JP,Jc,Je,Jb,Ja,Jf],[Qz,Jc,Je,Jd,Jb,Ja,Jf],[JH,JC,Jc,Je,Jd,Jb,Ja,Jf],[JH,Jc,J6,Je,Jd,Jb,Ja,Jf],[JH,Jc,KE,Je,Jd,Jb,Ja,Jf],[JH,Jc,Je,JE,Jd,Jb,Ja,Jf],[JH,Jc,Je,Jd,Kp,Jb,Ja,Jf],[JH,Jc,Je,Jd,Js,Ja,Jf],[KB,Jc,Je,Jd,Jb,Ja,Jf],[JD,Jc,Je,Jd,Jb,Ja,Jf],[Va,Jc,Je,Jd,Jb,Ja,Jf],[Kd,Jc,Je,Jd,Jb,Ja,Jf],[JC,Jc,Je,J1,Jd,Jb,Ja,Jf],[JC,Jc,Je,Jd,Jb,KP,Ja,Jf],[JC,Jc,Je,Jd,Jb,Js,Ja,Jf],[JC,Jc,Jd,Jb,Ji,Ja,Jf],[Jc,Vc,Je,Jd,Jb,Ja,Jf],[Jc,JX,Je,Jd,Jb,Ja,Jf],[Jc,Kj,Je,Jd,Jb,Jf],[Jc,Ko,Je,Jd,Jb,Ja],[Jc,Ko,Je,Jd,Jb,Ja,Jf],[Jc,KD,Je,Jd,Jb,Ja,Jf],[Jc,Vd,Je,Jd,Jb,Ja,Jf],[Jc,Qk,Je,Jd,Jb,Ja,Jf],[Jc,Kt,Je,Jd,Jb,Ja,Jf],[Jc,Kk,Je,Jd,Jb,Ja,Jf],[Jc,J6,Je,Jd,Jb,Js,Ja,Jf],[Jc,0xc0ccc0ccc0ccc0cc,Jd,Jb,Ja,Jf],[Jc,0xcc88cc88cc88cc88,Je,Jd,Jb,Js,Ja,Jf],[Jc,KE,Je,Jd,Jb,Js,Ja,Jf],[Jc,Je,Vi,Jd,Jb,Ja,Jf],[Jc,Je,0xeeaaeeaaeeaaeeaa,Jd,Jb,Ja,Jf],[Jc,Je,0xeeeeeeeeaaaaaaaa,Jd,Jb,Ja,Jf],[Jc,Je,K5,Jd,Jb,Ja,Jf],[Jc,Je,Jw,Jd,Jb,Ja,Jf],[Jc,Je,Kf,Jd,Jb,Js,Ja,Jf],[Jc,Je,Kf,Jd,Jb,Ja,Jf],[Jc,Je,JE,Jd,Jb,Js,Ja,Jf],[Jc,Je,Jd,QD,Jb,Jf],[Jc,Je,Jd,0xf0fff0ff00000000,Jb,Ja],[Jc,Je,Jd,KH,Jb,Ja],[Jc,Je,Jd,Vs,Jb,Ja,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 506) (nx := stop_x_7) (decHints stop_P 1435 [0x0bb091919b11c2df,0xf9f1df3104cbc1df,0x12df02b01b40af1d,0x10130353501b034e,0x1310b3136131f1df,0xb47a2df0b10b1360,0x0b13322df10b1310,0xdf071b41bbb01040,0x310104c09d034652,0x3501b0af1df9f1df,0xdf1010b313613035,0x3d040136013131f1,0x1a4282df01047bb0,0xc0131bc1dfc32df0,0x0713031a00f01014,0xb32df07712df198f,0x32df302df198f87f,0xb1df198f198faaf4,0x2f6a2df0406198f9,0xa61dfd32df3130b5,0x1364b1df01014c01,0xde12dfde1df08eb3,0x38acf9f080800d4b,0x1df01eb532df0eb0,0xd03707101c91dfa9,0xb8f0212df3684300,0x0ac037070a1f3787,0x703d02dfc02df1ac,0x5b1df632dfa0ae4f,0x01612dfa4040a0a1,0x32df1a71f4fe32df,0xc3bf2bfa1a0a00f7,0xdfab2df532df0409,0x8f4c9012df42fdb2,0xf1812df01322df30,0xf32df03bf2bf632d,0x32df101308f4c05f,0xf108f4cdafd91df7,0xf4c008f3d1df432d,0x2df3404078b8f008,0x32dfb8f80312df11,0x08ac01710971df8f,0x1a1df0a1dfe32df8,0xd1dfb32df8ac8780,0xc083ac0aca1f9d04,0x1a4a6f8a2df0401a,0xdf15f342df042df0,0x2dfa0a142df1aef1,0x1f02df09f242df02,0x2df04071a1a442df,0x168f07168f414f9a,0x8f168f2a1df542df,0x1919291919168f06,0xb43b716bf9192919,0xbf743b0b53b0b593,0x42df973c1df57bf6,0xc1df54c42df3b75a,0xbb0fe42df593b94d,0x3c1df77bf95d1df3,0x42df9dd1df4912df,0x74a12df412dfb0f6,0xd42df97b0fb42df9,0x4faa2df040194b0f,0xaf31df052df01a44,0x102d00b0cca0a4c1,0x1b400b313bf1df10,0x34752df02f1df1b0,0x082df1b4243531b7,0x2df7071b41b9b414,0x40b4bc4241b45425,0xb41b467071b41b9b,0x51b451b95f5cb541,0x607500b51b0cf50b,0xf51b5402df1b0cf5,0x5b1b88f5750cf50c,0x55b1b5b7505cf1df,0x2df79a02df79795b,0x64ec1df4b252dfb1,0xbd8f1b0b96069740,0xc7f1df61bf12df01,0xdf06d8f0ccf5f40c,0xa52df05e1df65822,0xfd8f1bccf5f041df,0xbf5f0a71df1b952d,0x2f0f5f1b31bf5f51,0x951b401b48f1bbb2,0x01b0b0fd401b1040,0x1b922df01b48f00b,0x062df07e1df6e1df,0x2dfe52df0fd141df,0xdf1bf52df48f1b50,0xd0fd1b5b1bfd0b71,0x401414041414142f,0x662df01a40bb00d0,0x461a0a562df1a0af,0xdf10147b0ba92df0,0x4cf01012d01034f1,0xb7b808f1f320b313,0xc0b37b07b0d1f400,0x6038c07b808400b0,0x1322df0167136060,0x2df0405f1df3f1df,0x5bf5c1cf2d462fcb,0x5bf5c32d08e1df10,0x5c1cf11cf2deaf10,0x1714711cf2dbb1df,0x561df832df741414,0x1797471c62df778f,0x3b73b0b678f71747,0xf5c71df3be62df4b,0x978f578f3b5b3b78,0xc1dfa22df74c12df,0x72df97b5f862df94,0xb5f172df9fc1df40,0x96d1dfb5f272df94,0xdf74d12df0b8c70b,0xd1df40b95c1dfb22,0xdf9ed1df472df0bc,0x64078c90d1df4372,0xb0b3b40b8c0b0650,0x8c0b93b9fd1df7b3,0x932df790b8c0b50b,0x7473b8c7a8f661df,0x78c471942df842df,0x4b3b8c97f62dfa8f,0xa8f0d71df3b672df,0xbec572df8ca8f53b,0x7471a761df71a8f7,0x1919a1a9c1ab61df,0xf6152dfc22df1919,0xb4da2df0b171341d,0xf1710b10bb72df10,0xa861df852df7a32d,0x2df1ad61df747171,0xf4252df8060a1ac7,0x789ea2dfba2df8a7,0x8fb8d70dfbd1df08,0x1d70df8d70dfa7f2,0xfb03408087919b19,0x0ca2df8646863038,0x8f71628fb6bc0878,0x9a1a1a681df74718,0xf7471bc719191fb6,0x12df01a1abca781d,0x0be1df178c1df07f,0x116f10bfa2df116f,0xc216f016f116ffaf,0xf14bf9cc1df22b2f,0xf6c1df2f22dfe22d,0xf3c2b3c982df2b4b,0x2fc2fc802df2962d,0xb2dffc1d1dfd72df,0xf32f23c2be71df20,0x83fdc782df2bbb56,0xd1df20b382df3c27,0xdf0bfa82df22b0b9,0xf22b3c220f23c6a1,0x0840707ac03cdb1d,0x03d03703d106e1f7,0x037070787107e1f3,0xb2dfe1f8e1f8e1f1,0xd010783d0f71df81,0x800b080b03d8bb00,0xd8a1df7a1df092df,0xd03d7d1dff82df83,0xb2df8656b32df863,0xdf0868780b086802,0x19160b6168628f82,0xdf352df1929291a9,0xdfaff1df151df892,0xb7809c32df7a13b2,0x780b0989173d0899,9]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[Jc,Je,Jd,Jb,JZ,Ja,Jf],[Jc,Je,Jd,Jb,KV,Ja,Jf],[Jc,Je,Jd,Jb,KO,Ja,Jf],[Jc,Je,Jd,Jb,KK,Ja,Jf],[Jc,Je,Jd,Jb,0xff44ff44ff44ff44,Ja,Jf],[Jc,Je,Jd,Jb,JF,Ja,Jf],[Jc,Je,Jd,Jb,KA,Ja,Jf],[Jc,Je,Jd,Jb,Kv,Ja,Jf],[Jc,Je,Jd,Jb,QG,Ja,Jf],[Jc,Je,Jd,Jb,Jz,Ja,Jf],[Jc,Je,Jd,Jb,K9,Js,Ja,Jf],[Jc,Je,Jd,Jb,K9,Ja,Jf],[Jc,Je,Jd,Jb,VA,Ja,Jf],[Jc,Je,Jd,Jb,KP,Ja,Jf],[Jc,Je,Jd,Jb,Js,Jj,Ja,Jf],[Jc,Je,Jd,Jb,Kg,Ja,Jf],[Jc,Je,Jd,Jb,QH,Ja,Jf],[Jc,Je,0xf5f0f5f0f5f0f5f0,Jb,Ja,Jf],[Jc,JE,Jd,Jb,Ji,Ja,Jf],[Jc,Jd,Kp,Jb,Ji,Ja,Jf],[Jc,Jd,Jb,Js,Ji,Ja,Jf],[Jc,Jd,Jb,Ji,Jj,Ja,Jf],[Qk,Je,Jd,Jb,Ja,Jf],[Kk,Je,Jd,Jb,Ja,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 506) (nx := stop_x_7) (decHints stop_P 608 [0x51df452df011c2df,0x2dfa0a40bb090fda,0x51dfb92df5a1a14b,0xf29f7c92dfb52df3,0xa1a1aed1ed1a7544,0x0b70b5af65132df1,0xf10b15b5b2df134f,0xf551dfd92df5232d,0xa6f96f7e92dfd52d,0xaba1a1a6b2df1a75,0xab1ab1aab47ab741,0xf032df210f2a1a1a,0x25f72b77c1df332d,0x2a62dfdc7925f22b,0x081df27b2df10f27,0xf2b2dc10f210f22b,0xf2b1df9a1df2182d,0x2dc2bbdcf23c782d,0x2dfdceb1df22bdc7,0xb0dc0bc61df20b1a,0x6b2cb0bcb4062066,0x240b0181df28b2df,0x0b10baa1df20cb0b,0x2c1f00bcb0bcbecf,0xb23fcb407cb70720,0x29b2dfc1f2b62dfc,0x3fc1f2c1f20281df,0xdf582dfba1df2022,0x2dfcb23f214f0682,0x23fcb23fcb23f739,0xa4fb6af552df01fb,0x08eb0a1a1afb1fb0,0x17af652df0de1df8,0xab2dfeb800d40890,0xeb8eb381df8db2df,0x1df8282df080deb8,0x87e8f83d03b1dfda,0x0b00d00dbdbb080d,0x7b0607b0600d0b08,0x068066b370c61060,0x8bb2df6b870c0b0c,0xdf800b840b0481df,0xc0b0ca3f0b10bea1,0x78980c9d32df70b0,0x90c9891d82df7984,0xf752df07b808f1f0,0xb2dff1f87b400c8a,0xf1f8f1f10581df8c,0x82df0fa1df808d1f,0x1f0b8d1f860f7b8e,0x2df80d1f0cd1f0cd,0x786662df8035f9e3,0x092df0808eb2df98,0x8978680d80835f98,0xfea2dfba2df41989,0xdf262df002df751d,0x02dfad30f730f362,0xa1a1a28f128f1a71,0x2dfbc851dfca2df4,0xa1a1abc5c1bca746,0x0e1df322df191919,0x161df2b2df5432df,0xaf14902df1bbf95f,0x1bbf195f1bbf95fb,0x32df1bbf95ffb1df,0x8f1a361df4b519c6,0x1a1a88f6b1df1418,0xf4b04bf32df0a88f,0x2df909fbb7f9fe1d,0x01f4b14b1b2df0eb,0x8d1df02b2df9fb10,0xbb2df09fb9fbb7f9,0x732df19fb70f0101,0xf562dfa28feb2df9,0x8f5a9128f141202d,0xfa32df191919a192,0xc2df1ae61df7fb2d,41376]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 225 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[Jg,Jc,Je,Jd,Jb,Ja,Jf],[Jo,Jc,Je,Jd,Jb,Ja,Jf],[Jo,Jc,Jd,Jb,Ja,Jf],[Jk,Jc,Je,Jd,Jb,Ja,Jf],[JJ,Jc,Je,Jd,Jb,Ja,Jf],[Jm,Jc,Je,Jd,Jb,Ja,Jf],[JO,Jc,Je,Jd,Jb,Ja,Jf],[KN,Jc,Je,Jd,Jb,Ja,Jf],[J4,Jc,Je,Jd,Jb,Ja,Jf],[Qg,Jc,Je,Jd,Jb,Ja,Jf],[Jt,Jc,Je,Jd,Jb,Ja,Jf],[JV,Jc,Je,Jd,Jb,Ja,Jf],[JL,Jc,Je,Jd,Jb,Ja,Jf],[Kh,Jc,Je,Jd,Jb,Ja,Jf],[Jh,Jc,Je,Jd,Jb,Ja,Jf],[JH,Jc,Je,Jd,Jb,Ja,Jf],[JC,Jc,Je,Jd,Jb,Ja,Jf],[Jc,J6,Je,Jd,Jb,Ja,Jf],[Jc,Vf,Je,Jd,Jb,Ja,Jf],[Jc,KE,Je,Jd,Jb,Ja,Jf],[Jc,Je,J1,Jd,Jb,Ja,Jf],[Jc,Je,JE,Jd,Jb,Ja,Jf],[Jc,Je,Jd,Kp,Jb,Ja,Jf],[Jc,Je,Jd,QE,Jb,Ja,Jf],[Jc,Je,Jd,Jb,Js,Ja,Jf],[Jc,Je,Jd,Jb,Jj,Ja,Jf],[Jc,Jd,Jb,Ji,Ja,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 225) (nx := stop_x_8) (decHints stop_P 839 [0x112fab140f98a1df,0xdff8f4d04f50f02f,0xfe2f03f80f31f881,0xf691dfccfcbf0fbc,0xf1db3f21f60fab70,0xd80f31f9a3f93fe8,0xbd3f11fcbc3fe2f7,0x36f63f32fab901fa,0x3f22f9abcbe3fe2f,0xfcb946fcbf3fe2f7,0x071df671df1e2f83,0x63fb6f419b133f9b,0x9fa6fa1a133f9b1a,0x4f976f86f133f9b0,0xf942f196f33f36f2,0x3fbd191dcf66fa14,0xd771df72f50fe0f3,0x91ed1f61df49f5da,0xdfc6f134f19f55f1,0xf29fa0f90f1ed291,0x162f55f73f54f944,0x9dcf66f1d6fed39f,0x5fecf191a919155f,0x6db71df69ff0f0b5,0xf0b175f1e61df64f,0x1918f781df74f134,0x3f61f9e6f51f175f,0x84f75f1f6f1c18f8,0x18fecf19118f9bd1,0xf1dd118f1c907f1c,0x1fcdd7f11ca9091d,0xf79f1a94fe8f81f7,0x61dfc71dfa1a1a29,0xf92fa4f1a9191df7,0x71dfa1a9b1a89f01,0x9bb7f361df6a1dfd,0xcc81df9dd9181df1,0xf19191919d81df11,0xdf061df7a1dff71d,0x2f91fa1ca9e7f161,0x1a37f199f46f27fa,0xf19b1a9491df1aba,0x19ca1a9b1a60f757,0x1dfe9f97ddb2fc4f,0xf7f2f9031df5d759,0x4f19ce71df67f1b4,0x93f77f7c2fcdb2fc,0x2f9c171d9ff2fa3f,0x4fd4f1f2f9c76f1d,0xfe6f1331dff2f1a4,0x151df199b903f9f2,0x1df561df91a1df19,0xa71df91cc7f9dd66,0x94fe4f7497f971df,0x89f405f78cf4f7d9,0xf8cf31df948c15f9,0x41df1b4f718d1999,0x1df941df97261df3,0xaf1c85f9a7f6d779,0x1f441df70af18d11,0x13af8d11af1c85f1,0xf39f2af185f8d42f,0x5f1c85f841df1c85,0xfa9b1a9891df1ab8,0x9b197f70f4aff41d,0xff2fb2fc4f14ca1a,0xf991dfa51df9251d,0x51dfddc41df50f53,0xce41dfd41df15af3,0x551dfb2fc4f7af14,0x4fb3f21ff51df6af,0x135f4c0af125fdde,0x8af751df1dd4c86f,0x1f851df1dda0f90f,0xf9dd51f1951dfdd9,0xf919a21df199b9e2,0xf4f41dfb41df91a1,0xf71fc61df551df57,0xfcc861dfd61df9c2,0xdf9a4f4961df441d,0x2fccb61df94cca61,0xf87f15af0b12d19a,0xbd91df371df90bf9,0xf1c65f9041dff0f0,0x61dfd9f25f12d11a,0xf1c65ff4fc3f9af8,0x5f2d96f145f2d11a,0x5f165f62f271df16,0xf481dfa65ff6f1c6,0xfd3f081df961dfc9,0xa1a9b1a9f91df105,0x19133f1947f581df,0x1dfb9f681dfa1a9b,0xdf115fe3f381dfa6,0xdf914a1a19ba90a1,0x9d4f1751df82ff81,0x19b99b42af1271df,0x55f9114f919117f9,0xf5af19191a9f9cb9,0xfcafb61df851dfb4,0x841df19bff31dff3,0xbf19bf34f192a1df,0x1f2f7af19bf07f19,0xfa9eaf1a1d7c61df,0xdf951df141a1a141,0x411c56fc91df9331,0x9f919152f919b99b,0xaf7fb4af9191c915,0x1df977f81ff51df6,0x0c9af03f80f31fd6,0xaffb992ffb081df7,0x7fb1281df24fb6ff,0x9fb0c381df03ffb1,0xd717bafaaf54fdaf,0x27f0ccaf03f1fcf5,0xf61f0c980fe2f31f,0xd70cb91dfa91df03,0xa22fdaf98af103f6,0x190bf1141df171df,0x9feaf35fa1a1a55f,0x0df9b32ffaf9d2f7,0x6f0bf93af5c45f94,0xf5c2a1df940df9bd,0xb84f5c99b33f9b37,9702905]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 27 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[Jc,Je,Jd,Jb,Ja,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 27) (nx := stop_x_9) (decHints stop_P 40 [0x1f83fbcf9b73fd3f,0xf4d21fe8ff0f02f1,0x46f36f1c01ff7f63,0xf5dadc3f60fe0f9b,0xdb3fa3f9b1c93ff7,0x7f50f1c7df7f53f6,0x0000f7f40f1c70ff]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 22694798867865804
def wit : Circuit := ⟨[⟨.and, [0,2]⟩,⟨.and, [0,4]⟩,⟨.or, [7,3]⟩,⟨.not, [8]⟩,⟨.or, [6,9]⟩,⟨.or, [1,3]⟩,⟨.and, [10,11]⟩,⟨.and, [4,5]⟩,⟨.or, [12,13]⟩,⟨.and, [2,9]⟩,⟨.not, [13]⟩,⟨.or, [15,16]⟩,⟨.and, [17,14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 2) (p1 := 10) (p2 := 15) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_133829__k13

theorem PEqualNP.Outside.V_meta_133829__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (22694798867865804 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (22694798867865804 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_133829__k13.upper, PEqualNP.Outside.V_meta_133829__k13.lower⟩
