import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127580__k13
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
def w0 : Nat := 0xf000f0c
def w1 : Nat := 0xcc000000cc
def w2 : Nat := 0xcc0000cccc
def w3 : Nat := 0xcccccccccc
def w4 : Nat := 0xff00000000
def w5 : Nat := 0x30f00000000
def w6 : Nat := 0xf0c00000f00
def w7 : Nat := 0x30f0f0f0f0f0
def w8 : Nat := 0x330000003300
def w9 : Nat := 0x33000000ff00
def w10 : Nat := 0x3300ff00ff00
def w11 : Nat := 0x33cc000033cc
def w12 : Nat := 0x33ff00000000
def w13 : Nat := 0xcc0000000000
def w14 : Nat := 0xcc000000cc00
def w15 : Nat := 0xcc000000cccc
def w16 : Nat := 0xcc000000ff00
def w17 : Nat := 0xcc00cccccccc
def w18 : Nat := 0xcc00ff00ff00
def w19 : Nat := 0xcccc00000000
def w20 : Nat := 0xcccc0000cccc
def w21 : Nat := 0xccff00000000
def w22 : Nat := 0xccff0000cccc
def w23 : Nat := 0xf0fc0000f0fc
def w24 : Nat := 0xff0000000000
def w25 : Nat := 0xff000000ff00
def w26 : Nat := 0xff3300000000
def w27 : Nat := 0xff330000ff00
def w28 : Nat := 0xffcc00000000
def w29 : Nat := 0xffcc0000cccc
def w30 : Nat := 0xffcc0000ff00
def w31 : Nat := 0xffcc0000ffcc
def w32 : Nat := 0xffff00000000
def w33 : Nat := 0xa000a000a000a
def w34 : Nat := 0xc000c000c000c
def w35 : Nat := 0xf0000000f0000
def w36 : Nat := 0x13000000130000
def w37 : Nat := 0x32003000320030
def w38 : Nat := 0x3f0000003f0000
def w39 : Nat := 0x5a005a005a005a
def w40 : Nat := 0x5f0000005f0000
def w41 : Nat := 0xc000c000c000c0
def w42 : Nat := 0xcc000000cc0000
def w43 : Nat := 0xcc00cc00000000
def w44 : Nat := 0xcc00cc00cc00cc
def w45 : Nat := 0xcc00cccccccccc
def w46 : Nat := 0xcccccc00cccccc
def w47 : Nat := 0xf0000000f00000
def w48 : Nat := 0xf000f000f000f0
def w49 : Nat := 0xf0f0f000f0f0f0
def w50 : Nat := 0xfa000000fa0000
def w51 : Nat := 0xfa00aa00fa00aa
def w52 : Nat := 0xfa00f000fa00f0
def w53 : Nat := 0xfa00fa00fa00fa
def w54 : Nat := 0xfc00f000fc00f0
def w55 : Nat := 0xff000000ff0000
def w56 : Nat := 0xff00cc00ff00cc
def w57 : Nat := 0xff00ccffffcccc
def w58 : Nat := 0xff00ff00000000
def w59 : Nat := 0xff33ff00000000
def w60 : Nat := 0xffccff00000000
def w61 : Nat := 0x300030003000300
def w62 : Nat := 0x303030f00000000
def w63 : Nat := 0x30f0000030f0000
def w64 : Nat := 0x30f030f00000000
def w65 : Nat := 0xa0a00000a0a0000
def w66 : Nat := 0xa0a0a0a0a0a0a0a
def w67 : Nat := 0xa0aaaaa0a0aaaaa
def w68 : Nat := 0xa0f00000a0f0000
def w69 : Nat := 0xc00cccc0c00cccc
def w70 : Nat := 0xc0c00000c0c0000
def w71 : Nat := 0xc0c0c0c0c0c0c0c
def w72 : Nat := 0xc0c0f0c0c0c0f0c
def w73 : Nat := 0xc0ccccc0c0ccccc
def w74 : Nat := 0xccc0ccc0ccc0ccc
def w75 : Nat := 0xe0e0e0e0e0e0e0e
def w76 : Nat := 0xf0000000f000000
def w77 : Nat := 0xf000f000f000f00
def w78 : Nat := 0xf000f0c00000000
def w79 : Nat := 0xf000f0c0f000f00
def w80 : Nat := 0xf000f0c0f000f0c
def w81 : Nat := 0xf00ff000f00ff00
def w82 : Nat := 0xf0300000f030000
def w83 : Nat := 0xf0c0f000f0c0f00
def w84 : Nat := 0xf0c0f0c00000000
def w85 : Nat := 0xf0c0f0c0c0c0c0c
def w86 : Nat := 0xf0c0f0c0f000f00
def w87 : Nat := 0xf0c0f0c0f0c0f0c
def w88 : Nat := 0xf0f00000f0f0000
def w89 : Nat := 0xf0f03000f0f0f00
def w90 : Nat := 0xf0f0c0000000000
def w91 : Nat := 0xf0f0c000f0f0000
def w92 : Nat := 0xf0f0c000f0f0c0c
def w93 : Nat := 0xf0f0f0000000000
def w94 : Nat := 0xf0f0f0300000000
def w95 : Nat := 0xf0f0f030f0f0000
def w96 : Nat := 0xf0f0f0f00000000
def w97 : Nat := 0xff00ff00ff00ff0
def w98 : Nat := 0xfff00000fff0000
def w99 : Nat := 0x1313000013130000
def w100 : Nat := 0x2222222222222222
def w101 : Nat := 0x3000300030003000
def w102 : Nat := 0x3030303030303030
def w103 : Nat := 0x3030f0f03030f0f0
def w104 : Nat := 0x3033000030330000
def w105 : Nat := 0x3033303030333030
def w106 : Nat := 0x3033f0f03033f0f0
def w107 : Nat := 0x30f030f030f030f0
def w108 : Nat := 0x30f030f0f0f0f0f0
def w109 : Nat := 0x30f0f0f030f0f0f0
def w110 : Nat := 0x30fc30f030fc30f0
def w111 : Nat := 0x30fcf0f030fcf0f0
def w112 : Nat := 0x3232000032320000
def w113 : Nat := 0x3232222232322222
def w114 : Nat := 0x3232303032323030
def w115 : Nat := 0x3232323232323232
def w116 : Nat := 0x3300330000000000
def w117 : Nat := 0x3300330033003300
def w118 : Nat := 0x33003300ff00ff00
def w119 : Nat := 0x330033ff00000000
def w120 : Nat := 0x3300ff003300ff00
def w121 : Nat := 0x3333000033330000
def w122 : Nat := 0x3333330000000000
def w123 : Nat := 0x3333330033330000
def w124 : Nat := 0x3333330033333300
def w125 : Nat := 0x33333300ffffff00
def w126 : Nat := 0x3333333300000000
def w127 : Nat := 0x333333ff00000000
def w128 : Nat := 0x3333ff3300000000
def w129 : Nat := 0x3333ff330000ff00
def w130 : Nat := 0x333f0000333f0000
def w131 : Nat := 0x33cc33cc33cc33cc
def w132 : Nat := 0x33cc33cccccccccc
def w133 : Nat := 0x33cc33ccff00ff00
def w134 : Nat := 0x33f3000033f30000
def w135 : Nat := 0x33f300f033f300f0
def w136 : Nat := 0x33ff000033ff0000
def w137 : Nat := 0x33ff00cc33ff00cc
def w138 : Nat := 0x33ff33ff00000000
def w139 : Nat := 0x3f003f003f003f00
def w140 : Nat := 0x3f0c3f003f0c3f00
def w141 : Nat := 0x3f0cff003f0cff00
def w142 : Nat := 0x3f3300003f330000
def w143 : Nat := 0x3f330f003f330f00
def w144 : Nat := 0x3f3f00003f3f0000
def w145 : Nat := 0x4444444444444444
def w146 : Nat := 0x4c0c00004c0c0000
def w147 : Nat := 0x4c0c44004c0c4400
def w148 : Nat := 0x4c0c4c0c4c0c4c0c
def w149 : Nat := 0x4c0ccccc4c0ccccc
def w150 : Nat := 0x4c4c4c4c4c4c4c4c
def w151 : Nat := 0x5000f0f05000f0f0
def w152 : Nat := 0x5050000050500000
def w153 : Nat := 0x5050505050505050
def w154 : Nat := 0x5050f0f05050f0f0
def w155 : Nat := 0x5500550055005500
def w156 : Nat := 0x5540554055405540
def w157 : Nat := 0x5544550055445500
def w158 : Nat := 0x5550550055505500
def w159 : Nat := 0x5550555055505550
def w160 : Nat := 0x5555000055550000
def w161 : Nat := 0x5555cc0055550000
def w162 : Nat := 0x5555cc005555cc00
def w163 : Nat := 0x5555cc005555cccc
def w164 : Nat := 0x5555cc005555ff00
def w165 : Nat := 0x55f055f055f055f0
def w166 : Nat := 0x5a5a5a5a5a5a5a5a
def w167 : Nat := 0x5a5aaaaa5a5aaaaa
def w168 : Nat := 0x5a5af0f05a5af0f0
def w169 : Nat := 0x5f0f00005f0f0000
def w170 : Nat := 0x5f0f55005f0f5500
def w171 : Nat := 0x5f5f00005f5f0000
def w172 : Nat := 0x7070707070707070
def w173 : Nat := 0x7530f5f07530f5f0
def w174 : Nat := 0x7755330055550000
def w175 : Nat := 0x7755330077553300
def w176 : Nat := 0x8888888888888888
def w177 : Nat := 0x88cc000088cc0000
def w178 : Nat := 0x8a8a8a8a8a8a8a8a
def w179 : Nat := 0x8aaa8aaa8aaa8aaa
def w180 : Nat := 0xa0a00000a0a00000
def w181 : Nat := 0xa0a0a0a0a0a0a0a0
def w182 : Nat := 0xa0a0aaaaa0a0aaaa
def w183 : Nat := 0xa0a0f0f0a0a0f0f0
def w184 : Nat := 0xa0f00000a0f00000
def w185 : Nat := 0xa0f0a0f0a0f0a0f0
def w186 : Nat := 0xa2a0a2a0a2a0a2a0
def w187 : Nat := 0xa2a2a2a2a2a2a2a2
def w188 : Nat := 0xaa00aa00aa00aa00
def w189 : Nat := 0xaaaa0000aaaa0000
def w190 : Nat := 0xaaaa00ccaaaa00cc
def w191 : Nat := 0xaaaa33ffaaaa0000
def w192 : Nat := 0xaaaaaaaaaaaaaaaa
def w193 : Nat := 0xaaaaffccaaaa0000
def w194 : Nat := 0xaaafaaaaaaafaaaa
def w195 : Nat := 0xaaeeaaaaaaeeaaaa
def w196 : Nat := 0xaaeeaaeeaaeeaaee
def w197 : Nat := 0xaaf0aaf0aaf0aaf0
def w198 : Nat := 0xaafaaafaaafaaafa
def w199 : Nat := 0xaaff0000aaff0000
def w200 : Nat := 0xaaffaaaaaaffaaaa
def w201 : Nat := 0xaeaeaeaeaeaeaeae
def w202 : Nat := 0xafaf0000afaf0000
def w203 : Nat := 0xafafaaaaafafaaaa
def w204 : Nat := 0xb3f30000b3f30000
def w205 : Nat := 0xbabababababababa
def w206 : Nat := 0xbabafafababafafa
def w207 : Nat := 0xbbaa3300aaaa0000
def w208 : Nat := 0xc00cc00cc00cc00c
def w209 : Nat := 0xc0c00000c0c00000
def w210 : Nat := 0xc0c0c0c0c0c0c0c0
def w211 : Nat := 0xc0c0ccccc0c0cccc
def w212 : Nat := 0xc0cc0000c0cc0000
def w213 : Nat := 0xc0cc00ccc0cc00cc
def w214 : Nat := 0xc0ccc0c0c0ccc0c0
def w215 : Nat := 0xc0ccc0ccc0ccc0cc
def w216 : Nat := 0xc0ccccccc0cccccc
def w217 : Nat := 0xc0f0c0f0c0f0c0f0
def w218 : Nat := 0xc0ff0000c0ff0000
def w219 : Nat := 0xc0ffc0c0c0ffc0c0
def w220 : Nat := 0xc8c8c8c8c8c8c8c8
def w221 : Nat := 0xc8ccc0c0c8ccc0c0
def w222 : Nat := 0xcc000000cc000000
def w223 : Nat := 0xcc00cc0000000000
def w224 : Nat := 0xcc00cc00cc00cc00
def w225 : Nat := 0xcc00cc00cccccccc
def w226 : Nat := 0xcc00cc00ff00ff00
def w227 : Nat := 0xcc00cccccc00cccc
def w228 : Nat := 0xcc0c0000cc0c0000
def w229 : Nat := 0xcc0c0c0ccc0c0c0c
def w230 : Nat := 0xcc0ccc00cc0ccc00
def w231 : Nat := 0xcc0ccc0ccc0ccc0c
def w232 : Nat := 0xcc0ccccccc0ccccc
def w233 : Nat := 0xccc0ccc0ccc0ccc0
def w234 : Nat := 0xcccc0000cccc0000
def w235 : Nat := 0xcccc00cc00000000
def w236 : Nat := 0xcccc00cccccc0000
def w237 : Nat := 0xcccc00cccccc00cc
def w238 : Nat := 0xcccc00cccccccccc
def w239 : Nat := 0xcccc33cccccc33cc
def w240 : Nat := 0xccccc0c0ccccc0cc
def w241 : Nat := 0xcccccc0000000000
def w242 : Nat := 0xcccccc00cccc0000
def w243 : Nat := 0xcccccc00cccccc00
def w244 : Nat := 0xcccccc00cccccccc
def w245 : Nat := 0xcccccc00ffffff00
def w246 : Nat := 0xcccccccc00000000
def w247 : Nat := 0xcccccccccccccccc
def w248 : Nat := 0xccccccff00000000
def w249 : Nat := 0xccccffcc00000000
def w250 : Nat := 0xccccffcc0000ff00
def w251 : Nat := 0xccccffccccccffcc
def w252 : Nat := 0xccfc0000ccfc0000
def w253 : Nat := 0xccfc00f0ccfc00f0
def w254 : Nat := 0xccfcccfcccfcccfc
def w255 : Nat := 0xccff0000ccff0000
def w256 : Nat := 0xccffcc0000ff0000
def w257 : Nat := 0xccffccff00000000
def w258 : Nat := 0xccffccffcccccccc
def w259 : Nat := 0xcfcc0f00cfcc0f00
def w260 : Nat := 0xcfccff00cfccff00
def w261 : Nat := 0xddcc5500ddcc5500
def w262 : Nat := 0xe0e0e0e0e0e0e0e0
def w263 : Nat := 0xececccccececcccc
def w264 : Nat := 0xecececececececec
def w265 : Nat := 0xecfca0f0ecfca0f0
def w266 : Nat := 0xeeeeeeeeeeeeeeee
def w267 : Nat := 0xf000f000f000f000
def w268 : Nat := 0xf000f0f0f000f0f0
def w269 : Nat := 0xf00ff0f0f00ff0f0
def w270 : Nat := 0xf030f030f030f030
def w271 : Nat := 0xf0f00000f0f00000
def w272 : Nat := 0xf0f0f0f0f0f0f0f0
def w273 : Nat := 0xf0f0f3fff0f0f0f0
def w274 : Nat := 0xf0f0fcf0f0f0f0f0
def w275 : Nat := 0xf0fc0000f0fc0000
def w276 : Nat := 0xf0fc00ccf0fc00cc
def w277 : Nat := 0xf0fcf0f0f0fcf0f0
def w278 : Nat := 0xf0fcf0fcf0fcf0fc
def w279 : Nat := 0xf0fcfcfcf0fcfcfc
def w280 : Nat := 0xf0ff0000f0ff0000
def w281 : Nat := 0xf0fff0f0f0fff0f0
def w282 : Nat := 0xf0fff0f300000000
def w283 : Nat := 0xf3f0f3f0f3f0f3f0
def w284 : Nat := 0xf3f0ff00f3f0ff00
def w285 : Nat := 0xf3f0fff0f3f0fff0
def w286 : Nat := 0xf3f30000f3f30000
def w287 : Nat := 0xf3fff0f0f3fff0f0
def w288 : Nat := 0xf5f00000f5f00000
def w289 : Nat := 0xf5f05500f5f05500
def w290 : Nat := 0xf5f0f5f0f5f0f5f0
def w291 : Nat := 0xf5f50000f5f50000
def w292 : Nat := 0xf5f5a0a0f5f5a0a0
def w293 : Nat := 0xf5f5f0f0f5f5f0f0
def w294 : Nat := 0xf8f8f8f8f8f8f8f8
def w295 : Nat := 0xfafa0000fafa0000
def w296 : Nat := 0xfafaaaaafafaaaaa
def w297 : Nat := 0xfafaf0f0fafaf0f0
def w298 : Nat := 0xfafafafafafafafa
def w299 : Nat := 0xfafff0f0fafff0f0
def w300 : Nat := 0xfc00f0f0fc00f0f0
def w301 : Nat := 0xfc0cf0f0fc0cf0f0
def w302 : Nat := 0xfcf00000fcf00000
def w303 : Nat := 0xfcf0cc00fcf0cc00
def w304 : Nat := 0xfcf0f0f0fcf0f0f0
def w305 : Nat := 0xfcf0fcf0f0f0f0f0
def w306 : Nat := 0xfcf0fcf0fcf0fcf0
def w307 : Nat := 0xfcf0fcfcfcf0fcfc
def w308 : Nat := 0xfcfc0000fcfc0000
def w309 : Nat := 0xfcfcf0f0fcfcf0f0
def w310 : Nat := 0xfcfcfcf0f0f0f0f0
def w311 : Nat := 0xfcfcfcf0fcfcfcf0
def w312 : Nat := 0xfcfcfcfcfcfcfcfc
def w313 : Nat := 0xfcfffcf0f0fff0f0
def w314 : Nat := 0xff000000ff000000
def w315 : Nat := 0xff003300ff003300
def w316 : Nat := 0xff003300ff00ff00
def w317 : Nat := 0xff00cc0000000000
def w318 : Nat := 0xff00cc00ff000000
def w319 : Nat := 0xff00cc00ff00cc00
def w320 : Nat := 0xff00cc00ffffcccc
def w321 : Nat := 0xff00ff0000000000
def w322 : Nat := 0xff00ff00ff00ff00
def w323 : Nat := 0xff00ff3300000000
def w324 : Nat := 0xff00ffcc00000000
def w325 : Nat := 0xff00ffccff00ff00
def w326 : Nat := 0xff00ffccff00ffcc
def w327 : Nat := 0xff0c0000ff0c0000
def w328 : Nat := 0xff0cff00ff0cff00
def w329 : Nat := 0xff0cff0cff0cff0c
def w330 : Nat := 0xff0f0000ff0f0000
def w331 : Nat := 0xff0fff00ff0fff00
def w332 : Nat := 0xff30fff0ff30fff0
def w333 : Nat := 0xff330000ff330000
def w334 : Nat := 0xff33ff3300000000
def w335 : Nat := 0xff33ff33cc00cc00
def w336 : Nat := 0xff33ff33ff00ff00
def w337 : Nat := 0xffa00000ffa00000
def w338 : Nat := 0xffa0ff00ffa0ff00
def w339 : Nat := 0xffa0ffa0ffa0ffa0
def w340 : Nat := 0xffa0ffaaffa0ffaa
def w341 : Nat := 0xffa0fff0ffa0fff0
def w342 : Nat := 0xffc00000ffc00000
def w343 : Nat := 0xffc0c0c0ffc0c0c0
def w344 : Nat := 0xffc0ff00ffc0ff00
def w345 : Nat := 0xffc0ffc0ffc0ffc0
def w346 : Nat := 0xffc0ffccffc0ffcc
def w347 : Nat := 0xffccff00ffccff00
def w348 : Nat := 0xffccffcc00000000
def w349 : Nat := 0xffccffcccccccccc
def w350 : Nat := 0xffccffccff00ff00
def w351 : Nat := 0xffccffccffccffcc
def w352 : Nat := 0xffecccccffeccccc
def w353 : Nat := 0xffecffccffecffcc
def w354 : Nat := 0xfff00000fff00000
def w355 : Nat := 0xfff0f0f0fff0f0f0
def w356 : Nat := 0xfff0fcf0f0f0f0f0
def w357 : Nat := 0xfff0ff00fff0ff00
def w358 : Nat := 0xfff0fff0fff0fff0
def w359 : Nat := 0xfff0fffcf0f0f0f0
def w360 : Nat := 0xfff30000fff30000
def w361 : Nat := 0xfff3f0f0fff3f0f0
def w362 : Nat := 0xfff3ff00fff3ff00
def w363 : Nat := 0xffff0000ffff0000
def w364 : Nat := 0xffff00cc00000000
def w365 : Nat := 0xffff00ccffff0000
def w366 : Nat := 0xffff00ccffff00cc
def w367 : Nat := 0xffff00ccffffcccc
def w368 : Nat := 0xffff00ff00000000
def w369 : Nat := 0xffff00ffffff0000
def w370 : Nat := 0xffff3300ffff0000
def w371 : Nat := 0xffff3300ffff3300
def w372 : Nat := 0xffff3300ffffff00
def w373 : Nat := 0xffff333300000000
def w374 : Nat := 0xffff3333ffff0000
def w375 : Nat := 0xffff33ff00000000
def w376 : Nat := 0xffff33ffffff0000
def w377 : Nat := 0xffffcc0000000000
def w378 : Nat := 0xffffcc00ffff0000
def w379 : Nat := 0xffffcc00ffffcc00
def w380 : Nat := 0xffffcc00ffffcccc
def w381 : Nat := 0xffffcc00ffffff00
def w382 : Nat := 0xffffcccc00000000
def w383 : Nat := 0xffffccccffff0000
def w384 : Nat := 0xffffccccffffcccc
def w385 : Nat := 0xffffccffffff0000
def w386 : Nat := 0xfffff3f0fffffff0
def w387 : Nat := 0xfffffcf0f0f0f0f0
def w388 : Nat := 0xfffffcf0fffff0f0
def w389 : Nat := 0xfffffcf0fffffcfc
def w390 : Nat := 0xffffff0000000000
def w391 : Nat := 0xffffff00ffff0000
def w392 : Nat := 0xffffff00ffffff00
def w393 : Nat := 0xffffff3300000000
def w394 : Nat := 0xffffff33ffff0000
def w395 : Nat := 0xffffffccffff0000
def w396 : Nat := 0xffffffff00000000

def s0_T : Nat := 7378697629483820646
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
def s0_PM : List Nat := s0_t.mts.map (Nat.pow 2)
def s0_QM : List Nat := s0_t.xts.map (Nat.pow 2)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 (Nat.pow 2 2 - 1) 2 2 (Nat.pow 2 2) (mkRep 2 2) (Nat.pow 2 4 - 1) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w192,w247]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 1880844493789993498
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  simp only [s1_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s1_s_0
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := s1_t.mts.map (Nat.pow 2)
def s1_QM : List Nat := s1_t.xts.map (Nat.pow 2)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := [[w192,w247,w272]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [0x1e0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 1 = s1_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 1446803456761533460
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  simp only [s2_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s2_s_0
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,4],[0,1,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := s2_t.mts.map (Nat.pow 2)
def s2_QM : List Nat := s2_t.xts.map (Nat.pow 2)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 (Nat.pow 2 6 - 1) 2 6 (Nat.pow 2 6) (mkRep 6 2) (Nat.pow 2 12 - 1) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_3 : List (List Nat) := [[w192,w247,w272]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [0x1e0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 1 = s2_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3182967604875373612
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  simp only [s3_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s3_s_0
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := s3_t.mts.map (Nat.pow 2)
def s3_QM : List Nat := s3_t.xts.map (Nat.pow 2)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_3 : List (List Nat) := [[w192,w247,w272]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [0x1e0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 1 = s3_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 4774451407313060418
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,6],[0,2,3,4,5,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := s4_t.mts.map (Nat.pow 2)
def s4_QM : List Nat := s4_t.xts.map (Nat.pow 2)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 (Nat.pow 2 6 - 1) 2 6 (Nat.pow 2 6) (mkRep 6 2) (Nat.pow 2 12 - 1) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,2,8,7,6,11,5,4,10,1,9,3,13,14,12]]
def s4_d_2 : List (List Nat) := [[w66,w153,w247],[w75,w192,w247],[w100,w145,w272],[w115,w192,w272],[w150,w192,w272],[w172,w192,w247],[w178,w247,w272],[w187,w247,w272],[w192,w210,w312],[w192,w220,w272],[w192,w247,w262],[w192,w247,w294],[w192,w264,w272],[w201,w247,w272],[w205,w247,w272]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 15 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w66,w192,w247,w272],[w71,w192,w247,w272],[w100,w192,w247,w272],[w102,w192,w247,w272],[w145,w192,w247,w272],[w153,w192,w247,w272],[w176,w192,w247,w272],[w181,w192,w247,w272],[w192,w210,w247,w272],[w192,w247,w266,w272],[w192,w247,w272,w298],[w192,w247,w272,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 15) (nx := s4_x_2) (decHints s4_P 18 [0x273b650142b131b0,0x20ba98]) s4_cfg (s4_l_2) s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 12 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w192,w247,w272]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 12) (nx := s4_x_3) (decHints s4_P 12 [0xb952608371a4]) s4_cfg (s4_l_3) s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 1 = s4_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 4813295546813661900
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (723401728380766730,3,[1,3],false) := mkSlice (w := 1) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false),(723401728380766730,3,[1,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  simp only [s5_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s5_s_0
  · exact s5_s_1
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(2,0,1)]),(0,[(0,0,1)]),(0,[(2,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2),(2,0,3)]),(0,[(0,0,1),(1,2,3)])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,6,7,9,14],[0,1,4,5,8,10,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := s5_t.mts.map (Nat.pow 2)
def s5_QM : List Nat := s5_t.xts.map (Nat.pow 2)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 8 8 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,9,10,4,8,2,11,3,5,1,6,7,12,13]]
def s5_d_4 : List (List Nat) := [[w71,w187,w247,w272,w322],[w71,w192,w247,w312,w322],[w100,w176,w247,w272,w322],[w176,w192,w247,w294,w322],[w187,w247,w272,w322],[w192,w247,w294,w322]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 6 [0x1e0b1ea3e0]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 6 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[w71,w192,w247,w272,w322],[w100,w192,w247,w272,w322],[w176,w192,w247,w272,w322],[w192,w247,w272,w312,w322]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 6) (nx := s5_x_4) (decHints s5_P 60 [0x1e301001b042e0,0x21e54e0230e01033,0xe02b061e021e52e0,0x3e01e70e02001e71,0x2e8011e010088]) s5_cfg (s5_l_4) s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
theorem s5_n_5 : 4 = s5_d_5.length := rfl
def s5_d_6 : List (List Nat) := [[w192,w247,w272,w322]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := levelStep_fast (nl := 4) (nx := s5_x_5) (decHints s5_P 13 [0x7e904603e92e0102]) s5_cfg (s5_l_5) s5_n_5 rfl (by decide +kernel)
def s5_x_6 := toC16 s5_d_6
theorem s5_n_6 : 1 = s5_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_l_6 (by decide +kernel)

def s6_T : Nat := 13310591802206107832
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,4,5,7],[0,1,2,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := s6_t.mts.map (Nat.pow 2)
def s6_QM : List Nat := s6_t.xts.map (Nat.pow 2)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w192,w247,w272]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 1 = s6_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 12360317780800088968
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,7,8,9,11,13,15],[0,1,2,4,5,6,10,12,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := s7_t.mts.map (Nat.pow 2)
def s7_QM : List Nat := s7_t.xts.map (Nat.pow 2)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[w192,w247,w272,w322]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 1 = s7_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 4787399453813260912
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (17361641481138401520,3,[0,1,3],true) := mkSlice (w := 4) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s8_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (2459565876494606882,3,[2,3],false) := mkSlice (w := 1) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(17361641481138401520,3,[0,1,3],true),(18374966859414961920,5,[0,1,2],false),(2459565876494606882,3,[2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  simp only [s8_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s8_s_0
  · exact s8_s_1
  · exact s8_s_2
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[(0,0,2)]),(1,[]),(0,[]),(1,[(2,2,1)]),(1,[(1,1,2)]),(1,[(2,0,2)]),(1,[(2,2,1),(2,0,3)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[4,5,6,9,14],[0,1,2,3,7,8,10,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := s8_t.mts.map (Nat.pow 2)
def s8_QM : List Nat := s8_t.xts.map (Nat.pow 2)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 8 8 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,3,8,9,1,10,12,11,4,2,13,5,14,7,6]]
def s8_d_2 : List (List Nat) := [[w117,w178,w217],[w117,w178,w283]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [0x0]) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w61,w192,w217,w247],[w102,w117,w178,w272],[w102,w117,w192,w217],[w102,w117,w192,w283],[w117,w178,w272],[w117,w179,w247,w272],[w117,w186,w247,w272]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 2) (nx := s8_x_2) (decHints s8_P 7 [0x23032]) s8_cfg (s8_l_2) s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 7 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w61,w117,w192,w247,w272],[w101,w117,w192,w247,w272],[w102,w117,w192,w272],[w102,w178,w247,w272,w322],[w117,w192,w217,w247,w272],[w117,w192,w247,w272,w283],[w178,w247,w272,w322]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 7) (nx := s8_x_3) (decHints s8_P 32 [0x70060300440ba028,0x40701b540230e05,0x62b2e]) s8_cfg (s8_l_3) s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 7 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w66,w192,w247,w272,w322],[w102,w192,w247,w272,w322],[w117,w192,w247,w272],[w181,w192,w247,w272,w322],[w192,w247,w272,w312,w322]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 7) (nx := s8_x_4) (decHints s8_P 59 [0x76e011001e3b4e01,0xe012e01e800111b0,0x5ce062a3442e0582,0xe4011e01e43e011,0x1e0b1e01017e0]) s8_cfg (s8_l_4) s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 5 = s8_d_5.length := rfl
def s8_d_6 : List (List Nat) := [[w192,w247,w272,w322]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 5) (nx := s8_x_5) (decHints s8_P 18 [0x9030601e902071e0,0x1e951e]) s8_cfg (s8_l_5) s8_n_5 rfl (by decide +kernel)
def s8_x_6 := toC16 s8_d_6
theorem s8_n_6 : 1 = s8_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 5783273117241724994
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s9_B s4_B s4_L (by decide +kernel)
def s9_Z : List SliceD := [(3689348814741910323,5,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s9_s_0
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,6,12,14],[0,2,3,4,5,7,8,9,10,11,13,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := s9_t.mts.map (Nat.pow 2)
def s9_QM : List Nat := s9_t.xts.map (Nat.pow 2)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 (Nat.pow 2 12 - 1) 4 12 (Nat.pow 2 12) (mkRep 12 4) (Nat.pow 2 48 - 1) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_5 : List (List Nat) := [[w192,w247,w272,w322]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [0xbfe0]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 1 = s9_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 5783308499182317680
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,17,25),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (3689348814741910323,7,[0,2,3,4],false) := mkSlice (w := 0) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (17361641481138401520,4,[0,1,3,4],true) := mkSlice (w := 4) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_5 : SliceProp true s10_R s10_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_6 : SliceProp true s10_R s10_T (3689292520605548544,5,[0,2,3],false) := mkSlice (w := 16) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_7 : SliceProp true s10_R s10_T (67555025218437360,3,[0,1,4],true) := mkSlice (w := 4) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_8 : SliceProp true s10_R s10_T (71776119077928960,5,[0,1,2],false) := mkSlice (w := 16) s10_B s4_B s4_L (by decide +kernel)
def s10_Z : List SliceD := [(3689348814741910323,7,[0,2,3,4],false),(17361641481138401520,4,[0,1,3,4],true),(71777214294589695,7,[0,1,2,4],false),(18446462603027742720,6,[0,1,2,3],false),(2459565876494606882,4,[2,3,4],false),(47851476196393130,4,[1,2,4],false),(3689292520605548544,5,[0,2,3],false),(67555025218437360,3,[0,1,4],true),(71776119077928960,5,[0,1,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  simp only [s10_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s10_s_0
  · exact s10_s_1
  · exact s10_s_2
  · exact s10_s_3
  · exact s10_s_4
  · exact s10_s_5
  · exact s10_s_6
  · exact s10_s_7
  · exact s10_s_8
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(8,[]),(5,[]),(8,[(0,0,2)]),(1,[]),(4,[(2,2,1)]),(7,[]),(8,[(2,2,0)]),(8,[(2,0,2)]),(3,[(2,2,0)]),(6,[(0,0,1),(1,2,3)]),(3,[(2,0,2)]),(3,[(1,0,2)]),(0,[(0,1,3)]),(0,[(0,0,1)]),(0,[(0,0,1),(1,2,4)]),(0,[(2,3,1)]),(0,[(0,0,3)]),(2,[(0,0,2)]),(0,[(2,0,1)]),(0,[]),(0,[(0,1,3),(2,3,2)]),(0,[(0,0,3),(2,3,2)]),(2,[(2,0,2)]),(8,[(1,0,2)]),(0,[(2,3,2)]),(0,[(2,3,1),(2,0,4)]),(2,[]),(8,[(0,0,2),(1,1,3)]),(0,[(0,0,1),(0,3,4)]),(0,[(0,0,3),(1,1,4)]),(0,[(0,0,3),(2,1,4)]),(0,[(0,0,1),(2,3,2)]),(0,[(0,1,3),(2,3,1)]),(0,[(0,1,3),(0,0,3)]),(0,[(0,1,3),(2,0,4)]),(3,[(2,0,2),(2,2,0)]),(0,[(0,0,1),(2,0,1)]),(0,[(2,0,1),(2,3,4)]),(0,[(2,0,1),(2,3,2)]),(0,[(0,0,3),(2,4,1)]),(0,[(0,0,1),(2,3,4)]),(6,[(1,0,1),(2,3,2)]),(0,[(0,0,1),(0,0,3)]),(3,[(1,0,2),(2,4,1)]),(0,[(2,3,2),(0,0,3),(2,1,5)]),(0,[(0,0,1),(0,3,4),(2,3,2)]),(0,[(2,0,1),(2,3,4),(2,3,2)]),(0,[(2,3,2),(0,1,3),(2,0,5)]),(0,[(0,0,3),(0,0,1),(2,3,2)]),(2,[(0,0,2),(2,0,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[4,5,6,12,13,14,17,22,28,30],[0,1,2,3,7,8,9,10,11,15,16,18,19,20,21,23,24,25,26,27,29,31])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := s10_t.mts.map (Nat.pow 2)
def s10_QM : List Nat := s10_t.xts.map (Nat.pow 2)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 51 51 (Nat.pow 2 22 - 1) 10 22 (Nat.pow 2 22) (mkRep 22 10) (Nat.pow 2 220 - 1) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,2,3,1,4,5,9,11,54,10,12,6,56,53,7,57],[61,8,55,72,18,59,62,75,79,65,66,69,67,90,87,28],[51,58,60,63,64,74,82,76,68,85,86,88,95,99,36,52],[94,24,71,70,73,21,83,77,80,93,98,89,100,97,23,78],[81,92,91,101,102,96,84,32,22,26,13,15,150,14,44,34],[39,29,111,118,42,45,46,104,107,103,144,135,35,140,149,109],[113,120,121,128,25,16,17,20,27,48,49,47,106,105,40,117],[110,37,50,33,108,112,114,31,115,122,119,41,124,125,127,146],[133,129,43,130,152,139,138,137,143,148,30,19,136,134,132,147],[145,158,151,126,159,123,155,131,116,141,156,142,157,38,153,154]]
def s10_d_3 : List (List Nat) := [[w36,w192,w263,w272],[w36,w192,w272,w352],[w40,w154,w192,w247],[w40,w192,w263,w272],[w40,w192,w272,w352],[w55,w154,w192,w263],[w171,w192,w272,w352]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 7 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w37,w114,w192,w272,w363],[w39,w166,w247,w272,w363],[w39,w181,w247,w272,w363],[w40,w180,w192,w247,w272],[w40,w181,w189,w247,w272],[w40,w189,w192,w247,w272],[w40,w192,w247,w271,w272],[w40,w192,w247,w272,w337],[w50,w181,w247,w272,w295],[w50,w181,w247,w272,w363],[w50,w192,w247,w271,w272],[w55,w65,w154,w192,w247],[w55,w66,w154,w192,w247],[w55,w67,w153,w247,w272],[w55,w67,w180,w247,w272],[w55,w67,w181,w247,w272],[w55,w113,w192,w271,w272],[w55,w114,w189,w192,w272],[w55,w115,w181,w272,w363],[w55,w115,w192,w271,w272],[w55,w153,w247,w272,w291],[w55,w154,w180,w192,w247],[w55,w154,w181,w189,w247],[w55,w154,w181,w192,w247],[w55,w166,w247,w272,w363],[w55,w180,w192,w263,w272],[w55,w181,w189,w247,w297],[w55,w181,w192,w263,w272],[w55,w181,w247,w272,w291],[w55,w181,w247,w272,w295],[w55,w189,w192,w263,w272],[w55,w192,w263,w271,w272],[w55,w192,w263,w272],[w99,w192,w263,w272,w322],[w112,w114,w192,w272,w322],[w115,w181,w272,w339,w363],[w154,w171,w192,w247,w322],[w154,w192,w247,w338,w363],[w154,w192,w247,w339,w363],[w154,w192,w263,w322,w363],[w166,w247,w272,w339,w363],[w167,w247,w272,w322,w363],[w168,w192,w247,w322,w363],[w171,w192,w247,w272,w337],[w171,w192,w263,w272,w322],[w181,w192,w272,w352,w363],[w181,w247,w272,w295,w339],[w192,w247,w271,w272,w340],[w192,w247,w297,w338,w363],[w192,w247,w297,w339,w363],[w192,w263,w272,w338,w363],[w192,w263,w272,w339,w363],[w192,w263,w272,w353,w363],[w192,w263,w297,w322,w363],[w192,w272,w337,w352,w363],[w192,w272,w339,w352,w363],[w192,w272,w352,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 7) (nx := s10_x_3) (decHints s10_P 35 [0xd2b3d7b2b2b8191f,0xc1b84c1b84c2b1b3,0xb984b1b0e2b5c5c4,0x4d97b7b5c9884]) s10_cfg (s10_l_3) s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
set_option maxHeartbeats 0 in
theorem s10_n_4 : 57 = s10_d_4.length := by decide +kernel
def s10_d_5 : List (List Nat) := [[w33,w181,w247,w272,w339,w363],[w33,w192,w247,w272,w339,w363],[w40,w171,w192,w247,w272,w363],[w40,w181,w192,w247,w272,w363],[w40,w192,w247,w272,w339,w363],[w40,w192,w247,w272,w363],[w50,w192,w247,w272,w295],[w50,w192,w247,w272,w295,w363],[w50,w192,w247,w272,w363],[w51,w192,w247,w271,w272,w363],[w52,w189,w192,w247,w272,w363],[w52,w192,w247,w272,w363],[w53,w181,w247,w272,w363],[w53,w192,w247,w271,w272,w363],[w55,w65,w189,w192,w247,w272],[w55,w66,w153,w247,w272,w363],[w55,w66,w181,w247,w272,w363],[w55,w66,w189,w192,w247,w272],[w55,w66,w192,w247,w271,w272],[w55,w66,w192,w247,w272,w291],[w55,w67,w192,w247,w271,w272],[w55,w67,w192,w247,w272],[w55,w115,w192,w272,w363],[w55,w152,w192,w247,w271,w272],[w55,w153,w189,w247,w272],[w55,w153,w192,w247,w271,w272],[w55,w154,w189,w192,w247,w272],[w55,w154,w192,w247,w272],[w55,w180,w181,w192,w247,w272],[w55,w180,w189,w192,w247,w272],[w55,w180,w192,w247,w271,w272],[w55,w180,w192,w247,w272],[w55,w181,w189,w192,w247,w272],[w55,w181,w189,w247,w272],[w55,w181,w192,w247,w271,w272],[w55,w181,w247,w272,w298,w363],[w55,w189,w192,w247,w272,w297],[w55,w192,w202,w247,w272],[w55,w192,w247,w271,w272,w296],[w55,w192,w247,w271,w272,w298],[w55,w192,w247,w272,w291],[w55,w192,w247,w272,w295],[w65,w154,w192,w247,w322,w363],[w66,w154,w192,w247,w322,w363],[w66,w181,w247,w272,w339,w363],[w66,w192,w247,w272,w339,w363],[w67,w152,w247,w272,w322,w363],[w67,w153,w247,w272,w322,w363],[w67,w180,w247,w272,w322,w363],[w67,w181,w247,w272,w322,w363],[w67,w189,w247,w271,w272,w322],[w88,w192,w247,w272,w339,w363],[w88,w192,w247,w272,w340,w363],[w113,w192,w271,w272,w322,w363],[w114,w189,w192,w272,w322,w363],[w114,w192,w272,w322,w363],[w115,w181,w272,w322,w363],[w115,w192,w271,w272,w322,w363],[w153,w189,w247,w271,w272,w322],[w153,w247,w272,w291,w322,w363],[w154,w180,w192,w247,w322,w363],[w154,w181,w189,w247,w322,w363],[w154,w181,w192,w247,w322,w363],[w154,w189,w192,w247,w271,w322],[w160,w181,w247,w272,w339,w363],[w166,w181,w247,w272,w322,w363],[w166,w247,w272,w322,w363],[w171,w180,w192,w247,w272,w322],[w171,w181,w189,w247,w272,w322],[w171,w189,w192,w247,w272,w322],[w171,w192,w247,w271,w272,w322],[w171,w192,w247,w272,w339,w363],[w180,w192,w247,w272,w338,w363],[w180,w192,w247,w272,w339,w363],[w180,w192,w247,w297,w322,w363],[w180,w192,w263,w272,w322,w363],[w180,w247,w272,w296,w322,w363],[w181,w189,w247,w271,w272,w322],[w181,w189,w247,w272,w339,w363],[w181,w189,w247,w297,w322,w363],[w181,w192,w247,w272,w337,w363],[w181,w192,w247,w272,w338,w363],[w181,w192,w247,w297,w322,w363],[w181,w192,w263,w272,w322,w363],[w181,w247,w272,w291,w322,w363],[w181,w247,w272,w292,w322,w363],[w181,w247,w272,w295,w322],[w181,w247,w272,w295,w322,w363],[w181,w247,w272,w298,w339,w363],[w182,w192,w247,w271,w272,w322],[w182,w192,w247,w272,w340,w363],[w183,w192,w247,w272,w341,w363],[w189,w192,w247,w271,w297,w322],[w189,w192,w247,w272,w291,w322],[w189,w192,w247,w272,w338,w363],[w189,w192,w247,w272,w339,w363],[w189,w192,w263,w272,w322,w363],[w189,w247,w271,w272,w296,w322],[w192,w202,w247,w271,w272,w322],[w192,w247,w271,w272,w295,w322],[w192,w247,w271,w272,w338,w363],[w192,w247,w271,w272,w339,w363],[w192,w247,w272,w337,w339,w363],[w192,w247,w272,w337,w363],[w192,w247,w272,w338,w363],[w192,w247,w272,w340,w363],[w192,w247,w272,w341,w363],[w192,w263,w271,w272,w322,w363],[w192,w263,w272,w322,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 57) (nx := s10_x_4) (decHints s10_P 404 [0x9926c7b28385d0e1,0xb115594b0e91b96c,0x1155116d5b550e1a,0x1f15b6d5b550e17c,0x2b14491f91f441e9,0xbbb225b000e17c01,0xdba8c0e2db13d7dc,0xe2f2ebe2f0e6beb3,0xc5511559cfb33e2f,0x50e3b2231f8d0e50,0xb669c221e520e5a5,0x1e3ba1f0e3b9dbb8,0xa1f8cac28ba1fa1f,0xb1ac40ffb2822a1f,0x6adbc4b38b550f71,0xcc7ebb1f2280e2eb,0xb368bb1fb1fbdb1f,0x3f2f227b221ac221,0xb39dcdf2ff2f1e53,0x3b1dd0ccb7cfb224,0x50e3bdc53b3bcd3b,0xd35b71cad35b622e,0x7ddb1103f03f78da,0xd111e53303f03f72,0xf18cbbed33550e1d,0xcfdfb0eb3d3d9c60,0x2e0b31fec5c0bdc1,0x8d0c11fc3e031f,0x9d8b3c0d2c3d3d7d,0xd1170f2bac3c00f0,0x7b3c1d80cb11e04,0xd980f5d224b03c1b,0xdc1f8300f990f810,0xfcc1d4c80f2c02de,0xf5d0e2cd7b24460,0xf1d4c4c90f10f11a,0xb11e0120f0e0db40,0x20f2bfc70fdd17ca,0xf10f1b0d2d011fd,0xb041f50f2cc1f1b0,0xf23f96c913f4b4b5,0x10e9fd8e96c1e9d1,0xb0f4c4ce1fbc3e91,0xbd1e4c]) s10_cfg (s10_l_4) s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxHeartbeats 0 in
theorem s10_n_5 : 109 = s10_d_5.length := by decide +kernel
def s10_d_6 : List (List Nat) := [[w53,w192,w247,w272,w363],[w55,w66,w192,w247,w272,w363],[w55,w153,w192,w247,w272,w363],[w55,w181,w192,w247,w272,w363],[w55,w189,w192,w247,w272],[w55,w192,w247,w271,w272],[w55,w192,w247,w272,w298,w363],[w65,w189,w192,w247,w272,w322,w363],[w65,w192,w247,w272,w322,w363],[w66,w153,w247,w272,w322,w363],[w66,w181,w192,w247,w272,w322,w363],[w66,w181,w247,w272,w322,w363],[w66,w189,w192,w247,w272,w322,w363],[w66,w192,w247,w271,w272,w322,w363],[w66,w192,w247,w272,w291,w322,w363],[w67,w192,w247,w271,w272,w322,w363],[w67,w192,w247,w272,w322,w363],[w88,w153,w192,w247,w272,w322,w363],[w88,w181,w192,w247,w272,w322,w363],[w88,w182,w192,w247,w272,w322,w363],[w88,w192,w203,w247,w272,w322,w363],[w88,w192,w247,w271,w272,w322],[w115,w192,w272,w322,w363],[w152,w192,w247,w271,w272,w322,w363],[w153,w189,w247,w272,w322,w363],[w153,w192,w247,w271,w272,w322,w363],[w154,w189,w192,w247,w272,w322,w363],[w154,w192,w247,w272,w322,w363],[w160,w181,w247,w272,w322,w363],[w171,w181,w192,w247,w272,w322,w363],[w171,w192,w247,w272,w322,w363],[w180,w181,w192,w247,w272,w322,w363],[w180,w189,w192,w247,w272,w322,w363],[w180,w192,w247,w271,w272,w322,w363],[w180,w192,w247,w272,w322,w363],[w181,w189,w192,w247,w272,w322,w363],[w181,w189,w247,w272,w322,w363],[w181,w192,w247,w271,w272,w322,w363],[w181,w192,w247,w272,w339,w363],[w181,w247,w272,w298,w322,w363],[w182,w192,w247,w272,w322,w363],[w183,w192,w247,w272,w322,w363],[w189,w192,w247,w271,w272,w322],[w189,w192,w247,w272,w297,w322,w363],[w192,w202,w247,w272,w322,w363],[w192,w247,w271,w272,w296,w322,w363],[w192,w247,w271,w272,w298,w322,w363],[w192,w247,w272,w291,w322,w363],[w192,w247,w272,w293,w322,w363],[w192,w247,w272,w295,w322],[w192,w247,w272,w295,w322,w363],[w192,w247,w272,w297,w322,w363],[w192,w247,w272,w339,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 109) (nx := s10_x_5) (decHints s10_P 813 [0x5e18c6e1ab2e17e0,0x1f2e6b46d6d9c7e0,0xe51fc0fc0f1c115,0xb111c70f78d2e711,0x54e3b70c51f77dcf,0xe50d612e621e52e1,0x26cc1e566cb65fb2,0xf1c11c0f1e21b82e,0xc2db110ec0f51f51,0x11cfc1c0fc0f2e2b,0x32ecc0f0e2b0f2bd,0x3ed0f4e3d0fd0fde,0xd0f40fcdeb3cbcdd,0xd0fcb1dc1b0fbd3e,0x1ead9e3adad5e31e,0xecac8b7d00fbc50f,0xd550e37eadcc0c2c,0x3e1fc12e6d11ab16,0x30f559d1e5d0f1e5,0x1f222ea60fa1a2c1,0x33fe0fe0f4ebed4f,0xb1e33f4474e0b0e,0xf0e0b1e043f0470e,0xfb13d3d2e044053,0x2e0b2e63f0e1a0f0,0xf1e63f73f1d0002f,0x5d4f1f0e20e71c73,0x8d44302f0c44adc,0x1f2d7d80f20f2d34,0xf7e6baa0e12f61f6,0xe6b1e12f6b6bfd10,0x40390f44664428b1,0xf22f42443e1f22f4,0xe0331e83f1e32e83,0xf93f1e19e0d1f03f,0x229d1e10b0b31f31,0x20e0a0ac20f032f,0x42f3e01e144000e6,0xd032f220e6cb2e3b,0xed71f300aacc42ff,0xec3f66aacdb3fa3f,0xf5d52f4e3b2271f1,0x15f040f5e3b3ec3,0xe2d3f1e020e1440,0x1f2e3f81143221e0,0x4fe0fe0f0e7f3f28,0xf21b22b2e20e60e0,0x272f1e04f262f281,0x35f52f025f10f30e,0x45f77db81f2214f1,0xdd71f24f62f155f0,0xf72f375f66f0f65f,0xf12f12f2d50f2d34,0x71f1e61f95f61f85,0x1f1e2b5f2a5f3b3b,0x40e2bc1e21e61f28,0xe052f54f62f3344f,0x1e264f1e041e2bd0,0x3f4484f74f74ff3f,0x2e282f1e74f0022a,0x72f3394f00e2b0f,0x1fa0f1dec82f10f,0x1fe3f2214f2e11e,0x4f5c9b11da4f101f,0xf008c5f1e01fd3f6,0x1f000e1a4f43f0d5,0xfb4f0b8c3e0b1e0d,0x21ee0f44fc0e0bc4,0xf5e2f5f2e5f110e,0x2f1ee0f1e244e0fe,0x116f106f17e00e22,0x41f331e25e01e21e,0xf44d4f04011f041f,0xfe4f041f41f33b3,0x1e31e41f42f82f08,0x4f23f06684f6424f,0x3b0e27e03c315b1d,0x4f0d2e3b32f3e02e,0xc6b6bc1ff0fe4f03,0xb93ff0f00f6b11f7,0xf02f2c6b11f9c6b6,0x75e26f7f1f772253,0x1e6b440e6b1e0b0e,0x6bae00e41e04470f,0x11f0afe0c4f2e09e,0xb4f14b0e13e0ba4,0xe14a411f40ea01fe,0x54f60fa6e1ab16c1,0xf44ef4f4402ea0e4,0xb4e6d2e0b1ef4f13,0x1f3ea000b0bbb0b0,0x9b4d9b9b1a0f12e0,0x19b9bde01f12244f,0x246f36f90f2294f1,0x1b7b2]) s10_cfg (s10_l_5) s10_n_5 rfl (by decide +kernel)
def s10_x_6 := toC16 s10_d_6
set_option maxHeartbeats 0 in
theorem s10_n_6 : 53 = s10_d_6.length := by decide +kernel
def s10_d_7 : List (List Nat) := [[w55,w192,w247,w272,w363],[w66,w192,w247,w272,w322,w363],[w88,w192,w247,w272,w322,w363],[w153,w192,w247,w272,w322,w363],[w160,w192,w247,w272,w322,w363],[w181,w192,w247,w272,w322,w363],[w189,w192,w247,w272,w322,w363],[w192,w247,w271,w272,w322,w363],[w192,w247,w272,w298,w322,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_7 : LevelN true s10_T 7 s10_d_7 := levelStep_fast (nl := 53) (nx := s10_x_6) (decHints s10_P 294 [0xe92f4e392f92f5e3,0x2f1e37b32b4d4b81,0x21fbb5b1e31b37e9,0xab43e30f2e15e05f,0xe0bb5b1e0fdeb1e7,0xe05f00718c1e17c1,0xf0b0b779c1e30fc,0xf8d0407dab44d1e3,0xa2f38b9e35ea2f70,0xdea2f5e3dc440c1e,0xe121fae08e38b2e3,0x11e07c9e01d00e68,0xc1e100fe01e1cb0e,0x2dbe02b2e1dc66c,0xb4e034e10e060f0e,0xfbb5bbe3de03be0d,0xb00f9b2e15e21f30,0xd1e2ecbc3e9be1f9,0xb5b2c003e21f50fd,0xdb0223cfc3e9b00b,0xc220d1e9bce21f0,0xbd5eb2f0e381e9b2,0x40fcdab6c90f5dec,0x3cfc2eb2f0e06e3,0x3ceb2f007e3cb08c,0xf1ef0f7b9e3ed2e,0xd0ac1cfb0a0fecb,0xf1e3ed2e3cc9c20f,0x8b8e38b9e306fef0,0xf06fe02c3e01b5e3,0x2e130fae09d4e0c2,0xc2e13110b0baa20f,0x1331e110f80f1e15,0x4b4e]) s10_cfg (s10_l_6) s10_n_6 rfl (by decide +kernel)
def s10_x_7 := toC16 s10_d_7
theorem s10_n_7 : 9 = s10_d_7.length := rfl
def s10_d_8 : List (List Nat) := [[w192,w247,w272,w322,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_8 : LevelN true s10_T 8 s10_d_8 := levelStep_fast (nl := 9) (nx := s10_x_7) (decHints s10_P 24 [0xed2f84dab1b1ec2f,0xed2fdec2f7b334b1,0x5c1ed2f32b336c1]) s10_cfg (s10_l_7) s10_n_7 rfl (by decide +kernel)
def s10_x_8 := toC16 s10_d_8
theorem s10_n_8 : 1 = s10_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 9 := lowSearch s10_B s10_l_8 (by decide +kernel)

def s11_T : Nat := 16059518370053021406
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  simp only [s11_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s11_s_0
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,4,6,7],[0,5])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := s11_t.mts.map (Nat.pow 2)
def s11_QM : List Nat := s11_t.xts.map (Nat.pow 2)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 (Nat.pow 2 2 - 1) 6 2 (Nat.pow 2 2) (mkRep 2 6) (Nat.pow 2 12 - 1) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[w192,w247,w272]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [0x1e0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 1 = s11_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 17434826091791708660
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  simp only [s12_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s12_s_0
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,4,5,6,7,8,12,13,14,15],[0,1,3,9,10,11])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := s12_t.mts.map (Nat.pow 2)
def s12_QM : List Nat := s12_t.xts.map (Nat.pow 2)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w192,w247,w272,w322]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [0x7e0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 1 = s12_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 17509136619531989756
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s13_B s11_B s11_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  simp only [s13_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s13_s_0
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,4,5,6,7,9,12,13,14,15],[0,1,8,10,11])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := s13_t.mts.map (Nat.pow 2)
def s13_QM : List Nat := s13_t.xts.map (Nat.pow 2)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 (Nat.pow 2 5 - 1) 11 5 (Nat.pow 2 5) (mkRep 5 11) (Nat.pow 2 55 - 1) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w192,w247,w272,w322]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x7e0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 1 = s13_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 794897463403612936
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,8,9,11],[0,1,2,4,5,6,7,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := s14_t.mts.map (Nat.pow 2)
def s14_QM : List Nat := s14_t.xts.map (Nat.pow 2)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 (Nat.pow 2 12 - 1) 4 12 (Nat.pow 2 12) (mkRep 12 4) (Nat.pow 2 48 - 1) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := [[w192,w247,w272,w322]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 1 = s14_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 18393544491350032194
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (71777214294589695,5,[0,1,2],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceD := [(71777214294589695,5,[0,1,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  simp only [s15_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s15_s_0
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,2,1)]),(0,[(2,2,0)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(2,1,0)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,6,8,9,10,11,12,13,14,15],[0,2,3,4,5,7])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := s15_t.mts.map (Nat.pow 2)
def s15_QM : List Nat := s15_t.xts.map (Nat.pow 2)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 12 12 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[2,3,4,5,6,7,8,1,9,10,11,0]]
def s15_d_5 : List (List Nat) := [[w192,w247,w272,w322]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 14 [0xe0ba984e76543210,0xa]) s15_cfg (LevelN_nil true s15_T 4) rfl rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 1 = s15_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 18393544688918527856
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s16_B s8_B s8_L (by decide +kernel)
def s16_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false),(3689348814741910323,5,[0,2,3,4],false),(71777214294589695,7,[0,1,2,4],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  simp only [s16_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s16_s_0
  · exact s16_s_1
  · exact s16_s_2
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[(2,3,1)]),(2,[(0,0,3)]),(2,[(2,2,1)]),(2,[(2,3,2)]),(1,[]),(0,[]),(2,[(1,1,3)]),(2,[(2,0,1)]),(2,[(0,0,2)]),(2,[(2,0,2)]),(2,[(2,0,3)]),(2,[(1,1,2)]),(2,[(0,2,3)]),(2,[(1,2,3)]),(2,[(2,2,3)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[4,5,6,8,9,10,11,12,13,14,15,17,22,24,25,26,27,28,29,30,31],[0,1,2,3,7,16,18,19,20,21,23])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := s16_t.mts.map (Nat.pow 2)
def s16_QM : List Nat := s16_t.xts.map (Nat.pow 2)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 15 15 (Nat.pow 2 11 - 1) 21 11 (Nat.pow 2 11) (mkRep 11 21) (Nat.pow 2 231 - 1) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[4,5,7,8,9,1,10,11,2,6,0,12,13,14,3]]
def s16_d_7 : List (List Nat) := [[w192,w247,w272,w322,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 29 [0x701614e514130210,0xb1b0b5ea09904e80,0x4e3b2]) s16_cfg (LevelN_nil true s16_T 6) rfl rfl (by decide +kernel)
def s16_x_7 := toC16 s16_d_7
theorem s16_n_7 : 1 = s16_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 8 := lowSearch s16_B s16_l_7 (by decide +kernel)

def s17_T : Nat := 16207576466990096620
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,5,6,7,13,14,15],[0,1,4,8,9,10,11,12])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := s17_t.mts.map (Nat.pow 2)
def s17_QM : List Nat := s17_t.xts.map (Nat.pow 2)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3 : List (List Nat) := [[w192,w247,w272,w322]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 1 = s17_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 18068717411758045888
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[6,7,9,11,12,13,14,15],[0,1,2,3,4,5,8,10])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := s18_t.mts.map (Nat.pow 2)
def s18_QM : List Nat := s18_t.xts.map (Nat.pow 2)
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 : List (List Nat) := [[w192,w247,w272,w322]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 1 = s18_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 6655295901103053916
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,4,6],[0,1,5,7])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := s19_t.mts.map (Nat.pow 2)
def s19_QM : List Nat := s19_t.xts.map (Nat.pow 2)
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_2 : List (List Nat) := [[w192,w247,w272]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelN true s19_T 2 s19_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 1) rfl rfl (by decide +kernel)
def s19_x_2 := toC16 s19_d_2
theorem s19_n_2 : 1 = s19_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 3 := lowSearch s19_B s19_l_2 (by decide +kernel)

def s20_T : Nat := 11811996159443772396
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (18374966859414961920,3,[0,1,2],true) := mkSlice (w := 8) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (361700864190383365,3,[1,3],false) := mkSlice (w := 0) s20_B s0_B s0_L (by decide +kernel)
def s20_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false),(18374966859414961920,3,[0,1,2],true),(361700864190383365,3,[1,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  simp only [s20_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s20_s_0
  · exact s20_s_1
  · exact s20_s_2
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,5,6,7,8,9,13,15],[0,1,4,10,11,12,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := s20_t.mts.map (Nat.pow 2)
def s20_QM : List Nat := s20_t.xts.map (Nat.pow 2)
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 3 3 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[1,0,2,3]]
def s20_d_4 : List (List Nat) := [[w117,w192,w247,w272,w322]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [0x0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 1 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w192,w247,w272,w322]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 1) (nx := s20_x_4) (decHints s20_P 8 [0x1e1322000fe1]) s20_cfg (s20_l_4) s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 1 = s20_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 6195921729617679868
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s21_B s19_B s19_L (by decide +kernel)
def s21_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  simp only [s21_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s21_s_0
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,4,5,6,7,8,10,12,14],[0,1,9,11,13,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := s21_t.mts.map (Nat.pow 2)
def s21_QM : List Nat := s21_t.xts.map (Nat.pow 2)
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w192,w247,w272,w322]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [0x0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 1 = s21_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 12442509728149187756
def s22_R : List Nat := [0,1,2]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := s22_t.mts.map (Nat.pow 2)
def s22_QM : List Nat := s22_t.xts.map (Nat.pow 2)
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_2 : List (List Nat) := [[w192,w247,w272]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_2 : LevelN true s22_T 2 s22_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 1) rfl rfl (by decide +kernel)
def s22_x_2 := toC16 s22_d_2
theorem s22_n_2 : 1 = s22_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 3 := lowSearch s22_B s22_l_2 (by decide +kernel)

def s23_T : Nat := 13406294754598894092
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s23_B s4_B s4_L (by decide +kernel)
def s23_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  simp only [s23_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s23_s_0
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,9,11,12,13,15],[0,1,4,5,6,7,8,10,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := s23_t.mts.map (Nat.pow 2)
def s23_QM : List Nat := s23_t.xts.map (Nat.pow 2)
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_5 : List (List Nat) := [[w192,w247,w272,w322]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [0x8fe0]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 1 = s23_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 13406366102595631856
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,16,18),(2,0,4),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s24_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s24_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s24_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s24_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s24_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (23925738098196565,4,[1,2,4],false) := mkSlice (w := 0) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_7 : SliceProp true s24_R s24_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_8 : SliceProp true s24_R s24_T (6148820867675914240,5,[1,2,3],false) := mkSlice (w := 16) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_9 : SliceProp true s24_R s24_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s24_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_10 : SliceProp true s24_R s24_T (57421771435671756,3,[2,4],false) := mkSlice (w := 2) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_11 : SliceProp true s24_R s24_T (14757170082422194176,3,[0,2,3],true) := mkSlice (w := 18) s24_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_12 : SliceProp true s24_R s24_T (1085086035472220160,3,[0,1,3],false) := mkSlice (w := 16) s24_B s22_B s22_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4],false),(3689348814741910323,4,[0,2,3,4],false),(14757395258967641292,6,[0,2,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(4919131752989213764,4,[2,3,4],false),(9838263505978427528,4,[2,3,4],false),(23925738098196565,4,[1,2,4],false),(47851476196393130,4,[1,2,4],false),(6148820867675914240,5,[1,2,3],false),(868082074056920076,3,[0,3,4],false),(57421771435671756,3,[2,4],false),(14757170082422194176,3,[0,2,3],true),(1085086035472220160,3,[0,1,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  simp only [s24_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s24_s_0
  · exact s24_s_1
  · exact s24_s_2
  · exact s24_s_3
  · exact s24_s_4
  · exact s24_s_5
  · exact s24_s_6
  · exact s24_s_7
  · exact s24_s_8
  · exact s24_s_9
  · exact s24_s_10
  · exact s24_s_11
  · exact s24_s_12
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(9,[]),(12,[]),(10,[]),(1,[]),(5,[]),(3,[(2,3,0)]),(11,[]),(8,[(2,0,2)]),(6,[(0,0,2)]),(7,[]),(2,[]),(3,[]),(3,[(1,2,3)]),(8,[(1,1,2)]),(8,[(2,1,2)]),(2,[(1,1,2)]),(3,[(2,3,2)]),(6,[(2,2,0)]),(8,[(2,0,1)]),(2,[(2,3,2)]),(0,[(0,0,3)]),(2,[(2,2,1)]),(7,[(0,0,2)]),(0,[(2,1,2),(2,0,4)]),(8,[(1,0,2)]),(3,[(2,1,2)]),(0,[(2,3,2)]),(2,[(2,2,1),(2,3,4)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(0,0,3),(2,3,2)]),(0,[(2,0,1)]),(0,[(0,0,1)]),(6,[(2,0,1)]),(0,[(2,3,1)]),(0,[(0,1,3)]),(2,[(2,3,1)]),(0,[(0,0,3),(0,1,3)]),(0,[(2,0,2)]),(3,[(0,1,3)]),(0,[]),(2,[(0,2,3)]),(8,[(2,1,2),(2,0,3)]),(3,[(2,3,2),(2,1,4)]),(0,[(0,0,3),(1,1,4)]),(8,[(0,0,1),(1,2,3)]),(0,[(2,3,0)]),(0,[(0,0,1),(1,2,4)]),(3,[(0,1,3),(1,2,4)]),(0,[(0,1,3),(2,3,2)]),(0,[(2,0,1),(1,2,4)]),(2,[(0,2,3),(1,1,4)]),(8,[(0,0,1)]),(6,[(1,0,1)]),(0,[(2,0,2),(1,1,4)]),(8,[(2,2,1),(2,0,3)]),(0,[(0,2,3)]),(0,[(2,1,2),(1,1,2)]),(0,[(0,0,3),(2,1,4)]),(6,[(1,0,1),(0,2,3)]),(0,[(2,1,2),(1,0,4)]),(8,[(0,1,2),(1,1,2)]),(0,[(2,3,2),(2,1,4)]),(0,[(2,3,2),(1,1,4)]),(0,[(0,0,3),(2,3,2),(2,1,5)]),(7,[(1,0,1),(0,2,3)]),(8,[(2,1,0),(2,0,1)]),(0,[(2,3,2),(2,0,4)]),(7,[(2,0,1)]),(0,[(0,0,3),(2,1,4),(2,3,2)]),(0,[(0,1,3),(0,0,3),(1,1,5)]),(8,[(1,0,1),(2,3,2)]),(0,[(2,3,2),(2,1,4),(0,0,3),(1,1,2)]),(8,[(1,0,1),(0,2,3)]),(0,[(0,0,1),(2,3,2)]),(0,[(0,1,3),(2,3,1)]),(0,[(0,0,1),(0,3,4)]),(0,[(1,1,2),(2,0,4)]),(0,[(1,1,2),(0,0,4)]),(0,[(0,0,3),(0,0,1)]),(0,[(0,0,1),(2,0,1)]),(0,[(0,0,1),(2,3,4)]),(0,[(0,0,1),(0,3,4),(2,3,2)]),(0,[(0,1,3),(2,3,2),(2,1,5)]),(0,[(2,3,2),(1,1,4),(0,1,3)]),(0,[(0,0,3),(1,1,4),(2,3,2)]),(0,[(2,3,2),(1,1,4),(0,0,3)]),(8,[(2,2,0)]),(0,[(0,0,3),(0,0,1),(2,3,2)]),(0,[(0,0,3),(2,3,2),(2,0,5)]),(8,[(0,0,1),(2,2,3)]),(8,[(2,1,0)]),(6,[(2,2,0),(1,1,3)]),(8,[(2,1,2),(1,0,3)]),(4,[]),(0,[(1,0,1),(1,2,4)]),(0,[(0,0,3),(0,0,1),(2,3,5)]),(0,[(0,0,3),(2,1,4),(2,0,1)]),(8,[(2,2,1),(1,0,3)]),(0,[(0,0,3),(2,1,4),(2,0,1),(2,3,2)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[4,5,6,7,9,11,12,13,14,15,18,19,25,27,28,29,31],[0,1,2,3,8,10,16,17,20,21,22,23,24,26,30])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := s24_t.mts.map (Nat.pow 2)
def s24_QM : List Nat := s24_t.xts.map (Nat.pow 2)
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 101 101 (Nat.pow 2 15 - 1) 17 15 (Nat.pow 2 15) (mkRep 15 17) (Nat.pow 2 255 - 1) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[1,0,2,4,3,5,7,6,8,9,13,14,10,16,17,11],[15,12,20,23,22,28,18,26,19,34,104,102,37,25,107,40],[43,114,179,24,105,103,44,110,131,42,101,200,118,106,156,109],[159,115,196,46,191,127,132,112,124,210,119,146,147,152,165,155],[172,173,30,207,128,111,123,117,212,113,126,188,130,133,134,135],[149,151,160,154,171,181,194,190,206,189,201,158,187,168,121,108],[120,116,125,129,138,144,161,167,205,137,163,164,157,170,174,182],[184,198,197,180,29,27,140,54,211,175,186,122,202,166,142,204],[177,136,141,145,153,148,209,162,178,183,195,139,203,199,49,215],[32,33,31,347,214,62,60,185,56,193,176,192,150,169,208,219],[220,224,232,237,244,287,256,21,67,53,65,48,143,52,372,216],[373,337,217,315,312,58,63,64,331,213,233,299,221,59,222,225],[223,226,231,238,243,251,257,260,266,262,308,325,39,35,41,73],[66,72,70,69,293,294,378,328,379,346,236,259,274,381,382,61],[268,267,292,384,68,320,385,50,311,348,386,345,269,309,335,242],[291,317,329,303,258,275,245,252,383,253,254,273,263,255,264,265],[277,276,282,283,286,284,285,289,339,295,361]]
def s24_d_3 : List (List Nat) := [[w55,w103,w192,w328],[w55,w106,w192,w358],[w103,w155,w328,w363],[w111,w192,w271,w322],[w192,w234,w301,w322]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 5 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w35,w192,w234,w268,w322],[w38,w192,w234,w272,w322],[w42,w103,w192,w271,w322],[w47,w155,w234,w272,w322],[w47,w192,w234,w309,w322],[w47,w200,w234,w272,w322],[w48,w192,w252,w309,w322],[w55,w70,w103,w192,w322],[w55,w71,w103,w192,w322],[w55,w83,w192,w234,w272],[w55,w103,w192,w234,w358],[w55,w103,w192,w247,w358],[w55,w106,w192,w272,w322],[w55,w155,w234,w272,w347],[w55,w155,w234,w272,w358],[w55,w159,w234,w272,w358],[w55,w192,w209,w272,w347],[w55,w192,w228,w272,w322],[w55,w192,w234,w268,w358],[w55,w192,w234,w272,w285],[w55,w192,w234,w272,w328],[w55,w192,w234,w272,w332],[w55,w192,w234,w272,w344],[w55,w192,w234,w272,w345],[w55,w192,w234,w281,w358],[w55,w192,w234,w309,w358],[w55,w192,w253,w272,w322],[w55,w192,w259,w272],[w55,w200,w234,w272,w347],[w55,w200,w234,w272,w358],[w70,w103,w155,w322,w363],[w70,w192,w234,w268,w322],[w71,w103,w155,w322,w363],[w97,w192,w208,w272,w363],[w103,w155,w234,w271,w322],[w103,w192,w234,w322,w354],[w103,w192,w234,w322,w357],[w103,w192,w322,w328,w363],[w110,w192,w272,w322,w363],[w111,w192,w272,w322,w363],[w134,w155,w272,w322,w363],[w136,w192,w272,w286,w322],[w140,w192,w272,w322,w363],[w141,w192,w272,w322,w363],[w143,w192,w212,w272,w322],[w144,w155,w234,w272,w322],[w146,w155,w272,w322,w363],[w147,w155,w272,w322,w363],[w148,w272,w290,w322,w363],[w149,w155,w272,w322,w363],[w151,w155,w234,w272,w322],[w155,w184,w234,w272,w322],[w155,w204,w272,w322,w363],[w155,w214,w272,w322,w363],[w155,w221,w272,w322,w363],[w155,w228,w272,w322,w363],[w155,w230,w272,w322,w363],[w155,w232,w272,w322,w363],[w155,w234,w268,w272,w322],[w155,w234,w271,w309,w322],[w155,w234,w272,w286,w322],[w155,w234,w272,w288,w322],[w155,w234,w272,w289,w322],[w155,w234,w272,w322,w354],[w155,w234,w272,w322,w357],[w155,w234,w272,w328,w363],[w155,w247,w272,w328,w363],[w155,w253,w272,w322,w363],[w155,w265,w272,w322,w363],[w157,w234,w271,w272,w322],[w158,w234,w271,w272,w322],[w158,w234,w272,w322,w357],[w159,w234,w271,w272,w322],[w159,w234,w272,w322,w354],[w165,w231,w272,w322,w363],[w173,w234,w272,w322,w363],[w173,w247,w272,w322,w363],[w192,w210,w272,w275,w322],[w192,w212,w271,w272,w322],[w192,w212,w272,w275,w322],[w192,w214,w271,w272,w322],[w192,w214,w272,w280,w322],[w192,w215,w272,w275,w322],[w192,w222,w271,w309,w322],[w192,w228,w252,w272,w322],[w192,w231,w281,w322,w363],[w192,w232,w281,w322,w363],[w192,w234,w268,w322,w358],[w192,w234,w271,w277,w322],[w192,w234,w271,w304,w322],[w192,w234,w272,w275,w322],[w192,w234,w272,w284,w322],[w192,w234,w272,w300,w322],[w192,w234,w272,w302,w322],[w192,w234,w272,w303,w322],[w192,w234,w272,w322,w362],[w192,w234,w302,w304,w322],[w192,w234,w309,w322,w354],[w192,w234,w309,w322,w357],[w192,w247,w269,w322,w363],[w192,w247,w271,w277,w322],[w192,w247,w281,w286,w322],[w192,w247,w309,w322,w354],[w192,w259,w271,w272,w322],[w192,w260,w271,w272,w322],[w195,w234,w271,w272,w322],[w196,w234,w271,w272,w322],[w199,w234,w261,w272,w322],[w199,w234,w272,w290,w322],[w200,w214,w272,w322,w363],[w200,w232,w272,w322,w363],[w200,w234,w268,w272,w322]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 5) (nx := s24_x_3) (decHints s24_P 59 [0xc059c40bfb8d0a5f,0xdf1b8b6460dfd6ff,0xc00b0b5b5b80c360,0x998b0c1e8fc849f5,0xbfcac09cac5b5b86,0xf00fb44ac5b7477f,0x77a40dfa40df49]) s24_cfg (s24_l_3) s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
set_option maxHeartbeats 0 in
theorem s24_n_4 : 112 = s24_d_4.length := by decide +kernel
def s24_d_5_0 : List (List Nat) := [[w23,w192,w247,w272,w278,w322],[w34,w159,w247,w272,w322,w363],[w35,w55,w192,w234,w272,w322],[w35,w155,w247,w272,w322,w363],[w35,w159,w247,w272,w322,w363],[w35,w192,w247,w268,w322,w363],[w35,w192,w247,w271,w272,w322],[w35,w192,w247,w272,w280,w322],[w35,w192,w247,w272,w322,w354],[w35,w192,w247,w281,w322,w363],[w35,w194,w247,w272,w322,w363],[w35,w200,w247,w272,w322,w363],[w38,w192,w247,w272,w322,w363],[w42,w55,w192,w234,w272,w322],[w42,w103,w192,w272,w322,w363],[w42,w136,w192,w272,w322,w363],[w42,w155,w234,w272,w322,w363],[w42,w192,w234,w271,w272,w322],[w42,w192,w247,w271,w272,w322],[w42,w200,w247,w272,w322,w363],[w44,w55,w192,w234,w272,w322],[w44,w103,w192,w272,w322,w363],[w44,w144,w192,w272,w322,w363],[w44,w192,w234,w271,w272,w322],[w44,w192,w247,w272,w275,w322],[w47,w55,w192,w234,w272,w322],[w47,w155,w247,w272,w322,w363],[w47,w192,w234,w272,w322],[w47,w192,w247,w281,w322,w363],[w47,w200,w247,w272,w322,w363],[w48,w55,w192,w234,w272,w322],[w48,w155,w231,w272,w322,w363],[w48,w155,w234,w272,w322,w363],[w48,w155,w247,w272,w358,w363],[w48,w159,w247,w272,w358,w363],[w48,w165,w247,w272,w322,w363],[w48,w192,w234,w309,w322,w363],[w48,w192,w247,w278,w322,w363],[w48,w192,w247,w281,w322,w363],[w48,w192,w247,w309,w322,w363],[w48,w192,w252,w272,w322],[w54,w192,w234,w272,w322,w363],[w54,w192,w247,w272,w322,w363],[w55,w70,w192,w234,w272,w322],[w55,w71,w192,w234,w272,w322],[w55,w73,w192,w247,w272,w322],[w55,w77,w192,w234,w247,w272],[w55,w77,w192,w234,w272],[w55,w77,w192,w247,w271,w272],[w55,w81,w192,w247,w271,w272],[w55,w103,w192,w234,w272,w322],[w55,w103,w192,w247,w272,w322],[w55,w120,w192,w234,w272],[w55,w155,w234,w272,w322],[w55,w155,w247,w271,w272,w322],[w55,w155,w247,w272,w358,w363],[w55,w159,w247,w272,w358,w363],[w55,w192,w209,w234,w272,w322],[w55,w192,w209,w247,w272,w322],[w55,w192,w210,w234,w272,w322],[w55,w192,w214,w272,w322,w363],[w55,w192,w227,w234,w272,w322],[w55,w192,w231,w272,w322,w363],[w55,w192,w232,w272,w322,w363],[w55,w192,w234,w247,w272,w358],[w55,w192,w234,w255,w272,w322],[w55,w192,w234,w268,w272,w322],[w55,w192,w234,w272,w281,w322],[w55,w192,w234,w272,w309,w322],[w55,w192,w234,w272,w322,w347],[w55,w192,w234,w272,w322,w358],[w55,w192,w234,w272,w347],[w55,w192,w234,w272,w358],[w55,w192,w247,w268,w271,w322],[w55,w192,w247,w268,w358,w363],[w55,w192,w247,w271,w272,w357],[w55,w192,w247,w271,w272,w358],[w55,w192,w247,w271,w281,w322],[w55,w192,w247,w272,w286,w322],[w55,w192,w247,w272,w322,w330],[w55,w192,w247,w272,w322,w333],[w55,w192,w247,w272,w322,w354],[w55,w192,w247,w272,w345,w363],[w55,w192,w247,w272,w354,w358],[w55,w192,w247,w281,w358,w363],[w55,w200,w234,w247,w272,w322],[w55,w200,w234,w272,w322],[w55,w200,w247,w271,w272,w322],[w55,w200,w247,w272,w358,w363],[w63,w192,w247,w272,w322,w363],[w68,w155,w247,w272,w322,w363],[w69,w192,w247,w272,w280,w322],[w70,w103,w192,w322,w363],[w70,w120,w192,w272,w322,w363],[w70,w155,w234,w272,w322,w363],[w70,w155,w247,w272,w322,w363],[w70,w192,w234,w271,w272,w322],[w71,w103,w192,w322,w363],[w71,w136,w192,w272,w322,w363],[w71,w155,w210,w272,w322,w363],[w71,w155,w234,w272,w322,w363],[w71,w192,w247,w272,w280,w322],[w71,w192,w247,w281,w322,w363],[w73,w155,w247,w272,w322,w363],[w77,w192,w234,w271,w272,w322],[w81,w192,w234,w271,w272,w322],[w82,w192,w247,w272,w322,w363],[w83,w192,w234,w272,w322,w363],[w83,w192,w247,w272,w322,w363],[w88,w155,w247,w271,w272,w322],[w88,w159,w247,w272,w322,w363],[w88,w192,w215,w272,w322,w363],[w88,w192,w216,w272,w322,w363],[w88,w192,w247,w272,w280,w322],[w88,w192,w247,w272,w322,w354],[w88,w194,w247,w272,w322,w363],[w88,w196,w247,w272,w322,w363],[w97,w192,w247,w272,w358,w363],[w97,w192,w247,w272,w363],[w98,w192,w234,w247,w272,w322],[w98,w192,w234,w272,w322],[w103,w155,w234,w272,w322,w363],[w103,w155,w247,w272,w322,w363],[w103,w192,w234,w271,w322],[w103,w192,w234,w322,w358,w363],[w103,w192,w247,w322,w358,w363],[w104,w192,w272,w280,w322],[w104,w192,w272,w280,w322,w363],[w105,w192,w272,w281,w322,w363],[w109,w192,w234,w322,w363],[w120,w192,w234,w271,w272,w322],[w121,w159,w272,w322,w358,w363],[w121,w192,w272,w280,w322],[w130,w192,w247,w272,w322,w363],[w134,w192,w272,w322,w363],[w135,w192,w272,w322,w363],[w136,w192,w234,w272,w322],[w136,w192,w247,w271,w272,w322],[w142,w192,w215,w272,w322,w363],[w142,w192,w247,w272,w322,w363],[w142,w192,w272,w322,w363],[w143,w192,w272,w322,w363],[w144,w155,w247,w272,w322,w363],[w144,w192,w234,w272,w322],[w148,w155,w185,w272,w322,w363],[w148,w155,w272,w322,w363],[w151,w155,w247,w272,w322,w363],[w155,w169,w247,w272,w322,w363],[w155,w170,w247,w272,w322,w363],[w155,w177,w234,w272,w322,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5_0 : LevelN true s24_T 5 s24_d_5_0 := levelStep_fast (nl := 112) (nx := s24_x_4) (decHints s24_P 576 [0x5b5b8b0060dfbcab,0xb1fca5f0d85b0bfc,0xc8d0155b100211,0xac8b3b3f892c2c8b,0x1f09d8d1f42cbbbb,0x114402cf1fabac0e,0xf440880fbb53c3f4,0xb05b2da1d7b88bb5,0xe50e0fb02f40b5,0xd12f0e09cfb5ba1e,0xad88b002dd3f50b0,0xd22f0b4e3f5b0a1d,0x9c34e3f44110bfb3,0xdfb5f00e5003f3f3,0x9f2b0e0c5f660f50,0x85b5f1e03c4459f5,0xc0969f01569f07b2,0xb1e042fdb932fbd1,0x90098b226db4ddbd,0x8b0e0aa99690f60e,0xba0f642f79f904f8,0x8b8b4ccd4d79f171,0xdfb440e8652f61e9,0x5b181846d46c2e85,0xf00c962f0b0b6d5b,0xc350df1c0f9b0fe6,0xfd5fed9dd950df00,0xf3feb89fa50df9d5,0x5c012f5cd3f1d5c0,0x6850df0995cd881d,0x3bf6ffc0f6fd0f0e,0x2fe0f9750df0fd3b,0xdfe5f7b9c63b3b7,0x8b2c6c2c2e6f0f65,0xb0b6d0b5b5b01f0e,0xf65e2c962c82f8b8,0x72f00b11fcc1e6c0,0xff0f62f7e0b00fd,0x8fda5f450df9966a,0xdb114f550df3b8,0xdd0e8d0b0b881d5b,0xf2d558845572f0b,0x8b11f8b82f772e8d,0x392f23911f5b5b81,0xf42fd6fdcd6f2e23,0xc2fdcb2f424f1ca2,0x260df0e0331e0661,0xb2f77134f04d221f,0x2f0a7c44f14f021f,0x6cc66066ab10a7cd,0x2231f01b102210e,0x44f5f220e90e2550,0xe621f7154f41fdc7,0xac60041fc50df001,0x31b64fa0f38b0e2f,0xe2ab3994492eabcd,0xb866006f99001e93,0xc74f5c0e304492ea,0x90e233d50df042e5,0xb440e3bbbb31330e,0xf7bc0ebb384fbbb,0x300f160df0c21e50,0xe451f94f10f51f43,0x44a4f410f61f1770]) s24_cfg (s24_l_4) s24_n_4 rfl (by decide +kernel)
def s24_d_5_1 : List (List Nat) := [[w155,w184,w247,w272,w322,w363],[w155,w185,w234,w272,w322,w363],[w155,w199,w234,w272,w322],[w155,w199,w247,w271,w272,w322],[w155,w209,w234,w272,w322,w363],[w155,w209,w247,w272,w322,w363],[w155,w210,w234,w272,w322,w363],[w155,w211,w247,w272,w322,w363],[w155,w231,w272,w322,w363],[w155,w234,w247,w271,w272,w322],[w155,w234,w261,w272,w322,w363],[w155,w234,w271,w272,w322],[w155,w234,w272,w290,w322,w363],[w155,w234,w272,w309,w322,w363],[w155,w234,w272,w322,w347,w363],[w155,w234,w272,w322,w358,w363],[w155,w247,w268,w272,w322,w363],[w155,w247,w272,w281,w322,w363],[w155,w247,w272,w286,w322,w363],[w155,w247,w272,w288,w322,w363],[w155,w247,w272,w289,w322,w363],[w155,w247,w272,w299,w322,w363],[w155,w247,w272,w309,w322,w363],[w155,w247,w272,w322,w330,w363],[w155,w247,w272,w322,w331,w363],[w155,w247,w272,w322,w354,w363],[w155,w247,w272,w322,w357,w363],[w156,w247,w272,w322,w345,w363],[w157,w234,w272,w322,w363],[w158,w247,w271,w272,w322,w363],[w158,w247,w272,w322,w357,w363],[w159,w233,w247,w272,w322,w363],[w159,w234,w272,w322,w358,w363],[w159,w234,w272,w322,w363],[w159,w247,w271,w272,w322,w363],[w159,w247,w272,w322,w354,w363],[w185,w247,w272,w290,w322,w363],[w188,w210,w247,w272,w345,w363],[w192,w209,w272,w322,w347,w363],[w192,w210,w218,w247,w272,w322],[w192,w210,w247,w272,w280,w322],[w192,w210,w247,w281,w322,w363],[w192,w210,w272,w278,w322,w363],[w192,w210,w272,w322,w333,w363],[w192,w210,w272,w322,w347,w363],[w192,w212,w247,w272,w280,w322],[w192,w212,w272,w280,w322],[w192,w212,w272,w280,w322,w363],[w192,w212,w272,w322,w363],[w192,w213,w271,w272,w322,w363],[w192,w214,w272,w281,w322,w363],[w192,w214,w272,w322,w363],[w192,w215,w271,w272,w322,w363],[w192,w215,w272,w278,w322,w363],[w192,w219,w247,w272,w322,w363],[w192,w222,w234,w271,w272,w322],[w192,w222,w272,w309,w322,w363],[w192,w224,w234,w271,w272,w322],[w192,w224,w272,w286,w322,w363],[w192,w224,w272,w309,w322,w363],[w192,w227,w247,w271,w272,w322],[w192,w228,w272,w322,w363],[w192,w229,w272,w322,w363],[w192,w230,w272,w322,w363],[w192,w231,w272,w322,w358,w363],[w192,w232,w272,w322,w363],[w192,w234,w247,w272,w280,w322],[w192,w234,w247,w272,w322,w354],[w192,w234,w247,w272,w322,w357],[w192,w234,w268,w272,w322],[w192,w234,w271,w272,w308,w322],[w192,w234,w271,w272,w309,w322],[w192,w234,w271,w272,w322,w347],[w192,w234,w271,w272,w322,w357],[w192,w234,w271,w272,w322,w358],[w192,w234,w271,w309,w322],[w192,w234,w272,w277,w322,w363],[w192,w234,w272,w278,w322,w363],[w192,w234,w272,w280,w322],[w192,w234,w272,w285,w322,w363],[w192,w234,w272,w286,w322],[w192,w234,w272,w304,w322,w363],[w192,w234,w272,w306,w322,w363],[w192,w234,w272,w322,w328,w363],[w192,w234,w272,w322,w329,w363],[w192,w234,w272,w322,w332,w363],[w192,w234,w272,w322,w333],[w192,w234,w272,w322,w344,w363],[w192,w234,w272,w322,w345,w363],[w192,w234,w272,w322,w354],[w192,w234,w272,w322,w354,w358],[w192,w234,w272,w322,w357],[w192,w234,w304,w322,w363],[w192,w234,w309,w322,w358,w363],[w192,w247,w268,w322,w358,w363],[w192,w247,w270,w322,w358,w363],[w192,w247,w271,w272,w280,w322],[w192,w247,w271,w272,w281,w322],[w192,w247,w271,w272,w322,w347],[w192,w247,w272,w275,w278,w322],[w192,w247,w272,w275,w322],[w192,w247,w272,w275,w322,w363],[w192,w247,w272,w276,w322,w363],[w192,w247,w272,w277,w322,w363],[w192,w247,w272,w279,w322,w363],[w192,w247,w272,w280,w281,w322],[w192,w247,w272,w287,w322,w363],[w192,w247,w272,w302,w322,w363],[w192,w247,w272,w303,w322,w363],[w192,w247,w272,w307,w322,w363],[w192,w247,w272,w314,w345,w363],[w192,w247,w272,w322,w327,w363],[w192,w247,w272,w322,w328,w363],[w192,w247,w272,w322,w332,w363],[w192,w247,w272,w322,w342,w363],[w192,w247,w272,w322,w343,w363],[w192,w247,w272,w322,w344,w363],[w192,w247,w272,w322,w346,w363],[w192,w247,w272,w322,w360,w363],[w192,w247,w272,w322,w361,w363],[w192,w247,w272,w322,w362,w363],[w192,w247,w278,w322,w358,w363],[w192,w247,w281,w322,w358,w363],[w192,w247,w309,w322,w358,w363],[w192,w253,w272,w322,w363],[w192,w259,w272,w322,w363],[w195,w234,w272,w322,w363],[w196,w234,w272,w322,w363],[w196,w247,w271,w272,w322,w363],[w197,w247,w272,w322,w358,w363],[w198,w231,w272,w322,w363],[w198,w234,w272,w322,w363],[w199,w247,w272,w290,w322,w363],[w200,w227,w247,w272,w322,w363],[w200,w247,w268,w272,w322,w363],[w200,w247,w272,w281,w322,w363],[w206,w234,w272,w322,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5_1 : LevelN true s24_T 5 s24_d_5_1 := levelStep_fast (nl := 112) (nx := s24_x_4) (decHints s24_P 487 [0x20f10f26f20f16f4,0x4480e4b4f436f0e7,0xf700f184461f20f,0xf4436f4474f3d440,0x741f71f448820ff2,0x71f7c4fb4ffb30f7,0x5b03f6d5b486c874,0xfc4fb2f74481f75d,0x3f0b43d474440ff2,0x7f07f30f5b03f41,0x91f8b6623f551e8b,0x5440b33f62f850f1,0x33f60f8b0b0b60f5,0xb0eb4c0fa2f1151f,0xbab44ab17fbbd4f2,0xb344bbbb9bcbc7ca,0xbc43f07c9bcbc7cb,0xfa1fd5fd5f81fd5f,0x13b50dfbce4f7cd5,0x3f253fec0c1f0b1f,0x34f052f4f2ec53fb,0xd1e20e33d5c505f2,0xc13f5ceb220e3441,0xc02f5c89feb225c5,0x5df6f0e015f005c5,0x1f000e70e0bd066,0x80e623f8cb0662e0,0x40df63b060f8091f,0xb653f0071f740df7,0xd309de1f39c25f6c,0x2f201e7abab1e929,0x1f07d001e3b2fdb5,0x4f2b1f35fb1f35fc,0x20580232f292f582,0x1e3442ec04f5802,0x8d0c2b0f58d8d550,0xf63f03f0b0cdd58d,0xb2233f0b00ea5564,0x6e2f25f50f0b30f0,0xf73f27f27f443e06,0xa5f63ff0f3935f35,0x2abe4f2aa1f7c01f,0xb83fabd4f4459fab,0x3ab1ab9d3b5fb5fa,0xcab43fabab1abf1f,0x5f35ff4f1b1f1bcb,0x8d48d51251c2f213,0x27f27f3058d8d58d,0xe50df15f1007d551,0x1e966ad2e256622f,0x490f690e644f9966,0x80f1e48b88d1f554,0x1e8b22441180f488,0xd7d0fb4f78b8b1e0,0xb008b8b221e8b15e,0x8b0e28b8]) s24_cfg (s24_l_4) s24_n_4 rfl (by decide +kernel)
def s24_d_5 : List (List Nat) := (s24_d_5_0 ++ s24_d_5_1)
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := (LevelN_append s24_l_5_0 s24_l_5_1)
def s24_x_5 := toC16 s24_d_5
set_option maxHeartbeats 0 in
theorem s24_n_5 : 287 = s24_d_5.length := by decide +kernel
def s24_d_6 : List (List Nat) := [[w34,w192,w247,w272,w322,w358,w363],[w34,w192,w247,w272,w322,w363],[w35,w55,w192,w247,w272,w322,w363],[w35,w88,w192,w247,w272,w322,w363],[w35,w192,w247,w272,w322,w358,w363],[w35,w192,w247,w272,w322,w363],[w41,w192,w247,w272,w322,w363],[w42,w55,w192,w247,w272,w322,w363],[w42,w192,w234,w272,w322,w363],[w42,w192,w247,w272,w322,w363],[w44,w48,w192,w247,w272,w322,w363],[w44,w55,w192,w247,w272,w322,w363],[w44,w88,w192,w247,w272,w322,w363],[w44,w192,w210,w272,w322,w363],[w44,w192,w234,w272,w322,w363],[w44,w192,w247,w270,w272,w322,w363],[w44,w192,w247,w271,w272,w322,w363],[w44,w192,w247,w272,w278,w322,w363],[w44,w192,w247,w272,w322,w333,w363],[w44,w192,w247,w272,w322,w358,w363],[w46,w192,w247,w272,w322,w363],[w47,w55,w192,w247,w272,w322,w363],[w47,w192,w247,w272,w322,w363],[w48,w55,w192,w247,w272,w322,w363],[w48,w77,w192,w247,w272,w363],[w48,w121,w192,w272,w322,w363],[w48,w155,w247,w272,w322,w363],[w48,w192,w231,w272,w322,w363],[w48,w192,w234,w247,w272,w322,w363],[w48,w192,w234,w272,w322,w363],[w48,w192,w247,w272,w322,w358,w363],[w48,w192,w247,w272,w358,w363],[w48,w192,w254,w272,w322,w363],[w48,w198,w247,w272,w322,w363],[w49,w192,w247,w272,w322,w363],[w55,w71,w192,w247,w272,w322,w363],[w55,w77,w192,w247,w272,w363],[w55,w155,w247,w272,w322,w363],[w55,w192,w210,w247,w272,w322,w363],[w55,w192,w227,w247,w272,w322,w363],[w55,w192,w234,w247,w272,w322],[w55,w192,w234,w272,w322],[w55,w192,w247,w268,w272,w322,w363],[w55,w192,w247,w271,w272,w322],[w55,w192,w247,w272,w281,w322,w363],[w55,w192,w247,w272,w322,w358,w363],[w55,w192,w247,w272,w358,w363],[w55,w200,w247,w272,w322,w363],[w70,w88,w192,w247,w272,w322,w363],[w70,w192,w234,w272,w322,w363],[w70,w192,w247,w272,w322,w363],[w71,w77,w192,w247,w272,w322,w363],[w71,w88,w192,w247,w272,w322,w363],[w71,w155,w247,w272,w322,w363],[w71,w192,w210,w272,w322,w363],[w71,w192,w224,w272,w322,w363],[w71,w192,w234,w272,w322,w363],[w71,w192,w247,w272,w314,w322,w363],[w71,w192,w247,w272,w322,w358,w363],[w73,w192,w247,w272,w322,w363],[w74,w192,w247,w272,w322,w363],[w76,w88,w192,w247,w272,w322,w363],[w77,w88,w192,w247,w272,w322,w363],[w77,w121,w192,w272,w322,w363],[w77,w192,w210,w247,w272,w322,w363],[w77,w192,w234,w247,w272,w322,w363],[w77,w192,w234,w272,w322,w363],[w77,w192,w247,w271,w272,w322,w363],[w81,w192,w247,w271,w272,w322,w363],[w88,w155,w247,w272,w322,w363],[w88,w192,w224,w247,w272,w322,w363],[w88,w192,w247,w271,w272,w322],[w88,w192,w247,w272,w322,w358,w363],[w98,w192,w247,w272,w322,w363],[w103,w192,w234,w272,w322,w363],[w103,w192,w247,w272,w322,w363],[w107,w192,w247,w272,w322,w363],[w120,w192,w234,w272,w322,w363],[w121,w155,w272,w322,w363],[w121,w192,w267,w272,w322,w363],[w121,w192,w272,w322,w358,w363],[w136,w192,w247,w272,w322,w363],[w139,w192,w210,w247,w272,w322,w363],[w144,w192,w247,w272,w322,w363],[w155,w185,w247,w272,w322,w363],[w155,w199,w247,w272,w322,w363],[w155,w210,w247,w272,w322,w363],[w155,w234,w247,w272,w322,w363],[w155,w234,w272,w322,w363],[w155,w247,w271,w272,w322,w363],[w155,w247,w272,w290,w322,w363],[w155,w247,w272,w322,w358,w363],[w159,w247,w272,w322,w358,w363],[w159,w247,w272,w322,w363],[w192,w209,w234,w272,w322,w363],[w192,w209,w247,w272,w322,w363],[w192,w210,w234,w272,w322,w363],[w192,w210,w247,w272,w314,w322,w363],[w192,w210,w247,w272,w322,w345,w363],[w192,w210,w247,w272,w322,w358,w363],[w192,w211,w247,w272,w322,w363],[w192,w215,w247,w272,w322,w363],[w192,w215,w272,w322,w363],[w192,w222,w234,w272,w322,w363],[w192,w224,w234,w272,w322,w363],[w192,w224,w247,w271,w272,w322,w363],[w192,w227,w247,w272,w322,w363],[w192,w231,w247,w272,w322,w363],[w192,w231,w272,w322,w363],[w192,w233,w247,w272,w322,w358,w363],[w192,w233,w247,w272,w322,w363],[w192,w234,w247,w267,w272,w322,w363],[w192,w234,w247,w271,w272,w322],[w192,w234,w247,w272,w322,w358,w363],[w192,w234,w267,w272,w322,w363],[w192,w234,w271,w272,w322],[w192,w234,w272,w309,w322,w363],[w192,w234,w272,w322,w347,w363],[w192,w234,w272,w322,w358,w363],[w192,w247,w267,w272,w358,w363],[w192,w247,w268,w272,w322,w363],[w192,w247,w270,w272,w322,w363],[w192,w247,w271,w272,w322,w357,w363],[w192,w247,w271,w272,w322,w358,w363],[w192,w247,w272,w278,w322,w363],[w192,w247,w272,w280,w322],[w192,w247,w272,w280,w322,w363],[w192,w247,w272,w281,w322,w363],[w192,w247,w272,w286,w322,w363],[w192,w247,w272,w306,w322,w363],[w192,w247,w272,w309,w322,w363],[w192,w247,w272,w314,w358,w363],[w192,w247,w272,w322,w329,w363],[w192,w247,w272,w322,w330,w363],[w192,w247,w272,w322,w331,w363],[w192,w247,w272,w322,w333,w363],[w192,w247,w272,w322,w345,w363],[w192,w247,w272,w322,w347,w363],[w192,w247,w272,w322,w354,w358,w363],[w192,w247,w272,w322,w354,w363],[w192,w247,w272,w322,w355,w363],[w192,w247,w272,w322,w357,w363],[w196,w247,w272,w322,w363],[w198,w247,w272,w322,w363],[w200,w247,w272,w322,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 287) (nx := s24_x_5) (decHints s24_P 2718 [0x30ce40df0037f11b,0x9b0e31130e5332b,0xb34432b171df2230,0xf5b5b1b02b3ebeb2,0xf1ac0b2dcc0bcd43,0xf11b3c2245f3b847,0xa0f10b4d9c0b2257,0x23bcc30030e0b0e5,0xb3c0b0bfb0b0b4d2,0xe08c001100e5000,0x2c2c1b022441e22b,0x5336c837b852fa1f,0x41df0e30e85971df,0xc0f0e867f8366237,0xc881d7b7b90e36d3,0x61df0e30e80e5336,0x8997b341e8366032,0x5092f440e2b08fd8,0x15a1f74400e84351,0x877f80f22332f435,0x300e399f0e312e35,0xf310e3554455a9f,0x9f0e35e85b9f533b,0xe867f831e85523c,0xf88dd5510e304f34,0x8d9f350e39b4432,0x44dd532fd03161df,0xb44872f533033c3f,0xe9f37f44350e32b,0x1df03e153512b2b0,0x1ec314e80e122336,0xfa03f7b11ba10e81,0xf0f5b082f5b11f83,0x550e00e5b0e500,0xad5b22a0e0c31df,0xb11ba0e5b1e290f2,0x5f11b83faaf2f7,0x20e15e246f10dc5b,0x50e0f9f0e02212,0xb01e2a0e00e5b0e5,0xf93f64fbb0e041e5,0x31f440af4bd2e493,0x4421f1e11af77ad4,0x1e8c2af8c004431f,0xe8c0e2087f0e0500,0x53366085eb2e2bd0,0x53af52200b3f0035,0xf326771df6220e5b,0x5b0e290f22a0e297,0x290e2002e2f21f2e,0xa7f187f2b11bdc0e,0x2114e01e1ba7f31f,0x50010e241f0ea7f2,0xe08c004afc3f00e,0x74f2040e4af1e22b,0x550e00e1c3f2e2,0x21e1b1e21b0e02af,0x550e00e12e1b12e,0x4e5b2e11e0931df0,0x5300310e212e2001,0x4fdb7c7015f3055f,0x1e3ba4e10011b228,0xf3b3ba4f3b10f0e1,0xb5afad1e40e83b51,0x1f70e481e1776aff,0xf50e71740f13d778,0xaf030e0f131df065,0x1f75d1e4fb40df07,0x719af7b309af8af7,0x6c11e7b75ff3fc4f,0x7e75f7700c4f2e7b,0xb71f166120f5d774,0xf7b32f7b97b84f7,0x75f12f75f75f10f3,0xf97b7b4b24f6c0e,0x8aafc2fac22f90ff,0x26f02f81fce75f1e,0x96c50f23f961fa2f,0xa4f9dc60f91f994f,0x2fb7f2d03bb7fbaf,0x1f33fe3f713b3bc,0x13c185f1daffdcaf,0xcaf2233f3ceafd4f,0xf5f17700f5d40f3e,0xc7ffaf51f54f116f,0x2f7bb2fc7f0cc82f,0x11b713b3bd4fc5f2,0xb3d0e0b220bf57f,0xe1f743f1b1b91f1b,0x1b1ea00e3fc5f00b,0x30f0b0b13f1e0b1e,0xfa54f110b0b60f0b,0x8af5552f0e10ea53,0xe1b77bafcdfaf11f,0x7712f7f3f11ea3f1,0x660e71701f1be1f,0x41df360e31edb022,0xf4f0edbd7fcb393e,0x3fcb3b1f3e5f20e3,0x60e31edba2fcbcb7,0x7d0edb0013b61df1,0xb9b9b00cbcb1c322,0xecb14fcb30e02b2,0x777d4e40d1e421e0,0x54f1f2e40d1e41bf,0xd150df5503302e,0xb050e38c3322eb0e,0xf30e04eeb2bf30ee,0x933bf350e36edb25,0x1f0edbd7fcb02ecb,0xb1e0ebeb63f00e3f,0xb00ebeb4030184fc,0xedb03555f2b2b9b9,0x44f4edb03013e01,0x1e03e100f0ecb030,0x311000e1002231e1,0xe3b2295fae7f1ca0,0xb3b2295f2d0f1ca0,0x2ebb1e9b4bf9bbbb,0xbf7f3bbb0e71ebba,0xb3bbbbb01ebb90e9,0x355336615bf232b2,0x1df63e910f9b6bf7,0xe71e9a908f39687,0x92999b9b447bf3b9,0xbf0a4f3b90e3bd2f,0xf051f00d2f85faa8,0x6f00d1f85faac21d,0xbf447d19d9f0df11,0x7887ed1fbabf1779,0x532c1f210e7ed7,0x200edc40df3c22e7,0xb45fd3f0e0b3b3b2,0x56f7e12e20031e10,0x81df522113e218f2,0x51df220e60e28f53,0x8f28f270e2522920,0x48f666d6e5f20e63,0xe50061f0e266f0e2,0x61df0e072e00e800,0xf1e058f28f1e210c,0xf1e268f2204f063,0x3e18c3e00e12e1b2,0x2210e212e01e11e2,0x71e926a41df662e9,0x90e6b1f6444b660e,0xbe494f690e678f66,0x3ebb224e05e7ce47,0xe2b0ebb1e2bbbb00,0xb0576f3e0b41e0b2,0x2f1e13ea000ebb0b,0xc1f561df03e7b6,0x6f4c317b25f7b6e1,0x2b2b114c88f4c4c8,0x5133ebeb4221df23,0x2e0f210e24e1c225,0xf1c2298f250df0e,0xf1a6f11e296f21cb,0xf0df4bbf2e41e1a6,0xbf8f0df77a8f3e46,0xe7180e1dbf770e4c,0xdf9d011dfa8f1e40,0x7fbf77ebf74e47f0,0xf77b6f4e40d5e411,0x7ae4b8f0e40d4498,0xf3e458f7d0cfb6f7,0xc8f0e474e4f1f4b8,0x4af0df4501df4477,0xebf2e7884cbf41cf,0x4cf438ff4f3cf2cf,0x8f7421fd8f2e4c0f,0x8f1f01df181f6e7e,0xf444f4b6ffbf788a,0x1ad5cf11e7e8f7c8,0x6f2e440f7ed1e7ed,0xcf1e4dbf0e4a6f4a,0x2e19d77e01df6e41,0xe4d8f1e470fc71df,0x6cf3d431f1e431f0,0xc57cf112e1bfb77,0x1b41f1b1b76f8cf5,0xb0b9cf13f1b41f1e,0x5acf6e500fe1b9c0,0xd3f0b0bbcf1e1b1e,0xe32cfe6f28521e1b,0x396f2292251df220,0x5002f1e233ccf0e2,0x1df2e0b6fd40df01,0x525d223301e210f6,0x3770e3b8f050df28,0x396f3e292dcf220e,0x471f1e233ecf0e2,0x1df301fcf10e61df,0x565f303100565f02,0xe39bf1ee6f139b9b,0x1c3e212071df1e20,0x2b2b9b9b9e10e233,0xb39b30f0df2231e1,0xfe19bbcbc31e19,0x8f31e19b3031df3,0xe11f0dffe0dfbcbc,0xe91e1d0fbcbc8bf1,0x33751dfc41df0e34,0xdf86f4c0e96e0df2,0x31dfecec0e933331,0xdf0e30e76e94c4c2,0x6f4c30e71e923d41,0xf8f550e933631df8,0x8f221761df094c4c,0xf0e3443151f8f358,0x7b1eec0e4c03861d,0x8c4cdaf7b337b37b,0x2232b2b013e046e,0xafae8c022303032e,0x97f303031e01e8c0,0x2eb087f0be0df022,0xcff40dff2f22eb1e,0x10e344315132b2b7,0xbae0df223000e2b1,0x235223602b332b32,0x2c8f2e620df56f70,0xdd51df0e06005052,0xe0dd0f8f1e053e0f,0x8f671df580f31df0,0xf30f2b2b35363636,0xe2002364e97e31d,0x20e9218f220e70e9,0xdf0e8fee620df90e,0x241df05073f4b141,0x31df66f073f641df,0xf077078f1d341df2,0xd1f90f0651df441d,0xf4ed20dfd2f009f0,0x30e6331df1e6233c,0xf6241dfe2f851df3,0x4b0e634f6966641d,0x4cf0e2c26f6670e6,0x966ccf711df63e2c,0x36341df36f6623e6,0x6770e650f623f663,0x8cf3e0bd8f0e0b56,0xb636348f851dfacf,0xa22a09f0e92922b2,0xdfa551df60fa91fa,0xd0df2e21b12ea451,0xfb7f015010e246fa,0xe73e2aaf24e06a,0x401501e20bf1e211,0x9f1e20e9b2e23e04,0x100441df811df82e,0xb0009fbcf83c2f5f,0xe730df9b3c3b54f3,0x31df9b9b399f343,0x9bc9fc3fc3f1e9b1,0xdf9b9b0092f37f33,0xfc2f51df061dfe51,0xfab5bf00fe180f72,0xab921df821dfab14,0x85f1e13e0dfab06f,0x300fe142f3b461df,0x4e0df03008fa21df,0xbab3b3b7bf3b6bf5,0x3b3b85fa0e3bf7f3,0xf5afc7f5158e195f,0xe21dfd21df315f7a,0xcca3b3b55e0df030,0xb220e3beaf05f57f,0xb1e3b13b461df3b3,0xb002bf75e01bf4ed,0x371df1e02ecbd7fc,0xf3e2b5e17ccb3310,0x135f35f1e12bd41d,0x20dfc1f22661df1e,0xf1e671e6230cf4ed,0x3f671df330e6631d,0xe650e617f610e60b,0xa120e100aa1b3e11,0xf14330df330df00e,0x1e0eb0e0502e330d,0x1df334e03bf1e08c,0x231e5b1af5b022a6,0xa0e5b7e25202297f,0x23e5babf5b2283f2,0x7e252022a31df235,0xeca9f1e840e84e2a,0xf08867f83eec1ebb,0xa1f800e880f0271d,0x1df3e07f41e07f33,0xb0e02bdcf3e2b561,0x61dfe4ffcf0012b2,0x63e2c40e2ce0f22d,0xe60e2c1e6966ecf5,0x6336d51dfb4f6601,0xf00b551df9cf0b3e,0x31e0b6cf0b4daa53,0xea451dfae31df030,0x4d43fa00ea45fa12,0xaa030327f27f5e1a,0xb5cf0b1ea02ea1e1,0x1df03035911df3e0,0x1aa0e0aa651dfaf3,0x5e4b9f09fe43ea00,0xfe1b1e477f88d9f,0xe21e1b1e53af6e50,0xe1b2e76e506fe1b1,0x5e71]) s24_cfg (s24_l_5) s24_n_5 rfl (by decide +kernel)
def s24_x_6 := toC16 s24_d_6
set_option maxHeartbeats 0 in
theorem s24_n_6 : 145 = s24_d_6.length := by decide +kernel
def s24_d_7 : List (List Nat) := [[w44,w192,w247,w272,w322,w363],[w48,w192,w247,w272,w322,w363],[w55,w192,w247,w272,w322,w363],[w71,w192,w247,w272,w322,w363],[w77,w192,w247,w272,w322,w363],[w88,w192,w247,w272,w322,w363],[w121,w192,w272,w322,w363],[w155,w247,w272,w322,w363],[w192,w210,w247,w272,w322,w363],[w192,w224,w247,w272,w322,w363],[w192,w234,w247,w272,w322,w363],[w192,w234,w272,w322,w363],[w192,w247,w267,w272,w322,w363],[w192,w247,w271,w272,w322,w363],[w192,w247,w272,w314,w322,w363],[w192,w247,w272,w322,w358,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 145) (nx := s24_x_6) (decHints s24_P 687 [0xe19f5598f540e19f,0xf0c348f1d3c30e11,0xfd1e8cc30e538f62,0x6c31e84be19f8f9f,0x11e4b6d3e4b12e4b,0x1e0f88c0f1a0f52f,0xf70f31f0e70fcd88,0x4b21f03c03e70f96,0x10b4f36f90f0504b,0x1e5bb0f093fbddc1,0x70fadce70fae0df2,0x1f82f0a0f011e01e,0x2f1bddc10f0f0201,0xf0ea3fdd2211e217,0x42f3ea3fbbfa3fa4,0xf04f80fb3f1e7bcc,0x7f2dac4e0df84fb0,0xcea3f0e11e6b18f1,0x64f7b05f3ea3f92f,0x6b74f6b7bcd7b17b,0xdd10f00f12e6b34f,0x6b12e6ba2f6be2f1,0x31e4b40f05e55f2e,0xcb61f3100c3f7f01,0x81fce55f5e0df01e,0x3d2e4b040f01e55f,0xf05d01e4b13f2e4b,0xbcb02f94fcbcb020,0x4f1e14b4b9e164fc,0x6b6b4e193f1115f1,0xfe168f3e0df1e1,0x24f1e19b20f9b30f,0xf2e103f9b3b3bc2f,0x2e1f2f3b3b22f172,0x1c61f51f5e29fe2f,0xdf21c4f772f1f21e,0xf6b50f2122dfbbe0,0xf1c21e29f23fae29,0x6b1ce0f1c91f1c94,0xb250f2f2f260f23e,0x6ef20df6bbe4b5e6,0xfa1f83f1ef20df7c,0xf49d2e45e6b03ff0,0xff3f77139f39f4c5,0x4e1f01f2e481f412,0x77c1f4ad06f47c47,0x3fe65f92f77123f,0x1e4b40f01e65f12f,0x1e4f3c086f25f10,0xf1e4b53f270727d,0x4b73f4b4b6c3e4b4,0x63f0e2030f00d01e,0xf0e14b0afe105f22,0xe4c3e154f0e16e0d,0x12e4b3d1e4b43f10,0xd1f1e11e4bd2f30e,0x7fec6f1e191f4c4c,0x67d30e71ec6f01f0,0x8f613f5f661f378f,0xe4b73f1e4b16cc38,0xd0e4bd2f0e4b13f0,0xd0f0e4b6b6b3e4b6,0x6be7f6b24f82f95f,0xc6fe1faec6f74f6e,0x4fe3f16f77ff4f1e,0xf0e4bd4f4dad0df4,0x47f6bc2f11f46f45,0x2f050bfe134f6e6b,0x245fd0f1e11e010b,0xe173e170f1083f02,0xe11e22e156f133f0,0xdfc1f03fe420df1,0x5071f0507d01e42,0xbe7f6b0c0f0d1f1e,0x4bf58f105e6b47f6,0xf06b50f2126fb0f0,0xe6b50f3e6b22f066,0x2e930df01fe1a2f2,0xe1ec02fec63f2e1,0xf0e13e6b3e132f15,0xe176f1e141f11f0d,0xce93f14e6b15e6b0,0x3fb1fe5f7e93f06f,0x2f2b12b5d2b0d1e9,0xcfc2b2bd3fed2b5,0xf2ba2b46f95f2b2b,0x6f2e1bddc156f1a1,0x6f1bd70fdc60faa6,0xdffe0df10f00faa7,0x2d9c1ea0f0]) s24_cfg (s24_l_6) s24_n_6 rfl (by decide +kernel)
def s24_x_7 := toC16 s24_d_7
theorem s24_n_7 : 16 = s24_d_7.length := rfl
def s24_d_8 : List (List Nat) := [[w192,w247,w272,w322,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_8 : LevelN true s24_T 8 s24_d_8 := levelStep_fast (nl := 16) (nx := s24_x_7) (decHints s24_P 31 [0xb4d1e39f42fae39f,0xa0f4bfc4bcc4bfb4,0x62fe0f3c4b6b4bcd,0x6b6d2d6b6b6c9c0c,0xac6b]) s24_cfg (s24_l_7) s24_n_7 rfl (by decide +kernel)
def s24_x_8 := toC16 s24_d_8
theorem s24_n_8 : 1 = s24_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 9 := lowSearch s24_B s24_l_8 (by decide +kernel)

def s25_T : Nat := 12253355657537563148
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (14757395258967641292,3,[0,2,3],true) := mkSlice (w := 2) s25_B s19_B s19_L (by decide +kernel)
def s25_Z : List SliceD := [(14757395258967641292,3,[0,2,3],true)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  simp only [s25_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s25_s_0
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,9,11,13,15],[0,1,4,5,6,7,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := s25_t.mts.map (Nat.pow 2)
def s25_QM : List Nat := s25_t.xts.map (Nat.pow 2)
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_3 : List (List Nat) := [[w192,w247,w272,w322]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 1 [0x0]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 1 = s25_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 13488486701947992880
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[4,5,8,9,11,12,13,15],[0,1,2,3,6,7,10,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := s26_t.mts.map (Nat.pow 2)
def s26_QM : List Nat := s26_t.xts.map (Nat.pow 2)
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := []
def s26_d_3 : List (List Nat) := [[w192,w247,w272,w322]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 1 = s26_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 4958252909290537152
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,14,15),(1,4,6),(2,2,6),(3,7,15),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s27_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (18446462603027742720,4,[0,1,2,3],true) := mkSlice (w := 16) s27_B s26_B s26_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false),(12297829382473034410,4,[1,2,3,4],false),(18446462603027742720,4,[0,1,2,3],true)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  simp only [s27_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s27_s_0
  · exact s27_s_1
  · exact s27_s_2
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[6,7,14,16,17,18,19,22,23,26,30],[0,1,2,3,4,5,8,9,10,11,12,13,15,20,21,24,25,27,28,29,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := s27_t.mts.map (Nat.pow 2)
def s27_QM : List Nat := s27_t.xts.map (Nat.pow 2)
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 3 3 (Nat.pow 2 21 - 1) 11 21 (Nat.pow 2 21) (mkRep 21 11) (Nat.pow 2 231 - 1) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,2,3]]
def s27_d_4 : List (List Nat) := [[w88,w192,w247,w272,w322]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 1 = s27_d_4.length := rfl
def s27_d_5 : List (List Nat) := [[w192,w247,w272,w322,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 1) (nx := s27_x_4) (decHints s27_P 6 [0x321010]) s27_cfg (s27_l_4) s27_n_4 rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 1 = s27_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 13522673662379569164
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,2,6),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s28_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s28_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (14757395258967641292,4,[0,2,3,4],true) := mkSlice (w := 2) s28_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s28_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s28_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (93823560602965,5,[1,2,3],false) := mkSlice (w := 0) s28_B s4_B s4_L (by decide +kernel)
def s28_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false),(3689348814741910323,4,[0,2,3,4],false),(14757395258967641292,4,[0,2,3,4],true),(1085102592571150095,6,[0,1,3,4],false),(71777214294589695,4,[0,1,2,4],false),(93823560602965,5,[1,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  simp only [s28_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s28_s_0
  · exact s28_s_1
  · exact s28_s_2
  · exact s28_s_3
  · exact s28_s_4
  · exact s28_s_5
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(4,[]),(1,[]),(5,[(2,2,0)]),(5,[(1,0,2)]),(2,[]),(5,[(0,0,2)]),(5,[(2,0,2)]),(3,[]),(3,[(1,1,2)]),(3,[(2,2,1)]),(3,[(0,1,2)]),(5,[(2,2,0),(2,0,2)]),(5,[(1,0,2),(2,3,1)]),(5,[(0,0,2),(1,1,3)]),(0,[]),(3,[(2,1,2)]),(3,[(2,2,1),(2,1,2)]),(4,[(2,1,2)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[2,3,12,13,17,19,21,23,24,25,27,28,29,31],[0,1,4,5,6,7,8,9,10,11,14,15,16,18,20,22,26,30])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := s28_t.mts.map (Nat.pow 2)
def s28_QM : List Nat := s28_t.xts.map (Nat.pow 2)
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 19 19 (Nat.pow 2 18 - 1) 14 18 (Nat.pow 2 18) (mkRep 18 14) (Nat.pow 2 252 - 1) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[1,2,5,3,7,19,10,6,11,4,0,12,14,21,20,8],[17,13,18,16,15,9,22]]
def s28_d_5 : List (List Nat) := [[w44,w117,w192,w272,w363],[w87,w192,w247,w322,w363],[w192,w247,w306,w322,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 20 [0x1e0b000b0b5b5b01,0x1b111b1b7b7b1e6b,0x1b]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 3 = s28_d_5.length := rfl
def s28_d_6 : List (List Nat) := [[w44,w192,w247,w272,w322,w363],[w117,w192,w247,w272,w322,w363],[w192,w224,w247,w272,w322,w363],[w192,w247,w272,w322,w351,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 3) (nx := s28_x_5) (decHints s28_P 77 [0x13e4220e8b0e11e4,0x20e30e9b0044500e,0xe2662e30e00e60e,0x81e13e71e3663350,0xe01880e70e01e82b,0x5eab1e2013e91e70,0x3e911993b2]) s28_cfg (s28_l_5) s28_n_5 rfl (by decide +kernel)
def s28_x_6 := toC16 s28_d_6
theorem s28_n_6 : 4 = s28_d_6.length := rfl
def s28_d_7 : List (List Nat) := [[w192,w247,w272,w322,w363]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 4) (nx := s28_x_6) (decHints s28_P 14 [0x3b5bb2b1e4b00fea,0x5ea3e4b1ea]) s28_cfg (s28_l_6) s28_n_6 rfl (by decide +kernel)
def s28_x_7 := toC16 s28_d_7
theorem s28_n_7 : 1 = s28_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 8 := lowSearch s28_B s28_l_7 (by decide +kernel)

def stop_T : Nat := 13522673662446681856
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,16,17),(1,12,14),(2,10,14),(3,0,8),(4,1,17),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,9,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (12297829382473034410,8,[1,2,3,4,5],false) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (1085102592571150095,9,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18374966859414961920,6,[0,1,2,4,5],true) := mkSlice (w := 8) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18446744069414584320,8,[0,1,2,3,4],false) := mkSlice (w := 32) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (9838263505978427528,5,[2,3,4,5],false) := mkSlice (w := 3) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (361700864190383365,7,[1,3,4,5],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (723401728380766730,5,[1,3,4,5],false) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (12249977906276641280,4,[1,2,4,5],true) := mkSlice (w := 9) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (93823560602965,7,[1,2,3,5],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (187647121205930,7,[1,2,3,5],false) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (12297829379609722880,6,[1,2,3,4],false) := mkSlice (w := 33) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (217020518514230019,4,[0,3,4,5],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (868082074056920076,6,[0,3,4,5],false) := mkSlice (w := 2) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (3689348813882916864,4,[0,2,3,4],false) := mkSlice (w := 32) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (18374966855136706560,4,[0,1,2,4],false) := mkSlice (w := 40) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (75058848482372,4,[2,3,5],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (361700864106168320,5,[1,3,4],false) := mkSlice (w := 32) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (93458488382720,3,[1,2,5],true) := mkSlice (w := 8) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (93823560581120,5,[1,2,3],false) := mkSlice (w := 32) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (187647121162240,5,[1,2,3],false) := mkSlice (w := 33) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (3377751260921868,3,[0,4,5],false) := mkSlice (w := 2) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (868082073854803968,3,[0,3,4],true) := mkSlice (w := 34) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (57421771422302208,3,[0,2,4],true) := mkSlice (w := 34) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (4222189075169280,3,[0,1,4],false) := mkSlice (w := 32) stop_B s22_B s22_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,9,[1,2,3,4,5],false),(12297829382473034410,8,[1,2,3,4,5],false),(1085102592571150095,9,[0,1,3,4,5],false),(18374966859414961920,6,[0,1,2,4,5],true),(18446744069414584320,8,[0,1,2,3,4],false),(9838263505978427528,5,[2,3,4,5],false),(361700864190383365,7,[1,3,4,5],false),(723401728380766730,5,[1,3,4,5],false),(12249977906276641280,4,[1,2,4,5],true),(93823560602965,7,[1,2,3,5],false),(187647121205930,7,[1,2,3,5],false),(12297829379609722880,6,[1,2,3,4],false),(217020518514230019,4,[0,3,4,5],false),(868082074056920076,6,[0,3,4,5],false),(3689348813882916864,4,[0,2,3,4],false),(18374966855136706560,4,[0,1,2,4],false),(75058848482372,4,[2,3,5],false),(361700864106168320,5,[1,3,4],false),(93458488382720,3,[1,2,5],true),(93823560581120,5,[1,2,3],false),(187647121162240,5,[1,2,3],false),(3377751260921868,3,[0,4,5],false),(868082073854803968,3,[0,3,4],true),(57421771422302208,3,[0,2,4],true),(4222189075169280,3,[0,1,4],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stop_s_0
  · exact stop_s_1
  · exact stop_s_2
  · exact stop_s_3
  · exact stop_s_4
  · exact stop_s_5
  · exact stop_s_6
  · exact stop_s_7
  · exact stop_s_8
  · exact stop_s_9
  · exact stop_s_10
  · exact stop_s_11
  · exact stop_s_12
  · exact stop_s_13
  · exact stop_s_14
  · exact stop_s_15
  · exact stop_s_16
  · exact stop_s_17
  · exact stop_s_18
  · exact stop_s_19
  · exact stop_s_20
  · exact stop_s_21
  · exact stop_s_22
  · exact stop_s_23
  · exact stop_s_24
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(16,[]),(23,[]),(19,[]),(13,[]),(21,[]),(3,[]),(19,[(0,0,2)]),(24,[]),(9,[(0,0,2)]),(14,[]),(18,[]),(19,[(2,2,0)]),(19,[(2,0,2)]),(12,[]),(9,[(2,0,2)]),(13,[(2,2,0)]),(15,[]),(9,[]),(4,[(0,1,3)]),(22,[]),(5,[]),(19,[(1,0,2)]),(19,[(0,0,2),(1,1,3)]),(13,[(2,3,2)]),(4,[(2,1,3)]),(10,[(0,0,2)]),(13,[(1,1,2)]),(17,[(0,0,1),(1,2,3)]),(4,[(2,3,1)]),(4,[(1,1,3)]),(4,[]),(13,[(0,1,3)]),(2,[(1,2,3),(0,1,5)]),(0,[(0,2,4),(2,0,5)]),(0,[(0,0,4),(0,0,2)]),(0,[(0,0,4),(2,2,5)]),(0,[(0,0,4),(1,2,5)]),(0,[(2,4,2),(2,0,5)]),(2,[(0,1,2),(1,3,5)]),(2,[(0,2,4),(2,3,0)]),(8,[]),(0,[(2,0,2),(2,4,5)]),(2,[(0,2,4),(1,3,5)]),(0,[(0,0,2),(2,4,5)]),(10,[(0,2,3)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,0,2),(0,4,5)]),(10,[]),(2,[(0,1,4),(1,2,5)]),(0,[(0,0,2),(2,0,2)]),(2,[(2,2,3)]),(2,[(1,2,3),(0,4,5)]),(11,[(2,2,0)]),(2,[(2,4,2)]),(2,[(2,3,0),(2,4,2)]),(2,[(1,2,3)]),(2,[(2,3,0),(0,1,2)]),(2,[(0,1,2)]),(0,[(0,2,4),(0,0,4)]),(0,[(1,0,2),(0,4,5)]),(0,[(0,0,2),(1,0,2)]),(0,[(1,0,2),(0,4,5),(0,0,2)]),(2,[(0,2,4),(2,4,2)]),(2,[(2,2,3),(2,1,5)]),(2,[(2,3,0),(0,1,4)]),(2,[(0,1,2),(2,4,5)]),(2,[(0,2,4)]),(2,[(0,1,4)]),(2,[(0,2,4),(2,4,3)]),(2,[(1,2,3),(2,4,5)]),(2,[(2,4,2),(1,3,5)]),(2,[(0,2,4),(0,1,4)]),(2,[(2,2,3),(2,4,5)]),(1,[(0,2,4)]),(10,[(2,2,0)]),(2,[(0,1,4),(2,4,3)]),(0,[]),(2,[(2,3,0)]),(2,[(2,4,3)]),(2,[(0,1,4),(2,5,2)]),(2,[(0,1,4),(1,3,5)]),(2,[(2,1,3),(2,4,5)]),(2,[(2,1,3),(2,2,5)]),(2,[(2,1,2),(1,3,5)]),(10,[(0,0,3)]),(2,[(0,1,4),(2,2,5)]),(2,[(0,1,2),(2,1,3)]),(10,[(2,3,2)]),(2,[(2,1,2)]),(2,[(0,2,4),(2,5,3)]),(2,[(0,1,4),(2,5,3)]),(10,[(2,0,2)]),(2,[(1,2,3),(2,1,5)]),(2,[(0,1,2),(0,1,4)]),(2,[(2,3,0),(2,1,2)]),(2,[(2,1,3)]),(2,[(2,4,2),(2,1,5)]),(2,[(0,1,2),(2,5,3)]),(2,[]),(2,[(2,1,3),(1,2,5)]),(2,[(0,1,2),(0,4,5)]),(4,[(0,1,3),(1,2,5)]),(1,[(0,0,4)]),(2,[(0,1,2),(2,1,2)]),(2,[(2,1,2),(2,4,5)]),(10,[(1,0,2),(0,3,4)]),(17,[(1,0,1),(2,3,2)]),(2,[(0,2,4),(2,1,5)]),(4,[(1,1,3),(2,5,2)]),(0,[(0,0,4),(2,5,2)]),(19,[(1,0,2),(2,3,1)]),(16,[(2,2,0)]),(2,[(0,1,2),(2,4,3)]),(11,[(0,0,2),(1,1,4)]),(3,[(2,4,2)]),(1,[(2,4,2)]),(2,[(1,2,3),(0,1,2)]),(2,[(0,0,3),(0,1,2),(1,3,6)]),(2,[(2,3,0),(0,2,4),(2,4,2)]),(2,[(2,3,0),(0,2,4),(0,1,4)]),(2,[(2,3,0),(0,1,4),(1,2,6)]),(13,[(0,0,2),(2,3,2)]),(0,[(2,4,2)]),(0,[(0,2,4)]),(0,[(2,4,0)]),(0,[(0,0,4)]),(0,[(2,2,0)]),(0,[(1,0,2)]),(2,[(1,1,3),(2,4,2)]),(2,[(0,2,4),(1,3,5),(0,1,4)]),(2,[(0,2,4),(2,1,3)]),(2,[(1,2,3),(0,4,5),(0,1,4)]),(2,[(1,2,3),(0,1,4)]),(0,[(0,0,2),(2,4,0)]),(0,[(2,4,0),(2,2,5)]),(0,[(2,4,0),(1,2,5)]),(0,[(0,0,4),(2,2,0)]),(0,[(2,0,2),(2,2,0)]),(0,[(2,2,0),(2,4,5)]),(0,[(1,0,2),(2,5,1)]),(2,[(2,3,0),(0,1,2),(0,4,6)]),(0,[(0,0,2),(1,0,2),(2,6,1)]),(2,[(2,4,2),(2,1,3)]),(2,[(1,2,3),(0,2,4)]),(2,[(0,1,4),(2,2,3)]),(10,[(1,0,2)]),(1,[(0,0,2),(2,0,2)]),(2,[(2,3,0),(0,1,4),(2,2,6)]),(0,[(2,0,2),(0,0,2),(1,3,6)]),(16,[(1,0,2)]),(2,[(2,1,2),(2,4,3)]),(10,[(2,3,0)]),(2,[(0,1,4),(2,2,5),(1,2,3)]),(4,[(2,1,3),(2,3,1)]),(2,[(2,3,0),(0,1,2),(2,4,6)]),(10,[(0,0,3),(0,2,3)]),(10,[(0,0,2),(2,3,4)]),(10,[(0,0,3),(2,2,4)]),(2,[(2,3,0),(2,4,2),(2,1,6)]),(10,[(0,0,2),(0,3,4)]),(20,[(0,0,2),(1,1,3)]),(0,[(2,4,3)]),(0,[(0,2,4),(2,4,3)]),(0,[(0,0,4),(2,4,3)]),(1,[(2,0,2)]),(1,[(0,0,2),(0,4,5)]),(0,[(1,0,2),(2,5,3)]),(0,[(0,0,2),(1,3,5)]),(0,[(0,0,4),(0,0,2),(2,4,3)]),(2,[(0,1,4),(2,2,5),(2,4,3)]),(2,[(2,3,0),(0,1,4),(2,6,2)]),(0,[(0,0,2),(1,3,5),(0,0,4)]),(2,[(2,3,0),(2,1,2),(2,4,6)]),(0,[(0,2,4),(2,4,2)]),(2,[(1,2,3),(2,2,3)]),(2,[(0,1,2),(0,4,5),(2,4,3)]),(2,[(0,2,4),(0,1,4),(2,6,3)]),(10,[(2,2,0),(2,3,4)]),(2,[(2,1,2),(2,4,5),(2,4,3)]),(10,[(1,0,2),(2,4,1)]),(1,[(0,2,4),(0,0,4)]),(2,[(0,1,4),(1,3,5),(0,2,4)]),(2,[(2,3,0),(0,2,4),(2,1,6)]),(10,[(2,3,0),(2,2,4)]),(2,[(0,1,2),(2,3,0),(0,1,4)]),(4,[(2,4,0),(2,1,3),(2,3,1)]),(2,[(0,1,2),(2,3,0),(2,1,2)]),(0,[(0,0,2),(0,0,4),(2,2,6),(2,4,3)]),(13,[(0,0,2)]),(1,[]),(2,[(0,2,4),(2,1,5),(2,4,3)]),(0,[(2,4,3),(0,2,4),(2,0,6)]),(2,[(0,1,4),(0,1,2),(2,4,3)]),(0,[(2,0,2),(2,4,5),(2,4,3)]),(2,[(2,4,2),(2,1,5),(1,1,3)]),(10,[(2,3,2),(2,0,4)]),(1,[(0,0,2),(2,4,5)]),(0,[(0,0,2),(1,3,5),(2,4,0)]),(2,[(0,1,2),(0,1,4),(1,3,6)]),(7,[]),(0,[(0,0,2),(2,4,5),(0,0,4),(2,2,7)]),(0,[(0,0,2),(1,3,5),(1,0,2),(0,4,7)]),(0,[(2,2,0),(2,4,3)]),(0,[(2,0,2),(2,4,3)]),(0,[(1,0,2),(2,4,3)]),(0,[(0,0,2),(2,4,3)]),(13,[(2,1,2)]),(2,[(2,1,3),(2,4,5),(0,1,2)]),(0,[(0,0,2),(0,4,5),(2,4,3)]),(0,[(0,0,4),(2,2,0),(2,4,3)]),(0,[(0,0,4),(2,2,5),(2,4,3)]),(0,[(2,2,0),(2,4,5),(2,4,3)]),(0,[(1,0,2),(0,4,5),(2,4,3)]),(0,[(1,0,2),(2,5,1),(2,4,3)]),(0,[(2,4,2),(0,0,2),(1,3,6)]),(0,[(0,2,4),(2,2,0),(2,4,6)]),(0,[(0,2,4),(0,0,2),(2,4,6)]),(0,[(0,2,4),(0,0,2),(1,3,6)]),(1,[(0,0,2),(0,0,4)]),(0,[(0,0,2),(0,0,4),(2,2,6)]),(0,[(0,0,4),(1,2,5),(0,0,2)]),(0,[(0,0,4),(0,0,2),(2,4,6)]),(13,[(2,2,1),(2,3,4)]),(0,[(0,0,2),(1,0,2),(2,6,3)]),(4,[(2,4,0),(1,1,3),(2,6,2)]),(0,[(0,0,2),(0,2,4),(2,0,6),(2,4,3)]),(0,[(0,2,4),(2,0,5),(0,0,4),(2,2,7)]),(0,[(0,0,2),(1,3,5),(0,0,4),(2,2,7)]),(0,[(0,2,4),(2,0,5),(2,4,3),(0,0,4),(2,2,8)]),(0,[(2,2,0),(2,4,2)]),(0,[(0,0,2),(2,4,2)]),(0,[(2,4,2),(1,0,5)]),(0,[(0,2,4),(2,2,0)]),(0,[(0,2,4),(2,0,2)]),(0,[(1,0,2),(0,2,4)]),(0,[(0,2,4),(0,0,2)]),(0,[(0,2,4),(1,0,5)]),(0,[(0,0,4),(2,0,2)]),(2,[(2,4,3),(0,2,4),(1,3,6)]),(1,[(2,4,3),(0,2,4)]),(0,[(0,2,4),(2,2,0),(2,4,3)]),(0,[(0,2,4),(2,0,2),(2,4,3)]),(0,[(1,0,2),(0,2,4),(2,4,3)]),(0,[(0,2,4),(0,0,2),(2,4,3)]),(0,[(0,2,4),(1,0,5),(2,4,3)]),(0,[(0,0,4),(2,0,2),(2,4,3)]),(0,[(0,0,4),(1,2,5),(2,4,3)]),(0,[(2,2,0),(2,0,2),(2,4,3)]),(10,[(2,2,0),(0,0,3)]),(0,[(0,0,2),(2,0,2),(2,4,3)]),(0,[(1,0,2),(0,0,2),(2,4,3)]),(0,[(0,2,4),(2,4,2),(2,0,6)]),(1,[(2,4,2),(2,0,3)]),(1,[(2,4,2),(2,0,5)]),(1,[(0,2,4),(1,3,5)]),(0,[(0,2,4),(0,0,4),(2,2,0)]),(0,[(0,2,4),(0,0,4),(0,0,2)]),(0,[(0,2,4),(1,0,5),(0,0,4)]),(0,[(0,0,4),(1,2,5),(0,2,4)]),(0,[(1,0,2),(0,4,5),(0,2,4)]),(1,[(2,0,3),(0,2,4)]),(0,[(2,2,0),(0,2,4),(2,0,6)]),(0,[(0,2,4),(1,0,2),(2,6,3)]),(0,[(0,2,4),(1,0,2),(2,6,1)]),(0,[(0,0,2),(0,2,4),(2,0,6)]),(2,[(0,0,3),(0,2,4)]),(2,[(0,1,4),(1,2,5),(2,2,3)]),(1,[(1,2,3),(0,4,5)]),(6,[(1,1,2),(0,3,4)]),(10,[(0,2,3),(2,4,1)]),(10,[(0,0,2),(2,3,0)]),(10,[(0,0,3),(0,0,2)]),(0,[(0,0,4),(2,2,5),(2,0,2)]),(0,[(2,0,2),(2,4,5),(0,0,4)]),(6,[(0,0,3),(1,1,4)]),(0,[(2,0,2),(2,4,5),(2,2,0)]),(0,[(2,0,2),(2,4,5),(0,0,2)]),(0,[(2,2,0),(0,2,4),(2,0,6),(2,4,3)]),(0,[(0,2,4),(1,0,2),(2,6,1),(2,4,3)]),(2,[(0,0,3),(2,4,3),(0,2,4)]),(0,[(0,0,4),(2,2,5),(2,0,2),(2,4,3)]),(0,[(0,0,4),(1,2,5),(0,0,2),(2,4,3)]),(0,[(2,0,2),(2,4,5),(2,2,0),(2,4,3)]),(0,[(2,0,2),(2,4,5),(0,0,2),(2,4,3)]),(0,[(1,0,2),(0,4,5),(0,0,2),(2,4,3)]),(0,[(0,0,2),(1,0,2),(2,6,1),(2,4,3)]),(0,[(0,0,4),(1,2,5),(0,0,2),(1,3,7)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[8,9,10,11,12,13,17,19,21,23,24,25,26,27,28,29,31,34,35,44,45,49,51,53,55,56,57,59,60,61,63],[0,1,2,3,4,5,6,7,14,15,16,18,20,22,30,32,33,36,37,38,39,40,41,42,43,46,47,48,50,52,54,58,62])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := stop_t.mts.map (Nat.pow 2)
def stop_QM : List Nat := stop_t.xts.map (Nat.pow 2)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 288 288 (Nat.pow 2 33 - 1) 31 33 (Nat.pow 2 33) (mkRep 33 31) (Nat.pow 2 1023 - 1) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[1,0,6,5,2,3,9,7,10,4,8,11,13,12,16,20],[22,15,18,14,21,19,17,27,23,25,53,26,24,40,29,30],[28,293,290,304,311,294,346,300,318,291,298,299,302,309,324,292],[332,296,343,333,335,338,31,74,288,301,303,317,323,334,345,114],[370,289,305,308,312,316,320,321,354,336,340,362,39,364,295,310],[313,341,339,347,348,359,355,360,371,44,363,297,307,322,314,344],[342,325,329,330,337,349,356,353,361,358,393,394,415,103,112,306],[315,319,327,326,331,357,350,351,109,366,372,505,377,440,467,32],[396,397,75,328,365,154,352,156,69,367,369,373,375,461,510,386],[413,472,418,417,432,442,443,460,407,85,88,48,113,111,122,115],[120,447,158,463,434,414,457,368,376,380,379,387,391,389,392,390],[395,466,508,416,420,429,427,458,402,431,433,441,444,446,450,455],[454,453,459,462,485,475,474,482,166,412,520,130,496,495,481,132],[381,383,398,408,399,401,411,378,92,51,33,116,35,78,38,574],[46,107,188,509,181,106,439,149,438,141,374,385,388,419,421,428],[425,430,435,437,436,449,448,468,452,451,465,486,493,487,477,478],[522,523,524,516,517,483,484,525,160,501,500]]
def stop_d_4 : List (List Nat) := [[w5,w189,w247,w305,w322],[w5,w189,w247,w322,w387],[w12,w118,w189,w247,w272],[w12,w189,w247,w305,w322],[w12,w189,w247,w322,w387],[w32,w118,w189,w247,w305],[w138,w189,w247,w322,w387]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 7 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[w5,w192,w247,w305,w322,w363],[w5,w192,w247,w322,w363,w387],[w6,w86,w189,w247,w322,w396],[w11,w131,w189,w272,w322,w396],[w11,w189,w224,w272,w322,w396],[w12,w118,w192,w247,w272,w363],[w12,w189,w223,w247,w272,w322],[w12,w189,w224,w246,w272,w322],[w12,w189,w246,w247,w272,w322],[w12,w189,w247,w272,w321,w322],[w12,w189,w247,w272,w322,w377],[w12,w191,w247,w272,w322,w396],[w12,w192,w247,w305,w322,w363],[w12,w192,w247,w322,w363,w387],[w28,w189,w224,w272,w322,w348],[w28,w189,w224,w272,w322,w396],[w28,w189,w247,w272,w321,w322],[w28,w193,w247,w272,w322,w348],[w28,w193,w247,w272,w322,w396],[w32,w43,w118,w189,w247,w272],[w32,w45,w189,w223,w272,w322],[w32,w85,w189,w247,w321,w322],[w32,w86,w189,w246,w247,w322],[w32,w118,w189,w223,w247,w272],[w32,w118,w192,w247,w272,w378],[w32,w118,w192,w247,w305,w363],[w32,w131,w189,w272,w322,w396],[w32,w189,w223,w247,w305,w322],[w32,w189,w224,w247,w305,w322],[w32,w189,w246,w247,w305,w322],[w32,w189,w247,w305,w321,w322],[w32,w189,w247,w305,w322],[w32,w192,w247,w305,w322,w378],[w32,w192,w247,w305,w322,w391],[w32,w207,w247,w272,w321,w322],[w45,w207,w272,w322,w363,w396],[w64,w160,w247,w305,w322,w363],[w64,w189,w247,w305,w322,w363],[w84,w86,w160,w247,w322,w363],[w84,w86,w189,w247,w322,w363],[w86,w192,w240,w322,w363,w396],[w87,w189,w224,w322,w379,w396],[w89,w96,w192,w247,w322,w363],[w92,w96,w192,w247,w322,w363],[w96,w192,w247,w273,w322,w363],[w96,w192,w247,w322,w363,w387],[w118,w119,w192,w247,w272,w363],[w118,w138,w160,w247,w272,w363],[w118,w160,w247,w305,w363,w396],[w118,w189,w247,w272,w378,w396],[w118,w189,w247,w305,w363,w396],[w118,w192,w247,w313,w363,w396],[w131,w189,w272,w322,w379,w396],[w132,w160,w272,w322,w363,w396],[w132,w189,w272,w322,w363,w396],[w133,w160,w247,w272,w363,w396],[w133,w189,w247,w272,w363,w396],[w138,w160,w247,w305,w322,w363],[w138,w189,w247,w272,w322,w377],[w138,w189,w247,w305,w322,w363],[w138,w192,w247,w322,w363,w387],[w160,w247,w305,w350,w363,w396],[w161,w247,w272,w322,w378,w396],[w163,w247,w272,w322,w380,w396],[w164,w247,w272,w322,w381,w396],[w189,w224,w247,w322,w387,w396],[w189,w247,w272,w321,w322,w380],[w189,w247,w272,w350,w378,w396],[w189,w247,w305,w322,w378,w396],[w189,w247,w305,w322,w379,w396],[w189,w247,w305,w322,w388,w396],[w189,w247,w305,w350,w363,w396],[w189,w247,w322,w377,w387,w396],[w189,w247,w322,w379,w387,w396],[w189,w247,w322,w387,w396],[w190,w224,w272,w322,w379,w396],[w190,w247,w272,w322,w379,w396],[w191,w247,w272,w322,w379,w396]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 7) (nx := stop_x_4) (decHints stop_P 47 [0xc7cec17c26f60fdd,0xdf7c5e0df4dec4d7,0xc5b6cec5b6c6c5e0,0xdd5e5bdd0e5b6ce,0x5bacecac6c7c0ecb,0x5b4d4ddd5bececac,0x60f6e]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 78 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w0,w80,w192,w247,w322,w363],[w1,w189,w224,w272,w322,w379,w396],[w1,w189,w247,w272,w322,w379,w396],[w5,w192,w247,w272,w322,w363,w396],[w6,w86,w192,w247,w322,w363,w396],[w6,w192,w247,w272,w322,w363,w396],[w7,w192,w247,w322,w363,w377,w396],[w11,w131,w192,w272,w322,w363,w396],[w11,w192,w224,w272,w322,w363,w396],[w12,w96,w192,w247,w272,w322,w363],[w12,w138,w189,w247,w272,w322,w396],[w12,w189,w224,w247,w272,w322,w396],[w12,w189,w247,w272,w322,w379,w396],[w12,w189,w247,w272,w322,w396],[w12,w192,w223,w247,w272,w322,w363],[w12,w192,w224,w246,w272,w322,w363],[w12,w192,w246,w247,w272,w322,w363],[w12,w192,w247,w272,w321,w322,w363],[w12,w192,w247,w272,w322,w363,w377],[w19,w79,w192,w247,w322,w363,w396],[w19,w86,w192,w247,w322,w363,w396],[w19,w117,w192,w272,w321,w322,w363],[w19,w118,w192,w247,w272,w321,w363],[w19,w192,w224,w272,w321,w322,w363],[w19,w192,w247,w272,w316,w321,w363],[w19,w192,w247,w272,w321,w325,w363],[w20,w79,w192,w247,w322,w363,w396],[w20,w86,w192,w247,w322,w363,w396],[w20,w192,w225,w272,w321,w322,w363],[w20,w192,w247,w272,w321,w325,w363],[w21,w192,w247,w272,w321,w322,w363],[w28,w189,w247,w272,w322,w348],[w28,w189,w247,w272,w322,w348,w396],[w28,w189,w247,w272,w322,w396],[w28,w192,w224,w272,w322,w348,w363],[w28,w192,w224,w272,w322,w363,w396],[w28,w192,w247,w272,w321,w322,w363],[w29,w189,w247,w272,w321,w322,w396],[w30,w96,w192,w247,w272,w322,w363],[w30,w189,w246,w247,w272,w322,w396],[w30,w189,w247,w272,w322,w396],[w31,w192,w224,w272,w322,w379,w396],[w32,w43,w118,w192,w247,w272,w363],[w32,w43,w189,w246,w247,w272,w322],[w32,w44,w118,w192,w247,w272,w363],[w32,w45,w117,w192,w272,w322,w363],[w32,w45,w192,w223,w272,w322,w363],[w32,w45,w192,w224,w272,w322,w363],[w32,w85,w192,w247,w321,w322,w363],[w32,w86,w192,w246,w247,w322,w363],[w32,w87,w192,w224,w322,w363,w396],[w32,w87,w192,w247,w321,w322,w363],[w32,w116,w189,w247,w272,w321,w322],[w32,w117,w192,w272,w322,w334,w363],[w32,w118,w189,w246,w247,w272,w322],[w32,w118,w192,w223,w247,w272,w363],[w32,w118,w192,w224,w246,w272,w363],[w32,w118,w192,w224,w247,w272,w363],[w32,w131,w192,w272,w322,w363,w396],[w32,w189,w223,w224,w247,w272,w322],[w32,w189,w223,w246,w247,w272,w322],[w32,w189,w223,w247,w272,w321,w322],[w32,w192,w223,w247,w272,w322,w378],[w32,w192,w223,w247,w272,w322,w391],[w32,w192,w223,w247,w305,w322,w363],[w32,w192,w224,w246,w272,w350,w363],[w32,w192,w224,w247,w305,w322,w363],[w32,w192,w224,w272,w322,w334,w363],[w32,w192,w224,w272,w322,w348,w363],[w32,w192,w246,w247,w272,w322,w378],[w32,w192,w246,w247,w305,w322,w363],[w32,w192,w247,w272,w321,w322,w370],[w32,w192,w247,w272,w321,w322,w371],[w32,w192,w247,w272,w321,w322,w378],[w32,w192,w247,w305,w321,w322,w363],[w32,w192,w247,w305,w322,w363],[w43,w118,w160,w247,w272,w363,w396],[w43,w118,w189,w247,w272,w363,w396],[w44,w118,w160,w247,w272,w363,w396],[w45,w116,w160,w272,w322,w363,w396],[w45,w116,w189,w272,w322,w363,w396],[w45,w117,w160,w272,w322,w363,w396],[w45,w160,w223,w272,w322,w363,w396],[w45,w160,w224,w272,w322,w363,w396],[w45,w160,w246,w272,w321,w322,w363],[w45,w189,w223,w272,w322,w363,w396],[w45,w189,w246,w272,w321,w322,w363],[w58,w175,w247,w272,w322,w363,w396],[w58,w189,w247,w272,w322,w380,w396],[w62,w192,w247,w272,w322,w363,w396],[w64,w192,w247,w305,w322,w363],[w78,w80,w192,w247,w322,w363],[w78,w80,w192,w247,w322,w363,w396],[w78,w192,w247,w272,w322,w324,w363],[w78,w192,w247,w272,w322,w363],[w78,w192,w247,w272,w322,w363,w396],[w79,w192,w246,w247,w322,w363,w396],[w80,w192,w247,w282,w322,w363,w396],[w84,w86,w192,w247,w322,w363],[w85,w160,w247,w321,w322,w363,w396],[w85,w189,w247,w321,w322,w363,w396],[w86,w160,w246,w247,w322,w363,w396],[w86,w160,w247,w322,w363,w396],[w86,w189,w246,w247,w322,w363,w396],[w86,w189,w247,w322,w363,w396],[w87,w160,w224,w322,w363,w396],[w87,w160,w247,w321,w322,w363,w396],[w87,w192,w224,w322,w363,w379,w396],[w89,w192,w247,w272,w322,w363,w396],[w90,w192,w247,w272,w322,w363,w396],[w91,w192,w247,w272,w322,w363,w396],[w92,w192,w247,w272,w322,w363,w396],[w94,w192,w247,w272,w322,w363,w396],[w95,w192,w247,w272,w322,w363,w396],[w96,w127,w192,w247,w272,w322,w363],[w96,w192,w247,w272,w322,w324,w363],[w96,w192,w247,w272,w322,w363,w364],[w96,w192,w247,w272,w322,w363,w365],[w96,w192,w247,w272,w322,w363,w372],[w96,w192,w247,w272,w322,w363,w377],[w96,w192,w247,w272,w322,w363,w378],[w96,w192,w247,w272,w322,w363,w380],[w96,w192,w247,w272,w322,w363,w393],[w96,w192,w247,w272,w322,w363,w394],[w108,w192,w247,w322,w363,w378,w396],[w117,w160,w246,w272,w321,w322,w363],[w117,w160,w272,w322,w334,w363,w396],[w117,w192,w246,w272,w322,w363,w390],[w117,w192,w246,w272,w322,w363,w391],[w118,w138,w192,w247,w272,w363],[w118,w160,w223,w247,w272,w363,w396],[w118,w160,w224,w246,w272,w363,w396],[w118,w160,w224,w247,w272,w363,w396],[w118,w160,w246,w247,w272,w321,w363],[w118,w189,w223,w247,w272,w363,w396],[w118,w189,w246,w247,w272,w321,w363],[w118,w192,w246,w247,w272,w363,w390],[w118,w192,w246,w247,w272,w363,w391],[w118,w192,w247,w256,w272,w363,w396],[w118,w192,w247,w272,w363,w378,w396],[w118,w192,w247,w272,w363,w379,w396],[w118,w192,w247,w305,w363,w396],[w124,w192,w246,w272,w322,w363,w390],[w127,w192,w247,w272,w321,w322,w363],[w127,w192,w247,w272,w322,w363,w390],[w131,w160,w224,w272,w322,w363,w396],[w131,w160,w272,w322,w363,w396],[w131,w189,w224,w272,w322,w363,w396],[w131,w189,w272,w322,w363,w396],[w131,w192,w272,w322,w363,w379,w396]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 78) (nx := stop_x_5) (decHints stop_P 404 [0x690dfab3e3b33f3b,0x4b121f1f1f3b3b0e,0x26f84f082c5bcb11,0xcb5b26f6af114b7c,0xbcb5d2fb54dec14b,0x94f31f2ac2acbc1c,0xd6ecbfc0ecb0d2fc,0xcccac1cb02f0ecb6,0xfc102f16c6d131f6,0x2c0e383182c82ced,0xf170f182c82c82c8,0x36f0e11d7e136f36,0x36f143f119b8c36f,0x6f36f0e1fd7e136f,0x8c31fd1d14b9b8c3,0xe6af0e816af2fb8c,0x12f01886af6af888,0xf611df911df12f22,0x1f02d12e0dfa4f80,0xf711df1e11df14b4,0xc0b0bb11df30e222,0x1fa4f9c6c7af12f9,0x14b7af6c07af90f5,0xa0f2e0df2ac2132f,0x9c36f00f2b6d17af,0x80f0b811dfdc02f2,0xc5b0bc0f290fb0f2,0xba11dfb0f51f53fc,0xdf14bc11dfa0fcc5,0x2051f00f090f1d11,0xbdd0e5bc0fdc5b0e,0xf42f7d5b5b63f1e5,0xb0df110f52f61f12,0x76d0f80f3e0df11a,0xb3b0e973d62fdd0e,0x33f46f46f33f33f3,0x33f1e3b46f46f33f,0xb1e033f3b1e46f1e,0x6f46f83f73f00aba,0x1f3e81e0df83f2d4,0xe86e26f73f7c0e84,0xb172f1e16b6b26f2,0xe693f0ecb5b82f4,0xfb2fb2003b33f33f,0xbfbcbcb8dcbcb82f,0x93f8c0df8c0dfcbc,0x118c0dfcbcbfb266,0xf19d9c0df6c0e733,0xdf19d19de0fab0d,0x639c9c0df92fad3e,0xdf6c90f92f20f71f,0x51f0e7e0fad6c4e0,0xe1f0f4d6b6b1e133,0x2f11edb0df5e1ec1,0x4b1f0f3]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w132,w192,w272,w322,w363,w396],[w133,w192,w247,w272,w363,w396],[w138,w160,w223,w247,w272,w322,w363],[w138,w160,w224,w246,w272,w322,w363],[w138,w160,w246,w247,w272,w322,w363],[w138,w160,w247,w272,w321,w322,w363],[w138,w189,w223,w247,w272,w322,w363],[w138,w189,w224,w246,w272,w322,w363],[w138,w189,w247,w272,w322,w379,w396],[w138,w192,w247,w272,w322,w363,w377],[w138,w192,w247,w272,w322,w363,w390],[w138,w192,w247,w305,w322,w363],[w160,w223,w247,w272,w350,w363,w396],[w160,w223,w247,w305,w322,w363,w396],[w160,w223,w272,w322,w349,w363,w396],[w160,w224,w246,w272,w321,w322,w363],[w160,w224,w246,w272,w350,w363,w396],[w160,w224,w247,w272,w350,w363,w396],[w160,w224,w247,w305,w322,w363,w396],[w160,w224,w272,w322,w334,w363,w396],[w160,w224,w272,w322,w335,w363,w396],[w160,w224,w272,w322,w348,w363],[w160,w224,w272,w322,w348,w363,w396],[w160,w225,w247,w272,w321,w322,w363],[w160,w246,w247,w272,w321,w350,w363],[w160,w246,w247,w272,w322,w334,w363],[w160,w246,w247,w305,w322,w363,w396],[w160,w246,w272,w321,w322,w349,w363],[w160,w247,w257,w272,w321,w322,w363],[w160,w247,w272,w321,w322,w348,w363],[w160,w247,w305,w321,w322,w363,w396],[w160,w247,w305,w322,w363,w396],[w162,w224,w247,w272,w322,w379,w396],[w174,w247,w272,w321,w322,w363,w396],[w175,w247,w272,w321,w322,w363,w396],[w189,w223,w247,w272,w322,w378,w396],[w189,w223,w247,w272,w322,w379,w396],[w189,w223,w247,w272,w350,w363,w396],[w189,w223,w247,w305,w322,w363,w396],[w189,w223,w272,w322,w349,w363,w396],[w189,w224,w247,w272,w322,w377,w396],[w189,w224,w247,w272,w322,w378,w396],[w189,w224,w247,w305,w322,w363,w396],[w189,w224,w272,w322,w335,w363,w396],[w189,w224,w272,w322,w351,w379,w396],[w189,w225,w247,w272,w322,w380,w396],[w189,w226,w247,w272,w322,w381,w396],[w189,w246,w247,w272,w322,w378,w396],[w189,w246,w247,w305,w322,w363,w396],[w189,w247,w272,w321,w322,w378,w396],[w189,w247,w272,w322,w377,w379,w396],[w189,w247,w272,w322,w377,w396],[w189,w247,w272,w322,w378,w396],[w189,w247,w272,w322,w380,w396],[w189,w247,w272,w322,w381,w396],[w189,w247,w305,w321,w322,w363,w396],[w189,w247,w305,w322,w363,w396],[w192,w224,w246,w272,w322,w363,w390],[w192,w224,w246,w272,w322,w363,w391],[w192,w224,w247,w322,w363,w387,w396],[w192,w224,w272,w322,w348,w363,w379],[w192,w239,w272,w322,w363,w396],[w192,w243,w246,w272,w321,w322,w363],[w192,w243,w246,w272,w322,w363,w390],[w192,w246,w247,w272,w321,w325,w363],[w192,w246,w247,w272,w350,w363,w390],[w192,w246,w247,w272,w350,w363,w391],[w192,w247,w248,w272,w322,w363,w390],[w192,w247,w248,w272,w322,w363,w391],[w192,w247,w257,w272,w322,w363,w390],[w192,w247,w257,w272,w322,w363,w391],[w192,w247,w272,w273,w322,w363,w396],[w192,w247,w272,w321,w322,w363,w380],[w192,w247,w272,w322,w359,w363],[w192,w247,w272,w322,w363,w386,w396],[w192,w247,w272,w322,w363,w387,w396],[w192,w247,w272,w322,w363,w388,w396],[w192,w247,w272,w322,w363,w389,w396],[w192,w247,w272,w350,w363,w378,w396],[w192,w247,w272,w350,w363,w379,w396],[w192,w247,w274,w322,w363,w396],[w192,w247,w305,w322,w363,w378,w396],[w192,w247,w305,w322,w363,w379,w396],[w192,w247,w305,w322,w363,w388,w396],[w192,w247,w305,w322,w363,w391,w396],[w192,w247,w305,w322,w363,w392,w396],[w192,w247,w305,w350,w363,w396],[w192,w247,w310,w322,w363,w390,w396],[w192,w247,w310,w322,w363,w392,w396],[w192,w247,w310,w322,w363,w396],[w192,w247,w322,w356,w363,w396],[w192,w247,w322,w363,w377,w387,w396],[w192,w247,w322,w363,w379,w387,w396],[w192,w247,w322,w363,w387,w396],[w207,w247,w272,w321,w322,w363,w396]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 78) (nx := stop_x_5) (decHints stop_P 252 [0x7d42f3e061f52f00,0xac119d19d30f11b0,0x1bc2131f9c0df81f,0xf81fcc0e7191fbc,0x1f30fe0f6b7da2f3,0x16b6b2e130f5b886,0x3d2e5b156fe0fa2f,0xac192fcbb2f15b5b,0xa1fac24e0dfcba3f,0xf5bb2fadcbb1f42f,0xc2fbc21152f53f81,0x1a0f81f5b5ba3f11,0xf11ac0df4d72ff0f,0xf00fada1f6d92fb1,0xc1f8ecbfccbd2f02,0x3f4e2cbfc1ecb01f,0xb22c3f4e23ecb22b,0xb4f4e10ecbd0f1ec,0xe2f7e5bdc3ecb1e1,0x3363f1e5b62f5b5b,0xdfac0df91f5bc2f,0xdcb111e377114bac,0x690df690dfd0fcb5,0xdf690df3b33f1e3b,0xcb5b8d5bcb4b1690,0x1f5b4bcbcb5b4bcb,0x5bb2f70e5bf11dfb,0x5ba3fcc40fb0f40f,0xdf5be2fcc40f40f,0xfc0f40f5bdd0e1a,0xb2e0a2fa1f40f5b4,0x1b0e5b1a0df5b001,0x2fed5c1f5b772e5b,0xbed1a0df1a0df5bd,0xf160f2e5b01f5b5,0x22f1]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 245 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w1,w192,w224,w272,w322,w363,w379,w396],[w1,w192,w247,w272,w322,w363,w379,w396],[w2,w192,w247,w272,w322,w363,w396],[w3,w192,w247,w272,w322,w363,w396],[w8,w192,w237,w272,w322,w363,w396],[w9,w192,w247,w272,w322,w363,w396],[w10,w192,w247,w272,w322,w363,w396],[w12,w138,w192,w247,w272,w322,w363,w396],[w12,w192,w224,w247,w272,w322,w363,w396],[w12,w192,w247,w272,w322,w363,w379,w396],[w12,w192,w247,w272,w322,w363,w396],[w13,w192,w247,w272,w322,w363,w396],[w14,w192,w237,w272,w322,w363,w396],[w14,w192,w247,w272,w322,w379,w396],[w14,w192,w251,w272,w322,w363,w396],[w15,w192,w247,w272,w322,w363,w396],[w16,w192,w247,w272,w322,w363,w396],[w17,w192,w247,w272,w322,w363,w396],[w18,w192,w247,w272,w322,w363,w396],[w19,w20,w192,w247,w272,w321,w322,w363],[w19,w117,w192,w246,w272,w322,w363,w396],[w19,w117,w192,w272,w322,w363,w396],[w19,w118,w192,w247,w272,w322,w363,w396],[w19,w192,w224,w272,w322,w363,w396],[w19,w192,w246,w247,w272,w321,w322,w363],[w19,w192,w247,w272,w316,w322,w363,w396],[w19,w192,w247,w272,w321,w322,w363],[w19,w192,w247,w272,w322,w325,w363,w396],[w19,w192,w247,w272,w322,w350,w363,w396],[w19,w192,w247,w272,w322,w383,w396],[w20,w58,w117,w192,w272,w322,w363,w396],[w20,w58,w192,w224,w272,w322,w363,w396],[w20,w58,w192,w225,w272,w322,w363,w396],[w20,w58,w192,w247,w272,w321,w322,w363],[w20,w58,w192,w258,w272,w322,w363,w396],[w20,w117,w192,w272,w321,w322,w363,w396],[w20,w118,w192,w247,w272,w322,w363,w396],[w20,w192,w224,w272,w321,w322,w363,w396],[w20,w192,w224,w272,w322,w379,w396],[w20,w192,w225,w272,w322,w363,w396],[w20,w192,w246,w247,w272,w321,w322,w363],[w20,w192,w247,w272,w316,w322,w363,w396],[w20,w192,w247,w272,w322,w325,w363,w396],[w20,w192,w247,w272,w322,w350,w363,w396],[w20,w192,w247,w272,w322,w366,w396],[w20,w192,w247,w272,w322,w379,w396],[w20,w192,w247,w272,w322,w383,w396],[w21,w192,w247,w257,w272,w322,w363,w396],[w21,w192,w247,w272,w322,w363,w396],[w22,w58,w192,w247,w272,w322,w363,w396],[w24,w192,w246,w247,w272,w322,w363],[w24,w192,w247,w272,w322,w363,w368],[w24,w192,w247,w272,w322,w391,w396],[w25,w72,w192,w247,w322,w363,w396],[w25,w87,w192,w247,w322,w363,w396],[w25,w118,w192,w247,w272,w363,w396],[w25,w192,w247,w249,w272,w322,w363],[w25,w192,w247,w272,w322,w348,w363],[w25,w192,w247,w272,w322,w371,w396],[w25,w192,w247,w272,w322,w379,w396],[w25,w192,w247,w272,w322,w391,w396],[w25,w192,w247,w272,w350,w363,w396],[w26,w192,w247,w272,w322,w363,w396],[w27,w192,w247,w272,w322,w363,w396],[w28,w192,w247,w272,w322,w348,w363],[w28,w192,w247,w272,w322,w348,w363,w396],[w28,w192,w247,w272,w322,w363,w396],[w29,w192,w247,w272,w321,w322,w363,w396],[w30,w192,w246,w247,w272,w322,w363,w396],[w30,w192,w247,w272,w322,w363,w396],[w31,w192,w224,w272,w322,w363,w396],[w31,w192,w247,w272,w321,w322,w363,w396],[w32,w43,w192,w246,w247,w272,w322,w363],[w32,w44,w117,w192,w272,w322,w363,w396],[w32,w44,w192,w224,w272,w322,w363,w396],[w32,w44,w192,w246,w247,w272,w322,w363],[w32,w44,w192,w247,w272,w321,w322,w363],[w32,w44,w192,w247,w272,w322,w334,w363],[w32,w45,w192,w247,w272,w321,w322,w363],[w32,w45,w192,w247,w272,w322,w363],[w32,w87,w192,w247,w322,w363,w396],[w32,w116,w192,w247,w272,w321,w322,w363],[w32,w117,w192,w246,w272,w322,w363],[w32,w117,w192,w247,w272,w321,w322,w363],[w32,w118,w192,w246,w247,w272,w322,w363],[w32,w118,w192,w247,w272,w322,w363],[w32,w192,w223,w224,w247,w272,w322,w363],[w32,w192,w223,w246,w247,w272,w322,w363],[w32,w192,w223,w247,w272,w321,w322,w363],[w32,w192,w223,w247,w272,w322,w363],[w32,w192,w224,w246,w247,w272,w322,w363],[w32,w192,w224,w246,w272,w322,w363],[w32,w192,w224,w247,w272,w321,w322,w363],[w32,w192,w224,w272,w322,w351,w363,w396],[w32,w192,w246,w247,w272,w322,w350,w363],[w32,w192,w246,w247,w272,w322,w383],[w32,w192,w247,w257,w272,w322,w363],[w32,w192,w247,w272,w321,w322,w349,w363],[w32,w192,w247,w272,w321,w322,w351,w363],[w32,w192,w247,w272,w321,w322,w391],[w32,w192,w247,w272,w322,w334,w363],[w32,w192,w247,w272,w322,w348,w363],[w32,w192,w247,w272,w322,w371,w396],[w43,w118,w192,w247,w272,w363,w396],[w43,w160,w246,w247,w272,w322,w363,w396],[w43,w160,w247,w272,w322,w363,w396],[w44,w117,w160,w272,w322,w363,w396],[w44,w118,w192,w247,w272,w363,w396],[w44,w160,w224,w247,w272,w322,w363,w396],[w44,w160,w224,w272,w322,w363,w396],[w44,w160,w246,w247,w272,w322,w363,w396],[w44,w160,w247,w272,w321,w322,w363,w396],[w44,w160,w247,w272,w322,w334,w363,w396],[w44,w192,w224,w272,w322,w363,w379,w396],[w44,w192,w247,w272,w322,w363,w379,w396],[w45,w116,w192,w272,w322,w363,w396],[w45,w117,w192,w272,w322,w363,w396],[w45,w160,w247,w272,w321,w322,w363,w396],[w45,w160,w247,w272,w322,w363,w396],[w45,w192,w223,w272,w322,w363,w396],[w45,w192,w224,w272,w322,w363,w396],[w45,w192,w246,w272,w321,w322,w363],[w57,w192,w247,w272,w322,w363,w396],[w58,w117,w160,w247,w272,w322,w363,w396],[w58,w160,w224,w247,w272,w322,w363,w396],[w58,w160,w225,w247,w272,w322,w363,w396],[w58,w160,w247,w258,w272,w322,w363,w396],[w58,w160,w247,w272,w321,w322,w363],[w58,w192,w247,w272,w322,w363,w371,w396],[w58,w192,w247,w272,w322,w363,w379,w396],[w58,w192,w247,w272,w322,w363,w380,w396],[w59,w192,w247,w272,w322,w363,w396],[w60,w192,w247,w272,w322,w363,w396],[w80,w192,w247,w322,w363,w396],[w85,w192,w247,w321,w322,w363,w396],[w86,w192,w246,w247,w322,w363,w396],[w86,w192,w247,w322,w363,w396],[w87,w160,w247,w322,w363,w396],[w87,w192,w224,w322,w363,w396],[w87,w192,w247,w321,w322,w363,w396],[w93,w192,w247,w272,w322,w363,w392,w396],[w116,w160,w247,w272,w321,w322,w363,w396],[w116,w189,w247,w272,w321,w322,w363,w396],[w116,w192,w247,w272,w322,w363,w391,w396],[w117,w160,w246,w272,w322,w363,w396],[w117,w160,w247,w272,w321,w322,w363,w396],[w117,w192,w237,w272,w322,w363,w396],[w117,w192,w246,w272,w321,w322,w363],[w117,w192,w246,w272,w322,w363,w392,w396],[w117,w192,w247,w272,w322,w363,w390,w396]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 245) (nx := stop_x_6) (decHints stop_P 1782 [0xc0011eb2c860f001,0xe2b0e4b612c2c17,0xe3b4e2b1e3b4e1b,0x2b1e3b4e1b1e2b1b,0xf1e02b2b1b2e3b6e,0xb00770e11e703f1d,0xb75e0b7e91e0b0e4,0x10b1e77e0b7e92e0,0xbfc1d0066f25c0df,0x1ebfd21d0d13214,0xdf1243fd90df2cc0,0x1b1b0e2b0e21ed90,0x3f0e00e0b1bec8af,0xf02f228c22ed0e24,0x71e00e20e4b00270,0x20020e050e7602df,0x770e82e711e070e,0xe077eba112e0a10e,0x774e11e703f1df1,0x21e04e1b0e20e4b0,0xe74e10e4b000e75e,0x4e1b1e270e04e24,0x24e75e121e79e21e,0xf000f1201004e96e,0xf19b0114b9b114c4,0x2e10033dbdb19f0d,0xbfb80b2d1edb116,0xe1b331e641f66160,0x1b1b112211066331,0x6f1df11449af69c,0x610e630b76f041f1,0x1b0df0e4c4f90f61,0xe351f10e311b0df,0x1b0df2d9c440090f,0x16606682c661b0df,0xb3082c6151f12f1b,0x1e13e6180f1b0e0,0xbdf0df633001b2e,0x2c03a0f10e30b0e3,0x1df2d3b16334a0f4,0xb61600bfb10e9b50,0x1e1eb0ea5e69c0e3,0x331e1b11e61b1b,0x6a0f1b1b166114e2,0xb0b76f00e10e49af,0xe682c610e60b0b10,0xc100f32f55660010,0x553f50e0b000e682,0x1e195e03e11e03e1,0xea1ebeb5ea0e11ea,0xe02e11e44e61b1b1,0xdf1000e14b001b5,0xe00e21edb4e11e2b,0x100e0bdcdbdb1e10,0x902e47e9113e02fb,0x22e070e03e48e700,0x4b3e970e03b3b002,0x7e80e92e0106e10e,0x91e0336e10e4b3e9,0x3e0b6e91007e89,0xe10e4b000b771e0b,0x2e03e92e13e92e04,0x1e04e94e10e4b001,0x11ae912e0904e8,0x5e00ea0e012e71e1,0x1e44e012e7eb2ea,0xe081e024e93b0e40,0x1e8b01df1e05e9b1,0x6ae90e2b0e4b00,0xe10e4b0092e02b2b,0xeaaf13e94e2b6e94,0xe9b3301edb4e11,0xb0e122f1163f1e10,0xe14b1009b9b3ddbd,0xb4e11eaaf100b0f0,0x1c0f1e10e03301ed,0x9b3ddbdb0e110f1e,0x2b3d2b2b0e9bfb0e,0x1100114b3b3b62f,0x2e9b4b4b0e80073f,0xf3e9b4e86c81b1b1,0x1e383f9b339b9b84,0xe110f1e3516d0e1,0x72f0e10e0df0e0df,0xd2b2b0e9bfb33551,0x20e03b3b701df2b3,0x314b0382f93f002,0xf03a4f8f0df61fbc,0xe0af0dfb1f18390d,0x3c0e35d6f0df0e20,0xc0df2b1f0e32f0df,0xb3b20f0c0df0e3b2,0xf1e2bfb0df2e2b3,0x3e2bfb0dffb0df22,0x8d9d2b0c0df0c0df,0x4e11e4b0df11edb,0xdf11dbdb110e033,0xf0e1ad0e16d0df6d,0xf1dc20ed3f1d3f71,0xe0b1f0f2a1f0e2c4,0xedb3c0e11e00edb3,0x12d0df2d0df1e120,0x12ddc2dbdb00dbdb,0xdf2c1f0e20f0df3,0x7d52f0b0b1e08d1f,0xaa0df2e0b42f082f,0x7daa0dfaa0df5e0b,0xd0df3d0df0b0b0e2,0xdfaa0df5d30f0b3,0x9d281f1d210b0baa,0xf2b91f08c130fd0f,0x270f207d1a3fdbe2,0xbd2f0bd4f01fa2f,0xdf221d3e2c3f20f,0x21d0df1d0df3e20b,0xf1f0b0dfb4f2b20f,0xb0b7d0b0df0b0df,0x9a0df1228c0e2b3f,0xf2122fd1e2130f22,0xe21e9a0df1e01c0d,0xf1c0df1c0df1edb0,0xdf29c70f20042fc2,0xdf110f14b9d224f0,0xdf2100b2fadbcbf0,0x2fdb0b0bc2f0b7f0,0xabab1e0ab1e0be49,0x1e0dbdb3e10e0b00,0xe14d0df4d0df1e1,0x23d11000b0b2dbdb,0xd312be0fd4f5f0df,0x42b71fd4f3f0df23,0xfe0df3b3bc3f3bbe,0xdf3b0df662b2b1e2,0xf3e2b880e2b333b0,0x1fb1f2b2c0df2c0d,0xe23b0df3b0df2b26,0xb4e14b4b0e9b1660,0xdf3e9b4e103301ed,0xb0e1b2f15d0df5d0,0xedb0e0b1000e2dbd,0xfdbdb2e16e0b1e00,0xe0baf000e0b10bc1,0xb21f94f0e01e6060,0x821f886f2282f6ea,0x2b4e80eba0df822e,0xe8ba0dfba0df880e,0x6f8111e6b1196f10,0xab0df0e6b1e80e1a,0x1df002e64e9ab0df,0xdf1e15d4eabe3f11,0x8bb0dfbb0df2e390,0xdfbb0df1188b6f2e,0x3f886f0e20e2bbb0,0xf3001882b6f889be,0xf1e100390dfcafca,0x3e0daf0034bcafca,0xe3b6e900e4fc6f,0x18d4e7f4f601df3e,0xf1e2bf3fe4f50f28,0xb0e7b0dfeafeaf50,0xe2bf4fd1fbe2b9b9,0x5f1002b2b7b0df0,0x20f2e7a4f1e050f,0x1f901df0e65e9550,0x3ffaf3e9009d6e7d,0xe94e2b03b1e91e0f,0xf8822b090e07e2b6,0x825f881880b0b815,0x42e770df25f0e828,0x22770df770df3e,0xdf10e0b00fb210e2,0x221100fb7d0df7d0,0x71e01e2fb2d6f35f,0x10e70e022001e25e,0xe35e11e75e15e75e,0xdd3b3bf6fe6f1e11,0xe39e12e301fe10bf,0xf1bf03b3b4e91e11,0xbe0f5e3b03b8e007,0xe027f17f2c0085ea,0xc2c892f9e080f083,0xbab4dab81e32eab2,0x8d3fd3fabab45fa,0x847f0e837f82e2c0,0x3e053f083e3d3f00,0xe108fe6b1ed3f6e3,0x1e0df803fde1f2f9,0x2c14b104fe50e188,0xdff2f1ee80df12e,0x32e01057f1e11ee8,0xf03b3b4e9ad0014e,0xe3b03b8e003f801d,0xfe01dfd01df771f5,0x67f0e27d1df46f46,0xd0df0e2412dfe4f1,0x77f22c4ff0fc6f18,0xb120e6b9b0e14b1,0xf1e6b1e1886b6b6e,0xf221e0b65f0e0b55,0x91e15e955ff4f167,0x1df4e72e05e712e,0x3e72d4e02ebd55f0,0x13f0b0e34b12787f,0x1df221e0bc01df0b,0x3113f3b1bf]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w117,w192,w247,w272,w322,w363,w391,w396],[w117,w192,w272,w322,w334,w363,w396],[w117,w192,w272,w322,w363,w366,w396],[w117,w192,w272,w322,w363,w383,w396],[w118,w160,w246,w247,w272,w322,w363,w396],[w118,w160,w247,w272,w322,w363,w396],[w118,w192,w223,w247,w272,w363,w396],[w118,w192,w224,w246,w272,w363,w396],[w118,w192,w224,w247,w272,w363,w396],[w118,w192,w246,w247,w272,w321,w363],[w118,w192,w246,w247,w272,w363,w392,w396],[w118,w192,w247,w272,w322,w363,w372,w396],[w118,w192,w247,w272,w322,w363,w392,w396],[w118,w192,w247,w272,w363,w392,w396],[w122,w192,w247,w272,w322,w363,w390,w396],[w123,w192,w247,w272,w322,w363,w391,w396],[w124,w192,w246,w272,w322,w363,w392,w396],[w124,w192,w247,w272,w322,w363,w390,w396],[w125,w192,w247,w272,w322,w363,w392,w396],[w125,w192,w247,w272,w322,w363,w396],[w126,w160,w224,w272,w322,w363,w396],[w126,w192,w224,w272,w322,w363,w379,w396],[w126,w192,w224,w272,w322,w363,w392,w396],[w126,w192,w243,w272,w322,w363,w392,w396],[w126,w192,w243,w272,w322,w363,w396],[w127,w192,w247,w272,w322,w363,w392,w396],[w127,w192,w247,w272,w322,w363,w396],[w128,w192,w247,w272,w322,w363,w396],[w129,w192,w247,w272,w322,w363,w396],[w131,w192,w224,w272,w322,w363,w396],[w131,w192,w272,w322,w363,w396],[w137,w192,w224,w272,w322,w363,w396],[w138,w160,w224,w247,w272,w322,w363,w396],[w138,w160,w247,w272,w322,w363,w396],[w138,w192,w223,w247,w272,w322,w363],[w138,w192,w224,w246,w272,w322,w363],[w138,w192,w246,w247,w272,w322,w363],[w138,w192,w247,w272,w321,w322,w363],[w138,w192,w247,w272,w322,w363,w379,w396],[w138,w192,w247,w272,w322,w363,w392,w396],[w160,w223,w224,w247,w272,w322,w363,w396],[w160,w223,w246,w247,w272,w322,w363,w396],[w160,w223,w247,w272,w321,w322,w363,w396],[w160,w223,w247,w272,w322,w363,w396],[w160,w224,w246,w247,w272,w322,w363,w396],[w160,w224,w246,w272,w322,w363,w396],[w160,w224,w247,w272,w321,w322,w363,w396],[w160,w224,w272,w322,w351,w363,w396],[w160,w225,w247,w272,w322,w363,w396],[w160,w226,w247,w272,w322,w363,w396],[w160,w246,w247,w272,w321,w322,w363],[w160,w246,w247,w272,w322,w350,w363,w396],[w160,w247,w257,w272,w322,w363,w396],[w160,w247,w272,w321,w322,w349,w363,w396],[w160,w247,w272,w321,w322,w351,w363,w396],[w160,w247,w272,w322,w334,w363,w396],[w160,w247,w272,w322,w336,w363,w396],[w160,w247,w272,w322,w348,w363],[w160,w247,w272,w322,w348,w363,w396],[w160,w247,w272,w322,w350,w363,w396],[w175,w247,w272,w322,w363,w396],[w189,w223,w246,w247,w272,w322,w363,w396],[w189,w223,w247,w272,w321,w322,w363,w396],[w189,w224,w247,w272,w322,w379,w396],[w192,w223,w247,w272,w322,w363,w378,w396],[w192,w223,w247,w272,w322,w363,w379,w396],[w192,w223,w247,w272,w322,w363,w391,w396],[w192,w223,w247,w272,w322,w363,w392,w396],[w192,w223,w247,w272,w350,w363,w396],[w192,w223,w247,w305,w322,w363,w396],[w192,w223,w272,w322,w349,w363,w396],[w192,w224,w237,w272,w322,w363,w396],[w192,w224,w246,w272,w321,w322,w363],[w192,w224,w246,w272,w322,w363,w379,w396],[w192,w224,w246,w272,w322,w363,w392,w396],[w192,w224,w246,w272,w350,w363,w396],[w192,w224,w247,w272,w322,w363,w377,w396],[w192,w224,w247,w272,w322,w363,w378,w396],[w192,w224,w247,w272,w322,w363,w390,w396],[w192,w224,w247,w272,w322,w363,w391,w396],[w192,w224,w247,w272,w350,w363,w396],[w192,w224,w247,w305,w322,w363,w396],[w192,w224,w272,w322,w334,w363,w396],[w192,w224,w272,w322,w335,w363,w396],[w192,w224,w272,w322,w348,w363],[w192,w224,w272,w322,w348,w363,w396],[w192,w224,w272,w322,w351,w363,w379,w396],[w192,w224,w272,w322,w363,w366,w396],[w192,w224,w272,w322,w363,w373,w396],[w192,w224,w272,w322,w363,w374,w396],[w192,w224,w272,w322,w363,w382,w396],[w192,w224,w272,w322,w363,w383,w396],[w192,w225,w247,w272,w321,w322,w363],[w192,w225,w247,w272,w322,w363,w380,w396],[w192,w225,w272,w322,w363,w384,w396],[w192,w226,w247,w272,w322,w363,w381,w396],[w192,w226,w247,w272,w322,w363,w392,w396],[w192,w235,w247,w272,w322,w363,w396],[w192,w236,w247,w272,w322,w363,w396],[w192,w238,w247,w272,w322,w363,w396],[w192,w241,w247,w272,w322,w363,w390,w396],[w192,w241,w247,w272,w322,w363,w392,w396],[w192,w241,w247,w272,w322,w363,w396],[w192,w242,w247,w272,w321,w322,w363,w396],[w192,w242,w247,w272,w322,w363,w391,w396],[w192,w242,w247,w272,w322,w363,w396],[w192,w243,w246,w272,w322,w363,w392,w396],[w192,w243,w246,w272,w322,w363,w396],[w192,w243,w247,w272,w321,w322,w363,w396],[w192,w243,w247,w272,w322,w363,w390,w396],[w192,w244,w247,w272,w322,w363,w396],[w192,w245,w247,w272,w322,w363,w392,w396],[w192,w245,w247,w272,w322,w363,w396],[w192,w246,w247,w272,w321,w322,w363,w391],[w192,w246,w247,w272,w321,w322,w363,w392],[w192,w246,w247,w272,w321,w350,w363],[w192,w246,w247,w272,w322,w325,w363,w396],[w192,w246,w247,w272,w322,w334,w363],[w192,w246,w247,w272,w322,w363,w372,w396],[w192,w246,w247,w272,w322,w363,w378,w396],[w192,w246,w247,w272,w322,w363,w379,w396],[w192,w246,w247,w272,w322,w363,w390],[w192,w246,w247,w272,w322,w363,w390,w392],[w192,w246,w247,w272,w322,w363,w391],[w192,w246,w247,w272,w350,w363,w392,w396],[w192,w246,w247,w305,w322,w363,w396],[w192,w246,w272,w321,w322,w349,w363],[w192,w247,w248,w272,w322,w363,w392,w396],[w192,w247,w250,w272,w322,w363,w396],[w192,w247,w257,w272,w321,w322,w363],[w192,w247,w257,w272,w322,w363,w392,w396],[w192,w247,w272,w311,w322,w363,w392,w396],[w192,w247,w272,w316,w322,w363,w396],[w192,w247,w272,w317,w322,w363,w396],[w192,w247,w272,w318,w322,w363,w396],[w192,w247,w272,w320,w322,w363,w396],[w192,w247,w272,w321,w322,w348,w363],[w192,w247,w272,w321,w322,w363,w368],[w192,w247,w272,w321,w322,w363,w369],[w192,w247,w272,w321,w322,w363,w370,w396],[w192,w247,w272,w321,w322,w363,w371,w396],[w192,w247,w272,w321,w322,w363,w378,w396],[w192,w247,w272,w321,w322,w363,w379,w396],[w192,w247,w272,w321,w322,w363,w382],[w192,w247,w272,w321,w322,w363,w383],[w192,w247,w272,w322,w323,w363,w396],[w192,w247,w272,w322,w324,w363],[w192,w247,w272,w322,w324,w363,w396],[w192,w247,w272,w322,w348,w363,w395],[w192,w247,w272,w322,w363,w364,w396]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 245) (nx := stop_x_6) (decHints stop_P 1762 [0xb177f221e0bff0df,0x411df5e087f3b4b4,0xf1e03b3e06ebda6f,0xe8006e92e85e061,0xe010e05eab0e16e0,0xbf21f75f2119b9b2,0xdf6b2112e0b3bf2,0x97fae0b2275f0e49,0x3e0b1e490dfe3f,0x77a4f0075f6a1df1,0xe785f0e7b7f77a7f,0xe72bfcd0df3e07d0,0xe0110042f771e603,0x94bf1e997fcd0df2,0xf771e699085f01e,0x90e03bf7a1df3e03,0xe6395bf3e941f00e,0xb0fb0b1008a1df0,0xaa1df1e0b0fb0b20,0xe990df6676f0e0b2,0x223b104f61e0b001,0x4b163b4b4b1af1df,0x4f220e0b06bf0e3,0x76f0b60b0b6bf3b1,0xb7e0b1e05eab2e0b,0x86b6bc7f0e10baba,0x6b0e21e6b0e20e18,0x34b6c0df6c0df166,0xe61f01df13314b13,0xc0c3e70e20e13310,0x2695fd90df0e2000,0x20e0b614f651e61e,0x6e7fd7f0e622662e,0xb2b000e2bae91e2b,0xe96e2b6e95e15e92,0xf7f7bf014b0e06dc,0x4b013e7178bf3e70,0xe81e52e031f016e9,0x54b00896f0e89bf2,0x884e9bc0015e3be,0x224f18255881e588,0xdf6b20e2b1e208f,0xe224f2e20e0b0eb9,0x2b5fb90df22a5f0,0x724f18f1d0e710,0x1e72e085f1e7abf7,0xe72e1b08fdb1dffd,0xf8c0e01b06e7b000,0x785f04e1ba5fed0d,0x70f04e7b0e70e01e,0x1e2005e9b5f9d0df,0xe0b066f5c0df228f,0xd1f20bbf5c0df210,0x2b24f297f6b8c1df,0xf38fa5f6b0d1df2b,0xbfb5f0b111fcbf75,0xbf6b2b50f5e250fd,0x5f1eeaf5d1dfeafe,0xeaf2224f0e20b0b7,0x97f48fa5f2b2b2e2,0x8f0e21e6b87e20e1,0x8858f9b0df9b0df0,0xb0df9b0df11222bf,0xd1f1b5f213e268f9,0xb1196f1f7f3e168f,0xc5f2e86b6bf2f6b6,0x90df6b885e28878f,0xf90df4e2110e20ef,0xff90df2e288f90df,0xe6b5e23e6b7e1225,0x34f156f56f5e4223,0x56f443bf8888f181,0x5f68f1f3ffbf156f,0xb838f1e456f56f5,0xb88f27f6b0b0b58f,0x2e0b0e21e6bbe126,0xf1dbf0e0b67f1e6b,0xf2b34f2b07f11ffb,0x6f6e2b34f2b03f11,0xb2b86f2b2b22a6fb,0xb1e80e2b2eda0df6,0x81e15e82b2b880e2,0xf06fe17e2b8e6b0e,0x89b834fbe6b9e178,0xb5e6b6e1c5fae13e,0x86e1889b834f80e9,0xf8812e9b0e848f5e,0xf970df47f84e970d,0x9b1184e9b2e8970d,0x5f1e1be6b14fe11e,0x2b2b1e0b15f0b0b6,0xd0df198f311df0cf,0xf1cf91f6a1dfa8fe,0xd0df0b2cf0b1a01d,0x1df8eaa2f05f3cf9,0xe670dfcafcafaa6d,0x70df28f22b8f2e11,0xfa1cafc8f1670df6,0x70df6c0dfca0df60,0x8f29d1df0d4cf1e6,0xf100b7fe8f702dfd,0xcf8fd8f2b8f1d0b3,0xf5cfd8f21d224bf0,0xcfd8f20c3f0b0b09,0xe038fa8f0b0b0c6,0x8cfbaf00e1b7cf1b,0xdf05b40f00eab5e0,0xf00bdbd0e0ebfcd1,0xabf005b0702df0a7,0xf3e0dbf3cfb4f770,0xe84e70e1883e0da,0xb68f101df71e64e9,0x79c3e033008e71e7,0xca0dfca0df719f1e,0xd0df2fd6622bd0df,0xdd0df029f330b0bb,0x4cfc2f1eabae058f,0xdf51f1df6266f2e2,0x26160e20e04b1fd1,0x24b129f61bbf210e,0x48fdd0df19f6110e,0xeab9e09cf02e1b,0x8c1df0e1df05b40f,0xf0e05b7f8f3e70e0,0x90abf00660df660d,0xf511dfd0f771e63e,0xf39fb1f1e06be7b6,0xdf10e065e72e1c7,0xf2e04e578f02fee3,0x2f015e3be5102f1d,0xee30dfc5fe30df02,0xf0010010f002fe71,0x2f57f8bf4b1c8fb2,0xbe91e82f1df6d4b7,0xd0df610e61e100e8,0xe52e63e162e1330,0xe54e0220e60e133,0xdf3e00e2110e22e0,0xdf1e0661e00e7c0,0x4e735f3e70025fcf,0xef0df2acf1e7a0f0,0xe81e02e2306100,0xcf00661e00e3c0df,0x1b4e814b11004b1b,0xb01e7002e2b1e04e,0xe05e83e1b5e80e01,0x3e2b001b0e2b1e70,0xcf91e62e95e2b7e9,0x23b3b95f0e0b49fc,0xe20e0b0ce02dfdcf,0xbd0e1bf02df2e1b3,0x21b0e61e2061e2bd,0x1dcf23b3be7f002e,0x21e0b4e1b3e23b3b,0xe30b0b011df21b7e,0x1e611e1b3e26ecf0,0xf1b1b11226330e1b,0x2fcf61e7f003e2fc,0xb3e2ecf6195f210e,0x331b1b4e21e0b4e1,0x8e18b0df1331b2e2,0x9af40c4e63e13e0c,0xfcf0e39af401e3b,0x2eab88f301df2c02,0x1eab0e00eab880e0,0x660330e608f1df00,0xdf016f1df081df55,0xe1c2e02e1b86f211,0x4b1066e91e1b00,0x4b198f010e0b0e9b,0xa3f0e2b0e6b7f8cf,0x4bca0dfca0df8c2b,0x8c662b2b224bf9cf,0xe37f1df49f49f1e4,0x49f10e31448a1df0,0xf13b3b113f29f49f,0xcf1e3c4f2e449f49,0x9f22c4f0e406bfe,0x9f115bf8f1df09f,0x9f09f1187f19f09f,0x67f1df1e60b3e00,0xe1b0e60d1df0cf60,0xe0606a7f0e07cf02,0xfe2f0e01b2e01e70,0xf56f993e0fbf201d,0xe20b0b4b14e056,0x80eab3e76e9b004f,0xdf80e0ab2e0116e,0xc4e01ebd4e067f8d,0xe20b4b1777f1e7d,0x4e0b6e44f0bf1df0,0x2df2e95e28e0bde9,0xe00e20e01ebd9901,0x7e70e0ee28e96e20,0x401df03b3b1004e2,0xd3e3b03b00ee934f,0xce72e8be45e70e83,0xc2a1f0e20e0fb233,0xdc2c1f0e20e0fb2d,0xd2f0e0b0e0fb22cf,0xbad0dfad0df70f0b,0x449e94470f1e0b0f,0xdf4e01e43e01ebd,0xfe93e2b043e01e6b,0x9fe12b0e00e2b03,0x3bfd0df1e35e12e3,0x1e71df59f3bff1df,0x3b55e133be15e31e,0xdf3b3bfd0df69f3b,0x4b002fe15e3b391,0x8011e014e02eab6e,0x491df080050e06e,0x4e83e]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w192,w247,w272,w322,w363,w365,w396],[w192,w247,w272,w322,w363,w367,w396],[w192,w247,w272,w322,w363,w372,w396],[w192,w247,w272,w322,w363,w375,w396],[w192,w247,w272,w322,w363,w376,w396],[w192,w247,w272,w322,w363,w377,w379,w396],[w192,w247,w272,w322,w363,w377,w396],[w192,w247,w272,w322,w363,w378,w396],[w192,w247,w272,w322,w363,w380,w396],[w192,w247,w272,w322,w363,w381,w396],[w192,w247,w272,w322,w363,w385,w396],[w192,w247,w272,w322,w363,w393,w396],[w192,w247,w272,w322,w363,w394,w396],[w192,w247,w272,w322,w363,w395,w396],[w192,w247,w305,w321,w322,w363,w396],[w192,w247,w305,w322,w363,w396]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 245) (nx := stop_x_6) (decHints stop_P 295 [0xf080055e04b05e2b,0xe2b2e00e85e0591d,0xb1e06600fe94b05,0xdf550e9b76f76f5e,0xb691df0b54f5002,0xe03e21e0b000e200,0x4b05e2003e29e73,0xf28e1df4e029e73e,0x2243f200c212dfdc,0x2df52b2b5e29e1df,0x5ac5312df112df10,0x2e20e0b22d5f264f,0xcf5e2ae1df0e243f,0x5202df50e2b660ed,0xe0b00289f279f,0x4c0df5e2be1df5e2,0xf5302df50e2b660e,0x235f3122991df299,0xf5e1ce1df111e202,0x1e10e0ae0c0e8b0d,0x6eabfbfb05e11e20,0x3e6333e2b4e013e0,0xe3a91df6091df665,0x3b4b65e2b333e2b3,0xbb9f6a9f6653e63b,0x1eaaf5e13e6001e3,0xe1013e03eab5e0,0xf1cf05b40f02e10e,0xe05b75cf5e74e0cb,0x5b40f1b1b00601f4,0xbee1df5b05b40f77,0x65e91e5b5d1df0e5,0x5b7902df1e73e060,0xb06cf0c9f2e660df,0xf1f6e660df5]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 316 = stop_d_7.length := by decide +kernel
def stop_d_8 : List (List Nat) := [[w1,w20,w192,w247,w272,w322,w363,w396],[w1,w192,w247,w272,w322,w363,w396],[w4,w192,w247,w272,w322,w363,w396],[w8,w25,w192,w247,w272,w322,w363,w396],[w14,w20,w192,w247,w272,w322,w363,w396],[w14,w25,w192,w247,w272,w322,w363,w396],[w14,w192,w224,w247,w272,w322,w363,w396],[w14,w192,w247,w272,w322,w363,w396],[w19,w20,w192,w247,w272,w322,w363,w396],[w19,w192,w246,w247,w272,w322,w363,w396],[w19,w192,w247,w272,w322,w363,w396],[w20,w44,w192,w247,w272,w322,w363,w396],[w20,w58,w192,w247,w272,w322,w363,w396],[w20,w117,w192,w272,w322,w363,w396],[w20,w192,w224,w247,w272,w322,w363,w396],[w20,w192,w224,w272,w322,w363,w396],[w20,w192,w246,w247,w272,w322,w363,w396],[w20,w192,w247,w272,w321,w322,w363,w396],[w24,w25,w192,w247,w272,w322,w363,w396],[w24,w192,w247,w272,w321,w322,w363,w396],[w24,w192,w247,w272,w322,w363,w396],[w25,w44,w192,w247,w272,w322,w363,w396],[w25,w58,w192,w247,w272,w322,w363,w396],[w25,w117,w192,w247,w272,w322,w363,w396],[w25,w126,w192,w247,w272,w322,w363,w396],[w25,w192,w224,w247,w272,w322,w363,w396],[w25,w192,w237,w247,w272,w322,w363,w396],[w25,w192,w246,w247,w272,w322,w363,w396],[w25,w192,w247,w251,w272,w322,w363,w396],[w25,w192,w247,w272,w321,w322,w363,w396],[w25,w192,w247,w272,w322,w351,w363,w396],[w25,w192,w247,w272,w322,w363,w368,w396],[w25,w192,w247,w272,w322,w392,w396],[w31,w192,w247,w272,w322,w363,w396],[w32,w44,w192,w247,w272,w322,w363,w396],[w32,w117,w192,w247,w272,w322,w363,w396],[w32,w192,w224,w247,w272,w322,w363,w396],[w32,w192,w246,w247,w272,w322,w363],[w32,w192,w247,w272,w321,w322,w363],[w32,w192,w247,w272,w322,w351,w363,w396],[w43,w192,w246,w247,w272,w322,w363,w396],[w43,w192,w247,w272,w322,w363,w396],[w44,w117,w192,w272,w322,w363,w396],[w44,w160,w247,w272,w322,w363,w396],[w44,w192,w224,w247,w272,w322,w363,w396],[w44,w192,w224,w272,w322,w363,w396],[w44,w192,w246,w247,w272,w322,w363,w396],[w44,w192,w247,w272,w321,w322,w363,w396],[w44,w192,w247,w272,w322,w334,w363,w396],[w44,w192,w247,w272,w322,w363,w366,w396],[w45,w192,w247,w272,w321,w322,w363,w396],[w45,w192,w247,w272,w322,w363,w396],[w56,w192,w247,w272,w322,w363,w396],[w58,w117,w192,w247,w272,w322,w363,w396],[w58,w160,w247,w272,w322,w363,w396],[w58,w192,w224,w247,w272,w322,w363,w396],[w58,w192,w225,w247,w272,w322,w363,w396],[w58,w192,w247,w258,w272,w322,w363,w396],[w58,w192,w247,w272,w321,w322,w363],[w58,w192,w247,w272,w322,w363,w369,w396],[w58,w192,w247,w272,w322,w363,w384,w396],[w87,w192,w247,w322,w363,w396],[w116,w192,w247,w272,w321,w322,w363,w396],[w117,w160,w247,w272,w322,w363,w396],[w117,w192,w246,w272,w322,w363,w396],[w117,w192,w247,w272,w321,w322,w363,w396],[w117,w192,w247,w272,w322,w363,w392,w396],[w118,w192,w246,w247,w272,w322,w363,w396],[w118,w192,w247,w272,w322,w363,w396],[w124,w192,w247,w272,w322,w363,w392,w396],[w126,w160,w247,w272,w322,w363,w396],[w126,w192,w224,w272,w322,w363,w396],[w126,w192,w247,w272,w322,w363,w392,w396],[w138,w192,w224,w247,w272,w322,w363,w396],[w138,w192,w247,w272,w322,w363,w396],[w160,w224,w247,w272,w322,w363,w396],[w160,w246,w247,w272,w322,w363,w396],[w160,w247,w272,w321,w322,w363,w396],[w160,w247,w272,w322,w351,w363,w396],[w192,w223,w224,w247,w272,w322,w363,w396],[w192,w223,w246,w247,w272,w322,w363,w396],[w192,w223,w247,w272,w321,w322,w363,w396],[w192,w223,w247,w272,w322,w363,w396],[w192,w224,w246,w247,w272,w322,w363,w396],[w192,w224,w246,w272,w322,w363,w396],[w192,w224,w247,w272,w321,w322,w363,w396],[w192,w224,w247,w272,w322,w363,w379,w396],[w192,w224,w247,w272,w322,w363,w392,w396],[w192,w224,w272,w322,w351,w363,w396],[w192,w224,w272,w322,w363,w384,w396],[w192,w225,w247,w272,w322,w363,w396],[w192,w226,w247,w272,w322,w363,w396],[w192,w237,w247,w272,w322,w363,w396],[w192,w243,w247,w272,w322,w363,w392,w396],[w192,w243,w247,w272,w322,w363,w396],[w192,w246,w247,w272,w321,w322,w363],[w192,w246,w247,w272,w322,w350,w363,w396],[w192,w246,w247,w272,w322,w363,w383,w396],[w192,w246,w247,w272,w322,w363,w392,w396],[w192,w247,w257,w272,w322,w363,w396],[w192,w247,w272,w315,w322,w363,w396],[w192,w247,w272,w319,w322,w363,w396],[w192,w247,w272,w321,w322,w349,w363,w396],[w192,w247,w272,w321,w322,w351,w363,w396],[w192,w247,w272,w321,w322,w363,w384,w396],[w192,w247,w272,w321,w322,w363,w391,w396],[w192,w247,w272,w321,w322,w363,w392,w396],[w192,w247,w272,w322,w326,w363,w396],[w192,w247,w272,w322,w334,w363,w396],[w192,w247,w272,w322,w336,w363,w396],[w192,w247,w272,w322,w348,w363],[w192,w247,w272,w322,w348,w363,w396],[w192,w247,w272,w322,w350,w363,w396],[w192,w247,w272,w322,w363,w366,w396],[w192,w247,w272,w322,w363,w368,w396],[w192,w247,w272,w322,w363,w369,w396],[w192,w247,w272,w322,w363,w371,w396],[w192,w247,w272,w322,w363,w373,w396],[w192,w247,w272,w322,w363,w374,w396],[w192,w247,w272,w322,w363,w379,w396],[w192,w247,w272,w322,w363,w382,w396],[w192,w247,w272,w322,w363,w383,w396],[w192,w247,w272,w322,w363,w390,w392,w396],[w192,w247,w272,w322,w363,w390,w396],[w192,w247,w272,w322,w363,w391,w396]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 316) (nx := stop_x_7) (decHints stop_P 5032 [0xba660e11ed9faa66,0xed9f3e65d1612e1,0xe11e64e13e1b2e8b,0xebeb1e31b1b2e161,0xed50df0e3a333e8b,0xdf30e2b0e38b2e32,0x2e32e1b04fe8b752,0x5e3bed50df1e61e1,0xe33e4ebeb1e31e8b,0xdf0e3422df0e310,0xf05fe43442e32e64,0x40df5e41e31e640d,0xb11aa001e27e3be6,0x1bc11a5e9a11ebe,0xe704d004e10e4b2e,0x8b6612e71e11e013,0xe1b8b660e11eeb8b,0x2ea0eeb3e68d1612,0xe11e61e166112e1b,0x1eeb1e11b1b2e161,0xb3e081fa015e90ea,0xcc0e01d000ea0ee,0xeb12e71ea1e0a3e7,0x12e708af003ea2e,0xeaeda7e92ea2e0a,0xea6eeb71e62e03e7,0x2e260df7508bcc00,0xf00e200d0aeda0e1,0x1e15e904feaf42d,0xa1e01eaae260df2e,0xe1b3e40eeb61e21e,0x120f11b72f1b82f2,0x12e1b2e4e5fe5f2e,0x1b2e162e10e63e16,0x6e40e23f61612f1b,0xe10e01ba22df2e1b,0x41f1ba0f2e1b4e41,0xe1b110e400f41b1b,0xe490f1b1e61b80f0,0xbdbdb3e44ee5f110,0x6353f0d62eb50df1,0x14400f4a32df51f3,0x2d1619c2e1bee44e,0x2e4beb50df1e61e1,0xe1aa013e8b5e432f,0xb2e8b5a0df5a0df2,0xe12e61e166113e1,0x12e5750df750df66,0xe61e11e61e15d10,0x1fd06101336552e1,0x80df72e41ef5f233,0x22f65e40e03300ef,0xf80df573f6b0f0e1,0xdc63f2e4c0f3e40e,0xe4c0ff80df44004,0xe12d2e131e155ae1,0x50afe1a4e11e74f5,0xbdc0b0b10f1e1de,0xb2e13316ea2eeb1e,0x6e12e61e166113e1,0x2e61e18d16114e1b,0xb52e60e52e1662e5,0xdf1b1b11363ea2ee,0x550e13631161e750,0x5fea6e02df0e69c6,0x61ea83fa2e11e1b0,0x662f1eabe750df1e,0x23f23f0e11ea63f6,0x12e40e1612e1bee4,0xb1b3d1b93f4e1b8e,0xb4e10e1b3e120f11,0x41ee1f20e484f1e1,0xb10d060e380df72e,0xe03301017c3b613,0x2f1616ae432f412f,0xdf5484f200210f6,0xc0f1e4c0f3e42e38,0x7e90e41ee1f1e244,0xe40ee1f1e091f402,0x91e471f002e48e90,0x27e90e40ecd0024e,0x92e40f32df00401e,0xf1e44e00e4f0f4de,0xf010100d00e43ee1,0xe42ea50df750912d,0xe905fe471f44f0f1,0xbea50df1e4ad2e45,0x90e8b1ed9f1e19e4,0x2e84e92e81e038e,0xef5f1e214e93e80e,0x1e06e43e72e00e41,0x1e31e73e42e83e7,0x74f0e1aa1aa000e1,0x13e7096f005e11e,0x1bc17e9a110eeb3e,0x6e713e92e11e0a0e,0x8c0067f000e10e0b,0xe94e11e890df1100,0x4e92e41e16e98e44,0x3e16ea2eeb11e900,0x33e708af00550e0,0x71ea81fa7e94ea2e,0xd9f80014e7a2e03e,0xe0cc000e10e8bd9f,0xe96e81e083e904d0,0x12e982e90e02e86,0xf000d000e40e23f0,0x712df006c00632d,0xd0040e00e190df2e,0xe190df79e40e0a,0x7111e47d0e0a2f0e,0xe010e0190df2e01e,0x1d000e10e4b0040,0xe11e014e98b00110,0xf911e9fe9f112e97,0x40e042f02e12e961,0x7e90e40ecd0013e9,0xf32df002e4339e4,0x2e01e491f4de94e4,0x94e10e4b004001e4,0xf6e96e11e0338b5e,0x11e9b4e952f1e9e9,0x5f400140e030f01e,0x1e43e72e00e4f5ff,0xe71e06e40e071f00,0xe9bb0e06f800be86,0x6f01febb1e03ea6,0x774e32e01e35e92e,0x1eb2e18e31efa0df,0xf3e130e1a1de5a2e,0x2e7a0dfee120e1d0,0x1311be5be1e2f7e1,0x2b0e1889b9ba1f0e,0xdf3e2bb3f01e2b33,0xb1160e8b5a0df5a0,0x790df790df2b1b1,0xf16f16f01f6e2b33,0x94f5e2b0e10e790d,0xdfcc0df2b2b1bf2b,0xfd2f1101f0e8bcc0,0x2b21f790df2b2bf1,0x1e1e0f11e0b0e12e,0x2e12d10b0e11e74f,0x1e74f3e0b3301edb,0xe147f11aa4edba11,0xb0b081df0b13e0b0,0xdb1e1bc0dfbc0df0,0xb50f0b11dbd2f1e,0xeeb2e0bd1f1edb0b,0x2fc6d1e20d020ea2,0x6f21b1b55219c61e,0xfec0df8e233016f1,0xe16f8b01f0eaec0d,0xe214f2faf0ea0e11,0xa101f59f116f16f2,0x6f16f0e2f6f2c9fa,0xe412e40e19e42e2e,0xe4ad4c40dfc40df3,0xdf1e42e4a0df0af,0xfe71df14f15f3ec4,0xe469f41105ff3fc1,0xf1f6fc9f3ec40df1,0x5ec40df1e150f1f1,0x4d4fd4f5e432f8e4,0xa0df08fe434e433e,0xf14fd6f1ed4f42e3,0x5fe6ff4fe4fe3f0b,0x4bed4f1e4d1f21f4,0x4b4b0e9b5e407f3e,0xf19b03301edb4e1,0xdfdc0dfae9b3e1d,0xf1edb3e159f1e1dc,0x18bdbdbc6f1edb16,0xe3c27f3c12e9b45f,0xb007b0e06011e9b2,0x22df0e060102e1b7,0x35e1b37f2ee60dfb,0xe1b0e060617f003,0x4b0e3c1f0e01b3e0,0x50df0e37b3310e3,0x3310e3c42df3e32e,0xe050df1b1b0061c,0xdff2f1ee60df2e8,0xe06062e32e1b1ee6,0x31e2b7e3ae050df3,0x24f014e53e3cbf53,0x2e89e539e5baf5e3,0xea80df03f1ea80df,0x2f0010a4f5e3de51,0x6b6ba64f54f5e8bd,0xf83e8b2e13ef50df,0x2b1cf091df1e2bf2,0x64f54f1e6b00fe8b,0x2b179f1e103f1e6b,0x99f1e8aef50df6b1,0x14e93010e8b882b8,0xdf6006014b3e0301,0x10d7f14e554f230,0x30df53e06067e51e,0xccf2e33e860df5e2,0x64fee230dff8f5e3,0xa9f0552e71e230df,0x85e36e860df6e780,0x4e1c0e060101f00,0x5e50dfe50df007b0,0x22df00441e06012e,0xe1b79fee0df6001b,0xb0e160157f000e35,0x303f1f0e053e02e1,0x1c30e0300e33c6e9,0x99fae0df03b3b12e,0xf21f5e3b03b01fe9,0x2b5e9f8f001e920d,0x66130e030e0302b,0x605fe9091df920df,0xe9ccf02e894f1e60,0xf05e8b1e01e12e34,0xf0e00e804fe95a0d,0xb02000e3c5e91ef9,0xdf2ef9f2e1c30e03,0x391df0e0d5f00591,0x3b5e90e0991df1e0,0x5f05ef9fe3f5e3b0,0x2ec60df0bdbd7bd,0x42df02b2b1e1c102,0xfeef9f5e1c107c6d,0x989f2e91ef9f691d,0x2e1c00606491df0e,0x3b03b06ec60df2e9,0x533de8be4f2e1c2e,0xdf00e2b0e35e8b9e,0x52e32e504fe8b742,0x1e8b1e03e8b06fe,0xe710e030e03017b0,0x4400e0af2e03014,0xdf1e02787f3e70e,0x700dc0e01e7b9f6e,0x81a6ff2f85e45c5e,0x70df770df0cf55f1,0xe413f9e43e730df7,0xf88e8f1e730df02f,0x2e4be730df4e48b9,0xe35c0e03016e413f,0xfb1e03014e750e00,0x3e70e0e8f7e0df02,0xe063f2e03e72785f,0xe31001e520df2e70,0xf0e03032e7330e00,0x55f1e520df0212d,0xf05e72775f5e70e,0x1e30e03012e70e0b,0x20e03013e77b0e0,0xe70e0a6f8e0dffb0,0x92f025e70022f00,0xf33212df6e32e73e,0xe3042df2e35ef30d,0xb00ef30df72c0040,0xf1eea0df42e2c3b3,0x30df00c0f049e913,0x70e07e803b1e4aef,0x42df0010e02e34e,0xe8de71e0f5f05e4,0x2df00110e01e42e0,0xe4180df180df0541,0x32df001001003003,0x20e00af06e40e0d,0x2e045e03e180df1e,0xc80df14b33108fe5,0x1df51ec80df5bf1e,0xf3b7f352f319e5aa,0xd00c6fd3fd3f13d3,0x7b007b5e94400ec,0xb0732df0020142df,0xf0010e0a7f6bf014,0x17e7f5e70e0391d,0x2e12f1df2e1f4f4e,0xdf10e0b8e1aae6ba,0xb03f5e6b07fe1ae1,0xde6b1e195f0e11e6,0xe0bb9f0b0bf7f1e1,0x5c4e57b5e53c5e51,0x1014b11e54b0012e,0xe980df95f1e980df,0xf08f010303003e51,0x9bf100fe5002d80,0x50f4e5c007bf01,0x2e5c7ebd4400ecd,0xe5c20242df0e07b0,0xdf014b0732df002,0x491df04ebdf7f9e,0x7e70e07bf0010f3e,0xeb0e1d1f4e017daf,0xaa1e1aa4e0ca11eb,0x4f74f7e1832df221,0x19bf1334e132e0c7,0x8bf000b2e3115e0c,0xc3c003001e1af300,0xc22df002eab1e5c3,0x5f2e1af2e5c10010,0xb17f0e018f04eaba,0x1df00eab0e041f00,0xf0e0bbf1eab3e0db,0x205e1aff3f0e066,0x2e650df7501e5c1,0xe42dfabf107b18f,0xfee1af5e5c0b0b6c,0xf9928f2e91e1afb5,0x650df3e03d00b957,0x5c0b7d0ebf38f0ce,0x11ea1e0c4e105f8e,0xf7e1532df221aa1e,0xf334e130e0c74f74,0x48f001e3114e0c58,0xbee1df5e6bbe1300,0xfe44e10e6b2cf0e6,0x6b2be6bc7f4e6b02,0x5e5902df3e59e4be,0xb17b2e5f02df2e53,0xdf1014b10e57714,0xe51e680dfc7f1e68,0xf1be53e7b1078f16,0x31e0c4e15e7b10c5,0xdf1e1335e1612df3,0x90df8e41622df522,0xc0cc5f0c0c890df8,0x3e0c25e0c88f25f0,0xe04b011e401e1011,0x6d015e72e7b30020,0x6d1df1eb20df1e0,0x5f0027cd1df3e70e,0xdf0e62e0777b0e06,0x5eb20df0e70e69d1,0xb90dfb90df3e7b30,0x223e7b102e240df0,0x5f010fc31f052df0,0xf7d1dfeeb20df7b6,0xe02e240df1eb20d,0xdf7b7b00b8f00606,0xa8f0203cf0be240,0x64f54f0bfea3e7b0,0x2e13e930df6b6b8b,0xd1df1e239f4cf3ea,0xf113e930df7d1df6,0x8f1ea1e164f54f98,0xe930dfc7f121acfc,0x41e2e8f22bcf1eab,0xf3e140df6b6b0efe,0xf1df9e1df39ffd1d,0x6e4b5fa5ff2f37f1,0xcfc8f2e140df6b11,0x11e43e195f179f1a,0xe1df2e4ae140df6b,0xe1df1e11f15fe48,0xdf591df1be1df39f,0xfce1dfbcf1a7f691,0x1e48e1df2e4f7f99,0x8e413f9e404fe11f,0xe198f0ffe13e413f,0xb5bf4e6b2af6e6bc,0xb9bce1df2e18b8e6,0x41e129f19f6e1889,0x1ef20df0014b4e14,0xdf70089f002004cf,0x2df028f0050e7702,0x77f1df3e72e01030,0xe63e9065f001e7b2,0xf6006014b1faf771,0x1c00366fd1df3f1d,0xe050e1b332df1b00,0xb00b8f0010d22df0,0x618f0e0af1df02e1,0xe01b2e01e70e060,0xcf02d8f002fb015f,0x7a52df71e00e1dff,0x2df05c0010011f0e,0x77f00a8f002034,0x278f1df5e71e0d5f,0x5fef20df10d6f4e0,0xcd5f01ef20df39f0,0xdf560dfbf1df7501,0x5c18f03e560dfb52,0x20d0352df6f1df10,0x3e06065e97b65f02,0x2004f06e560df1e7,0x8fae220df14f6e7b,0xdf114e1b3006e7bc,0xb8f002e7b10e22,0x28f0e0602df03e1b,0x60650e03e50e1601,0xfc9f0e00e50e01e5,0x220dfacf03fe220d,0x1e50e755304e7b1e,0xd1df4e7b20ff1df0,0xdf001ee50df1b1b9,0xdf06db1df0303102,0xe50df0e5009c6112,0x35f020002df0ae,0x14b002fb0f6f4e7b,0x4e7b5e9bcfce0df0,0x2e7b20442df02ebd,0x89f0051e90a8f00,0x5e70e035f0062f3e,0xcf3eae6f4e0179cf,0xcd7fa9febeb5eae,0xeaeda00ea110e3af,0x3afcd1df227f1df1,0xfa6aa1a9f7cf13af,0xfff1df13dd31ea83,0x1130e02e3af578,0xebebbea6d00202df,0xea0e10e570df0c33,0x70df3cf2204f0e10,0x3e30ea10e3570df5,0xe570df5c5f002df1,0xdf3008cf001e3102,0xed30df98f03fed30,0x7cf1cbf534f5e51,0x38e5aa1df4e56e71,0xe35cf6cf0e3e2fbe,0x2eeb07fea59f0012,0x2e055d1df03ea4e5,0x11e031e52ea01fe5,0xf50e0012df01ea5a,0x520df0cf07fe520d,0xb2e160df7500e31e,0x52df312df10103e7,0xdf1b1b5e7b22fd04,0x2df0600e3001e160,0xf2e72e7b0073f641,0x212df030306e160d,0x4b114b4b113e7b00,0x780df1014b11e53e,0x1fe51e780df2cf1e,0x8c0552df512df110,0x12df110fe55e7b11,0xcc00cfe8b7e7b106,0x40df0fc0dffc0dfa,0x712df09e8b1e12e0,0x3e040dffbf00e2b0,0xe03e8b96f0e08af0,0x8b1e01e8ae040df2,0x2df0c33ebebbea1e,0xe11ea1e344f44f93,0x4f44f86f22b12df0,0x5f022df13e3aa334,0x2df3a1e3aa3e44f2,0x44f0e30cfea36332,0x12df63ea1e13ea5e,0xe44f60d1df60e26c,0x22df61ea0e11e362,0xf1eabe44f88f0e61,0xeb30df1ea366222d,0xdf090e48e1df07f,0x103054af5001e84,0xf0466f0303922df0,0x840df032f90f642d,0x991df0432df1003e,0x4f047bf0e035f010,0x2df1e4ae840df008,0x22df44ad0132df72,0xb9e1df6e420df408,0xc0e0300af1df04ea,0xdf00eab0e0a0f085,0xeab5000e3c1e0102,0xb07a1df01e130df5,0x922df0e0232df00a,0xf3e3c50e0b2f0100,0x3eabe5f09e4e71d,0x1eab1e400f40412e,0xf1e4663e03eab9e0,0x5fe5fbe40e12e469,0xf04f0e580df0c22e,0xebf38fbbf0e3232d,0x30c12dfb12df61e4,0xf11b6f8c1df03363,0xbf002df990df990d,0xf161122df022df69,0x2e580df510e4558,0xf44044822df0e101,0x3e12e4f22df4032d,0x14b11e54b4b114b0,0xdfae1df1eb80df10,0xe5c7b010fe51eb80,0x10e0f9d652df0113,0xdf010832df1be51e,0xe1081df4e5c00732,0x1a1103fe350df29f,0x1e03e197f10e0b8e,0x5ea21fe50cfea1e1,0xa02bf00e20b32df0,0x203b3b11ea1e02e,0xf00be1dfde0dffb0,0xe0432df3e010e077,0x96a1df1e911f2e90,0x1f028e3b03b11c3e,0xbf0e3c0e04af0e0b,0xe0dffb00203b3b10,0xe911f02fe9ce1dfb,0xe3b03b11c3e9b7f1,0xc0e04af0e0a1f026,0x24e0cd0be445f0e3,0xb32df000e401fe9,0x47e0a91df001ebd0,0xbe40e0542df00400,0xf3b3b8f1dfe1fe1f,0x22df03b3bd12dfe7,0x4ea20df3b3b09f47,0x9e3b1e4f0f402e4,0x433b3b2e407f1e40,0xf13b104fe1fe1fbe,0xb0c4822df033222d,0xe36e44e090df3b3,0xfe10e34e4005e3b2,0x38e14e290df4e312,0x1e13bf18e460df2e,0x12e3114e33e460df,0x41e1842df942df6e,0x1cf07fe920df3e14,0xe9f8f2e91e920df,0xf006063e1c7b9baf,0xf652e91c1c00b22d,0xb030333e1cce960d,0x852df61030e1c0e3,0xf2e1c0e32b2bb3f0,0xf14b2e312e35e51b,0x880dfee1df1e880d,0xe53e32e52e32e51e,0xf0e3112e1c2e312f,0x30df5e58e1c0e3c3,0x8fe55cf2e529faec,0xf1330f3133c34af0,0x103315e51b4fa42d,0xc30df0eaaf114b01,0xf2e55ec30df19f1e,0x31333e3c1efe56c,0xdf01131e3c04af01,0xe3c3e10d0fc2f952,0x1df07fe420df27f2,0xdf01eab1e420df1f,0xf083104e3c4e3602,0x1df3ce130df3e093,0x3a2f4e37e130df8a,0xa3f0e39b9b3e3c0e,0xf0afe8b8e3c551e3,0x24f0e9ccf2e93ed9,0xe011a02e8b5d1e8b,0xe8b33103fe450df2,0xe8b0e31e01e8b112,0xb3f00e2b0b42df01,0x40df940df070cfe4,0x10712df01e41e09,0x3fe940df2e01070f,0x1f01fe4f32dfae40,0xdf073ef5f0bfe47,0xdf01e41e0740df74,0xdf2e010fd010812,0x42df9e433003fe74,0xe1a03fe1be433e40,0x1e106fe50cfe1eb4,0xb242df11a131e1bc,0xb0e147f5e187f0b0,0x2df11fe1e0f10e0,0x250df0d0df04fe1e,0xe41143f134e103fe,0xf6e1eb10bfe4101f,0xe104fe506fe1f02d,0x6e43e13e4118c134,0xeeb8ea2e8a0dfcea,0xd0ea11d7f12e3af3,0x1e22df11360f2ea8,0xa81f1ea04fe3af12,0xa85f22442df1e12e,0x252df152df1eaeda,0x2e50cfe4fc02f1e2,0xdf01e41afe5012df,0x542df030ac030b32,0xee5f0afe411ee400,0x8f0e0112df01eab3,0x150df0ae420f1e40,0x30c32df01e403fe,0xf1e400642df0306c,0x2dfe1fe1f0afe400,0x48f33322df13b1b1,0xf4bf3b3b0c4032df,0x7e3440e430df3349,0xe3b2e31e43b3b2e4,0xcf1e430df0cfe430,0xdfa12df1e48bf338,0xf41dbfec3b13bc12,0x4fe430df1e4f22d,0x1f0afe433ce43ee4,0xb3b9cf1ea20df3ee,0x12dfe12df1e4daf3,0x2df4168f7c3b13bf,0xe404fea20df1e413,0xbe4f0fce491f1]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 125 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w20,w192,w247,w272,w322,w363,w396],[w25,w192,w247,w272,w322,w363,w396],[w32,w192,w247,w272,w322,w363,w396],[w44,w192,w247,w272,w322,w363,w396],[w58,w192,w247,w272,w322,w363,w396],[w117,w192,w247,w272,w322,w363,w396],[w126,w192,w247,w272,w322,w363,w396],[w160,w247,w272,w322,w363,w396],[w192,w224,w247,w272,w322,w363,w396],[w192,w246,w247,w272,w322,w363,w396],[w192,w247,w272,w321,w322,w363,w396],[w192,w247,w272,w322,w351,w363,w396],[w192,w247,w272,w322,w363,w384,w396],[w192,w247,w272,w322,w363,w392,w396]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 125) (nx := stop_x_8) (decHints stop_P 776 [0x1553ebb3e06f0ebb,0x57f131f4d2e060df,0xfc6d5511bf160fdd,0x4febb11591df11e4,0xbbed50d5fd1d1e50,0x60df55418ca0e50e,0xe4cc4470f1ebbae0,0x6c0ebb3e06f0ebb1,0xe6f32f5ec5a0f31f,0x3fbbb0f1ebb5ee9f,0xbb4d7f63f1e480f4,0x2ddc51f1ee9f05fe,0x9f90f4453f1ebb9c,0xf0ebbb0f0ebbbee,0xbb1e06f6e441f440,0xe450e450e4fc40e,0x7c0e480f40ef40df,0xf4e42e2a0df05fe4,0xf22f73f3d1ef40d,0xef40df1e462f2e41,0xd5e5af8e483f2e4b,0xe950df55d20df8d5,0xf3a9f92f8b8b0e53,0xf1e1c72f38b8b60,0xe5af93fee5af54fe,0x8b82f1e58d5d1e51,0x50df551c520f50d5,0xb31c39d32d38bae9,0x41e0af4422f1c1c8,0x9f42f53530f72f34,0x630df730df730dfc,0x7c3391df81f2e43e,0xaf40af44cbc4c44,0x5ff5f3340e630df4,0xb70df52f1eb70dff,0x61f337d1e630df1e,0x630df1e4c4cc91f4,0x6e4cbc4c341f34be,0x1e5eb0dfeb0df1e5,0xf0e5d20dfae5bbbb,0x50e5c0e5a0e5491d,0x74f74f14b15e507f,0xef70dfc3f1ef70df,0x4f55ed1e582f9e51,0xc2f19cd0f102fe5b,0x510f5c5c161f5c5c,0x64f8e51e40e5eb0e,0xe5691df0e5f6f0e5,0x14b14b15e54c55a0,0xed70dfe2f1ed70df,0xf1be54be5a1f4e51,0x1febb5e4c190fc1,0x3f93fe3ff1f1e2af,0x2afe2f4421f1ebbc,0xe452f4494f1ebbbe,0xdff1f07fed20df1,0xdf555af8d5d1ed2,0xcd5ffafaa0e53ea3,0x1e7b50fe4faa31fa,0xf553ea30df01fd2f,0xd1d14f5a558d5dd6,0x5a1f57b5f3fd1f5f,0xfa51f15faaea30df,0x43d7b7ba7d7b7b05,0x423f23f4423f23f4,0x423f45423f523f55,0x21f1ee70dfe5fe5f,0x40df550e41ee70df,0xdf081df50fc6f3e4,0x4b2fb1f72f84f091,0x44fc02f991df0bf4,0xf1e440df130df1e5,0xc54b4f520f5f3fd1,0xe440df551e4c0e58,0x4c69f4c453f45f4a,0xd4cd4cd4cd462f6e,0xcd4cdcd44cdcd44c,0x4f1ec70dfe1fe1f4,0x340df11f1ec70df9,0x1fad547f50ff4f0e,0xc2f9d17f05f5b3f7,0xe4c69f4c470f37f4,0x2fe340df11f11f1,0x480f12fe8ff2f2e4,0x4400f03f44cbc4c4,0x5e583f2e4cbc2e4c,0xdf1eb2e5a4b4b331,0x51e080dfe3f1e080,0x4e52af06fe5d6f3e,0xf3dc3155af8e5a2f,0xe5c0f0e5a133c317,0x554c4c1e579f99f1,0xf50cfebb73f3c3c1,0x3e514f2e51e4eb0d,0x7f51ebb0efe5bbbb,0x191f4437ff0f2e52,0x5540e589f51e45bb,0x830df3e06f0cfebb,0x9f1ebbd0f3315f1e,0x5a3f60f353e71df5,0x4fe830dfc1f4445f,0x403f2ebbb0f1ebb0,0x1df1ebbb0fbbbb34,0x7c31e4b9fa9]) stop_cfg (stop_l_8) stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 14 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w192,w247,w272,w322,w363,w396]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 14) (nx := stop_x_9) (decHints stop_P 34 [0xed40df31feed40df,0xc0d6d0e360df2af1,0x4c02fbbddccbb6ce,0xfedbbbe360dfac4c,0x4cbb4d4c4cfcbb60,0x7c4c]) stop_cfg (stop_l_9) stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 13522673662446681856
def wit : Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [14]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 8) (p1 := 40) (p2 := 44) (p3 := 46) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127580__k13

theorem PEqualNP.Outside.V_meta_127580__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13522673662446681856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13522673662446681856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127580__k13.upper, PEqualNP.Outside.V_meta_127580__k13.lower⟩
