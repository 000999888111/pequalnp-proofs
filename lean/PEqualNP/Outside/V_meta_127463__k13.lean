import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127463__k13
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 1012762419733073422
def w4 : Nat := 17216961135462248174
def w5 : Nat := 723401728380766730
def w6 : Nat := 18374966859414961920
def w7 : Nat := 17940362863843014904
def w8 : Nat := 14178673876263027908
def w9 : Nat := 9838263505978427528
def w10 : Nat := 4919131752989213764
def w11 : Nat := 18085043209519168250
def w12 : Nat := 18377781652132396810
def w13 : Nat := 868082074056920076
def w14 : Nat := 18229723555195321596
def w15 : Nat := 2459565876494606882
def w16 : Nat := 5787213827046133840
def w17 : Nat := 5832250510525092080
def w18 : Nat := 14699973487531969536
def w19 : Nat := 18446462603027742720
def w20 : Nat := 2497847057451721386
def w21 : Nat := 3526372316402430192
def w22 : Nat := 12249977906276641280
def w23 : Nat := 187647121205930
def w24 : Nat := 17361464872083148880
def w25 : Nat := 17197820544983690922
def w26 : Nat := 6124988953138320640
def w27 : Nat := 18446650250148948650
def w28 : Nat := 225176545447116
def w29 : Nat := 18182435037542415444
def w30 : Nat := 913681716079365294
def w31 : Nat := 18420003542893920160
def w32 : Nat := 11574427654092267680
def w33 : Nat := 18442521884633399280
def w34 : Nat := 2814792717434890
def w35 : Nat := 67555025218437360
def w36 : Nat := 47851476196393130
def w37 : Nat := 14766965554206919918
def w38 : Nat := 14719114078010526788
def w39 : Nat := 17364456273855836410
def w40 : Nat := 12295014589755599520
def w41 : Nat := 12252792698994076170
def w42 : Nat := 15046755950319947984
def w43 : Nat := 6365935209750747224
def w44 : Nat := 6076574518398440532
def w45 : Nat := 13889313184910721216
def w46 : Nat := 4485090715960753726
def w47 : Nat := 6510615555426900570
def w48 : Nat := 14902075604643794638
def w49 : Nat := 4340410370284600380
def w50 : Nat := 12153149036796881064
def w51 : Nat := 17506321826814554866
def w52 : Nat := 17072280789786094828
def w53 : Nat := 578721382704613384
def w54 : Nat := 18374403900871474942
def w55 : Nat := 9982943851654580874
def w56 : Nat := 3617008641903833650
def w57 : Nat := 7378697629483820646
def w58 : Nat := 15914838024376868060
def w59 : Nat := 3038287259199220266
def w60 : Nat := 9259542123273814144
def w61 : Nat := 5497853135693827148
def w62 : Nat := 14468034567615334600
def w63 : Nat := 289360691352306692
def w64 : Nat := 144680345676153346
def w65 : Nat := 4629771061636907072
def w66 : Nat := 10127624197330734220
def w67 : Nat := 16927600444109941482
def w68 : Nat := 12587190073825341102
def w69 : Nat := 3472328296227680304
def w70 : Nat := 12898506148373639936
def w71 : Nat := 597861973183170636
def w72 : Nat := 3963228146148325120
def w73 : Nat := 17294086455919964160
def w74 : Nat := 632765402879363272
def w75 : Nat := 633891319966337228
def w76 : Nat := 3674993371882992384
def w77 : Nat := 17654379923751630080
def w78 : Nat := 5245647708211661004
def w79 : Nat := 3679497040230888208
def w80 : Nat := 12649678472152395660
def w81 : Nat := 5208492444341520456
def w82 : Nat := 18397485201154441040
def w83 : Nat := 14717988160923552832
def w84 : Nat := 22518341739479120
def w85 : Nat := 5476460711041321984
def w86 : Nat := 18396359284067467084
def w87 : Nat := 17312101129311547456
def w88 : Nat := 4679311413463761136
def w89 : Nat := 18062524867779689130
def w90 : Nat := 12320347724212513530
def w91 : Nat := 17339123139398922400
def w92 : Nat := 11596945995831746800
def w93 : Nat := 12731870419501494448
def w94 : Nat := 14411738713266636800
def w95 : Nat := 6143003626529903936
def w96 : Nat := 18431262713763659720
def w97 : Nat := 13811061947366031274
def w98 : Nat := 17676898265491109200
def w99 : Nat := 11889684438444975360
def w100 : Nat := 12610271374108307200
def w101 : Nat := 14123503939001304064
def w102 : Nat := 18432388630850633676
def w103 : Nat := 1302123111085380114
def w104 : Nat := 9548902814626120836
def w105 : Nat := 6485282420969986560
def w106 : Nat := 6488097213687421450
def w107 : Nat := 745920070120245850
def w108 : Nat := 12632789715847786320
def w109 : Nat := 14429753386658220096
def w110 : Nat := 5494475384432905280
def w111 : Nat := 865830239882972164
def w112 : Nat := 13853283838127554624
def w113 : Nat := 11957239463663412720
def w114 : Nat := 14469160484702308556
def w115 : Nat := 5533882482476993740
def w116 : Nat := 6533133897166379690
def w117 : Nat := 4918005835902239808
def w118 : Nat := 9836011671804479616
def w119 : Nat := 21392424652505164
def w120 : Nat := 6845575888801652480
def w121 : Nat := 17699416607230588320
def w122 : Nat := 18422818335611355050
def w123 : Nat := 18014673391583296000
def w124 : Nat := 56295854348697800
def w125 : Nat := 790956753599204090
def w126 : Nat := 5764695485306654720
def w127 : Nat := 18037191733322775120
def w128 : Nat := 1080880403494997760
def w129 : Nat := 17721934948970067440
def w130 : Nat := 768438411859724970
def w131 : Nat := 6868094230541131600
def w132 : Nat := 12658122850304700330
def w133 : Nat := 18227471721021373684
def w134 : Nat := 3508357643010846896
def w135 : Nat := 360293467831665920
def w136 : Nat := 11529390970613309440
def w137 : Nat := 14754017507706719424
def w138 : Nat := 17215835218375274218
def w139 : Nat := 2461817710668554794
def w140 : Nat := 17316604797659443280
def w141 : Nat := 6147507294877799760
def w142 : Nat := 13892690936171643084
def w143 : Nat := 211930866303168
def w144 : Nat := 9980129058937145984
def w145 : Nat := 18446567056632405760
def w146 : Nat := 16123132685467049920
def w147 : Nat := 13808247154648596384
def w148 : Nat := 16131824324886642880
def w149 : Nat := 6872211557990727680
def w150 : Nat := 4539697694678990592
def w151 : Nat := 4539839162311819178
def w152 : Nat := 6872282201612828736
def w153 : Nat := 18429010879589711808
def w154 : Nat := 723578337436019370
def w155 : Nat := 18446531872260308736
def w156 : Nat := 13906834177581318144
def w157 : Nat := 10340475303326957440
def w158 : Nat := 18446674533894045888
def w159 : Nat := 15408268063582530090
def w160 : Nat := 17361376567555522560
def w161 : Nat := 9271364252687040682
def w162 : Nat := 1080933180053143296
def w163 : Nat := 12297783022596030592
def w164 : Nat := 13889359544787725034
def w165 : Nat := 9151454082924314368
def w166 : Nat := 18446603890271944832
def w167 : Nat := 18446639212082995360
def w168 : Nat := 9259626012575059148
def w169 : Nat := 11600991167830753280
def w170 : Nat := 12297641735351828480
def w171 : Nat := 2233819500556328704
def w172 : Nat := 18446709855705096416
def w173 : Nat := 4557396670794375200
def w174 : Nat := 13816938794068189344
def w175 : Nat := 13889101254044418048
def w176 : Nat := 18446708618754514880
def w177 : Nat := 4557395433843793664
def w178 : Nat := 16212889118198186176
def w179 : Nat := 16927554084232937664
def w180 : Nat := 46359877003818
def w181 : Nat := 2459715994191571626
def w182 : Nat := 12297679264776069666
def w183 : Nat := 246015726772160
def w184 : Nat := 18446604165149851840
def w185 : Nat := 9277556796665397440
def w186 : Nat := 18446508962904746538
def w187 : Nat := 16122991123344940800
def w188 : Nat := 3038428546443422378
def w189 : Nat := 11601132729952862400
def w190 : Nat := 6845717450923761600
def w191 : Nat := 12297688095228832298
def w192 : Nat := 9169151822089117440
def w193 : Nat := 9259588483150817962
def w194 : Nat := 11574251045037015040
def w195 : Nat := 18374779942438196480
def w196 : Nat := 18428964700101334464
def w197 : Nat := 3038240899322216448
def w198 : Nat := 18374920679926584576
def w199 : Nat := 15408221703705526272
def w200 : Nat := 3026699325762764544
def w201 : Nat := 4557361348983324672
def w202 : Nat := 11574392332281217152
def w203 : Nat := 3038499190065523434
def w204 : Nat := 18374755753182379776
def w205 : Nat := 6872245642851196672
def w206 : Nat := 12297687914840205824
def w207 : Nat := 16212853796387135648
def w208 : Nat := 3026606597418822314
def w209 : Nat := 6845611073173749504
def w210 : Nat := 2233854684928425728
def w211 : Nat := 4557407708860328490
def w212 : Nat := 1080968364425240320
def w213 : Nat := 17361500193894199408
def w214 : Nat := 3472469583471882416
def w215 : Nat := 14757245141270676548
def w216 : Nat := 12288221703838402696
def w217 : Nat := 17348095291722617024
def w218 : Nat := 4539651515190613248
def w219 : Nat := 3472480621537835706
def w220 : Nat := 13889171897666519104
def w221 : Nat := 17361564214676728490
def w222 : Nat := 12285961073571430528
def w223 : Nat := 13889218257543522922
def w224 : Nat := 1081144286285725440
def w225 : Nat := 3458958715867148448
def w226 : Nat := 3472540227093983472
def w227 : Nat := 17361429550272098352
def w228 : Nat := 723543015624968842
def w229 : Nat := 16068947927803911936
def w230 : Nat := 10344486871501832192
def w231 : Nat := 8102099357864587376
def w232 : Nat := 13799239817952804736
def w233 : Nat := 1085227322716422272
def w234 : Nat := 1081003548797337344
def w235 : Nat := 1085086035472220160
def w236 : Nat := 7668058320836127338
def w237 : Nat := 723648981058120426
def w238 : Nat := 9187132410620231744
def w239 : Nat := 17361588498421825728
def w240 : Nat := 723437050191817258
def w241 : Nat := 14612750235102538474
def w242 : Nat := 4557573279849627840
def w243 : Nat := 17361394228461047824
def w244 : Nat := 18374709573694002432
def w245 : Nat := 17361411889366573088
def w246 : Nat := 1081109101913628416
def w247 : Nat := 2315115122590281968
def w248 : Nat := 10772774688166811008
def w249 : Nat := 12727366751153598624
def w250 : Nat := 17361429344113668096
def w251 : Nat := 3459029428208726256
def w252 : Nat := 18442309747608665856
def w253 : Nat := 11574445314997792944
def w254 : Nat := 18084813617747339818
def w255 : Nat := 5353349399072926442
def w256 : Nat := 1083889397453733802
def w257 : Nat := 723543153063922346
def w258 : Nat := 1085297966338523328
def w259 : Nat := 4195712363702921770
def w260 : Nat := 6148937871175019114
def w261 : Nat := 1085344326215527146
def w262 : Nat := 17361422927432526378
def w263 : Nat := 12250000996020829952
def w264 : Nat := 12297900026095135466
def w265 : Nat := 6845716626290040576
def w266 : Nat := 8102064036053536848
def w267 : Nat := 9151407903435937024
def w268 : Nat := 18374826121926573824
def w269 : Nat := 4539838432167378688
def w270 : Nat := 9187061766998130688
def w271 : Nat := 4919281870686178508
def w272 : Nat := 18446612720724707464
def w273 : Nat := 17361517854799724672
def w274 : Nat := 18374967589559402410
def w275 : Nat := 18446656872988520624
def w276 : Nat := 5714786453487026176
def w277 : Nat := 18446537661876225092
def w278 : Nat := 17361447211177623616
def w279 : Nat := 13527547196131213440
def w280 : Nat := 9187136825846613060
def w281 : Nat := 17650807902529930308
def w282 : Nat := 264913582878960
def w283 : Nat := 176609055252640
def w284 : Nat := 16204198715729174752
def w285 : Nat := 14757170082422194176
def w286 : Nat := 6845751810662137600
def w287 : Nat := 6872388167045980320
def w288 : Nat := 18374790937554476800
def w289 : Nat := 2315026818062655648
def w290 : Nat := 4539908800911572736
def w291 : Nat := 6149008514797120170
def w292 : Nat := 12249884447788258560
def w293 : Nat := 16204163393918124224
def w294 : Nat := 4629912348881109184
def w295 : Nat := 13810920479733202688
def w296 : Nat := 13889242541288620160
def w297 : Nat := 17361553176610775200
def w298 : Nat := 18374817325833549568
def w299 : Nat := 18374930060135161224
def w300 : Nat := 150117696964744
def w301 : Nat := 18432351247455280588
def w302 : Nat := 57571305017084108
def w303 : Nat := 14757253971723439180
def w304 : Nat := 868223361301122188
def w305 : Nat := 67730947078922480
def w306 : Nat := 15986934255957377024
def w307 : Nat := 141287244202112
def w308 : Nat := 152325310155402
def w309 : Nat := 13455272147882261178
def w310 : Nat := 3689480167726754474
def w311 : Nat := 17361606159327350992
def w312 : Nat := 141467632828586
def w313 : Nat := 9151383714180120320
def w314 : Nat := 9259612766895915200
def w315 : Nat := 11574515958619894000
def w316 : Nat := 18410996481076035520
def w317 : Nat := 16915801404440903616
def w318 : Nat := 15408433634571829440
def w319 : Nat := 3026488219530182400
def w320 : Nat := 9175309087206096640
def w321 : Nat := 258290743306986
def w322 : Nat := 2459786637813672682
def w323 : Nat := 17216744789369563690
def w324 : Nat := 3038503605291904750
def w325 : Nat := 13763210471169638144
def w326 : Nat := 578862669948815496
def w327 : Nat := 14178532589018825796
def w328 : Nat := 13816903472257138816
def w329 : Nat := 16927388513243638314
def w330 : Nat := 6148891511298015296
def w331 : Nat := 18446533246649843776
def w332 : Nat := 210736865394602
def w333 : Nat := 18084954904991541930
def w334 : Nat := 18446720893771049706
def w335 : Nat := 11574286366848065568
def w336 : Nat := 18446586229366419568
def w337 : Nat := 9838113388281462784
def w338 : Nat := 868294004923223244
def w339 : Nat := 12297652773417781770
def w340 : Nat := 194269960777904
def w341 : Nat := 18446546492328987724
def w342 : Nat := 83889301245004
def w343 : Nat := 5787390436101386480
def w344 : Nat := 14757311369666396288
def w345 : Nat := 17072196900484849824
def w346 : Nat := 14757183328101338124
def w347 : Nat := 154532923346060
def w348 : Nat := 14757240726044295232
def w349 : Nat := 18446550907555369040
def w350 : Nat := 15914683491453522000
def w351 : Nat := 14757320200119158920
def w352 : Nat := 868152717679021132
def w353 : Nat := 14757432788391882478
def w354 : Nat := 6148820867675914240
def w355 : Nat := 3689292520605548544
def w356 : Nat := 9838338564826909900
def w357 : Nat := 8102028714242486320
def w358 : Nat := 2314903191723978800
def w359 : Nat := 12250071364765024000
def w360 : Nat := 8463724059399893040
def w361 : Nat := 15046614663075745872
def w362 : Nat := 5787355114290335952
def w363 : Nat := 4919273040233415876
def w364 : Nat := 2459707163738808994
def w365 : Nat := 8608349214746279936
def w366 : Nat := 13527405908887011328
def w367 : Nat := 12659337080509235200
def w368 : Nat := 17216886076613765802
def w369 : Nat := 75058848482372
def w370 : Nat := 88304527626320
def w371 : Nat := 18446744069414584320

def s0_T : Nat := 8391460049216894068
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,16,32,64]
def s0_QM : List Nat := [1,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 4 2 4 85 255 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 14033993530586874562
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[1]],[1,6,7],[0,2,3,4,5])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,64,128]
def s1_QM : List Nat := [1,4,8,16,32]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,3,2,1]]
def s1_d_1 : List (List Nat) := [[w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w1,w4,w2],[w5,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 18429573838133198786
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[1,6,7,8,11,13],[0,2,3,4,5])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,64,128,256,2048,8192]
def s2_QM : List Nat := [1,4,8,16,32]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 31 6 5 32 34636833 1073741823 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_4 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [2016]) s2_cfg (LevelN_nil true s2_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 3761688987579986996
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [4,16,32]
def s3_QM : List Nat := [1,2,8,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w1,w7],[w8,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w9,w1,w2],[w10,w1,w2],[w1,w2,w11],[w5,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [12816]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 17853104289602533314
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (12297829382473034410,4,[3,2,1],true) := mkSlice (w := 1) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (1085102592571150095,3,[1,0,3],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(12297829382473034410,4,[3,2,1],true),(71777214294589695,4,[0,1,2],false),(1085102592571150095,3,[1,0,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,0,2)]),(2,[]),(1,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,6,7,8,9,10,13,15],[0,2,3,4,5,11])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,64,128,256,512,1024,8192,32768]
def s4_QM : List Nat := [1,4,8,16,32,2048]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 4 4 63 8 6 64 4467856773185 281474976710655 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,2,3,5,4,1,6]]
def s4_d_3 : List (List Nat) := [[w5,w1,w2,w12],[w5,w13,w1,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 2 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w5,w1,w2,w6],[w0,w1,w2,w14,w6],[w13,w0,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 2) (nx := s4_x_3) (decHints s4_P 9 [13240456192]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 3 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 3) (nx := s4_x_4) (decHints s4_P 15 [2386381561955108320,33]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 8680820740569200760
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[0]],[3,5,6],[1,2,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [8,32,64]
def s5_QM : List Nat := [2,4,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 3 3 8 73 511 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,3,1,2,5]]
def s5_d_1 : List (List Nat) := [[w9,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w9,w0,w2],[w9,w2],[w15,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 1 [0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 3 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 3) (nx := s5_x_2) (decHints s5_P 5 [274960]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 1446803456761533460
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[1]],[2,4],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,16]
def s6_QM : List Nat := [1,8,32,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 2 4 16 17 255 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[w4,w11],[w10,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w0,w1,w11],[w10,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [16]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 4 [12306]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 3981242819539908416
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s7_B s3_B s3_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(17361641481138401520,4,[0,1,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[6,9,10],[1,2,4,7,11,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [64,512,1024]
def s7_QM : List Nat := [2,4,16,128,2048,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 3 3 63 3 6 64 4161 262143 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2]]
def s7_d_5 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 9 [530506171028192]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 16091607007031779152
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[4,6,8,9,10,12],[0,2,5,7,13])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [16,64,256,512,1024,4096]
def s8_QM : List Nat := [1,4,32,128,8192]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 31 6 5 32 34636833 1073741823 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 10772774688166811008
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (14757395258967641292,4,[3,0,2],false) := mkSlice (w := 2) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(14757395258967641292,4,[3,0,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[7,10,12,15],[2,3,4,5,6,11,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [128,1024,4096,32768]
def s9_QM : List Nat := [4,8,16,32,64,2048,8192,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 255 4 8 256 16843009 4294967295 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [1248]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 17708423943926379968
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[6,7,10,13,14],[2,4,11])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [64,128,1024,8192,16384]
def s10_QM : List Nat := [4,16,2048]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 7 5 3 8 4681 32767 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 18401594076108396624
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (57421771435671756,3,[0,2,4],false) := mkSlice (w := 2) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (280375465148160,4,[2,0,1],false) := mkSlice (w := 8) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (18374966859414961920,5,[2,0,1,4],false) := mkSlice (w := 8) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (14757395258967641292,6,[2,0,3,4],false) := mkSlice (w := 2) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (17361641481138401520,6,[4,3,1,0],true) := mkSlice (w := 4) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (3689348814741910323,4,[0,3,2,4],false) := mkSlice (w := 0) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_6 : SliceProp true s11_R s11_T (281470681808895,5,[0,1,3,2],false) := mkSlice (w := 0) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_7 : SliceProp true s11_R s11_T (12297829382473034410,4,[2,1,3,4],false) := mkSlice (w := 1) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_8 : SliceProp true s11_R s11_T (225176545447116,4,[2,0,3],false) := mkSlice (w := 2) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(57421771435671756,3,[0,2,4],false),(280375465148160,4,[2,0,1],false),(18374966859414961920,5,[2,0,1,4],false),(14757395258967641292,6,[2,0,3,4],false),(17361641481138401520,6,[4,3,1,0],true),(3689348814741910323,4,[0,3,2,4],false),(281470681808895,5,[0,1,3,2],false),(12297829382473034410,4,[2,1,3,4],false),(225176545447116,4,[2,0,3],false)]
set_option maxRecDepth 16384 in
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_8
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,0,1)]),(2,[]),(3,[]),(4,[(0,1,2),(0,1,3)]),(1,[]),(4,[]),(5,[]),(4,[(0,1,2)]),(2,[(2,0,2)]),(1,[(2,0,2)]),(4,[(0,1,3)]),(6,[]),(4,[(2,1,3)]),(4,[(1,0,3)]),(7,[]),(4,[(3,0,3)]),(8,[]),(4,[(3,0,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[4,6,11,12,15,16,17,19,20,22,29,30],[0,2,3,5,7,8,9,10,13,14,21,23])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [16,64,2048,4096,32768,65536,131072,524288,1048576,4194304,536870912,1073741824]
def s11_QM : List Nat := [1,4,8,32,128,256,512,1024,8192,16384,2097152,8388608]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 19 19 4095 12 12 4096 (ofL [281543712968705,281543712968705,4097]) (ofL [1152921504606846975,1152921504606846975,16777215]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[5,2,3,12,0,6,7,8,1,4,20,16,19,14,15,17],[18,11,13,9,21,22,23,24,10,25]]
def s11_d_4 : List (List Nat) := [[w17,w0,w18,w19],[w20,w21,w0,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 5 [280644]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 2 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w17,w0,w1,w6,w19],[w22,w0,w18,w2,w19],[w23,w0,w1,w24,w6,w19],[w0,w1,w24,w6,w19],[w0,w18,w25,w2,w6,w19],[w20,w0,w18,w2,w6,w19],[w21,w0,w18,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 2) (nx := s11_x_4) (decHints s11_P 53 [11034401040165509956,9583740929664097172,11994325661969958430,9571027675316]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
theorem s11_n_5 : 7 = s11_d_5.length := rfl
def s11_d_6 : List (List Nat) := [[w22,w0,w1,w2,w6,w19],[w26,w0,w1,w2,w6,w19],[w0,w1,w2,w6,w19,w27],[w23,w0,w1,w2,w6,w19],[w0,w18,w2,w6,w19],[w28,w0,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 7) (nx := s11_x_5) (decHints s11_P 176 [1975749094053914129,1459466907302232852,5053708453499896090,1475908749034290005,3691600395377508398,372482320296521731,795837675368820993,3724495629447705941,7147216129218317067,2162257378231634875,1662919124847126390,5432667290750541854,2187379581500744886,103568306483680]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_x_6 := toC16 s11_d_6
theorem s11_n_6 : 6 = s11_d_6.length := rfl
def s11_d_7 : List (List Nat) := [[w0,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7 : LevelN true s11_T 7 s11_d_7 := levelStep_fast (nl := 6) (nx := s11_x_6) (decHints s11_P 25 [12365541047019655650,3883559413381541411,257]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 8 := lowSearch s11_B s11_l_7 (by decide +kernel)

def s12_T : Nat := 13021231110853801140
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,4,7],[0,3,6])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [4,16,128]
def s12_QM : List Nat := [1,8,64]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 7 3 3 8 73 511 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3,4]]
def s12_d_1 : List (List Nat) := [[w10,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 1 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w9,w1,w2],[w0,w4,w2],[w10,w0,w2],[w10,w1,w2],[w10,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 1) (nx := s12_x_1) (decHints s12_P 2 [0]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 5 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 5) (nx := s12_x_2) (decHints s12_P 5 [274960]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 6315268940836919204
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (14757395258967641292,4,[3,2,0],true) := mkSlice (w := 2) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(1085102592571150095,3,[0,1,3],false),(12297829382473034410,4,[1,3,2],false),(14757395258967641292,4,[3,2,0],true),(71777214294589695,4,[1,0,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_4
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[]),(2,[(2,0,2)]),(0,[(2,0,1)]),(3,[(1,0,1)]),(3,[]),(0,[]),(2,[]),(4,[(1,0,2)]),(3,[(3,0,1)]),(4,[]),(2,[(1,0,2)]),(4,[(2,0,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,5,7,8,9,10,12,14],[0,1,3,4,6,11,13,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,32,128,256,512,1024,4096,16384]
def s13_QM : List Nat := [1,2,8,16,64,2048,8192,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 13 13 255 8 8 256 72340172838076673 18446744073709551615 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[1,6,5,7,10,3,0,4,8,9,2,14,17,13,15,18],[19,11,16,20,21,22,26,27,28,29,30,12,31,23,24,25],[32,33]]
def s13_d_3 : List (List Nat) := [[w0,w2,w29,w6],[w30,w0,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 2 = s13_d_3.length := rfl
def s13_d_4_0 : List (List Nat) := [[w0,w1,w2,w6,w31],[w13,w32,w0,w6],[w32,w0,w1,w6,w33],[w0,w1,w2,w6,w12],[w34,w0,w1,w2,w6],[w5,w0,w2,w14,w6],[w5,w13,w0,w2,w6],[w5,w13,w0,w6],[w5,w0,w1,w6,w33],[w35,w5,w0,w1,w6],[w36,w0,w37,w2,w6],[w36,w0,w38,w2,w6],[w0,w1,w2,w39,w6],[w36,w0,w2,w14,w6],[w36,w13,w0,w2,w6],[w0,w2,w14,w6,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_0 : LevelN true s13_T 4 s13_d_4_0 := levelStep_fast (nl := 2) (nx := s13_x_3) (decHints s13_P 30 [153211616625075718,1203219841399594576,0]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_1 : List (List Nat) := [[w0,w14,w6,w33],[w35,w0,w14,w6],[w13,w0,w2,w6,w33],[w40,w0,w1,w2,w6],[w41,w0,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_1 : LevelN true s13_T 4 s13_d_4_1 := levelStep_fast (nl := 2) (nx := s13_x_3) (decHints s13_P 17 [9915097410597648503,8]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4 : List (List Nat) := (s13_d_4_0 ++ s13_d_4_1)
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := (LevelN_append s13_l_4_0 s13_l_4_1)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 21 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w32,w0,w1,w2,w6],[w5,w0,w1,w2,w6],[w36,w0,w1,w2,w6],[w0,w2,w14,w6],[w13,w0,w2,w6],[w0,w1,w2,w6,w33],[w35,w0,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 21) (nx := s13_x_4) (decHints s13_P 164 [194836832027017520,265906304428749668,3477262371885556016,3795298133824812339,122934270101693121,339653210978595891,15780913723686487010,4472705626468757739,777892109483745456,8294282279152304156,16430329986019027931,4688284733308874753,308779127650583556,68]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 7 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 7) (nx := s13_x_5) (decHints s13_P 26 [1385758694115578417,6578424326085351346,4]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 6338631363909343140
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (281470681808895,7,[0,1,2,3],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(281470681808895,7,[0,1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[2,5,7,8,9,14,16,17,18,20,22,23],[0,1,3,4,6,11,13,15,19,31])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,32,128,256,512,16384,65536,131072,262144,1048576,4194304,8388608]
def s14_QM : List Nat := [1,2,8,16,64,2048,8192,32768,524288,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 1023 12 10 1024 (ofL [1127000493261825,1127000493261825]) (ofL [1152921504606846975,1152921504606846975]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_7 : List (List Nat) := [[w0,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [110560]) s14_cfg (LevelN_nil true s14_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 8 := lowSearch s14_B s14_l_7 (by decide +kernel)

def s15_T : Nat := 9187483429707480960
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s15_B s5_B s5_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[7,11,13,14],[3,5,6,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [128,2048,8192,16384]
def s15_QM : List Nat := [8,32,64,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 15 4 4 16 4369 65535 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [3296]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 10706345580035347604
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[],[1]],[2,4,7],[0,1,3,5,6])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [4,16,128]
def s16_QM : List Nat := [1,2,8,32,64]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 31 3 5 32 1057 32767 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[6,2,0,4,40,3,7,13,14,5,10,50,27,36,38,39],[11,56,57,8,9,41,32,42,15,54,55,24,25,26,28,29],[30,31,12,1,45,46,44,49,16,21,23,61,63,33,35,73],[68,70,17,19,96,97,98,43,106,59,60,34,65,67,71,72],[18,75,76,22,79,84,20,89,90,85,86,87,93,92,47,48],[51,108,53,37,111]]
def s16_d_1 : List (List Nat) := [[w10,w42],[w43,w1],[w44,w45],[w46,w0],[w47,w48],[w49,w50]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_1 : LevelN true s16_T 1 s16_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 0) rfl rfl (by decide +kernel)
def s16_x_1 := toC16 s16_d_1
theorem s16_n_1 : 6 = s16_d_1.length := rfl
def s16_d_2_0 : List (List Nat) := [[w0,w1,w2],[w9,w1,w42],[w5,w16,w1],[w0,w1,w51],[w0,w8,w2],[w9,w52,w2],[w50,w1,w2],[w53,w16,w1],[w47,w0,w1],[w47,w1,w2],[w0,w8,w11],[w0,w45,w54],[w55,w4,w2],[w13,w56,w0],[w44,w1,w2],[w5,w16,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_2_0 : LevelN true s16_T 2 s16_d_2_0 := levelStep_fast (nl := 6) (nx := s16_x_1) (decHints s16_P 14 [13887179760361474]) s16_cfg s16_l_1 s16_n_1 rfl (by decide +kernel)
def s16_d_2_1 : List (List Nat) := [[w5,w16,w8],[w10,w42,w2],[w10,w0,w42],[w10,w1,w42],[w10,w42],[w5,w47,w1],[w10,w57,w2],[w10,w58,w2],[w0,w45,w58],[w10,w16,w45],[w59,w10,w2],[w0,w45,w14],[w44,w45,w1],[w49,w0,w1],[w50,w45,w14],[w44,w0,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_2_1 : LevelN true s16_T 2 s16_d_2_1 := levelStep_fast (nl := 6) (nx := s16_x_1) (decHints s16_P 10 [623074349347]) s16_cfg s16_l_1 s16_n_1 rfl (by decide +kernel)
def s16_d_2_2 : List (List Nat) := [[w44,w45,w14],[w44,w45],[w49,w0,w45],[w49,w0,w14],[w13,w44,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_2_2 : LevelN true s16_T 2 s16_d_2_2 := levelStep_fast (nl := 6) (nx := s16_x_1) (decHints s16_P 2 [25]) s16_cfg s16_l_1 s16_n_1 rfl (by decide +kernel)
def s16_d_2 : List (List Nat) := (s16_d_2_0 ++ (s16_d_2_1 ++ s16_d_2_2))
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := (LevelN_append s16_l_2_0 (LevelN_append s16_l_2_1 s16_l_2_2))
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 37 = s16_d_2.length := rfl
def s16_d_3_0 : List (List Nat) := [[w5,w32,w1,w2],[w5,w0,w1,w2],[w10,w9,w0,w2],[w10,w0,w1,w2],[w60,w0,w1,w2],[w0,w1,w52,w2],[w53,w0,w1,w2],[w61,w0,w1,w2],[w9,w0,w4,w2],[w9,w1,w4,w2],[w9,w32,w1,w2],[w10,w32,w1,w2],[w5,w0,w1,w11],[w10,w1,w4,w2],[w0,w45,w1,w11],[w13,w0,w1,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_0 : LevelN true s16_T 3 s16_d_3_0 := levelStep_fast (nl := 37) (nx := s16_x_2) (decHints s16_P 28 [7136317870596953010,5413655216647089308,7720027]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_1 : List (List Nat) := [[w0,w62,w1,w2],[w0,w1,w2,w54],[w3,w0,w1,w2],[w63,w0,w1,w2],[w9,w0,w1,w2],[w5,w0,w48,w2],[w0,w1,w48,w2],[w0,w1,w51],[w64,w0,w1,w2],[w5,w0,w8,w2],[w0,w8,w1,w2],[w0,w8,w2],[w0,w1,w4,w2],[w5,w16,w0,w1],[w5,w16,w1,w2],[w5,w16,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_1 : LevelN true s16_T 3 s16_d_3_1 := levelStep_fast (nl := 37) (nx := s16_x_2) (decHints s16_P 30 [11834144863661278648,13310308158296288220,16995700363019860415,123]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_2 : List (List Nat) := [[w65,w0,w1,w2],[w0,w1,w58,w2],[w66,w0,w1,w2],[w10,w16,w1,w2],[w10,w0,w45,w2],[w13,w16,w0,w1],[w0,w1,w67,w2],[w59,w0,w1,w2],[w13,w0,w45,w2],[w13,w0,w1,w2],[w0,w45,w1,w14],[w0,w45,w14],[w50,w0,w1,w2],[w50,w1,w2,w14],[w50,w1,w2],[w44,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_2 : LevelN true s16_T 3 s16_d_3_2 := levelStep_fast (nl := 37) (nx := s16_x_2) (decHints s16_P 31 [15212311807234459900,1955075481290261184,1093736358584536124,1818002384]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_3 : List (List Nat) := [[w44,w1,w2,w14],[w44,w1,w2],[w13,w0,w1,w14],[w0,w68,w1,w2],[w55,w0,w1,w2],[w0,w45,w1,w2],[w0,w1,w2,w14],[w13,w69,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_3 : LevelN true s16_T 3 s16_d_3_3 := levelStep_fast (nl := 37) (nx := s16_x_2) (decHints s16_P 19 [3111161556712610736,1981614056551881549,76]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3 : List (List Nat) := ((s16_d_3_0 ++ s16_d_3_1) ++ (s16_d_3_2 ++ s16_d_3_3))
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := (LevelN_append (LevelN_append s16_l_3_0 s16_l_3_1) (LevelN_append s16_l_3_2 s16_l_3_3))
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 56 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w9,w0,w1,w2],[w0,w1,w4,w2],[w5,w0,w1,w2],[w10,w0,w1,w2],[w0,w45,w1,w2],[w0,w1,w2,w14],[w13,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 56) (nx := s16_x_3) (decHints s16_P 110 [11208083987024149355,8463910461997293931,1116119695337807227,1117172810069991669,14024481650931515593,13524574922986603719,17365334194698902543,12948713087717191711,11361247188076649396,14540937737717795757,15905803622226642906,52563093390146779,16936756118086538527,2568437876924379]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 7 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 7) (nx := s16_x_4) (decHints s16_P 12 [507000310868850882]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 6944656592455360608
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[],[0]],[5,6],[1,2,4,7])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [32,64]
def s17_QM : List Nat := [2,4,16,128]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 15 2 4 16 17 255 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,3,2]]
def s17_d_1 : List (List Nat) := [[w32,w45],[w69,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_1 : LevelN true s17_T 1 s17_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 0) rfl rfl (by decide +kernel)
def s17_x_1 := toC16 s17_d_1
theorem s17_n_1 : 2 = s17_d_1.length := rfl
def s17_d_2 : List (List Nat) := [[w32,w1,w2],[w69,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 2) (nx := s17_x_1) (decHints s17_P 2 [16]) s17_cfg s17_l_1 s17_n_1 rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 2 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 2) (nx := s17_x_2) (decHints s17_P 4 [4896]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 13204755596030555968
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s18_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (14757395258967641292,6,[0,2,3],false) := mkSlice (w := 2) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (18374966859414961920,4,[0,2,1],true) := mkSlice (w := 8) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false),(6148914691236517205,4,[1,2,3],false),(14757395258967641292,6,[0,2,3],false),(18374966859414961920,4,[0,2,1],true)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,1)]),(1,[(0,0,1)]),(1,[]),(0,[]),(2,[(0,0,1),(1,0,1)]),(2,[(3,0,1)]),(2,[(0,0,1)]),(2,[(3,0,1),(0,0,1)]),(2,[(0,0,1),(3,0,2)]),(2,[(0,0,1),(3,3,2)]),(2,[(0,0,1),(0,3,2)]),(2,[]),(2,[(3,0,1),(1,0,1)]),(2,[(0,1,2),(1,0,1)]),(2,[(1,0,1),(0,3,2)]),(2,[(1,0,1),(3,3,2)]),(2,[(3,0,1),(2,0,1)]),(3,[]),(3,[(0,1,2)]),(1,[(2,0,1)]),(2,[(2,0,2)]),(3,[(3,1,2)]),(1,[(3,0,1)]),(2,[(1,1,2),(0,3,0)]),(0,[(0,0,1)]),(3,[(0,0,2)]),(0,[(1,0,1)]),(2,[(1,1,2)]),(2,[(1,1,2),(2,3,0)]),(3,[(3,0,2)]),(2,[(3,0,1),(0,3,2)]),(2,[(3,0,2),(3,3,1)]),(2,[(3,0,2),(3,0,1)]),(2,[(0,1,2)]),(2,[(0,1,2),(3,0,1)]),(2,[(2,1,2)]),(2,[(1,0,2)]),(2,[(0,1,2),(1,3,0)]),(2,[(1,0,1)]),(2,[(2,0,1),(3,3,2)]),(2,[(3,0,1),(3,3,2)]),(2,[(0,0,2),(3,0,1)]),(2,[(3,0,1),(3,1,2)]),(2,[(0,0,2),(3,3,1)]),(2,[(1,0,2),(0,3,1)]),(2,[(2,0,2),(1,3,1)]),(2,[(2,0,2),(3,3,1)]),(2,[(2,1,2),(1,3,0)]),(2,[(3,1,2),(1,3,0)]),(2,[(2,0,1)]),(2,[(0,0,2)]),(2,[(3,0,2)]),(2,[(3,1,2)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[6,8,9,10,12,13,15],[0,1,2,3,4,5,7,11,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [64,256,512,1024,4096,8192,32768]
def s18_QM : List Nat := [1,2,4,8,16,32,128,2048,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 53 53 511 7 9 512 18049651735527937 9223372036854775807 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[2,17,3,11,0,5,30,1,6,33,8,28,46,51,4,16],[35,36,20,27,31,37,40,32,34,38,55,62,13,56,57,59],[63,64,102,41,42,53,54,58,61,65,92,99,49,50,52,60],[9,66,14,71,72,78,87,88,90,91,96,109,39,44,47,67],[68,69,73,77,79,80,81,93,97,98,103,19,106,107,23,43],[48,70,74,75,76,83,84,85,86,89,95,100,101,104,108,82],[94,18,105,110,111,115,125,127,130,7,22,24,112,113,116,117],[118,45,126,129,131,133,134,10,12,15,21,25,26,29,114,119],[120,121,122,123,124,128,132,135,136,137,138,139,140]]
def s18_d_2 : List (List Nat) := [[w65,w26,w70],[w71,w65,w6],[w72,w65,w73],[w74,w65,w6],[w75,w65,w6],[w76,w65,w77],[w78,w16,w6],[w79,w16,w77],[w80,w1,w77],[w81,w66,w6],[w81,w6,w82],[w47,w83,w6],[w84,w81,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [1508]) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 13 = s18_d_2.length := rfl
def s18_d_3_0 : List (List Nat) := [[w65,w61,w67,w6],[w65,w85,w0,w6],[w65,w0,w70,w6],[w65,w61,w26,w6],[w61,w26,w2,w86],[w61,w0,w87,w6],[w61,w26,w70,w2],[w88,w61,w0,w6],[w71,w61,w2,w6],[w61,w2,w89,w6],[w61,w90,w2,w6],[w0,w62,w91,w6],[w92,w0,w62,w6],[w65,w93,w62,w6],[w65,w94,w2,w6],[w72,w65,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3_0 : LevelN true s18_T 3 s18_d_3_0 := levelStep_fast (nl := 13) (nx := s18_x_2) (decHints s18_P 14 [5458374614491776836,64324]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_d_3_1 : List (List Nat) := [[w65,w62,w73,w6],[w95,w62,w2,w6],[w0,w62,w73,w96],[w97,w62,w2,w6],[w72,w0,w62,w73],[w74,w0,w62,w6],[w65,w1,w77,w6],[w66,w1,w77,w6],[w16,w1,w98,w6],[w16,w99,w1,w6],[w16,w1,w77,w82],[w16,w100,w1,w77],[w16,w101,w1,w6],[w75,w16,w1,w6],[w16,w1,w77,w102],[w76,w16,w1,w77]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3_1 : LevelN true s18_T 3 s18_d_3_1 := levelStep_fast (nl := 13) (nx := s18_x_2) (decHints s18_P 15 [5533864202607983404,876404260941]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_d_3_2 : List (List Nat) := [[w65,w47,w1,w6],[w47,w66,w1,w6],[w47,w1,w6,w82],[w84,w47,w1,w6],[w81,w16,w47,w6],[w81,w16,w1,w6],[w81,w16,w6],[w103,w16,w47,w6],[w16,w104,w1,w6],[w16,w105,w1,w6],[w16,w106,w1,w6],[w5,w16,w83,w6],[w107,w16,w1,w6],[w0,w108,w1,w2],[w92,w1,w89,w6],[w16,w109,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3_2 : LevelN true s18_T 3 s18_d_3_2 := levelStep_fast (nl := 13) (nx := s18_x_2) (decHints s18_P 18 [4903369876514914500,510031883356]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_d_3_3 : List (List Nat) := [[w110,w16,w0,w6],[w111,w0,w112,w6],[w10,w112,w38,w6],[w111,w10,w38,w6],[w113,w0,w1,w6],[w92,w0,w114,w6],[w115,w2,w89,w6],[w116,w1,w2,w6],[w117,w118,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3_3 : LevelN true s18_T 3 s18_d_3_3 := levelStep_fast (nl := 13) (nx := s18_x_2) (decHints s18_P 3 [1140]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_d_3 : List (List Nat) := ((s18_d_3_0 ++ s18_d_3_1) ++ (s18_d_3_2 ++ s18_d_3_3))
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := (LevelN_append (LevelN_append s18_l_3_0 s18_l_3_1) (LevelN_append s18_l_3_2 s18_l_3_3))
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 57 = s18_d_3.length := rfl
def s18_d_4_0 : List (List Nat) := [[w65,w61,w0,w2,w6],[w65,w61,w0,w6],[w85,w61,w0,w2,w6],[w61,w0,w2,w6,w86],[w119,w61,w0,w2,w6],[w61,w0,w70,w2,w6],[w61,w26,w2,w6],[w61,w0,w73,w2,w6],[w35,w61,w0,w2,w6],[w120,w0,w1,w73,w2],[w35,w120,w0,w1,w2],[w26,w1,w2,w121,w6],[w32,w1,w2,w89,w6],[w32,w90,w1,w2,w6],[w0,w62,w2,w6,w122],[w0,w1,w91,w11,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4_0 : LevelN true s18_T 4 s18_d_4_0 := levelStep_fast (nl := 57) (nx := s18_x_3) (decHints s18_P 58 [17601258855827002427,6746441168924323810,18141608331754618044,14108138108861565960,13890016439634494532,113405045]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_1 : List (List Nat) := [[w0,w1,w2,w123,w122],[w92,w0,w1,w11,w6],[w26,w0,w62,w2,w6],[w26,w0,w1,w2,w123],[w65,w0,w62,w2,w6],[w65,w62,w2,w6],[w0,w94,w62,w2,w6],[w0,w62,w2,w6,w96],[w124,w0,w62,w2,w6],[w72,w0,w62,w2,w6],[w0,w62,w73,w6],[w125,w0,w1,w73,w6],[w16,w1,w77,w6],[w16,w47,w1,w6],[w5,w126,w16,w1,w6],[w5,w16,w1,w6,w82]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4_1 : LevelN true s18_T 4 s18_d_4_1 := levelStep_fast (nl := 57) (nx := s18_x_3) (decHints s18_P 78 [15255174583083254508,1103650254475837254,15429116257018056518,1097510215189930936,2051214746833642485,10518191162508498719,3436521460447500303,15131003061954126324,13907061626653101501,1083414493842298159,311256]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_2 : List (List Nat) := [[w84,w5,w16,w1,w6],[w5,w16,w100,w1,w6],[w16,w1,w2,w89,w6],[w16,w92,w0,w1,w6],[w126,w0,w1,w2,w82],[w126,w0,w100,w1,w2],[w126,w1,w2,w89,w6],[w126,w92,w0,w1,w6],[w16,w26,w1,w2,w82],[w16,w0,w83,w2,w6],[w16,w0,w1,w73,w82],[w16,w90,w1,w2,w6],[w16,w0,w1,w91,w6],[w84,w0,w100,w1,w2],[w16,w26,w100,w1,w2],[w16,w0,w100,w1,w73]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4_2 : LevelN true s18_T 4 s18_d_4_2 := levelStep_fast (nl := 57) (nx := s18_x_3) (decHints s18_P 21 [17307397206987037967,17307403534113756128,224]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_3 : List (List Nat) := [[w0,w100,w1,w2,w122],[w26,w0,w100,w1,w2],[w0,w100,w1,w73,w2],[w35,w0,w100,w1,w2],[w16,w1,w2,w127,w6],[w16,w22,w1,w73,w6],[w128,w16,w22,w1,w6],[w16,w26,w1,w129,w6],[w16,w26,w92,w1,w6],[w16,w26,w1,w73,w6],[w128,w16,w26,w1,w6],[w16,w1,w73,w89,w6],[w130,w16,w1,w73,w6],[w16,w131,w0,w1,w6],[w17,w0,w1,w73,w6],[w128,w17,w0,w1,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4_3 : LevelN true s18_T 4 s18_d_4_3 := levelStep_fast (nl := 57) (nx := s18_x_3) (decHints s18_P 18 [72058839041765427,3223298]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_4 : List (List Nat) := [[w22,w1,w2,w89,w6],[w22,w132,w1,w2,w6],[w0,w112,w38,w2,w6],[w0,w112,w38,w6],[w0,w38,w2,w133,w6],[w111,w0,w38,w2,w6],[w111,w0,w38,w6],[w134,w0,w38,w2,w6],[w26,w1,w2,w89,w6],[w126,w0,w1,w129,w6],[w26,w132,w1,w2,w6],[w26,w0,w114,w2,w6],[w135,w92,w0,w1,w6],[w92,w0,w1,w73,w6],[w128,w92,w0,w1,w6],[w115,w0,w73,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4_4 : LevelN true s18_T 4 s18_d_4_4 := levelStep_fast (nl := 57) (nx := s18_x_3) (decHints s18_P 43 [17854009995517917127,4620547001475804929,4769101032329804924,3521585593789444127,3539674212071520047,139021]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_5 : List (List Nat) := [[w136,w1,w2,w89,w6],[w130,w126,w1,w2,w6],[w118,w0,w137,w2,w6],[w118,w137,w2,w6],[w0,w137,w138,w2,w6],[w139,w0,w137,w2,w6],[w117,w0,w137,w2,w6],[w117,w137,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4_5 : LevelN true s18_T 4 s18_d_4_5 := levelStep_fast (nl := 57) (nx := s18_x_3) (decHints s18_P 33 [69525363716452895,17316326205933695476,8697068748191101955,12818382748512108559,69529776]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4 : List (List Nat) := ((s18_d_4_0 ++ (s18_d_4_1 ++ s18_d_4_2)) ++ (s18_d_4_3 ++ (s18_d_4_4 ++ s18_d_4_5)))
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := (LevelN_append (LevelN_append s18_l_4_0 (LevelN_append s18_l_4_1 s18_l_4_2)) (LevelN_append s18_l_4_3 (LevelN_append s18_l_4_4 s18_l_4_5)))
def s18_x_4 := toC16 s18_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_n_4 : 88 = s18_d_4.length := by decide +kernel
def s18_d_5_0 : List (List Nat) := [[w61,w0,w2,w6],[w120,w0,w1,w2,w6],[w26,w32,w1,w2,w6],[w32,w0,w1,w73,w2,w6],[w35,w32,w0,w1,w2,w6],[w0,w1,w2,w11,w6,w122],[w26,w0,w1,w2,w11,w6],[w0,w62,w2,w6],[w0,w1,w73,w11,w6],[w0,w1,w2,w123,w6],[w0,w1,w2,w77,w6],[w5,w16,w1,w6],[w126,w16,w0,w1,w2,w6],[w126,w0,w1,w2,w6],[w16,w0,w1,w2,w6,w82],[w84,w16,w0,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_0 : LevelN true s18_T 5 s18_d_5_0 := levelStep_fast (nl := 88) (nx := s18_x_4) (decHints s18_P 245 [3241217942574105056,4959807756090526780,12760489069387842780,13890743723083235337,12703707732443268805,13968864292357447708,15878292402078748352,1091295438032610753,12763595102846298902,1097730330650847452,10192788847041081847,15568822931703082674,15780644001396887338,2495260451724648898,1108073534079881490,72400450492029398,16190706742228615650,1221338560094933235,301492694567489807,2251320087092939566,15068564768478441978,7691825043996802267,2242348127623300659,6138160830348245790,18306882964797132575,193]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_1 : List (List Nat) := [[w16,w0,w100,w1,w2,w6],[w0,w100,w1,w2,w6],[w16,w22,w1,w2,w6],[w16,w0,w1,w2,w6,w122],[w16,w26,w0,w1,w2,w6],[w16,w26,w1,w2,w6],[w16,w0,w1,w73,w2,w6],[w16,w0,w1,w73,w6],[w35,w16,w0,w1,w2,w6],[w128,w16,w0,w1,w6],[w17,w0,w1,w2,w6],[w22,w0,w1,w73,w2,w6],[w128,w22,w0,w1,w2,w6],[w0,w1,w91,w2,w6],[w0,w38,w2,w6],[w0,w1,w39,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_1 : LevelN true s18_T 5 s18_d_5_1 := levelStep_fast (nl := 88) (nx := s18_x_4) (decHints s18_P 250 [17438180882943901137,13240916862790803458,13527526646144021307,39560459222974223,10127692991792988177,12691449495517524255,923937290607317244,13902626054273569280,1090472747966598417,1182528616793944064,990144177022897936,15842259348838351105,13271846349976900592,17427540594838875581,3008969700652556834,2277867110998483675,297012458753659634,17590778952744112480,11741552869935558465,378023895923360831,12322428164614599666,1094954228599033696,1229483871350951730,17676422866176291552,16167387541630570340,16221444960495363058,5]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_2 : List (List Nat) := [[w0,w1,w140,w2,w6],[w0,w1,w140,w6],[w126,w26,w0,w1,w2,w6],[w26,w0,w1,w2,w129,w6],[w135,w26,w0,w1,w2,w6],[w26,w92,w0,w1,w2,w6],[w92,w0,w1,w2,w6],[w26,w0,w1,w73,w2,w6],[w128,w26,w0,w1,w2,w6],[w136,w0,w1,w73,w2,w6],[w0,w1,w73,w2,w89,w6],[w0,w1,w2,w89,w6],[w130,w0,w1,w73,w2,w6],[w126,w0,w1,w73,w2,w6],[w40,w1,w2,w6],[w141,w0,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_2 : LevelN true s18_T 5 s18_d_5_2 := levelStep_fast (nl := 88) (nx := s18_x_4) (decHints s18_P 167 [16263372579609117104,12785158259931484161,14357331245092705249,14048433898752472063,9511534809996698874,14534023850816966416,13607098077327462511,3395749755451799993,878026016263549693,14568981309183464434,1297388457549669360,3405845941485087659,9024875917273787,15199688304376228530,16154960385261100815,12912022309172354853,2171263542173377024,287355361]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_3 : List (List Nat) := [[w141,w1,w2,w6],[w0,w137,w2,w6],[w0,w90,w1,w2,w6],[w0,w132,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_3 : LevelN true s18_T 5 s18_d_5_3 := levelStep_fast (nl := 88) (nx := s18_x_4) (decHints s18_P 72 [2170930862611381771,18397174779447932897,16324178525091356421,1296312324756315665,1226668615046214415,2256851112156934384,2248230782555648549,10449071511703813]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5 : List (List Nat) := ((s18_d_5_0 ++ s18_d_5_1) ++ (s18_d_5_2 ++ s18_d_5_3))
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := (LevelN_append (LevelN_append s18_l_5_0 s18_l_5_1) (LevelN_append s18_l_5_2 s18_l_5_3))
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 52 = s18_d_5.length := rfl
def s18_d_6_0 : List (List Nat) := [[w32,w0,w1,w2,w6],[w0,w1,w2,w11,w6],[w5,w0,w1,w2,w6],[w16,w0,w1,w2,w6],[w22,w0,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_0 : LevelN true s18_T 6 s18_d_6_0 := levelStep_fast (nl := 52) (nx := s18_x_5) (decHints s18_P 214 [360477635995972832,144259089814257920,16934163668946975598,5918292998004584507,3365001371160988674,16950400223360987725,2387122082117845051,144147086852358689,4468084166386254080,2169923726070384322,17005598048389518562,7058846049071533933,486951855743894864,2269347054791728525,233636129892635128,40796279973883139,72212822793314347,3282047902094798110,194549570833425]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_1 : List (List Nat) := [[w0,w1,w2,w6,w122],[w36,w0,w1,w2,w6],[w26,w0,w1,w2,w6],[w0,w1,w73,w2,w6],[w0,w1,w2,w6,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_1 : LevelN true s18_T 6 s18_d_6_1 := levelStep_fast (nl := 52) (nx := s18_x_5) (decHints s18_P 210 [11316631531264849584,1434028329892053248,4824165751725321006,17847768635626496737,18167272454951657633,8869804810786898129,12876815678760870206,17139906468273118162,5547030332527784416,3102981311608877296,2290662239582206507,18298671000053203185,17499900489579302159,4150625684243947393,1265821115768977817,2587513841015398945,3391229283333759262,10028973084895162128,4472658352544094145,7698]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_2 : List (List Nat) := [[w35,w0,w1,w2,w6],[w128,w0,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6_2 : LevelN true s18_T 6 s18_d_6_2 := levelStep_fast (nl := 52) (nx := s18_x_5) (decHints s18_P 90 [3544633078010933505,2577155960452748721,13092568529023107314,153723760096210453,15646086832267080226,12478951010289173459,4403996873702054671,1241533029393]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6 : List (List Nat) := (s18_d_6_0 ++ (s18_d_6_1 ++ s18_d_6_2))
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := (LevelN_append s18_l_6_0 (LevelN_append s18_l_6_1 s18_l_6_2))
def s18_x_6 := toC16 s18_d_6
theorem s18_n_6 : 12 = s18_d_6.length := rfl
def s18_d_7 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 12) (nx := s18_x_6) (decHints s18_P 16 [14754851001660523491,30500507793372372]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 8 := lowSearch s18_B s18_l_7 (by decide +kernel)

def s19_T : Nat := 15625477333024561368
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide)) (by decide +kernel)
def s19_PM : List Nat := [8,16,128]
def s19_QM : List Nat := [2,4,32]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 7 3 3 8 73 511 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelN true s19_T 2 s19_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 3 := lowSearch s19_B s19_l_2 (by decide +kernel)

def s20_T : Nat := 3873154779190408640
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (14757395258967641292,4,[0,3,2],false) := mkSlice (w := 2) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s20_B s19_B s19_L (by decide +kernel)
def s20_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,3,2],false),(14757395258967641292,4,[0,3,2],false),(18374966859414961920,3,[2,1,0],true)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[(0,0,2),(0,1,2)]),(1,[(0,0,2)]),(2,[]),(1,[]),(0,[]),(1,[(0,1,2)]),(3,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[6,7,8,10,13],[0,1,2,3,4,5,9,11,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [64,128,256,1024,8192]
def s20_QM : List Nat := [1,2,4,8,16,32,512,2048,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 8 8 1023 5 10 1024 1100586419201 1125899906842623 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[5,3,0,2,4,8,9,10,7,1,6]]
def s20_d_3 : List (List Nat) := [[w0,w45,w73,w6],[w128,w0,w45,w6],[w0,w142,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 3 [658]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 3 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w0,w45,w2,w6],[w0,w1,w73,w2,w6],[w128,w0,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 3) (nx := s20_x_3) (decHints s20_P 22 [11549007437057176355,6755333]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 3 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 3) (nx := s20_x_4) (decHints s20_P 14 [9828509500986901472,7]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 8617769383698659224
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (17361641481138401520,6,[3,0,1],true) := mkSlice (w := 4) s21_B s16_B s16_L (by decide +kernel)
def s21_Z : List SliceD := [(17361641481138401520,6,[3,0,1],true)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[3,4,7,9,10,13],[0,1,2,5,6,11])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,16,128,512,1024,8192]
def s21_QM : List Nat := [1,2,4,32,64,2048]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 63 6 6 64 1090785345 68719476735 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_6 : List (List Nat) := [[w0,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [53216]) s21_cfg (LevelN_nil true s21_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T : Nat := 8466650203439469952
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s22_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (17294086455919964160,6,[4,0,1],true) := mkSlice (w := 12) s22_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (18374966859414961920,8,[4,2,1,0],true) := mkSlice (w := 8) s22_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (225176545447116,4,[3,0,2],false) := mkSlice (w := 2) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (12297829382473034410,6,[3,1,2,4],false) := mkSlice (w := 1) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (280375465148160,4,[1,2,0],true) := mkSlice (w := 8) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_8 : SliceProp true s22_R s22_T (17361641481138401520,7,[0,1,3,4],false) := mkSlice (w := 4) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_9 : SliceProp true s22_R s22_T (14699973487531969536,4,[4,2,0],true) := mkSlice (w := 10) s22_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_10 : SliceProp true s22_R s22_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_11 : SliceProp true s22_R s22_T (264913582878960,4,[3,0,1],false) := mkSlice (w := 4) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_12 : SliceProp true s22_R s22_T (14757395258967641292,7,[0,3,2,4],false) := mkSlice (w := 2) s22_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_13 : SliceProp true s22_R s22_T (12249977906276641280,4,[1,4,2],false) := mkSlice (w := 9) s22_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_14 : SliceProp true s22_R s22_T (57421771435671756,4,[0,2,4],false) := mkSlice (w := 2) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_15 : SliceProp true s22_R s22_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_16 : SliceProp true s22_R s22_T (9838263505978427528,4,[3,4,2],false) := mkSlice (w := 3) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_17 : SliceProp true s22_R s22_T (12297641735351828480,3,[2,1,3],true) := mkSlice (w := 17) s22_B s19_B s19_L (by decide +kernel)
def s22_Z : List SliceD := [(47851476196393130,4,[1,2,4],false),(71777214294589695,5,[0,1,2,4],false),(67555025218437360,4,[0,1,4],false),(17294086455919964160,6,[4,0,1],true),(18374966859414961920,8,[4,2,1,0],true),(225176545447116,4,[3,0,2],false),(12297829382473034410,6,[3,1,2,4],false),(280375465148160,4,[1,2,0],true),(17361641481138401520,7,[0,1,3,4],false),(14699973487531969536,4,[4,2,0],true),(868082074056920076,3,[0,3,4],false),(264913582878960,4,[3,0,1],false),(14757395258967641292,7,[0,3,2,4],false),(12249977906276641280,4,[1,4,2],false),(57421771435671756,4,[0,2,4],false),(217020518514230019,3,[0,3,4],false),(9838263505978427528,4,[3,4,2],false),(12297641735351828480,3,[2,1,3],true)]
set_option maxRecDepth 16384 in
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_17
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[(0,1,2)]),(2,[(0,0,1)]),(3,[(1,0,2),(2,1,2)]),(4,[(0,1,2),(0,1,3)]),(3,[(1,0,1),(0,0,1)]),(5,[(1,0,2)]),(6,[(2,0,2),(0,1,2)]),(7,[(0,0,1)]),(8,[(3,0,2),(1,4,1)]),(9,[]),(10,[]),(3,[(3,0,1),(0,1,2)]),(3,[(1,0,2),(0,3,1)]),(8,[(3,0,2)]),(3,[(1,0,2),(0,1,2)]),(3,[(3,0,2),(0,1,2)]),(11,[(2,0,1)]),(12,[(1,1,2)]),(3,[(2,1,2),(3,0,2)]),(3,[(3,1,2),(2,1,2)]),(6,[(1,0,2),(0,1,2)]),(3,[(2,1,2),(1,3,0)]),(13,[(0,1,2),(0,0,2)]),(3,[(3,0,1),(3,1,2)]),(14,[(0,0,1)]),(3,[(3,0,2),(1,0,2)]),(15,[]),(3,[(3,0,1),(2,3,2)]),(16,[(2,0,2)]),(4,[(0,1,2)]),(12,[(2,1,2)]),(8,[(3,0,2),(0,0,1)]),(12,[]),(8,[]),(12,[(0,0,2)]),(12,[(2,0,2),(1,1,2)]),(5,[]),(4,[]),(17,[]),(16,[(0,0,1)]),(6,[(0,1,2)]),(3,[(0,1,2),(1,1,2)]),(12,[(2,1,2),(2,0,2)]),(3,[(0,1,2),(2,1,2)]),(12,[(2,1,2),(1,0,2)]),(8,[(3,0,2),(3,0,1)]),(6,[(0,2,3),(0,1,2)]),(3,[(3,1,2),(1,3,0)]),(12,[(0,0,2),(1,4,3)]),(12,[(0,0,2),(1,2,3)]),(3,[(2,1,2)]),(6,[(3,2,3),(0,1,2)]),(3,[(3,0,1)]),(3,[(0,0,1)]),(8,[(3,0,2),(1,0,3)]),(5,[(2,0,2)]),(12,[(2,0,3),(1,1,2)]),(14,[]),(12,[(1,1,2),(1,0,1)]),(12,[(1,2,3),(1,1,2)]),(12,[(1,2,3),(2,1,2)]),(8,[(3,0,2),(1,1,3)]),(12,[(2,2,3),(1,1,2)]),(12,[(3,2,3),(2,1,2)]),(11,[]),(8,[(1,0,3),(3,0,1)]),(3,[(2,0,1),(1,3,2)]),(12,[(2,0,2),(1,2,3)]),(3,[(1,1,2)]),(2,[]),(8,[(3,1,2),(1,4,0)]),(3,[(3,1,2)]),(3,[(1,0,2),(2,3,1)]),(5,[(2,0,1)]),(3,[(1,0,1),(0,3,2)]),(3,[(1,0,1),(2,3,2)]),(16,[]),(3,[(1,0,1)]),(3,[(3,0,1),(0,3,2)]),(3,[(3,0,1),(3,3,2)]),(12,[(2,0,3),(1,4,2)]),(8,[(0,0,1),(2,4,3)]),(0,[]),(6,[(0,1,2),(3,0,3)]),(3,[(2,0,1),(3,3,2)]),(13,[(0,0,2)]),(14,[(2,0,1)]),(12,[(2,2,3),(2,0,2)]),(11,[(2,0,2)]),(12,[(0,0,2),(3,4,1)]),(3,[(0,1,2)]),(12,[(2,1,2),(0,0,2)]),(3,[(0,1,2),(3,1,2)]),(3,[(1,1,2),(2,3,0)]),(3,[(3,0,2)]),(3,[(1,0,2)]),(3,[(2,0,2),(3,3,1)]),(3,[(3,0,1),(1,3,2)]),(3,[(0,1,2),(1,3,0)]),(8,[(0,0,1),(1,4,3)]),(8,[(2,1,3),(3,4,0)]),(12,[(2,0,3)]),(12,[(1,2,3)]),(12,[(2,2,3),(3,4,0)]),(8,[(3,0,1),(2,4,3)]),(7,[]),(8,[(2,0,3),(1,0,3)]),(3,[(3,0,1),(1,0,1)]),(8,[(1,0,3)]),(3,[(2,0,1)]),(6,[(0,2,3)]),(6,[(1,0,2)]),(6,[(3,2,3)]),(8,[(1,1,3)]),(3,[(0,0,2)]),(12,[(3,2,3)]),(3,[(2,0,2)]),(3,[(0,0,2),(3,3,1)]),(3,[(3,0,2),(3,3,1)]),(3,[(0,0,1),(1,3,2)]),(4,[(3,0,3),(3,4,2)]),(12,[(2,0,2),(2,4,3)]),(12,[(2,0,3),(2,1,2)]),(12,[(2,0,2),(1,4,3)]),(8,[(3,1,2)]),(12,[(1,2,3),(0,4,0)]),(3,[(3,0,2),(2,0,2)]),(12,[(1,0,2)]),(12,[(2,0,2)]),(4,[(0,1,2),(0,0,1)]),(4,[(0,0,2),(0,4,3)]),(4,[(3,0,2),(0,4,3)]),(6,[]),(4,[(0,2,3),(0,0,3)]),(4,[(0,2,3),(3,0,3)]),(4,[(3,0,2),(0,2,3)]),(12,[(2,2,3)]),(4,[(3,0,1),(0,1,3)]),(4,[(0,0,3),(3,4,2)]),(4,[(3,0,3)]),(4,[(0,0,2),(3,4,3)]),(4,[(3,0,2),(3,4,3)]),(4,[(0,0,1)]),(8,[(2,2,3)]),(4,[(0,2,3)]),(4,[(2,2,3)]),(4,[(0,1,3)]),(4,[(2,1,3)]),(4,[(0,0,3)]),(4,[(1,0,3)]),(4,[(2,0,3)]),(4,[(2,1,2)]),(4,[(0,0,2)]),(4,[(3,0,2)]),(4,[(3,0,1)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[7,8,10,12,15,16,17,18,19,20,21,22,24,26,28,29,30],[0,1,2,3,4,5,6,9,11,13,14,23,25,27,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [128,256,1024,4096,32768,65536,131072,262144,524288,1048576,2097152,4194304,16777216,67108864,268435456,536870912,1073741824]
def s22_QM : List Nat := [1,2,4,8,16,32,64,512,2048,8192,16384,8388608,33554432,134217728,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 156 156 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[11,41,65,0,17,6,33,34,37,8,1,12,27,53,70,35],[77,30,51,7,4,91,38,16,39,54,31,83,3,15,14,95],[58,102,57,133,32,72,29,25,56,115,47,5,55,80,28,10],[89,109,46,36,49,69,96,78,82,20,103,110,90,74,19,52],[114,2,43,44,18,117,13,42,60,79,48,85,101,137,22,106],[129,166,98,160,40,61,81,111,159,50,75,168,45,64,169,100],[26,163,203,118,125,130,156,161,170,233,93,140,157,167,204,67],[116,147,158,164,165,171,172,176,188,189,205,92,99,181,201,202],[211,214,225,227,230,241,242,263,264,271,275,291,296,306,94,97],[119,162,177,178,191,192,199,212,215,216,217,218,222,223,226,228],[231,234,235,239,245,248,252,260,261,265,268,269,276,282,284,287],[288,292,294,297,302,303,323,333,349,371,121,145,174,175,185,186],[187,190,193,196,197,200,207,208,210,220,221,224,229,237,243,244],[246,249,250,256,266,273,279,289,290,301,309,311,312,324,326,327],[332,361,362,363,372,380,385,389,402,104,128,9,173,179,180,182],[183,184,194,195,198,206,209,213,219,232,236,238,240,247,254,257],[259,262,267,270,272,274,277,280,281,293,295]]
def s22_d_2 : List (List Nat) := [[w143,w144,w145]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_2 : LevelN true s22_T 2 s22_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [3]) s22_cfg (LevelN_nil true s22_T 1) rfl rfl (by decide +kernel)
def s22_x_2 := toC16 s22_d_2
theorem s22_n_2 : 1 = s22_d_2.length := rfl
def s22_d_3_0 : List (List Nat) := [[w143,w0,w146,w145],[w0,w147,w148,w19],[w59,w149,w147,w19],[w23,w59,w150,w149],[w59,w151,w32,w19],[w59,w152,w153,w19],[w59,w152,w31,w19],[w154,w150,w60,w155]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3_0 : LevelN true s22_T 3 s22_d_3_0 := levelStep_fast (nl := 1) (nx := s22_x_2) (decHints s22_P 3 [242426]) s22_cfg s22_l_2 s22_n_2 rfl (by decide +kernel)
def s22_d_3_1 : List (List Nat) := [[w154,w150,w60,w156],[w157,w0,w19,w158],[w150,w0,w159,w2],[w59,w97,w156,w160],[w59,w161,w160,w155],[w162,w59,w163,w19],[w154,w97,w45,w156],[w154,w161,w45,w155]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3_1 : LevelN true s22_T 3 s22_d_3_1 := levelStep_fast (nl := 1) (nx := s22_x_2) (decHints s22_P 2 [24819]) s22_cfg s22_l_2 s22_n_2 rfl (by decide +kernel)
def s22_d_3 : List (List Nat) := (s22_d_3_0 ++ s22_d_3_1)
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := (LevelN_append s22_l_3_0 s22_l_3_1)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 16 = s22_d_3.length := rfl
def s22_d_4_0 : List (List Nat) := [[w5,w9,w164,w6,w19],[w149,w165,w0,w45,w19],[w120,w0,w45,w19,w166],[w120,w60,w0,w19,w158],[w150,w149,w60,w0,w19],[w120,w0,w45,w145,w167],[w120,w168,w0,w2,w145],[w120,w149,w0,w45,w145]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_0 : LevelN true s22_T 4 s22_d_4_0 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 5 [54112707]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_1 : List (List Nat) := [[w120,w169,w0,w45,w167],[w120,w170,w0,w45,w167],[w23,w120,w0,w45,w167],[w0,w45,w146,w19,w167],[w171,w0,w45,w19,w167],[w120,w0,w45,w19,w172],[w173,w120,w0,w45,w19],[w120,w32,w0,w148,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_1 : LevelN true s22_T 4 s22_d_4_1 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 6 [40143002381]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_2 : List (List Nat) := [[w23,w120,w149,w0,w45],[w120,w0,w45,w148,w19],[w144,w32,w45,w146,w19],[w32,w0,w146,w19,w158],[w171,w59,w32,w19],[w59,w120,w32,w19,w158],[w120,w152,w0,w45,w19],[w120,w0,w174,w45,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_2 : LevelN true s22_T 4 s22_d_4_2 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 13 [10030364450987491161,139]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_3 : List (List Nat) := [[w0,w45,w146,w19,w145],[w120,w0,w175,w45,w145],[w143,w120,w0,w45,w145],[w120,w0,w45,w19,w176],[w177,w120,w0,w45,w19],[w120,w0,w45,w178,w19],[w143,w120,w169,w0,w45],[w120,w0,w45,w179,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_3 : LevelN true s22_T 4 s22_d_4_3 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 18 [12752839177102110475,24112888421190555]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_4 : List (List Nat) := [[w120,w0,w45,w164,w19],[w180,w120,w0,w45,w19],[w181,w120,w0,w45,w19],[w120,w182,w0,w45,w19],[w120,w144,w45,w146,w19],[w120,w0,w146,w19,w158],[w143,w120,w0,w146,w19],[w183,w120,w0,w45,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_4 : LevelN true s22_T 4 s22_d_4_4 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 15 [11730251621420038733,213234426]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_5 : List (List Nat) := [[w120,w0,w45,w19,w184],[w120,w185,w0,w19,w158],[w120,w0,w45,w19,w186],[w59,w120,w0,w19,w158],[w143,w59,w120,w0,w19],[w120,w0,w45,w187,w19],[w0,w45,w187,w19],[w188,w120,w0,w45,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_5 : LevelN true s22_T 4 s22_d_4_5 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 8 [79959666953029]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_6 : List (List Nat) := [[w120,w189,w0,w45,w19],[w120,w163,w0,w45,w19],[w120,w190,w0,w45,w19],[w190,w0,w45,w19],[w120,w191,w0,w45,w19],[w120,w192,w0,w45,w19],[w120,w193,w0,w45,w19],[w59,w150,w194,w0,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_6 : LevelN true s22_T 4 s22_d_4_6 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 5 [222345869583]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_7 : List (List Nat) := [[w150,w194,w0,w45,w155],[w173,w32,w67,w6,w19],[w59,w150,w32,w19,w167],[w59,w32,w6,w19,w172],[w150,w173,w32,w0,w19],[w59,w32,w148,w6,w19],[w150,w32,w0,w148,w19],[w152,w0,w148,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_7 : LevelN true s22_T 4 s22_d_4_7 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 2 [5114]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_8 : List (List Nat) := [[w59,w150,w149,w32,w19],[w149,w0,w147,w45,w19],[w23,w149,w0,w45,w195],[w23,w59,w149,w45,w6],[w23,w150,w149,w0,w45],[w59,w150,w149,w0,w19],[w59,w32,w179,w6,w19],[w59,w150,w32,w170,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_8 : LevelN true s22_T 4 s22_d_4_8 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 7 [14780763361898657599,53745]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_9 : List (List Nat) := [[w59,w32,w45,w195,w19],[w32,w0,w45,w196,w19],[w59,w32,w164,w6,w19],[w23,w59,w150,w32,w19],[w151,w32,w0,w45,w19],[w197,w59,w150,w32,w19],[w59,w150,w32,w19,w186],[w59,w32,w6,w186,w158]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_9 : LevelN true s22_T 4 s22_d_4_9 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 9 [2255689824679883571,8]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_10 : List (List Nat) := [[w59,w32,w45,w198,w19],[w180,w59,w150,w32,w19],[w59,w150,w32,w199,w19],[w59,w32,w199,w6,w158],[w200,w59,w32,w45,w19],[w59,w150,w32,w19,w158],[w59,w150,w201,w32,w19],[w59,w150,w32,w147,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_10 : LevelN true s22_T 4 s22_d_4_10 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 12 [3584921588666741187,3]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_11 : List (List Nat) := [[w59,w32,w147,w19],[w59,w150,w32,w19,w155],[w59,w150,w32,w156,w19],[w59,w152,w45,w6,w19],[w59,w202,w6,w19,w158],[w59,w152,w32,w6,w19],[w59,w152,w6,w19,w158],[w59,w203,w32,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_11 : LevelN true s22_T 4 s22_d_4_11 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 8 [3419340668450955245,26108]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_12 : List (List Nat) := [[w59,w32,w204,w19],[w150,w205,w0,w45,w19],[w150,w32,w206,w45,w19],[w150,w0,w45,w207,w19],[w208,w150,w32,w45,w19],[w150,w152,w0,w45,w19],[w209,w0,w45,w19,w158],[w210,w0,w45,w179,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_12 : LevelN true s22_T 4 s22_d_4_12 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 6 [1436608688]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_13 : List (List Nat) := [[w150,w211,w0,w160,w19],[w211,w0,w160,w6,w158],[w212,w0,w45,w19,w158],[w0,w45,w213,w195,w19],[w214,w0,w45,w195,w19],[w0,w215,w2,w196,w19],[w55,w215,w2,w195,w19],[w216,w215,w2,w195,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_13 : LevelN true s22_T 4 s22_d_4_13 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 2 [83]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_14 : List (List Nat) := [[w0,w215,w217,w195,w19],[w0,w1,w24,w196,w19],[w0,w45,w24,w196,w19],[w218,w0,w45,w24,w19],[w0,w45,w24,w198,w19],[w151,w0,w45,w24,w19],[w59,w150,w0,w24,w19],[w150,w0,w45,w24,w155]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_14 : LevelN true s22_T 4 s22_d_4_14 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 1 [10]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_15 : List (List Nat) := [[w150,w0,w45,w156,w24],[w219,w0,w45,w195,w19],[w23,w55,w45,w195,w19],[w0,w164,w2,w196,w19],[w163,w45,w2,w195,w19],[w0,w220,w2,w196,w19],[w0,w45,w221,w195,w19],[w219,w55,w2,w195,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_15 : LevelN true s22_T 4 s22_d_4_15 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 2 [164]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_16 : List (List Nat) := [[w222,w1,w2,w196,w19],[w222,w45,w2,w196,w19],[w0,w45,w217,w196,w19],[w0,w45,w160,w196,w19],[w0,w45,w160,w195,w158],[w69,w151,w0,w45,w19],[w0,w223,w2,w6,w19],[w163,w164,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_16 : LevelN true s22_T 4 s22_d_4_16 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 3 [204707]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_17 : List (List Nat) := [[w0,w164,w2,w6,w186],[w5,w60,w164,w6,w19],[w0,w164,w160,w6,w158],[w224,w0,w45,w164,w19],[w163,w45,w2,w198,w19],[w180,w224,w0,w45,w19],[w151,w60,w0,w2,w19],[w59,w151,w0,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_17 : LevelN true s22_T 4 s22_d_4_17 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 6 [558245848275]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_18 : List (List Nat) := [[w225,w151,w0,w45,w19],[w151,w0,w45,w160,w19],[w59,w226,w150,w0,w19],[w59,w150,w0,w227,w19],[w0,w1,w159,w2,w6],[w228,w150,w0,w45,w19],[w181,w0,w45,w229,w19],[w165,w230,w0,w45,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_18 : LevelN true s22_T 4 s22_d_4_18 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 1 [3]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_19 : List (List Nat) := [[w230,w0,w45,w6,w166],[w150,w60,w230,w0,w19],[w150,w231,w0,w232,w19],[w154,w165,w0,w45,w19],[w224,w0,w45,w19,w166],[w154,w0,w45,w6,w166],[w233,w0,w45,w6,w166],[w234,w0,w45,w19,w166]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_19 : LevelN true s22_T 4 s22_d_4_19 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 2 [179]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_20 : List (List Nat) := [[w235,w236,w45,w6,w19],[w235,w236,w60,w6,w19],[w237,w60,w6,w19],[w150,w60,w206,w2,w19],[w150,w60,w0,w160,w155],[w208,w150,w60,w2,w19],[w150,w60,w0,w156,w160],[w154,w150,w60,w0,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_20 : LevelN true s22_T 4 s22_d_4_20 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 14 [1215814729119838976,253316550007939319]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_21 : List (List Nat) := [[w154,w150,w60,w19],[w238,w0,w239,w6,w19],[w154,w60,w6,w19,w158],[w224,w60,w0,w19,w158],[w240,w60,w6,w19,w158],[w162,w60,w0,w19,w158],[w154,w60,w241,w6,w19],[w237,w150,w0,w45,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_21 : LevelN true s22_T 4 s22_d_4_21 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 14 [9508839374928674867,155161856]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_22 : List (List Nat) := [[w203,w0,w2,w6,w158],[w242,w0,w67,w2,w6],[w237,w0,w45,w6,w158],[w237,w201,w0,w45,w6],[w0,w45,w243,w244,w19],[w237,w224,w0,w45,w19],[w59,w150,w193,w2,w19],[w0,w45,w159,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_22 : LevelN true s22_T 4 s22_d_4_22 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 3 [401152]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_23 : List (List Nat) := [[w197,w150,w0,w2,w186],[w59,w150,w0,w245,w19],[w150,w201,w0,w2,w186],[w224,w0,w45,w19,w186],[w246,w0,w45,w19,w186],[w59,w150,w163,w2,w19],[w180,w150,w0,w199,w2],[w247,w59,w150,w0,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_23 : LevelN true s22_T 4 s22_d_4_23 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 4 [26290468383]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_24 : List (List Nat) := [[w247,w59,w0,w6,w158],[w59,w150,w201,w0,w160],[w59,w150,w248,w2,w19],[w59,w97,w156,w2,w19],[w59,w150,w249,w19],[w59,w150,w97,w160,w19],[w59,w161,w2,w19,w155],[w59,w150,w161,w160,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_24 : LevelN true s22_T 4 s22_d_4_24 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 9 [17455777274273002444,193282]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_25 : List (List Nat) := [[w59,w150,w0,w160,w155],[w59,w150,w0,w250,w19],[w59,w251,w150,w0,w19],[w59,w150,w0,w156,w160],[w59,w0,w160,w252,w19],[w162,w59,w0,w160,w19],[w154,w59,w150,w0,w19],[w59,w163,w239,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_25 : LevelN true s22_T 4 s22_d_4_25 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 8 [14337851273064495]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_26 : List (List Nat) := [[w59,w253,w6,w19,w158],[w224,w59,w0,w19,w158],[w162,w59,w0,w19,w158],[w59,w0,w227,w204,w19],[w59,w0,w160,w204,w19],[w143,w224,w59,w0,w19],[w224,w0,w45,w254,w19],[w240,w224,w0,w45,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_26 : LevelN true s22_T 4 s22_d_4_26 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 6 [858977173]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_27 : List (List Nat) := [[w224,w59,w0,w239,w19],[w154,w255,w45,w6,w19],[w208,w97,w45,w2,w19],[w0,w97,w45,w156,w160],[w154,w150,w97,w45,w19],[w256,w150,w0,w45,w19],[w161,w0,w45,w160,w155],[w154,w150,w161,w45,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_27 : LevelN true s22_T 4 s22_d_4_27 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 15 [4183052035332128515,704284717103]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_28 : List (List Nat) := [[w154,w150,w0,w45,w155],[w257,w150,w0,w45,w19],[w154,w150,w0,w45,w156],[w258,w150,w0,w45,w158],[w154,w0,w45,w252,w19],[w154,w162,w0,w45,w19],[w259,w150,w0,w160,w19],[w188,w0,w45,w229,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_28 : LevelN true s22_T 4 s22_d_4_28 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 9 [37151603042526202,3]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_29 : List (List Nat) := [[w260,w45,w2,w6,w19],[w240,w163,w45,w6,w19],[w162,w163,w0,w45,w19],[w209,w163,w0,w45,w19],[w154,w163,w45,w6,w19],[w224,w163,w0,w45,w19],[w261,w0,w45,w6,w158],[w0,w45,w160,w198,w158]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_29 : LevelN true s22_T 4 s22_d_4_29 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 2 [13040]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_30 : List (List Nat) := [[w0,w45,w262,w6,w158],[w180,w162,w0,w45,w19],[w263,w0,w45,w160,w158],[w224,w258,w0,w45,w158],[w162,w0,w45,w155,w158],[w228,w264,w45,w6,w19],[w228,w191,w45,w6,w19],[w265,w191,w0,w45,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_30 : LevelN true s22_T 4 s22_d_4_30 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 5 [2771360333]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_31 : List (List Nat) := [[w154,w191,w45,w6,w19],[w224,w191,w0,w45,w19],[w228,w0,w45,w204,w19],[w154,w0,w45,w204,w19],[w266,w267,w0,w45,w19],[w224,w0,w45,w241,w19],[w154,w0,w45,w268,w19],[w240,w0,w220,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_31 : LevelN true s22_T 4 s22_d_4_31 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 4 [64]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_32 : List (List Nat) := [[w154,w269,w0,w45,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_32 : LevelN true s22_T 4 s22_d_4_32 := levelStep_fast (nl := 16) (nx := s22_x_3) (decHints s22_P 1 [0]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s22_d_4 : List (List Nat) := (((((s22_d_4_0 ++ s22_d_4_1) ++ (s22_d_4_2 ++ s22_d_4_3)) ++ ((s22_d_4_4 ++ s22_d_4_5) ++ (s22_d_4_6 ++ s22_d_4_7))) ++ (((s22_d_4_8 ++ s22_d_4_9) ++ (s22_d_4_10 ++ s22_d_4_11)) ++ ((s22_d_4_12 ++ s22_d_4_13) ++ (s22_d_4_14 ++ s22_d_4_15)))) ++ ((((s22_d_4_16 ++ s22_d_4_17) ++ (s22_d_4_18 ++ s22_d_4_19)) ++ ((s22_d_4_20 ++ s22_d_4_21) ++ (s22_d_4_22 ++ s22_d_4_23))) ++ (((s22_d_4_24 ++ s22_d_4_25) ++ (s22_d_4_26 ++ s22_d_4_27)) ++ ((s22_d_4_28 ++ s22_d_4_29) ++ (s22_d_4_30 ++ (s22_d_4_31 ++ s22_d_4_32))))))
set_option maxRecDepth 16384 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s22_l_4_0 s22_l_4_1) (LevelN_append s22_l_4_2 s22_l_4_3)) (LevelN_append (LevelN_append s22_l_4_4 s22_l_4_5) (LevelN_append s22_l_4_6 s22_l_4_7))) (LevelN_append (LevelN_append (LevelN_append s22_l_4_8 s22_l_4_9) (LevelN_append s22_l_4_10 s22_l_4_11)) (LevelN_append (LevelN_append s22_l_4_12 s22_l_4_13) (LevelN_append s22_l_4_14 s22_l_4_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s22_l_4_16 s22_l_4_17) (LevelN_append s22_l_4_18 s22_l_4_19)) (LevelN_append (LevelN_append s22_l_4_20 s22_l_4_21) (LevelN_append s22_l_4_22 s22_l_4_23))) (LevelN_append (LevelN_append (LevelN_append s22_l_4_24 s22_l_4_25) (LevelN_append s22_l_4_26 s22_l_4_27)) (LevelN_append (LevelN_append s22_l_4_28 s22_l_4_29) (LevelN_append s22_l_4_30 (LevelN_append s22_l_4_31 s22_l_4_32))))))
def s22_x_4 := toC16 s22_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_n_4 : 257 = s22_d_4.length := by decide +kernel
def s22_d_5_0 : List (List Nat) := [[w59,w165,w0,w1,w2,w19],[w165,w0,w1,w2,w19,w166],[w165,w270,w0,w1,w2,w19],[w60,w0,w1,w2,w195,w19],[w59,w231,w45,w6,w19],[w150,w231,w0,w45,w19],[w231,w0,w45,w6,w19,w158],[w201,w231,w0,w45,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_0 : LevelN true s22_T 5 s22_d_5_0 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 34 [1108150201326088627,12685339385356066822,846686629768400831,123914688]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_1 : List (List Nat) := [[w271,w9,w22,w2,w6,w19],[w150,w0,w45,w2,w19,w272],[w0,w45,w273,w6,w19],[w9,w22,w215,w2,w6,w19],[w0,w45,w213,w6,w19],[w120,w9,w0,w45,w19],[w9,w0,w215,w2,w274,w19],[w9,w0,w215,w2,w195,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_1 : LevelN true s22_T 5 s22_d_5_1 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 49 [11532030236292745984,3731085644020582266,10055140183957517116,1984752335498984508,711611]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_2 : List (List Nat) := [[w9,w0,w45,w2,w195,w19],[w9,w0,w164,w2,w6,w19],[w201,w9,w67,w2,w6,w19],[w59,w150,w9,w0,w2,w19],[w59,w150,w9,w2,w19],[w59,w9,w2,w6,w19,w158],[w150,w9,w0,w2,w19,w158],[w150,w201,w9,w0,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_2 : LevelN true s22_T 5 s22_d_5_2 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 37 [13903653223596790259,18100871865361510651,3711246292583772411,832463281674027248,3067]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_3 : List (List Nat) := [[w154,w9,w0,w45,w6,w19],[w154,w9,w45,w6,w19],[w224,w9,w0,w45,w19],[w60,w0,w2,w6,w19,w275],[w0,w93,w45,w6,w19,w275],[w276,w0,w93,w45,w6,w19],[w59,w93,w45,w6,w19],[w150,w0,w93,w45,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_3 : LevelN true s22_T 5 s22_d_5_3 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 69 [5765514419052635798,10444748738802069685,12923225383771321339,11758902136322643281,12712254579402277739,2319]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_4 : List (List Nat) := [[w0,w93,w45,w6,w19,w158],[w201,w0,w93,w45,w6,w19],[w150,w0,w45,w2,w19,w277],[w0,w45,w278,w6,w19,w277],[w0,w45,w278,w6,w19],[w0,w279,w45,w2,w6,w19],[w280,w0,w45,w2,w6,w19],[w0,w45,w281,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_4 : LevelN true s22_T 5 s22_d_5_4 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 37 [12753076150506782027,525645353557427808,8622735158256864007]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_5 : List (List Nat) := [[w154,w10,w45,w6,w19],[w165,w0,w1,w2,w19,w167],[w149,w165,w0,w1,w2,w19],[w165,w32,w0,w45,w19],[w120,w0,w1,w2,w19,w166],[w32,w0,w45,w6,w19,w166],[w120,w60,w0,w45,w19],[w149,w60,w0,w45,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_5 : LevelN true s22_T 5 s22_d_5_5 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 65 [1005798066555531008,13446518404428077953,4539631764694579641,15002980228156092417,1047932337688120116,15130037061534381040,2285970470861264]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_6 : List (List Nat) := [[w150,w60,w32,w0,w19],[w60,w32,w0,w6,w19,w158],[w61,w120,w0,w45,w19],[w61,w149,w0,w45,w6,w19],[w61,w0,w1,w2,w195,w19],[w120,w0,w1,w2,w145,w167],[w120,w149,w0,w1,w2,w145],[w120,w32,w0,w45,w19,w145]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_6 : LevelN true s22_T 5 s22_d_5_6 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 57 [12898312874940891139,11821898383245640455,13309202019425885083,16176222882790683593,7130154758336087217,11189668929048920820]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_7 : List (List Nat) := [[w282,w120,w32,w0,w1,w145],[w120,w169,w0,w1,w2,w167],[w120,w32,w169,w0,w45,w19],[w282,w120,w32,w169,w0,w1],[w120,w194,w0,w45,w19],[w120,w32,w0,w45,w19,w167],[w120,w170,w0,w1,w2,w167],[w23,w120,w0,w1,w2,w167]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_7 : LevelN true s22_T 5 s22_d_5_7 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 30 [17992050955381588931,12817292132880069763,2277428965671185922,6]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_8 : List (List Nat) := [[w120,w0,w45,w1,w19,w167],[w120,w0,w45,w19,w167],[w283,w120,w0,w45,w19],[w120,w149,w32,w0,w45,w19],[w120,w168,w0,w2,w19],[w23,w120,w149,w0,w1,w2],[w120,w149,w0,w45,w1,w19],[w120,w149,w0,w45,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_8 : LevelN true s22_T 5 s22_d_5_8 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 78 [18171746260925657115,4351032766606457475,15202097558975102091,10376806877036982272,10023682769625431837,12683416055679550603,4343211514090134433,10035176606810278795,3019112587]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_9 : List (List Nat) := [[w120,w32,w170,w0,w45,w19],[w23,w120,w32,w0,w45,w19],[w120,w32,w0,w1,w19,w158],[w120,w32,w0,w45,w146,w19],[w32,w0,w45,w146,w19],[w171,w32,w0,w45,w19],[w120,w0,w45,w284,w19],[w120,w32,w45,w67,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_9 : LevelN true s22_T 5 s22_d_5_9 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 113 [13852205253710840768,15261889570017313731,12725918224042888180,10443848356411849161,4159372846192132110,12794445080612303003,13778959885449246903,3389169483012309808,10444907396605926400,1048090740383070479,39191592070515611,1047993666913710832,2332547248]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_10 : List (List Nat) := [[w59,w120,w32,w0,w45,w19],[w59,w120,w32,w45,w19],[w120,w32,w0,w45,w19,w158],[w201,w120,w32,w0,w45,w19],[w120,w0,w45,w19,w145],[w120,w169,w0,w45,w19],[w120,w170,w0,w45,w1,w19],[w120,w170,w0,w45,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_10 : LevelN true s22_T 5 s22_d_5_10 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 103 [13382650474468520896,218618218574185417,2949987467038559295,17327028228336848159,3793190474789553195,13764336526680103731,11865395350508846853,4224450731993439034,3729891003059179331,2200857622939912373,2228]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_11 : List (List Nat) := [[w23,w120,w0,w45,w1,w19],[w23,w120,w0,w45,w19],[w59,w120,w0,w45,w1,w19],[w120,w0,w45,w1,w19,w158],[w201,w120,w0,w45,w1,w19],[w120,w0,w45,w285,w19],[w28,w120,w0,w45,w19],[w120,w0,w45,w146,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_11 : LevelN true s22_T 5 s22_d_5_11 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 118 [3716476577601663945,12746309817559432252,10032910061257869496,13957136329265069195,1088538226915818499,10343436132361744313,14555706235941554358,4326093970005009861,1971552972419629116,209993503999916571,14582430423922483339,17838662164573534649,312448119931]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_12 : List (List Nat) := [[w120,w185,w0,w45,w19],[w59,w120,w0,w45,w19],[w120,w0,w175,w45,w19],[w120,w0,w45,w19,w158],[w143,w120,w0,w45,w19],[w201,w120,w0,w45,w19],[w181,w120,w0,w1,w2,w19],[w120,w182,w0,w1,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_12 : LevelN true s22_T 5 s22_d_5_12 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 137 [11212589279764614922,10343514078478077579,17586146468711578633,16769391478161948571,5731860748344134400,2661627976922451715,289356313491639044,11023158020402018544,4590853705631947770,19210944385382591,628445711719723147,18316384875819535243,5257036675846893691,13016735506497579248,17654360188374284472,164886197846050]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_13 : List (List Nat) := [[w286,w32,w0,w45,w19],[w287,w0,w1,w2,w6,w167],[w287,w0,w1,w2,w6],[w286,w0,w45,w19],[w59,w194,w0,w45,w6,w19],[w150,w194,w0,w45,w19],[w32,w170,w0,w45,w6,w167],[w23,w32,w0,w45,w6,w167]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_13 : LevelN true s22_T 5 s22_d_5_13 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 64 [3458820630684277562,12182024382034485984,15443001809299517518,6848181320222193880,17676357025697804444,2518644115]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_14 : List (List Nat) := [[w150,w32,w0,w1,w19,w167],[w0,w45,w284,w6,w19,w167],[w32,w45,w67,w6,w19,w167],[w59,w32,w45,w6,w19,w167],[w150,w32,w0,w45,w19,w167],[w32,w0,w45,w6,w19,w172],[w173,w32,w0,w45,w6,w19],[w32,w0,w45,w288,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_14 : LevelN true s22_T 5 s22_d_5_14 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 44 [1315296630227144731,5733134128843652287,6257175603418390278,13402766255400669941,56076176959929]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_15 : List (List Nat) := [[w23,w149,w32,w0,w45,w6],[w150,w149,w32,w0,w1,w19],[w32,w0,w45,w148,w6,w19],[w32,w0,w148,w6,w19],[w149,w32,w45,w67,w6,w19],[w59,w149,w32,w45,w6,w19],[w150,w149,w32,w0,w45,w19],[w23,w149,w0,w1,w2,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_15 : LevelN true s22_T 5 s22_d_5_15 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 40 [1144468592810213264,17600056287437262701,11066540398450000902,2260618168663104063,585186957030129295,1506959]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_16 : List (List Nat) := [[w23,w149,w0,w45,w6],[w59,w149,w0,w45,w6,w19],[w150,w149,w0,w45,w19],[w32,w0,w45,w179,w6,w19],[w59,w32,w170,w45,w6,w19],[w150,w32,w170,w0,w45,w19],[w32,w0,w1,w24,w195,w19],[w23,w32,w0,w45,w195,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_16 : LevelN true s22_T 5 s22_d_5_16 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 56 [8016681739757115900,17600312655593119634,2276482430689300262,12727057439710513562,17309286184108226516,3101757828058090372,385063748]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_17 : List (List Nat) := [[w32,w0,w45,w1,w195,w19],[w32,w0,w45,w195,w19],[w32,w0,w164,w1,w6,w19],[w32,w0,w45,w164,w6,w19],[w180,w32,w0,w45,w6,w19],[w23,w59,w32,w45,w6,w19],[w23,w150,w32,w0,w45,w19],[w201,w32,w1,w67,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_17 : LevelN true s22_T 5 s22_d_5_17 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 53 [4326741821413903555,1869912162771944394,11176051722084742003,10732571472277752691,4521428150152262080,3049422652485755]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_18 : List (List Nat) := [[w59,w150,w32,w0,w1,w19],[w59,w150,w32,w1,w19],[w59,w32,w1,w6,w19,w158],[w150,w32,w0,w1,w19,w158],[w150,w201,w32,w0,w1,w19],[w152,w0,w45,w1,w6,w19],[w289,w0,w45,w6,w19],[w181,w32,w0,w45,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_18 : LevelN true s22_T 5 s22_d_5_18 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 50 [11183335083626509059,16175522692918673856,8897707420195422641,17293935449444082694,104]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_19 : List (List Nat) := [[w32,w182,w0,w45,w6,w19],[w59,w32,w284,w6,w19],[w150,w32,w45,w67,w19],[w32,w45,w67,w6,w19,w158],[w201,w32,w45,w67,w6,w19],[w32,w0,w45,w6,w19,w186],[w59,w150,w32,w0,w45,w19],[w59,w150,w32,w0,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_19 : LevelN true s22_T 5 s22_d_5_19 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 62 [18176302559786524528,3472275531805425877,18086748294914044027,556680195335731379,4087213822546477059,17547421968241990686,854]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_20 : List (List Nat) := [[w59,w32,w0,w6,w19,w158],[w143,w59,w32,w0,w6,w19],[w197,w59,w32,w45,w6,w19],[w59,w32,w45,w6,w19,w186],[w180,w59,w32,w45,w6,w19],[w59,w32,w45,w199,w6,w19],[w59,w150,w32,w45,w19],[w59,w150,w32,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_20 : LevelN true s22_T 5 s22_d_5_20 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 66 [18054705374190853906,126126556803116854,932265601201719631,13681442713356399,8879777995988795840,11486147377501504284,882481910464384242,16785026794673903347]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_21 : List (List Nat) := [[w59,w32,w45,w6,w19,w158],[w59,w32,w6,w19,w158],[w143,w59,w32,w6,w19],[w59,w201,w32,w45,w6,w19],[w150,w32,w0,w147,w45,w19],[w32,w0,w147,w45,w19],[w150,w32,w0,w45,w19,w155],[w150,w32,w0,w45,w156,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_21 : LevelN true s22_T 5 s22_d_5_21 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 80 [9725364010397478128,7637365713809644561,79922258977699743,13038413509975012096,12698448474826585011,18414988016248109833,11458583376881742861,14263949622306970372,4297345511462997488,38829639565570271]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_22 : List (List Nat) := [[w150,w32,w0,w45,w19,w158],[w150,w201,w32,w0,w45,w19],[w188,w32,w0,w45,w6,w19],[w188,w32,w45,w6,w19],[w290,w32,w0,w45,w19],[w202,w0,w45,w6,w19,w158],[w152,w32,w0,w45,w6,w19],[w152,w0,w45,w6,w19,w158]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_22 : LevelN true s22_T 5 s22_d_5_22 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 52 [11507312383413389855,14374428539816783,12914275040656228432,2314269687804004793,4674526398430770191,134091942888953]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_23 : List (List Nat) := [[w152,w0,w45,w6,w19],[w32,w163,w0,w45,w6,w19],[w32,w191,w0,w45,w6,w19],[w32,w191,w45,w6,w19],[w32,w0,w45,w204,w19],[w32,w0,w174,w45,w6,w19],[w193,w32,w0,w45,w6,w19],[w59,w271,w0,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_23 : LevelN true s22_T 5 s22_d_5_23 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 62 [1082458481427857271,16087131925984899300,10336029388261095744,2162572259776006012,13182088924672723722,4158637472007035699,55540]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_24 : List (List Nat) := [[w291,w292,w1,w2,w19],[w150,w0,w1,w179,w2,w19],[w60,w0,w179,w2,w6,w19],[w59,w0,w179,w2,w6,w19],[w150,w0,w45,w179,w2,w19],[w0,w45,w293,w179,w6,w19],[w59,w294,w0,w2,w6,w19],[w165,w170,w0,w45,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_24 : LevelN true s22_T 5 s22_d_5_24 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 23 [2283520604440235929,17820954526047225419,11535196]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_25 : List (List Nat) := [[w170,w0,w45,w2,w6,w166],[w150,w60,w170,w0,w2,w19],[w170,w0,w45,w2,w6,w186],[w59,w150,w170,w0,w2,w19],[w150,w0,w295,w45,w2,w19],[w150,w170,w0,w45,w2,w155],[w150,w211,w0,w1,w2,w19],[w28,w211,w0,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_25 : LevelN true s22_T 5 s22_d_5_25 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 16 [12696637948419836672,12933215838006]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_26 : List (List Nat) := [[w150,w0,w296,w2,w19],[w150,w211,w0,w45,w2,w19],[w150,w211,w0,w2,w19],[w150,w0,w45,w160,w19,w27],[w150,w0,w45,w297,w19],[w163,w45,w2,w6,w19,w27],[w0,w296,w2,w6,w19,w158],[w211,w0,w2,w6,w19,w158]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_26 : LevelN true s22_T 5 s22_d_5_26 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 54 [18154555456506310659,4592475571228163011,7999452927488898043,11182591306572509884,13650234595960683267,5]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_27 : List (List Nat) := [[w0,w45,w160,w6,w27,w158],[w0,w45,w297,w6,w19,w158],[w191,w45,w2,w6,w19,w27],[w143,w211,w0,w2,w6,w19],[w211,w0,w45,w160,w6,w19],[w212,w0,w45,w297,w19],[w212,w0,w45,w19],[w0,w1,w213,w2,w195,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_27 : LevelN true s22_T 5 s22_d_5_27 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 44 [13128064313435557231,255302025769605893,3353845596725087027,425787982634258682,52869465807]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_28 : List (List Nat) := [[w23,w0,w45,w213,w6,w19],[w23,w0,w45,w2,w298,w19],[w23,w69,w0,w2,w298,w19],[w0,w1,w2,w195,w299,w19],[w300,w0,w45,w2,w195,w19],[w300,w69,w0,w2,w195,w19],[w300,w0,w164,w2,w6,w19],[w181,w0,w1,w2,w195,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_28 : LevelN true s22_T 5 s22_d_5_28 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 16 [13432860257084641031,5312275760192]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_29 : List (List Nat) := [[w15,w0,w215,w2,w195,w19],[w0,w220,w1,w2,w195,w19],[w214,w0,w1,w2,w195,w19],[w0,w45,w215,w2,w195,w19],[w69,w0,w215,w2,w195,w19],[w0,w215,w2,w195,w301,w19],[w302,w0,w215,w2,w195,w19],[w23,w214,w0,w45,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_29 : LevelN true s22_T 5 s22_d_5_29 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 17 [18253061753975093771,5705330424372776857,77]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_30 : List (List Nat) := [[w214,w0,w45,w6,w19],[w59,w0,w215,w2,w6,w19],[w0,w303,w1,w2,w195,w19],[w23,w0,w45,w24,w195,w19],[w304,w0,w1,w2,w195,w19],[w0,w45,w1,w24,w195,w19],[w0,w45,w24,w195,w19],[w305,w0,w1,w24,w195,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_30 : LevelN true s22_T 5 s22_d_5_30 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 29 [14702920176994248256,14973444308954038399,44101723384]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_31 : List (List Nat) := [[w0,w45,w164,w24,w6,w19],[w180,w0,w45,w24,w6,w19],[w23,w150,w0,w45,w24,w19],[w59,w0,w1,w24,w6,w19],[w59,w0,w45,w24,w6,w19],[w150,w0,w45,w24,w19],[w0,w45,w24,w6,w19,w158],[w23,w0,w1,w306,w2,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_31 : LevelN true s22_T 5 s22_d_5_31 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 32 [14919262165955672863,14955716249790687737,12461486554254803130,62206017361916592]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_32 : List (List Nat) := [[w291,w1,w2,w195,w19],[w0,w164,w1,w2,w195,w19],[w23,w0,w1,w2,w196,w19],[w23,w69,w0,w45,w195,w19],[w307,w0,w45,w2,w195,w19],[w0,w45,w164,w2,w195,w19],[w180,w0,w45,w2,w195,w19],[w0,w220,w45,w2,w195,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_32 : LevelN true s22_T 5 s22_d_5_32 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 30 [9168175409785413193,1287760992422378416,18044740957156263158,14961166112899056844,13]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_33 : List (List Nat) := [[w23,w0,w45,w2,w196,w19],[w23,w218,w0,w45,w2,w19],[w23,w0,w45,w160,w195,w19],[w219,w0,w1,w2,w195,w19],[w23,w55,w1,w2,w195,w19],[w69,w219,w0,w2,w195,w19],[w308,w69,w0,w2,w195,w19],[w23,w69,w309,w2,w195,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_33 : LevelN true s22_T 5 s22_d_5_33 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 23 [15039411205852429215,14934834332498719666,1287854799821196363,1305263355]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_34 : List (List Nat) := [[w23,w69,w55,w2,w195,w19],[w23,w216,w1,w2,w195,w19],[w23,w0,w1,w217,w195,w19],[w310,w0,w1,w2,w195,w19],[w0,w1,w221,w2,w195,w19],[w59,w0,w1,w2,w195,w19],[w0,w45,w1,w2,w196,w19],[w0,w1,w2,w196,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_34 : LevelN true s22_T 5 s22_d_5_34 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 23 [14719472082870800863,12372091099173144527,6674585009250065571,10]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_35 : List (List Nat) := [[w28,w0,w45,w2,w195,w19],[w60,w0,w45,w2,w195,w19],[w59,w0,w45,w2,w195,w19],[w0,w45,w2,w196,w19],[w0,w45,w2,w195,w19,w158],[w143,w0,w45,w2,w195,w19],[w0,w45,w160,w195,w19],[w150,w0,w164,w1,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_35 : LevelN true s22_T 5 s22_d_5_35 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 53 [14054391098255740740,15068467872457322300,9200310741095898173,2374624436353299380,9168000581286709821,13455421653813316165,0]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_36 : List (List Nat) := [[w218,w0,w164,w1,w2,w19],[w28,w0,w164,w2,w6,w19],[w180,w150,w0,w1,w2,w19],[w151,w0,w45,w1,w2,w19],[w23,w151,w0,w1,w2,w19],[w151,w0,w1,w2,w19],[w23,w191,w45,w2,w6,w19],[w23,w0,w45,w2,w268,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_36 : LevelN true s22_T 5 s22_d_5_36 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 20 [17779014719737904059,265818905298127561,2667]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_37 : List (List Nat) := [[w23,w0,w45,w2,w6,w166],[w307,w0,w164,w2,w6,w19],[w180,w0,w164,w2,w6,w19],[w60,w0,w164,w2,w6,w19],[w59,w0,w164,w2,w6,w19],[w150,w0,w45,w164,w2,w19],[w0,w164,w2,w6,w19,w158],[w143,w0,w164,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_37 : LevelN true s22_T 5 s22_d_5_37 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 23 [7492616903846393344,12012108417547365617,50093197327596299]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_38 : List (List Nat) := [[w218,w0,w45,w164,w2,w19],[w0,w45,w164,w160,w6,w19],[w23,w163,w45,w2,w6,w19],[w23,w0,w45,w2,w198,w19],[w23,w0,w45,w2,w6,w186],[w180,w0,w220,w2,w6,w19],[w180,w163,w45,w2,w6,w19],[w180,w0,w45,w311,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_38 : LevelN true s22_T 5 s22_d_5_38 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 30 [17834168748583861151,17320685626801043008,11486008253713693644,14184001201666127373,5]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_39 : List (List Nat) := [[w180,w0,w45,w2,w198,w19],[w180,w0,w45,w2,w6,w186],[w180,w150,w0,w45,w2,w19],[w180,w0,w45,w160,w6,w19],[w23,w269,w0,w45,w2,w19],[w59,w0,w220,w2,w6,w19],[w0,w220,w2,w6,w19,w158],[w23,w165,w0,w45,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_39 : LevelN true s22_T 5 s22_d_5_39 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 25 [12012903365366493535,3280858793807706891,801282982842]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_40 : List (List Nat) := [[w23,w150,w60,w0,w2,w19],[w23,w59,w150,w0,w2,w19],[w23,w151,w0,w45,w2,w19],[w150,w151,w0,w45,w2,w19],[w151,w0,w45,w2,w19],[w312,w150,w0,w45,w2,w19],[w23,w150,w0,w45,w2,w155],[w23,w150,w0,w45,w156,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_40 : LevelN true s22_T 5 s22_d_5_40 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 37 [12834679151969051103,12246090259815526851,16081723278261399603,14551938260895922721,12632322844909281069,98211]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_41 : List (List Nat) := [[w23,w150,w0,w45,w160,w19],[w23,w0,w45,w160,w6,w158],[w23,w0,w45,w2,w204,w19],[w23,w0,w45,w221,w6,w19],[w23,w224,w0,w45,w19],[w313,w314,w0,w2,w19],[w150,w315,w0,w45,w19],[w314,w315,w0,w316,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_41 : LevelN true s22_T 5 s22_d_5_41 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 79 [6337346974958993055,2880462785272024240,18432957686694361507,14974606206251143,4156886953637184259,17307333576575618992,2572169217]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_42 : List (List Nat) := [[w313,w314,w315,w0,w19],[w0,w45,w1,w317,w2,w19],[w0,w45,w317,w2,w19],[w150,w0,w1,w318,w2,w19],[w319,w0,w1,w318,w2,w19],[w320,w0,w45,w1,w2,w19],[w150,w0,w45,w318,w2,w19],[w150,w0,w318,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_42 : LevelN true s22_T 5 s22_d_5_42 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 62 [11050303172345081859,13067921485295145183,12960290706954367915,7780880720810854075,13674049090897537849,2463]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_43 : List (List Nat) := [[w319,w0,w45,w318,w2,w19],[w319,w0,w318,w2,w19],[w150,w314,w0,w2,w19],[w320,w0,w45,w2,w19],[w165,w0,w1,w2,w19,w158],[w201,w165,w0,w1,w2,w19],[w150,w0,w1,w2,w19,w166],[w236,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_43 : LevelN true s22_T 5 s22_d_5_43 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 45 [14827507572381959865,4108127298027272605,52246377822120811,18760670845707]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_44 : List (List Nat) := [[w238,w0,w1,w2,w6,w19],[w203,w0,w1,w2,w6,w19],[w193,w1,w67,w2,w6,w19],[w28,w201,w0,w67,w2,w6],[w321,w201,w0,w1,w2,w6],[w322,w0,w45,w2,w6,w19],[w226,w0,w45,w67,w6,w19],[w0,w45,w67,w227,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_44 : LevelN true s22_T 5 s22_d_5_44 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 12 [18255216267762459,203]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_45 : List (List Nat) := [[w237,w0,w45,w1,w6,w19],[w150,w0,w1,w2,w19,w186],[w201,w0,w1,w2,w6,w186],[w59,w236,w1,w2,w6,w19],[w59,w150,w97,w1,w2,w19],[w59,w150,w161,w1,w2,w19],[w59,w150,w0,w285,w2,w19],[w28,w59,w150,w0,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_45 : LevelN true s22_T 5 s22_d_5_45 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 23 [17923412908603874054,14362224956672819328,124551698421641649]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_46 : List (List Nat) := [[w59,w150,w0,w1,w160,w19],[w59,w290,w0,w1,w2,w19],[w59,w163,w1,w2,w6,w19],[w28,w59,w0,w2,w6,w158],[w59,w0,w1,w2,w204,w19],[w59,w193,w1,w2,w6,w19],[w0,w45,w323,w2,w6,w19],[w59,w226,w0,w45,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_46 : LevelN true s22_T 5 s22_d_5_46 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 21 [1983333223923912571,8534434890903565104,2431]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_47 : List (List Nat) := [[w59,w0,w45,w227,w6,w19],[w224,w59,w0,w45,w1,w19],[w197,w0,w1,w2,w6,w186],[w59,w0,w1,w2,w198,w19],[w180,w0,w1,w199,w2,w6],[w200,w59,w0,w1,w2,w19],[w59,w324,w0,w2,w6,w19],[w201,w0,w325,w1,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_47 : LevelN true s22_T 5 s22_d_5_47 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 16 [2158098539483922294,4288849557520773891]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_48 : List (List Nat) := [[w150,w0,w1,w2,w155,w158],[w150,w201,w0,w1,w2,w155],[w150,w0,w45,w1,w160,w155],[w150,w0,w156,w1,w2,w158],[w188,w150,w0,w1,w2,w19],[w150,w163,w0,w1,w2,w19],[w150,w191,w0,w1,w2,w19],[w150,w193,w0,w1,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_48 : LevelN true s22_T 5 s22_d_5_48 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 21 [4593052374935497676,13469423933056921627,1488]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_49 : List (List Nat) := [[w181,w150,w0,w45,w2,w19],[w226,w150,w0,w45,w19],[w150,w182,w0,w45,w2,w19],[w150,w0,w45,w227,w19],[w154,w150,w0,w45,w1,w19],[w242,w0,w1,w2,w6,w158],[w242,w0,w1,w2,w6],[w226,w0,w45,w6,w158]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_49 : LevelN true s22_T 5 s22_d_5_49 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 49 [10443766952897519644,11586366568485453568,18116594945340469355,2427916268107509760,70371160103680]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_50 : List (List Nat) := [[w0,w45,w227,w6,w158],[w258,w0,w45,w1,w6,w158],[w267,w193,w0,w1,w2,w19],[w289,w181,w0,w45,w6,w19],[w228,w0,w45,w6,w19],[w326,w154,w0,w45,w6,w19],[w154,w0,w45,w327,w6,w19],[w59,w165,w0,w45,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_50 : LevelN true s22_T 5 s22_d_5_50 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 28 [170938531541176320,86096025214429040,53541894]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_51 : List (List Nat) := [[w59,w150,w60,w0,w2,w19],[w59,w150,w60,w2,w19],[w59,w60,w2,w6,w19,w158],[w60,w230,w0,w45,w6,w19],[w231,w165,w0,w45,w19],[w231,w0,w45,w6,w19,w166],[w231,w270,w0,w45,w6,w19],[w150,w231,w60,w0,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_51 : LevelN true s22_T 5 s22_d_5_51 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 64 [17294723622920580400,11243252962455252352,13386179263341911959,2157235289383959029,302267970132250419,17321721521311674524,1125618771168726880,188]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_52 : List (List Nat) := [[w231,w60,w0,w6,w19,w158],[w165,w0,w45,w2,w19,w166],[w165,w270,w0,w45,w2,w19],[w165,w60,w67,w2,w19],[w165,w60,w0,w2,w19,w158],[w165,w0,w45,w2,w19,w158],[w201,w165,w0,w45,w2,w19],[w165,w0,w45,w160,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_52 : LevelN true s22_T 5 s22_d_5_52 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 45 [3472276068628431552,3394205280043779,12950674716523278347,48016436995]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_53 : List (List Nat) := [[w60,w67,w2,w6,w19,w166],[w150,w60,w0,w2,w19,w166],[w150,w0,w45,w2,w19,w166],[w0,w45,w160,w6,w19,w166],[w0,w45,w160,w6,w166],[w0,w45,w273,w6,w19,w166],[w270,w60,w67,w2,w6,w19],[w150,w270,w60,w0,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_53 : LevelN true s22_T 5 s22_d_5_53 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 31 [801078539637026816,16090808628441633199,17325544707667835441,11534400]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_54 : List (List Nat) := [[w236,w45,w2,w6,w19],[w150,w60,w67,w2,w19],[w60,w67,w2,w6,w19,w158],[w201,w60,w67,w2,w6,w19],[w236,w60,w2,w6,w19],[w60,w67,w160,w6,w19],[w150,w60,w0,w2,w19,w158],[w150,w201,w60,w0,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_54 : LevelN true s22_T 5 s22_d_5_54 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 61 [271093320055263249,17348129853583405107,3665986240777555776,17364857684986371568,17308177860662387485,3096983895805760]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_55 : List (List Nat) := [[w150,w60,w0,w232,w2,w19],[w60,w0,w232,w2,w19],[w150,w60,w0,w2,w19,w155],[w150,w60,w0,w156,w2,w19],[w150,w60,w0,w160,w19],[w238,w0,w45,w2,w6,w19],[w238,w60,w0,w2,w6,w19],[w238,w0,w2,w6,w19,w158]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_55 : LevelN true s22_T 5 s22_d_5_55 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 64 [13128520598573610511,1149244750856990768,17537297526360583942,6985276553780523805,12404072190500412915,4746565515090026736,828449059200310768,6061264558180991663,0]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_56 : List (List Nat) := [[w60,w0,w160,w6,w19,w158],[w60,w0,w239,w6,w19,w158],[w60,w0,w2,w204,w19],[w0,w328,w45,w2,w6,w19],[w154,w60,w0,w45,w6,w19],[w154,w60,w45,w6,w19],[w224,w60,w0,w45,w19],[w321,w150,w0,w45,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_56 : LevelN true s22_T 5 s22_d_5_56 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 89 [16092520339701971701,3689257544017901633,845706275453710384,11204691756352139439,229684285872801355,265478116271494478,3675781940076253242,13569080229364483,195626159]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_57 : List (List Nat) := [[w150,w0,w45,w67,w160,w19],[w203,w0,w45,w2,w6,w19],[w0,w175,w67,w2,w6,w158],[w163,w45,w67,w2,w6,w19],[w321,w0,w45,w2,w6,w158],[w0,w45,w67,w160,w6,w158],[w0,w45,w329,w2,w6,w19],[w143,w201,w0,w67,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_57 : LevelN true s22_T 5 s22_d_5_57 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 24 [12610202875536112387,2157329779131374325,3354853604]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_58 : List (List Nat) := [[w193,w45,w67,w2,w6,w19],[w321,w201,w0,w45,w2,w6],[w201,w0,w45,w67,w160,w6],[w321,w0,w45,w243,w6,w19],[w321,w0,w45,w2,w244,w19],[w321,w0,w45,w160,w6,w19],[w237,w0,w45,w160,w6,w19],[w237,w0,w45,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_58 : LevelN true s22_T 5 s22_d_5_58 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 39 [17536875394894922753,4681122728382235933,798577440036436747,2157501812403147504,2160392873192783075,1215814729344344036,7]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_59 : List (List Nat) := [[w224,w0,w45,w67,w160,w19],[w59,w193,w45,w2,w6,w19],[w197,w0,w45,w2,w6,w186],[w197,w59,w150,w0,w2,w19],[w59,w150,w0,w2,w19,w186],[w59,w0,w2,w6,w186,w158],[w59,w0,w45,w245,w6,w19],[w150,w0,w45,w2,w19,w186]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_59 : LevelN true s22_T 5 s22_d_5_59 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 31 [5899438847596294912,2674562386202271218,2161216845086050063,7453249941175430981,3474054181677031191]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_60 : List (List Nat) := [[w0,w45,w2,w6,w186,w158],[w201,w0,w45,w2,w6,w186],[w0,w45,w160,w6,w19,w186],[w0,w45,w245,w6,w19,w186],[w59,w163,w45,w2,w6,w19],[w59,w0,w45,w2,w198,w19],[w180,w0,w45,w199,w2,w6],[w180,w59,w150,w0,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_60 : LevelN true s22_T 5 s22_d_5_60 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 24 [17705710478355980128,17567580202285368605,3587770072264733691,18037443658781381087,41]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_61 : List (List Nat) := [[w59,w150,w0,w199,w2,w19],[w59,w0,w199,w2,w6,w158],[w247,w59,w0,w45,w6,w19],[w200,w59,w0,w45,w2,w19],[w59,w236,w45,w2,w6,w19],[w59,w150,w97,w45,w2,w19],[w59,w150,w161,w45,w2,w19],[w59,w150,w0,w175,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_61 : LevelN true s22_T 5 s22_d_5_61 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 33 [2158082885078897119,2159313645245756597,1157934406763143093,16068961925665087728,652569802576]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_62 : List (List Nat) := [[w59,w150,w0,w2,w19,w158],[w143,w59,w150,w0,w2,w19],[w59,w150,w201,w0,w2,w19],[w59,w150,w0,w45,w160,w19],[w59,w150,w97,w2,w19],[w59,w150,w161,w2,w19],[w59,w150,w0,w2,w19,w155],[w59,w150,w0,w156,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_62 : LevelN true s22_T 5 s22_d_5_62 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 63 [2049411960493372253,17460982855679281791,3967666701789502576,4490616422121042160,17311645511899137551,9295096899222832669,2746618406501216307,2159492746429084419,6205384562786628390,2157722987290032412,123854694]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_63 : List (List Nat) := [[w59,w150,w0,w160,w19],[w59,w290,w0,w45,w2,w19],[w143,w59,w0,w2,w6,w158],[w59,w0,w45,w160,w6,w158],[w59,w163,w2,w6,w19,w158],[w59,w330,w2,w6,w19,w158],[w59,w0,w160,w6,w19,w158],[w59,w0,w239,w6,w19,w158]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_63 : LevelN true s22_T 5 s22_d_5_63 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 39 [1593701488850370745,3940430191980143071,8860075210648609247,18045648481127767068,18258119923662446474,2158834660954167600,230]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_64 : List (List Nat) := [[w59,w0,w45,w2,w204,w19],[w143,w203,w0,w2,w6,w19],[w59,w203,w0,w2,w6,w19],[w143,w59,w0,w227,w6,w19],[w143,w59,w0,w2,w204,w19],[w59,w0,w2,w204,w19],[w143,w59,w0,w160,w6,w19],[w59,w201,w0,w45,w160,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_64 : LevelN true s22_T 5 s22_d_5_64 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 33 [17295422596101111856,16138119282643928333,217025250964016993,14055460787262077807,60782591368175089]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_65 : List (List Nat) := [[w0,w45,w160,w254,w6,w19],[w240,w0,w45,w160,w6,w19],[w154,w59,w0,w45,w6,w19],[w59,w0,w160,w239,w6,w19],[w224,w59,w0,w45,w160,w19],[w224,w59,w0,w45,w19],[w0,w325,w45,w2,w19,w158],[w201,w0,w325,w45,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_65 : LevelN true s22_T 5 s22_d_5_65 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 50 [14307346625619681165,7708384772022054667,11164678504730003119,208165260717289951,3676494167118140208,265713966613143024,59]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_66 : List (List Nat) := [[w0,w325,w45,w160,w19],[w150,w0,w45,w2,w19,w331],[w0,w45,w160,w6,w19,w331],[w0,w45,w160,w6,w331],[w0,w45,w278,w6,w19,w331],[w154,w65,w45,w6,w19],[w0,w97,w45,w156,w2,w19],[w150,w0,w249,w45,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_66 : LevelN true s22_T 5 s22_d_5_66 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 67 [12950674716539752384,16159182691579407875,6277445048066588916,17662537218654416896,3995219789715239391,216236211142308003,2550525174243807]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_67 : List (List Nat) := [[w332,w150,w0,w45,w2,w19],[w150,w0,w97,w45,w160,w19],[w161,w0,w45,w2,w19,w155],[w150,w161,w0,w45,w160,w19],[w150,w206,w0,w45,w2,w19],[w150,w0,w45,w2,w155,w158],[w150,w201,w0,w45,w2,w155],[w150,w0,w45,w160,w19,w155]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_67 : LevelN true s22_T 5 s22_d_5_67 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 40 [2159319751769197357,4139334762419576598,2160222718352825843,8205336548304007335,373584360846068491,16776403275574108]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_68 : List (List Nat) := [[w150,w0,w45,w160,w155],[w150,w0,w45,w250,w19,w155],[w150,w0,w45,w250,w19],[w208,w150,w0,w45,w2,w19],[w150,w0,w45,w156,w2,w158],[w251,w150,w0,w45,w19],[w150,w0,w45,w156,w160],[w188,w150,w0,w45,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_68 : LevelN true s22_T 5 s22_d_5_68 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 90 [13424294515866459963,6865207599707429283,4268140362467158780,16068961161365074874,4423049426175329,4746625910561582347,13165658246448450033,2157231238933420719,2159944040611134327,13240145159647256356,848413790475712]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_69 : List (List Nat) := [[w150,w163,w0,w45,w2,w19],[w150,w0,w45,w160,w19,w158],[w150,w0,w45,w160,w158],[w150,w0,w45,w239,w19,w158],[w150,w191,w0,w45,w2,w19],[w150,w193,w0,w45,w2,w19],[w150,w201,w0,w45,w160],[w150,w0,w45,w160,w252,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_69 : LevelN true s22_T 5 s22_d_5_69 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 51 [14180042993945217792,17806653005023084546,787285716835015199,651750211070062603,10719605110085650688,46010]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_70 : List (List Nat) := [[w0,w45,w160,w252,w19],[w162,w0,w45,w160,w19],[w150,w0,w45,w160,w333,w19],[w154,w150,w0,w45,w160,w19],[w154,w150,w0,w45,w19],[w289,w188,w0,w45,w6,w19],[w242,w0,w45,w2,w6,w158],[w242,w0,w45,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_70 : LevelN true s22_T 5 s22_d_5_70 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 78 [13033426246292610544,4252436660262580387,12752787572770909961,3109768459381899279,17296813243866579423,2159601226343714578,9216368124952775607,2158483782862286603,3315213134574714936,2]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_71 : List (List Nat) := [[w163,w45,w2,w6,w19,w334],[w163,w0,w45,w160,w6,w158],[w163,w0,w45,w239,w6,w19],[w202,w163,w0,w45,w6,w19],[w163,w0,w45,w160,w6,w19],[w0,w45,w160,w6,w158,w334],[w0,w45,w2,w198,w19,w158],[w180,w330,w45,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_71 : LevelN true s22_T 5 s22_d_5_71 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 25 [12649194406339183071,540959493088353788,15490555190378885341,6681122977087128031,880926523]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_72 : List (List Nat) := [[w180,w0,w45,w160,w6,w158],[w180,w0,w45,w239,w6,w19],[w253,w0,w45,w6,w19,w158],[w263,w0,w45,w2,w19,w158],[w330,w0,w45,w160,w6,w158],[w0,w45,w2,w204,w19,w158],[w154,w0,w45,w6,w19,w158],[w224,w0,w45,w19,w158]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_72 : LevelN true s22_T 5 s22_d_5_72 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 52 [18123011758944548735,5465151089220521905,13100551164168893455,15937336386112058051,11069786869227302908,17631480441052371487,5780510006698825245,21840]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_73 : List (List Nat) := [[w258,w0,w45,w6,w19,w158],[w0,w45,w160,w333,w6,w158],[w154,w0,w45,w160,w6,w158],[w224,w0,w45,w160,w158],[w258,w0,w45,w160,w6,w158],[w258,w0,w45,w6,w158],[w240,w0,w45,w6,w19,w158],[w162,w0,w45,w239,w19,w158]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_73 : LevelN true s22_T 5 s22_d_5_73 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 37 [2545381229484400,17878715679545351941,14352015399161507584,13837755967703621106,2]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_74 : List (List Nat) := [[w162,w0,w45,w19,w158],[w0,w264,w45,w227,w6,w19],[w191,w0,w45,w227,w6,w19],[w191,w0,w45,w2,w204,w19],[w335,w191,w0,w45,w6,w19],[w191,w0,w45,w160,w6,w19],[w0,w45,w227,w204,w19],[w143,w228,w0,w45,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_74 : LevelN true s22_T 5 s22_d_5_74 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 60 [13665287674785560985,3927666529482129887,17293991415276995039,3476127386376870173,16108535367234942720,17363098331498017937,8988253201288030493,7574489492358271455]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_75 : List (List Nat) := [[w0,w45,w160,w204,w19],[w143,w154,w0,w45,w6,w19],[w143,w224,w0,w45,w19],[w266,w193,w0,w45,w6,w19],[w267,w193,w0,w45,w2,w19],[w259,w0,w45,w160,w6,w19],[w0,w45,w241,w160,w6,w19],[w154,w0,w45,w239,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_75 : LevelN true s22_T 5 s22_d_5_75 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 79 [11808571392453451248,14474512799728970240,722706652369329663,25084190373052569,1665751992955898256,7748757569280626688,2159714435034848756,16100921705336144680,12613208204580682129,11]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_76 : List (List Nat) := [[w154,w224,w0,w45,w19],[w307,w154,w0,w45,w6,w19],[w154,w0,w45,w241,w6,w19],[w240,w154,w0,w45,w6,w19],[w154,w0,w220,w45,w6,w19],[w224,w0,w45,w239,w19],[w181,w0,w1,w229,w2,w19],[w228,w0,w327,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_76 : LevelN true s22_T 5 s22_d_5_76 := levelStep_fast (nl := 257) (nx := s22_x_4) (decHints s22_P 71 [16715551878926699418,40738759516697424,12186160825066556757,13837771778757833183,52105792416456187,13335036424162767024,10574645140896397839,649958768837171952,402933]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s22_d_5 : List (List Nat) := ((((((s22_d_5_0 ++ s22_d_5_1) ++ (s22_d_5_2 ++ s22_d_5_3)) ++ ((s22_d_5_4 ++ s22_d_5_5) ++ (s22_d_5_6 ++ (s22_d_5_7 ++ s22_d_5_8)))) ++ (((s22_d_5_9 ++ s22_d_5_10) ++ (s22_d_5_11 ++ (s22_d_5_12 ++ s22_d_5_13))) ++ ((s22_d_5_14 ++ s22_d_5_15) ++ (s22_d_5_16 ++ (s22_d_5_17 ++ s22_d_5_18))))) ++ ((((s22_d_5_19 ++ s22_d_5_20) ++ (s22_d_5_21 ++ s22_d_5_22)) ++ ((s22_d_5_23 ++ s22_d_5_24) ++ (s22_d_5_25 ++ (s22_d_5_26 ++ s22_d_5_27)))) ++ (((s22_d_5_28 ++ s22_d_5_29) ++ (s22_d_5_30 ++ (s22_d_5_31 ++ s22_d_5_32))) ++ ((s22_d_5_33 ++ s22_d_5_34) ++ (s22_d_5_35 ++ (s22_d_5_36 ++ s22_d_5_37)))))) ++ (((((s22_d_5_38 ++ s22_d_5_39) ++ (s22_d_5_40 ++ s22_d_5_41)) ++ ((s22_d_5_42 ++ s22_d_5_43) ++ (s22_d_5_44 ++ (s22_d_5_45 ++ s22_d_5_46)))) ++ (((s22_d_5_47 ++ s22_d_5_48) ++ (s22_d_5_49 ++ (s22_d_5_50 ++ s22_d_5_51))) ++ ((s22_d_5_52 ++ s22_d_5_53) ++ (s22_d_5_54 ++ (s22_d_5_55 ++ s22_d_5_56))))) ++ ((((s22_d_5_57 ++ s22_d_5_58) ++ (s22_d_5_59 ++ (s22_d_5_60 ++ s22_d_5_61))) ++ ((s22_d_5_62 ++ s22_d_5_63) ++ (s22_d_5_64 ++ (s22_d_5_65 ++ s22_d_5_66)))) ++ (((s22_d_5_67 ++ s22_d_5_68) ++ (s22_d_5_69 ++ (s22_d_5_70 ++ s22_d_5_71))) ++ ((s22_d_5_72 ++ s22_d_5_73) ++ (s22_d_5_74 ++ (s22_d_5_75 ++ s22_d_5_76)))))))
set_option maxRecDepth 16384 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s22_l_5_0 s22_l_5_1) (LevelN_append s22_l_5_2 s22_l_5_3)) (LevelN_append (LevelN_append s22_l_5_4 s22_l_5_5) (LevelN_append s22_l_5_6 (LevelN_append s22_l_5_7 s22_l_5_8)))) (LevelN_append (LevelN_append (LevelN_append s22_l_5_9 s22_l_5_10) (LevelN_append s22_l_5_11 (LevelN_append s22_l_5_12 s22_l_5_13))) (LevelN_append (LevelN_append s22_l_5_14 s22_l_5_15) (LevelN_append s22_l_5_16 (LevelN_append s22_l_5_17 s22_l_5_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s22_l_5_19 s22_l_5_20) (LevelN_append s22_l_5_21 s22_l_5_22)) (LevelN_append (LevelN_append s22_l_5_23 s22_l_5_24) (LevelN_append s22_l_5_25 (LevelN_append s22_l_5_26 s22_l_5_27)))) (LevelN_append (LevelN_append (LevelN_append s22_l_5_28 s22_l_5_29) (LevelN_append s22_l_5_30 (LevelN_append s22_l_5_31 s22_l_5_32))) (LevelN_append (LevelN_append s22_l_5_33 s22_l_5_34) (LevelN_append s22_l_5_35 (LevelN_append s22_l_5_36 s22_l_5_37)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s22_l_5_38 s22_l_5_39) (LevelN_append s22_l_5_40 s22_l_5_41)) (LevelN_append (LevelN_append s22_l_5_42 s22_l_5_43) (LevelN_append s22_l_5_44 (LevelN_append s22_l_5_45 s22_l_5_46)))) (LevelN_append (LevelN_append (LevelN_append s22_l_5_47 s22_l_5_48) (LevelN_append s22_l_5_49 (LevelN_append s22_l_5_50 s22_l_5_51))) (LevelN_append (LevelN_append s22_l_5_52 s22_l_5_53) (LevelN_append s22_l_5_54 (LevelN_append s22_l_5_55 s22_l_5_56))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s22_l_5_57 s22_l_5_58) (LevelN_append s22_l_5_59 (LevelN_append s22_l_5_60 s22_l_5_61))) (LevelN_append (LevelN_append s22_l_5_62 s22_l_5_63) (LevelN_append s22_l_5_64 (LevelN_append s22_l_5_65 s22_l_5_66)))) (LevelN_append (LevelN_append (LevelN_append s22_l_5_67 s22_l_5_68) (LevelN_append s22_l_5_69 (LevelN_append s22_l_5_70 s22_l_5_71))) (LevelN_append (LevelN_append s22_l_5_72 s22_l_5_73) (LevelN_append s22_l_5_74 (LevelN_append s22_l_5_75 s22_l_5_76)))))))
def s22_x_5 := toC16 s22_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_n_5 : 616 = s22_d_5.length := by decide +kernel
def s22_d_6_0 : List (List Nat) := [[w61,w9,w0,w2,w6,w19],[w165,w9,w0,w1,w2,w19],[w9,w0,w1,w2,w6,w19,w166],[w59,w60,w0,w1,w2,w6,w19],[w59,w60,w1,w2,w6,w19],[w61,w60,w0,w2,w6,w19],[w165,w60,w0,w1,w2,w19],[w165,w0,w1,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_0 : LevelN true s22_T 6 s22_d_6_0 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 164 [5410149596023645771,850950593032477491,4381099437932539695,13529288317073567747,12758434938294909889,1491173180185362657,1606396500539915501,12684405247105091599,12775387663867318017,18387948852546830388,4381100494499803378,4539979366354846464,18017277280484590343,1221524689208261136,12695861805876183808,4767555181805571,45067]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_1 : List (List Nat) := [[w60,w0,w1,w2,w6,w19,w166],[w0,w1,w2,w6,w19,w166],[w307,w0,w1,w2,w6,w19],[w270,w60,w0,w1,w2,w6,w19],[w60,w170,w0,w1,w2,w6,w19],[w23,w60,w0,w1,w2,w6,w19],[w28,w60,w0,w2,w6,w19],[w0,w1,w2,w6,w19,w336]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_1 : LevelN true s22_T 6 s22_d_6_1 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 132 [12805055031469666639,16849143868068789693,13455531960206531937,1061453261159989259,10499220934476446624,906643059065751359,1966669862783989211,5970378975916109980,5425486251481477659,1968562030825901851,8968317616406603035,7914756858372283863,206346241732608]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_2 : List (List Nat) := [[w231,w0,w45,w6,w19],[w28,w231,w0,w2,w6,w19],[w271,w9,w0,w2,w6,w19],[w337,w9,w22,w1,w2,w6,w19],[w0,w45,w2,w6,w19,w272],[w0,w1,w273,w2,w6,w19],[w9,w0,w215,w2,w6,w19],[w9,w0,w1,w2,w298,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_2 : LevelN true s22_T 6 s22_d_6_2 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 222 [11530910494788459616,13877191734127669259,12734696163600872891,795947169427929776,7129310294865260715,14682303576532519851,6103985393617383435,6225477057353921973,13570948444547397659,829784660978974552,1511099930237056460,9818675460319222079,12014044384927544752,1205866087419993451,16983252179902006790,3405548634714126848,12805541783442062340,17756704233153215429,14757188990182054691,6655380300949560115,14754797271574847738,1971507207577848892]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_3 : List (List Nat) := [[w300,w9,w22,w1,w2,w6,w19],[w300,w0,w215,w2,w6,w19],[w0,w1,w213,w2,w6,w19],[w300,w0,w1,w2,w298,w19],[w0,w1,w2,w298,w19],[w300,w0,w45,w2,w6,w19],[w120,w9,w0,w1,w2,w19],[w9,w0,w1,w2,w6,w19,w167]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_3 : LevelN true s22_T 6 s22_d_6_3 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 169 [8973559473337791755,122078456893781628,17295518041817024391,8132791448826404866,12948097083564421341,2274876080527569331,4265950961706578361,4484231468607484835,13460235419100885946,9816619832550597555,13220278223699934672,11651065939987803905,1115904096769628987,4358143622946812350,14105427462044454556,11280110289782817795,1124945749688258460,30122515743153]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_4 : List (List Nat) := [[w9,w32,w0,w45,w6,w19],[w9,w170,w0,w45,w2,w6,w19],[w23,w9,w0,w215,w2,w6,w19],[w23,w9,w0,w1,w2,w195,w19],[w9,w0,w1,w2,w195,w19],[w23,w9,w0,w45,w2,w6,w19],[w9,w45,w67,w2,w6,w19],[w59,w9,w0,w45,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_4 : LevelN true s22_T 6 s22_d_6_4 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 178 [8579608761741047371,13986873276221829399,3400704471979150105,1993741870847563907,13092366358736122051,8965554263058799429,14725886065923576566,2274863969516396788,12186534785207553225,14754722261685132380,10516485452134550332,5074956127850318655,12804842811660808639,2021867815013787061,17402179099589087489,878679029739237138,3681060551604820763,6562050410272263963,175960431377]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_5 : List (List Nat) := [[w59,w9,w45,w2,w6,w19],[w150,w9,w0,w45,w2,w19],[w150,w9,w0,w2,w19],[w9,w0,w45,w2,w6,w19,w158],[w9,w0,w2,w6,w19,w158],[w143,w9,w0,w2,w6,w19],[w201,w9,w0,w45,w2,w6,w19],[w9,w0,w45,w160,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_5 : LevelN true s22_T 6 s22_d_6_5 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 262 [14251658119365027425,2235395164641693445,9291409882969856216,1981856579811933247,17344987014393276431,13239099322556939152,13549936732944773303,4230518018546713328,12804793608394705947,12880043721403383738,6645829480998517425,882634817839258675,12731881457571573955,3515828899869211322,12734687761282607883,13199096569594560698,7039610411464129973,14034415743035838364,9421830461736205250,13597267527822879788,14664196548724855073,4746842501928828083,11260608527979033012,9421276391116752428,4292080578687627264,9807462680535698187,7523380527610430399,13778951319230028715,2964965828]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_6 : List (List Nat) := [[w9,w0,w227,w2,w6,w19],[w326,w0,w1,w2,w6,w19],[w154,w9,w0,w1,w2,w6,w19],[w154,w9,w1,w2,w6,w19],[w338,w9,w0,w2,w6,w19],[w224,w9,w0,w1,w2,w19],[w9,w339,w0,w1,w2,w6,w19],[w60,w0,w93,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_6 : LevelN true s22_T 6 s22_d_6_6 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 163 [14632570123337842688,1945709754000914635,8631283632580884232,4319435945345976541,1948663476079584866,9358676078241337352,13596385967015493816,11154232468549559100,3675125360536374426,18066242696124892224,17417214593807919947,12683737466638373098,6625640653394089140,15921920]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_7 : List (List Nat) := [[w0,w93,w1,w2,w6,w19,w275],[w0,w1,w2,w6,w19,w275],[w340,w0,w1,w2,w6,w19],[w276,w0,w93,w1,w2,w6,w19],[w0,w93,w45,w6,w19],[w282,w0,w93,w1,w6,w19],[w0,w45,w2,w6,w19,w277],[w0,w1,w278,w2,w6,w19,w277]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_7 : LevelN true s22_T 6 s22_d_6_7 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 175 [338252379827328447,10812563750064599421,1154783432368954781,316940874153699095,1989758411790614630,17295256133433937920,1246172671867400248,7256624880459794673,7780261036520642123,400592411128576240,80734859244277055,13842789258460266769,1607256059425983178,4624078132695517126,1112523658916562995,17364014366728829567,15791884]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_8 : List (List Nat) := [[w0,w1,w278,w2,w6,w19],[w59,w10,w45,w2,w6,w19],[w150,w10,w0,w45,w2,w19],[w10,w0,w45,w2,w6,w19,w158],[w201,w10,w0,w45,w2,w6,w19],[w10,w0,w45,w160,w6,w19],[w0,w1,w2,w281,w6,w19],[w154,w10,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_8 : LevelN true s22_T 6 s22_d_6_8 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 206 [6944815539268157467,11533361347870482176,15065860232191219515,15316462030254322456,11794595041693849816,8897758398428279267,10305141604411420723,12912298639836483381,13966771726261010367,8932746244459564914,2282465683559956,10447502913700626551,13818728680807664636,14298870304674475969,9042440297908384186,17363734698263309805,12143682644836124863,12913614565005769659,9869657135582806193,488]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_9 : List (List Nat) := [[w165,w32,w0,w1,w2,w19],[w32,w0,w1,w2,w6,w19,w166],[w120,w60,w0,w1,w2,w19],[w60,w0,w1,w2,w6,w19,w167],[w149,w60,w0,w1,w2,w6,w19],[w60,w32,w0,w45,w6,w19],[w61,w120,w0,w1,w2,w19],[w61,w0,w1,w2,w6,w19,w167]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_9 : LevelN true s22_T 6 s22_d_6_9 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 170 [12948020021593485498,11236649247787647747,17388120740940688899,505334814472863912,12698092911615856763,12682392410644229639,939494958946381832,10456034098010610063,1707152654208268735,3814748939679805441,4968314818722992160,17509997185437102832,10033080685030227763,4340348301359463563,9007674782732365888,562961769648607259,82580604806400]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_10 : List (List Nat) := [[w61,w149,w0,w1,w2,w6,w19],[w61,w32,w0,w45,w6,w19],[w0,w1,w2,w6,w19,w341],[w342,w0,w1,w2,w6,w19],[w61,w170,w0,w1,w2,w6,w19],[w23,w61,w0,w1,w2,w6,w19],[w120,w32,w0,w1,w2,w19,w145],[w120,w32,w169,w0,w1,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_10 : LevelN true s22_T 6 s22_d_6_10 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 131 [10304716090498471093,5437840687229088955,5439504040931735987,52056017151721547,3316345051226877100,13523107229206578694,11634796550845198493,8778001458974604219,10370954140393605072,698296517998100668,5303846589745968283,11181201253811816880,224355568]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_11 : List (List Nat) := [[w120,w194,w0,w1,w2,w19],[w120,w32,w0,w1,w2,w19,w167],[w120,w0,w1,w2,w19,w167],[w283,w120,w0,w1,w2,w19],[w120,w149,w32,w0,w1,w2,w19],[w120,w149,w0,w1,w2,w19],[w120,w32,w170,w0,w1,w2,w19],[w23,w120,w32,w0,w1,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_11 : LevelN true s22_T 6 s22_d_6_11 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 133 [6845547163188113451,4327782495422529550,8042208179351437195,16037189890239945712,2162202926613657841,292380688953150268,12690457660831571278,11216700866557903809,17313029437553134991,4340424064299122704,5711531300536454148,8015285562464535624,14105341014129523776,1871051976250244099]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_12 : List (List Nat) := [[w120,w32,w0,w45,w1,w19],[w120,w32,w0,w45,w19],[w282,w120,w32,w0,w1,w19],[w120,w0,w1,w2,w19,w145],[w120,w169,w0,w1,w2,w19],[w120,w170,w0,w1,w2,w19],[w23,w120,w0,w1,w2,w19],[w120,w0,w45,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_12 : LevelN true s22_T 6 s22_d_6_12 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 299 [355837746725297051,76279734857740291,4767500923341707,3958920192833093903,14107719944247115915,13900835354894701811,4521428177040028611,1025805811398676015,10055149217739982064,8004850339924665840,3026347992315626738,932398066528710539,12684582689228687088,14105409531559282872,4912868383006901747,13381376761221760043,6641449478819006898,11171654050121105422,11212631171195481002,4224547540592231467,4342697389066241475,4323930649204636715,17632991894129127484,12879941665153631289,4323930638618182594,5329037689422917692,12747917869052423979,1220662483548698056,10017635445422231466,628449162747753887,13015275057507250447,1223412306638070728,1083009130518480543,1]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_13 : List (List Nat) := [[w120,w0,w45,w19],[w120,w0,w285,w1,w2,w19],[w28,w120,w0,w1,w2,w19],[w343,w32,w0,w1,w6,w19],[w286,w32,w0,w1,w2,w19],[w194,w0,w1,w2,w6,w167],[w194,w32,w0,w45,w6,w19],[w286,w0,w1,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_13 : LevelN true s22_T 6 s22_d_6_13 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 219 [10447208603517360956,5738986827549179834,17920842765328840884,17915318278093245334,2159674233069095500,1059654615730976,6674409432918475023,13854300577018788444,17415672376384816067,1220773990465867536,3594003346512429060,11212533618232541303,4625455456108264123,12685636493810607328,14976424657808125966,1324568638336518,4468698982686658203,671038605240238233,12222949311843843760,5783469647251218596,12748284016289383715,21541965918]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_14 : List (List Nat) := [[w194,w0,w45,w6,w19],[w283,w0,w1,w2,w6,w167],[w32,w170,w0,w1,w2,w6,w167],[w23,w32,w0,w1,w2,w6,w167],[w32,w0,w45,w1,w6,w19,w167],[w32,w0,w45,w6,w19,w167],[w282,w32,w0,w1,w6,w167],[w170,w0,w1,w2,w6,w167]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_14 : LevelN true s22_T 6 s22_d_6_14 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 137 [10419535160629275545,10436247439196049321,10441306605576885534,440558919582586192,8070619789668584734,11357371217812938975,13020383581916061327,14829681805448303793,17951946390640582495,8633288322008895372,12461928499096899953,8170968595511731,2309697944423353632,218960347]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_15 : List (List Nat) := [[w23,w0,w1,w2,w6,w167],[w0,w344,w1,w2,w6,w19,w167],[w0,w344,w1,w2,w6,w19],[w32,w0,w1,w24,w6,w19],[w32,w0,w1,w2,w288,w19],[w283,w149,w0,w1,w2,w6],[w283,w32,w0,w45,w6,w19],[w0,w303,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_15 : LevelN true s22_T 6 s22_d_6_15 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 172 [1228846840642470098,1007505453097006621,13389514064099137206,7690947086532596145,11357499890790785181,12682260110173581339,1369097253318324237,11172217612362712065,194780697856772538,7850337285949158640,16999691311649054784,5706076786761446576,103348793032862991,13116241345095139840,15018022321944665601,28311657]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_16 : List (List Nat) := [[w283,w0,w1,w24,w6,w19],[w283,w0,w1,w2,w288,w19],[w0,w1,w2,w288,w19],[w168,w32,w0,w2,w6,w19],[w23,w149,w32,w0,w1,w2,w6],[w149,w32,w0,w45,w1,w6,w19],[w149,w32,w0,w45,w6,w19],[w282,w149,w32,w0,w1,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_16 : LevelN true s22_T 6 s22_d_6_16 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 181 [5621633284437041184,3472281635124198155,12106908100147716,333367547421303472,5887642093230490634,2234333089071501595,2668928270590812048,153700738796896850,16280934268209715968,10328287717494573857,8149102085674332059,12903132589485842209,4680796024795576761,17298087547209052175,1143066371973271684,2317084480922321136,2162854479945277920,61455]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_17 : List (List Nat) := [[w168,w0,w2,w6,w19],[w23,w149,w0,w1,w2,w6],[w149,w0,w45,w6,w19],[w32,w170,w0,w45,w1,w6,w19],[w32,w170,w0,w45,w6,w19],[w23,w32,w0,w1,w24,w6,w19],[w23,w32,w0,w1,w2,w195,w19],[w32,w0,w1,w2,w195,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_17 : LevelN true s22_T 6 s22_d_6_17 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 216 [3339797515767797848,5919139456624829506,3179358359845685570,16289996069383635029,10770738343453389441,11050309125867659225,16807712062548539183,1287799236875360593,13039353608935938398,5768004690578116021,5115723387556425849,9151641352540600819,13078190618819899428,13189649814667792670,3117690177501387250,12762635862948822431,4363931744013140063,15799694277515021219,13150304389547963435,61690518667259122]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_18 : List (List Nat) := [[w23,w32,w0,w45,w1,w6,w19],[w23,w32,w0,w45,w6,w19],[w32,w45,w1,w67,w6,w19],[w59,w32,w0,w45,w1,w6,w19],[w59,w32,w45,w1,w6,w19],[w150,w32,w0,w45,w1,w19],[w150,w32,w0,w1,w19],[w32,w0,w45,w1,w6,w19,w158]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_18 : LevelN true s22_T 6 s22_d_6_18 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 244 [11176609686198124295,8264119079975786111,3464956752874244471,12762866200674736939,11056110169912492304,3136740888191432655,77020918151450913,16069057875245138206,1946030771128900385,10166677471210378160,8944675595043804575,10232460823453876503,12690026305068900219,12948904118950304513,13812548509886003641,70926263950310159,16857186839096733916,2157408870747603376,508327040415439619,11183347390913447155,3742507211993170734,5745732167997083392,17513426665096609984,3241764696831094788,756531722705821515,324080704283]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_19 : List (List Nat) := [[w32,w0,w1,w6,w19,w158],[w143,w32,w0,w1,w6,w19],[w201,w32,w0,w45,w1,w6,w19],[w32,w0,w45,w285,w6,w19],[w28,w32,w0,w45,w6,w19],[w32,w0,w45,w284,w6,w19],[w32,w45,w67,w6,w19],[w59,w32,w0,w45,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_19 : LevelN true s22_T 6 s22_d_6_19 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 290 [6435571170883349548,15842281463071367669,16281324028568526367,14603676749364767,54955794759684368,14177361669734993439,6157745292385280036,1954617075114572399,17015266933767956036,2427921057784273900,515396963524615665,11212610819334073458,13260034921764009139,13381047096591642897,5497882270587636537,16483651503569980443,1231279182982472112,572070346550496512,8102276969788427136,65779246467586769,13911638080935224051,10155747945951711258,17513050688269176048,1418944975876416285,8581129211869844318,16078866185488478283,3570543141194168625,16128795376500064123,6336877038814694673,16085223855021459441,3714011818228529]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_20 : List (List Nat) := [[w59,w32,w45,w6,w19],[w150,w32,w0,w45,w19],[w32,w0,w175,w45,w6,w19],[w32,w0,w45,w6,w19,w158],[w143,w32,w0,w45,w6,w19],[w201,w32,w0,w45,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_20 : LevelN true s22_T 6 s22_d_6_20 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 278 [2052369368417945360,17518437615697361692,1125618518267544031,5693288229708611601,17847900685523078926,2157979635382166557,14389501863273361492,18030515011404560897,16839868522890853346,16698012470417153840,70655652204330752,1013836753768611439,16114756834897638207,4368222804267367217,4667963812160872927,18357481400623435792,16072856546434895932,16839487789891329857,9007336779543296,15929198896111103020,13375674262053780443,2158555314739551732,18392495398142992165,15366808779277590282,18145308499911769051,16184593127420469338,2157242982061838609,3462875716768620389,14186562048804540895,12613792965191567860,2158995887702197443,3049463687430088085,6049530583705138447,5546762963455549685,14407272559360978773,8224]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_21 : List (List Nat) := [[w0,w1,w345,w2,w6,w19],[w289,w0,w1,w2,w6,w19],[w181,w32,w0,w1,w2,w6,w19],[w226,w32,w0,w1,w6,w19],[w32,w182,w0,w1,w2,w6,w19],[w32,w0,w346,w1,w6,w19],[w347,w0,w1,w2,w6,w19],[w28,w66,w0,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_21 : LevelN true s22_T 6 s22_d_6_21 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 157 [15695780729237346071,6925809156505040665,11533361347366903872,2305884722036856379,16077883621490755440,8304075931166769969,14899315005726917639,12715297091074064910,17010468390659366389,13076056521971007724,12685157714967855825,3674956335814864341,14653393798395815424,14]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_22 : List (List Nat) := [[w0,w348,w1,w2,w6,w19,w349],[w0,w348,w1,w2,w6,w19],[w0,w1,w350,w2,w6,w19],[w170,w0,w1,w2,w195,w19],[w23,w170,w1,w2,w195,w19],[w294,w0,w1,w2,w6,w19],[w271,w0,w45,w2,w6,w19],[w291,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_22 : LevelN true s22_T 6 s22_d_6_22 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 199 [3246632538966439350,1633605697515085083,13221571366407187809,11562712640314027301,5531593822257724347,2374305486819181071,4806540662530130447,16432677658257657643,1061453261159993602,9009059021798304,393912171364175876,7036512379946366800,1969517500460636950,4911269424744060187,2040657351293243586,2514580353949246753,6156118676628]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_23 : List (List Nat) := [[w0,w45,w1,w179,w2,w6,w19],[w0,w1,w179,w2,w6,w19],[w59,w170,w0,w1,w2,w6,w19],[w150,w170,w0,w45,w1,w2,w19],[w150,w170,w0,w1,w2,w19],[w0,w45,w179,w2,w6,w19],[w294,w0,w45,w2,w6,w19],[w60,w170,w0,w45,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_23 : LevelN true s22_T 6 s22_d_6_23 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 178 [8540644024737271285,8246894745837697243,11994623372762957430,1294033995886672827,5887645042433790013,126030102203783152,13893246257726151803,796521131543805389,15870316534649008139,5899685953853633500,2901484188145398015,7052430334548799711,13954041407170246241,2238581014715560194,1421449623195098625,4818886949369548844,2159857829705453600,13839088724322934582,90300185]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_24 : List (List Nat) := [[w59,w170,w0,w45,w2,w6,w19],[w150,w170,w0,w45,w2,w19],[w150,w0,w45,w1,w2,w19,w27],[w0,w296,w1,w2,w6,w19],[w211,w0,w45,w1,w2,w6,w19],[w211,w0,w1,w2,w6,w19],[w28,w0,w45,w2,w6,w19,w27],[w0,w45,w351,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_24 : LevelN true s22_T 6 s22_d_6_24 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 187 [17610796315149406708,9159429879653987613,6748751654828498709,16069606350445818777,833375315165565025,17825774361071792251,11086978506458131401,12968990048273838093,13477617832578218767,13533930774568974,14127219629603500059,8171244185086965679,15212977828634457959,12635750096658567427,2744624572570014520,16240368507143368475,3584618156054901105,6560556616529992460,9814308777630283450]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_25 : List (List Nat) := [[w0,w45,w1,w297,w6,w19],[w150,w0,w45,w2,w19,w27],[w0,w45,w2,w6,w19,w27,w158],[w143,w0,w45,w2,w6,w19,w27],[w0,w296,w45,w2,w6,w19],[w211,w0,w45,w2,w6,w19],[w0,w45,w160,w6,w19,w27],[w0,w45,w297,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_25 : LevelN true s22_T 6 s22_d_6_25 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 244 [3458871584671364065,937699112958089996,15237749706663768096,13555331112605295408,15428752040571908301,17513618662398238195,17452213485625870109,12675366247146264349,15078888672371088889,17370437468769087763,16234292514622734897,268528118588092422,16124608446132913199,1490992682450813553,12012994009505359281,4674555122913456628,2158304070715105084,8205333632789676006,6151852906086927864,18161217393997617499,18201741244492094960,3323596101532621099,14775472555596804375,145647765558517552,2160205126165123290,950492007156773031]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_26 : List (List Nat) := [[w28,w0,w351,w2,w6,w19],[w282,w0,w1,w297,w6,w19],[w352,w0,w1,w2,w6,w19],[w212,w0,w1,w297,w2,w19],[w212,w0,w1,w2,w19],[w23,w0,w1,w213,w2,w6,w19],[w23,w0,w1,w2,w298,w19],[w300,w0,w1,w2,w195,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_26 : LevelN true s22_T 6 s22_d_6_26 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 185 [9814330632025035029,4792272002161510,8072545996064776560,7354667437961303808,16166649223695809441,880660091967507953,2158314999511560397,924377913351667863,741039750319225018,10018457223239545786,6631744827372030128,304841454402002747,35032755515687004,18063669511516458973,12804222803200053024,12739484942776513459,16078118066041596834,11578959485722295665]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_27 : List (List Nat) := [[w300,w0,w1,w2,w195,w19],[w300,w23,w0,w45,w2,w6,w19],[w23,w0,w215,w1,w2,w195,w19],[w0,w215,w1,w2,w195,w19],[w23,w0,w220,w1,w2,w6,w19],[w23,w214,w0,w1,w2,w6,w19],[w23,w0,w45,w215,w2,w6,w19],[w0,w220,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_27 : LevelN true s22_T 6 s22_d_6_27 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 119 [17603937074319258127,10517276709996967709,12612363681924184351,8205289874902792299,1088706843647014333,15978134594642255358,9358378815713047362,4957053331052634356,4831317912099127775,17978896963151036895,3243078952190453789,14995693166546435247,2157422230271634690,2158017737502956472,121914998222949240,4296450241002865360,7247778064]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_28 : List (List Nat) := [[w214,w0,w1,w2,w6,w19],[w0,w45,w215,w2,w6,w19],[w28,w0,w215,w2,w6,w19],[w23,w0,w303,w1,w2,w6,w19],[w23,w0,w1,w2,w288,w19],[w283,w0,w1,w2,w195,w19],[w23,w0,w1,w24,w2,w195,w19],[w0,w1,w24,w2,w195,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_28 : LevelN true s22_T 6 s22_d_6_28 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 180 [13519806519553574496,2157224339095513787,7266590922667720904,14347068929655774050,8587521978707138503,1632192828305960987,8964508982910463329,12804393206135088838,14995715751459712097,12682616274931363074,3110785623743546369,12989140762313831098,804978748397767885,15799800857561389838,11471428354928741163,13876117997576536765,12876562844645662204,3117382964085498557,58832687583]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_29 : List (List Nat) := [[w23,w304,w0,w1,w2,w6,w19],[w23,w0,w45,w1,w24,w6,w19],[w23,w0,w45,w24,w6,w19],[w304,w0,w1,w2,w6,w19],[w0,w45,w1,w24,w6,w19],[w0,w45,w24,w6,w19],[w282,w0,w1,w24,w6,w19],[w23,w0,w1,w353,w2,w195,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_29 : LevelN true s22_T 6 s22_d_6_29 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 185 [656960461497393276,10511167822590229936,2158510508417206209,3101620233948934233,18229686127818825483,17489666218686948025,7052768411208870173,15926941632234764806,12753068362802524160,432586358890979330,11536817072418545760,833175353684658042,18168278119724624683,193848710441008171,147090324967251755,13189638918857490618,6949056424067641522,795852935249571952,20929563867]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_30 : List (List Nat) := [[w23,w15,w0,w1,w2,w195,w19],[w23,w354,w1,w2,w195,w19],[w23,w0,w45,w1,w2,w195,w19],[w23,w0,w45,w2,w195,w19],[w23,w69,w0,w1,w2,w195,w19],[w23,w69,w0,w2,w195,w19],[w23,w0,w1,w2,w195,w301,w19],[w23,w302,w0,w1,w2,w195,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_30 : LevelN true s22_T 6 s22_d_6_30 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 121 [9358423184795361228,2158591709535909076,16443655182349373385,2160795280006315447,2157988939889925128,17950768459769932569,11664070275806388036,16087618916422655474,3705067263988252545,3168596747501088863,11664098022055518687,12667741169421959862,16072233849425022155,17987904458140285089,804811911044311581,2160498427853086478,10518472776242814922,14703086534792182980,3164374616581988139,18050954848941911003,224]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_31 : List (List Nat) := [[w23,w0,w285,w1,w2,w195,w19],[w23,w355,w0,w1,w2,w195,w19],[w23,w305,w0,w1,w2,w195,w19],[w23,w0,w1,w160,w2,w195,w19],[w0,w45,w1,w2,w195,w19],[w0,w45,w2,w195,w19],[w69,w0,w2,w195,w19],[w0,w285,w1,w2,w195,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_31 : LevelN true s22_T 6 s22_d_6_31 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 162 [3110665704269207839,12816975404463206580,4404252341195108528,7490432014780314079,4263534432550143019,13669616343256904159,12950765021637651277,2376392395923506339,3113871764609949483,3113292712773959375,13236606227044483763,5310271224242518947,4920941115443688618,14755417237412297259,6647844881668683205,3110592348749477068,12962533192969720308,5027199716940858290,14142653160317172254,69]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_32 : List (List Nat) := [[w28,w0,w1,w2,w195,w19],[w0,w1,w160,w2,w195,w19],[w282,w0,w1,w2,w195,w19],[w23,w291,w1,w2,w6,w19],[w23,w0,w164,w1,w2,w6,w19],[w0,w45,w164,w1,w2,w6,w19],[w0,w164,w1,w2,w6,w19],[w180,w0,w45,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_32 : LevelN true s22_T 6 s22_d_6_32 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 166 [2374608340128838619,16094980840968537546,5027640942908523697,17591328567026004659,11836219259563059997,5599156497624065083,16490849926153258188,874897368092328628,14492003942315194843,2157261957392751377,12735495710149648168,7384691587251687616,13768931991262508663,7455462282479251953,16985079319479413535,8211488203296415216,7472032197188385567,18352695410594375542,42765]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_33 : List (List Nat) := [[w180,w0,w1,w2,w6,w19],[w23,w59,w0,w1,w2,w6,w19],[w23,w150,w0,w45,w1,w2,w19],[w23,w150,w0,w1,w2,w19],[w23,w28,w0,w45,w2,w6,w19],[w307,w23,w0,w45,w2,w6,w19],[w307,w0,w45,w2,w6,w19],[w23,w0,w45,w164,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_33 : LevelN true s22_T 6 s22_d_6_33 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 146 [8346975992396058587,4442355115465588071,4409584458548317883,16076962393046188558,17378741267117229969,12817168801778629405,17343497525125651214,13969897815308678925,8133462290505711809,49733896161443771,14659462038517648179,7913584023337550512,18208542240013410070,2158306188389862173,13969950668417052460,2161181423189106164,7712980549695041546,3318537486358781966,486915821465882845,1881931933053482783,6192789945355]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_34 : List (List Nat) := [[w0,w45,w164,w2,w6,w19],[w180,w23,w0,w45,w2,w6,w19],[w180,w0,w45,w2,w6,w19],[w23,w0,w220,w45,w2,w6,w19],[w0,w220,w45,w2,w6,w19],[w23,w60,w0,w45,w2,w6,w19],[w23,w59,w0,w45,w2,w6,w19],[w23,w150,w0,w45,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_34 : LevelN true s22_T 6 s22_d_6_34 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 200 [14921571858392793567,2283877798588019199,16117290124988871163,11991713030764194753,268751556749735711,2295742857273799697,2157425160460820231,15122924949583552508,17483500683010110417,7430776786206534941,12959783290393818941,6709787001335181542,15265637991030584095,15551456442403593715,17496534155413975539,10168548221800888861,2162520144321974800,268528118588539359,202673879739401233,702698009896230957,13627312710721068811,4453248526140621279,17422687391518159874,16075535862176975133,16117769397547770065,2157472573651025617,17360071699393011486,12732432639867198493,3718035885763981495,4476000656602368779,13412247306069922271,16081148165043205586,177377]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_35 : List (List Nat) := [[w23,w0,w45,w2,w6,w19,w158],[w23,w143,w0,w45,w2,w6,w19],[w23,w0,w45,w160,w6,w19],[w23,w0,w1,w221,w2,w6,w19],[w23,w224,w0,w1,w2,w19],[w314,w0,w1,w2,w6,w19],[w356,w0,w45,w2,w6,w19],[w314,w356,w0,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_35 : LevelN true s22_T 6 s22_d_6_35 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 229 [10511169177349964255,16078199285952148170,15060238114941247169,2160796307353100051,7934762792301490587,16071044554695766101,2157427680980342753,14207618759952038250,16275813468988687775,5899918792107594645,13886816324100681943,6033147894273587728,5958459326892343429,12876557564856993075,13402971634917183764,10392106738652294147,2167939396165181504,7757456368165024887,140549738497198699,3698058978328642041,2274352125689545813,4980441475046382480,3679794956451676244,85]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_36 : List (List Nat) := [[w314,w0,w2,w6,w19],[w357,w0,w2,w6,w19],[w315,w0,w45,w1,w6,w19],[w315,w0,w45,w6,w19],[w69,w315,w0,w6,w19],[w314,w315,w0,w1,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_36 : LevelN true s22_T 6 s22_d_6_36 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 234 [2158068782003126753,229757299298672798,1731642870956900425,13572446576282992768,5782692566544006235,6922420093741126181,17950791630024476256,4652276697792708608,7063351856345845792,11392207414858107393,4620884661336280976,9259427222691791763,4629771061906407552,2473921305356750912,3458781633025282053,216315581476904972,2216354323989]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_37 : List (List Nat) := [[w314,w315,w0,w6,w19],[w358,w315,w0,w6,w19],[w359,w0,w45,w1,w2,w19],[w359,w0,w45,w2,w19],[w69,w359,w0,w2,w19],[w0,w45,w1,w318,w2,w6,w19],[w0,w1,w318,w2,w6,w19],[w150,w354,w0,w45,w1,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_37 : LevelN true s22_T 6 s22_d_6_37 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 257 [17513339926272152192,3477627603238571549,9242392892654242051,289643283087886337,4558757405634331652,2159939063176649668,12225488735342698462,6072349992876801562,16112223693826050107,12225489901117484769,5279382337434140180,9491433331229415748,12949321467593170513,6072349992440576851,9689072256424342804,1670295266021567335,4045714955319075175,18042958811024737177,14212130009787579203,376929207345952002,8870960947301179871,3520]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_38 : List (List Nat) := [[w0,w45,w318,w2,w6,w19],[w0,w318,w2,w6,w19],[w314,w0,w45,w2,w6,w19],[w150,w354,w0,w45,w2,w19],[w360,w0,w2,w6,w19],[w165,w0,w45,w1,w2,w19],[w0,w45,w1,w2,w6,w19,w166]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_38 : LevelN true s22_T 6 s22_d_6_38 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 251 [10682318586905932257,4895939679827760191,12988282817970529314,4624145384872997094,7503297558725368115,4766038887910096787,4869398644382733363,11533273388583936331,10378545607899004987,288800962006482975,3725505974039193859,17428700888624653203,4012904110396212019,14255269319979163395,9390641120227728845,13572481768406669393,4923600034460974171,13167042529002332757,12732506323551914502,644541610414059530,1946031192755794399,13907308192457505536,7041081087811507474,1792]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_39 : List (List Nat) := [[w60,w1,w67,w2,w6,w19],[w150,w60,w0,w1,w2,w19],[w60,w0,w1,w2,w6,w19,w158],[w201,w60,w0,w1,w2,w6,w19],[w150,w0,w45,w1,w67,w2,w19],[w0,w175,w1,w67,w2,w6,w19],[w201,w0,w1,w67,w2,w6,w19],[w0,w45,w285,w67,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_39 : LevelN true s22_T 6 s22_d_6_39 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 120 [207480094487154688,1225454203834401536,14748174751272993228,17501123404956173260,770168358971682589,3218666474678800190,13960630869316661727,17428818153222485177,4591340312503257817,17428650971653812219,1562167557644106461,2158545963093832177,13461736130707674623,5053089295068262733]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_40 : List (List Nat) := [[w28,w0,w45,w67,w2,w6,w19],[w321,w0,w45,w1,w2,w6,w19],[w0,w45,w1,w67,w160,w6,w19],[w0,w45,w1,w2,w6,w19,w186],[w59,w65,w1,w2,w6,w19],[w59,w150,w0,w45,w1,w2,w19],[w59,w150,w0,w1,w2,w19],[w59,w0,w175,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_40 : LevelN true s22_T 6 s22_d_6_40 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 153 [1959116393302576045,2237364321731677979,17561417810965103579,1947155940299705397,3310166550005231612,3314003924753707840,7833532649519976544,3538687872695721840,18157118623746887699,13842687566945188731,13837990915157750001,1043704796201824433,15923456196741150479,207127010260353759,10318726624900558328,16100636378466840818,2052369328390474785,18015207135720705820,13547636305424473968,16076871064764763575,3330]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_41 : List (List Nat) := [[w59,w0,w1,w2,w6,w19,w158],[w143,w59,w0,w1,w2,w6,w19],[w59,w201,w0,w1,w2,w6,w19],[w59,w0,w45,w285,w2,w6,w19],[w28,w59,w0,w45,w2,w6,w19],[w59,w0,w45,w1,w160,w6,w19],[w197,w59,w0,w1,w2,w6,w19],[w59,w0,w1,w2,w6,w19,w186]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_41 : LevelN true s22_T 6 s22_d_6_41 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 89 [6851049611955285020,17600312663754119159,14839888044317536301,16069332464027381233,1540281598888466512,13984485472613765855,11542148666242057793,2031389293514265311,1088494295311376156,7422071836226104819,17932210975450798989,4740268486792401197,15807966689273189087,200469]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_42 : List (List Nat) := [[w0,w1,w2,w6,w19,w186],[w180,w59,w0,w1,w2,w6,w19],[w59,w0,w1,w199,w2,w6,w19],[w28,w59,w0,w2,w6,w19],[w0,w325,w45,w1,w2,w19],[w0,w45,w1,w2,w6,w19,w331],[w201,w65,w0,w1,w2,w6,w19],[w150,w0,w97,w45,w1,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_42 : LevelN true s22_T 6 s22_d_6_42 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 131 [3599254681066396635,15833173766026218340,15114582680288583091,1360046669427503560,1373342880706535240,3311712727516860639,3688715340857151393,16361389869095394445,7740469185754070545,16072699323153621152,12682611657209154322,13093374515307409651,17428772257733464497,4088936113104721884,13167030435974742751,96907318]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_43 : List (List Nat) := [[w150,w161,w0,w45,w1,w2,w19],[w150,w0,w45,w1,w2,w19,w155],[w150,w0,w45,w156,w1,w2,w19],[w150,w0,w175,w1,w2,w19],[w150,w0,w45,w1,w2,w19,w158],[w150,w0,w1,w2,w19,w158],[w143,w150,w0,w1,w2,w19],[w150,w201,w0,w45,w1,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_43 : LevelN true s22_T 6 s22_d_6_43 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 159 [12928545537593356299,16090459167104299782,6659423830490872850,1014118518048418830,15920556695276422507,14253259962773629932,3311006370119339461,157395152867012610,1991138793954794496,2521928908635077403,13470598521113525548,18147957982076300198,11672155866034016813,18121285396199758367,18428097301565143819,13835299999296781217,2246735612898119374,26177499253394442,18121354581305849308,30086832063023]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_44 : List (List Nat) := [[w150,w201,w0,w1,w2,w19],[w150,w0,w45,w285,w2,w19],[w28,w150,w0,w45,w2,w19],[w150,w0,w45,w1,w160,w19],[w150,w0,w1,w2,w19,w155],[w150,w0,w156,w1,w2,w19],[w188,w0,w45,w1,w2,w6,w19],[w290,w0,w45,w1,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_44 : LevelN true s22_T 6 s22_d_6_44 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 285 [14777119209828361914,12839493372803759565,796006265447632831,17307860184156012795,17942582937437999008,16076720354254703248,17013249341700561410,18157118816864094128,419029098657897755,5542991744967451359,13239950007449366970,13886762305037648055,10447436065724882701,13024897218339666939,12722930363488128959,1360081633034825735,121599096952655310,1130679551266398943,719185814347579612,12951420982965240028,14249601348543491260,14101811723168170928,266757690489752780,11368127456308801643,878417280699845179,7740522332358905052,2223717917457297628,31575117209342011,11132936622229691163,12293149156812962667,4252242589350289200,5765175433143263968]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_45 : List (List Nat) := [[w0,w175,w1,w2,w6,w158],[w188,w0,w1,w2,w6,w19],[w290,w0,w1,w2,w19],[w163,w0,w45,w1,w2,w6,w19],[w143,w0,w1,w2,w6,w158],[w0,w45,w285,w2,w6,w158],[w28,w0,w45,w2,w6,w19,w158],[w28,w0,w45,w2,w6,w158]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_45 : LevelN true s22_T 6 s22_d_6_45 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 176 [11686270536266940848,536076136897053184,6125045375061179322,11575563449654288866,370227843117909417,13043550765773226043,18282164214298318116,8133239440749355053,23344838232264206,18231164048009856303,15007149664589647648,11516296886943084591,6235324013170836524,7353290632904835712,17667370581574661676,17667377363949522896,589138]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_46 : List (List Nat) := [[w0,w45,w1,w160,w6,w158],[w163,w0,w1,w2,w6,w19],[w191,w0,w45,w1,w2,w6,w19],[w0,w45,w1,w2,w204,w19],[w143,w201,w0,w1,w2,w6],[w191,w0,w1,w2,w6,w19],[w143,w0,w1,w2,w204,w19],[w0,w1,w2,w204,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_46 : LevelN true s22_T 6 s22_d_6_46 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 206 [851708459691474971,2512760114261323820,13246891643915776189,17368643973450172276,797050262924234672,122072209067229201,3311006296402949471,13411160795610460161,13896708472911412406,5478024468877815309,5623345426449828512,8081256534941637378,17383105050758068743,2238849480924245994,15783916795512685313,6691223545802653723,269286941912727564,1038148421067578,14672969537758628411,57319442938114208]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_47 : List (List Nat) := [[w193,w0,w45,w1,w2,w6,w19],[w28,w201,w0,w45,w2,w6],[w193,w0,w1,w2,w6,w19],[w181,w0,w45,w2,w6,w19],[w226,w0,w45,w6,w19],[w182,w0,w45,w2,w6,w19],[w0,w45,w227,w6,w19],[w154,w0,w45,w1,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_47 : LevelN true s22_T 6 s22_d_6_47 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 289 [539700350888386379,17442773404785523563,5766102861048110917,12808221806787635205,11488928525308613921,9036081592047558427,3310404886048307019,6865161784471567074,16069347941279475028,7740456797971877666,14394703096296378730,10557266713527681783,27127160548515593,206890981005082698,2472134929139445234,17439383477195557124,15050331323518464557,13166844661677228490,9804886358795641254,1294045343221374805,9224518686556942421,5533740094436073352,345845197864720517,5819264211810967372,13075363074553985544,9309749176729339276,17295927730996471910,6381477290393794619,3136900274320355509,655136328459]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_48 : List (List Nat) := [[w224,w0,w45,w1,w19],[w59,w60,w0,w45,w2,w6,w19],[w59,w60,w45,w2,w6,w19],[w231,w60,w0,w45,w6,w19],[w165,w60,w0,w45,w2,w19],[w165,w0,w45,w2,w19],[w60,w0,w45,w2,w6,w19,w166],[w0,w45,w2,w6,w19,w166]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_48 : LevelN true s22_T 6 s22_d_6_48 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 268 [765888640182794810,16082501224760973993,3833548652743755026,6343695043105632344,3665679799160609032,7255654339384901907,78266952678572305,17668430033085039088,5406587879944119085,16069693050607416502,12324977825464125234,662837321483135744,12369981192543023839,879010837954211840,12322693741481996299,9452477138154156080,16069937681841466864,18822542424805170,484817607629974192,17511044541407955882,17310441942353457965,17370106398577473053,17304006177418244112,10605400637720704045,4912851052911259983,3817293270439248607,12751029609690952751,7218691101993800657,16070021137405493504,3310219326894503746,12014042703063293844,107]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_49 : List (List Nat) := [[w270,w60,w0,w45,w2,w6,w19],[w60,w45,w67,w2,w6,w19],[w60,w67,w2,w6,w19],[w150,w60,w0,w45,w2,w19],[w150,w60,w0,w2,w19],[w60,w0,w45,w2,w6,w19,w158],[w60,w0,w2,w6,w19,w158],[w143,w60,w0,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_49 : LevelN true s22_T 6 s22_d_6_49 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 235 [17988271887340454959,12983308465895170861,409841047440462080,17510207540034404608,17594984182020363309,3310639338925461265,13906006293884895493,16070042896164904752,1094478158290098754,1084258193928893196,13883683904423182588,553995533779165434,242356839227600670,5993710850425045727,167441328584567552,18069658725517578975,3473980875907224877,5971551360476263179,16071013025393618423,4818575911077722930,6205380479004393227,51882513509719539,16074523490725636875,16282257439991920978,3312895261139984172,3310922858353335395,4590625948329526276,5971494666402587343,14174162090873007116,16145703735866164018,16154675935387508531,57153370574225988]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_50 : List (List Nat) := [[w201,w60,w0,w45,w2,w6,w19],[w60,w0,w45,w160,w6,w19],[w150,w0,w45,w67,w2,w19],[w0,w175,w45,w67,w2,w6,w19],[w0,w45,w67,w2,w6,w19,w158],[w143,w0,w45,w67,w2,w6,w19],[w201,w0,w45,w67,w2,w6,w19],[w321,w0,w45,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_50 : LevelN true s22_T 6 s22_d_6_50 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 192 [17970200086370538207,14968748127495213,792791865734914171,4818570350418964489,3310423443006303735,1598197352117690389,12682219034185018283,3666146897779043834,15218519710304985823,15289140412744887210,4012766855809925123,807265814671601531,3311049722031897467,2318779188162637126,18321451701781787565,15448154983578656522,16074421466403119823,16115618842855274850,13127415734608777986,17806970471420206256,3310620664371875602,7124648628383465398,8313363701053791774,16623735824971915127,6582958719150534128,3312506236757209951,3999960804570070]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_51 : List (List Nat) := [[w0,w45,w67,w160,w6,w19],[w197,w59,w0,w45,w2,w6,w19],[w59,w0,w45,w2,w6,w19,w186],[w0,w45,w2,w6,w19,w186],[w180,w59,w0,w45,w2,w6,w19],[w59,w0,w45,w199,w2,w6,w19],[w59,w65,w45,w2,w6,w19],[w59,w150,w0,w45,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_51 : LevelN true s22_T 6 s22_d_6_51 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 195 [14969966244066619644,3313190479889156031,10447478320724631366,12697668193727020284,5868999539448393907,15280622496440515283,16091888509097597658,16365505344924045768,3311025090840720095,3314422685786824551,12046551824462962567,16097586848126410225,2289814264297418961,16124907548810621427,3311024450404683122,17800353775735742439,6709787123428075313,5904721321455529460,16086197122365579036,3310218152824927697,2157931066899504952,6354003492217090324,3312259945720196593,86430486342005128,13469425556656525057,4593591420849268406,18118789845609024379,12118616512812379421,3665653238242417692,12844792847116731189,18123293526777597703,16134196231900481581,507778]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_52 : List (List Nat) := [[w59,w150,w0,w2,w19],[w59,w0,w175,w45,w2,w6,w19],[w59,w0,w45,w2,w6,w19,w158],[w59,w0,w2,w6,w19,w158],[w143,w59,w0,w45,w2,w6,w19],[w143,w59,w0,w2,w6,w19],[w59,w201,w0,w45,w2,w6,w19],[w59,w0,w45,w160,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_52 : LevelN true s22_T 6 s22_d_6_52 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 226 [17596372120093767603,2035546833721971501,9740713641828383611,10583234034445550303,8877470296268731184,16103527762109214195,8878760644547427121,16103532864195748319,11974499327179605138,3310641686915379264,8277383916214738777,17487304927074915372,9430287223354361901,2040684316361043452,1016762442577228511,1243632875506970100,2041289455455821586,2060728818021359388,13343586123525578510,10583231470413923615,3310642786429447670,17514363770775580873,16129974077453490221,1095236697273212562,10583206433997336051,4625461271564648902,1081725081321938420,4401196554520572147,14227679453419271249,3314230271337941201,11736205316901830714,13236169420283269620,9015641798392393904,17772013185226570757,15177939237331984209,10583313955197269944,3039360832266382836,16084785149882114783,31574434]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_53 : List (List Nat) := [[w0,w325,w45,w2,w19],[w0,w45,w2,w6,w19,w331],[w150,w65,w0,w45,w2,w19],[w65,w0,w45,w2,w6,w19,w158],[w201,w65,w0,w45,w2,w6,w19],[w65,w0,w45,w160,w6,w19],[w150,w0,w97,w45,w2,w19],[w150,w161,w0,w45,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_53 : LevelN true s22_T 6 s22_d_6_53 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 244 [12251684806032633825,4277297844494314043,3310350432591293936,6582993903416261578,3747768949818654479,17361651638965821187,9155660238350396912,230716035591546554,16070408078373171248,13835110844731297186,3313139555297915594,17856936547187687669,3319082559751453155,4251557133977389663,11736356636972589791,17364754330880135183,9008104019610835757,11798002887932177901,17524537677459983243,13452308370671245357,7726820095311964982,14072391983910270643,4195722332874863541,12698641780052762803,3523700572847552186,3310676919585037616,3311190001002405800,15227]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_54 : List (List Nat) := [[w150,w0,w45,w2,w19,w155],[w150,w0,w45,w156,w2,w19],[w150,w0,w175,w45,w2,w19],[w150,w0,w45,w2,w19,w158],[w143,w150,w0,w45,w2,w19],[w150,w201,w0,w45,w2,w19],[w150,w0,w45,w160,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_54 : LevelN true s22_T 6 s22_d_6_54 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 280 [13460041837845864251,3311785879004751052,12626866428794036069,16275789919239937526,12334789501082360881,3313438622705452720,12889261648908073931,12889208036092741310,13429077293087167410,16083994271991279091,2158864397611515826,14042185002411012158,3310248042627270096,14500232001216031260,4336389260904582148,3310674505504055040,14483582792545398866,3312875674936668866,3310799795608009228,2158152406822924232,17712759632509924205,487197296710147488,13812750853114690493,17307593866341759952,13533442421905460269,16162308018464407564,3429890955053630930,17525148660262740210,10430266066480241709,3311081268795112203,14997815995475460072,17562080053998673157,11572447512010382125,3313026224015262431,14640634709324921820,16106330151917058363,17295109959648670818,15195140942249254886,41906648576293120,14042043515550761211,2172332922501382]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_55 : List (List Nat) := [[w188,w0,w45,w2,w6,w19],[w290,w0,w45,w2,w19],[w0,w175,w45,w2,w6,w158],[w163,w0,w45,w2,w6,w19,w158],[w163,w0,w45,w2,w6,w19],[w0,w45,w2,w6,w19,w158,w334],[w180,w0,w45,w2,w6,w19,w158],[w330,w0,w45,w2,w6,w19,w158]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_55 : LevelN true s22_T 6 s22_d_6_55 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 190 [8241307848307445760,18318579748964210,9529668771477602783,10557266711917069042,5377416318903624617,25101794705776810,9237502976202920415,7124575882844315707,17294018479503974406,145291681940319533,10583198270855529161,6714289602687741432,12957649836575216351,1113713709477205028,1171764551402260347,17677155238629827295,16135304487796412080,1102306565122227824,15195058250507596027,15280532791331028756,14610204121503757007,2049946715300220882,18217869446279778783,17090583079237311789,1842781148847202092,292552617261519583]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_56 : List (List Nat) := [[w143,w0,w45,w2,w6,w19,w158],[w143,w0,w45,w2,w6,w158],[w0,w45,w160,w6,w19,w158],[w0,w45,w160,w6,w158],[w0,w45,w239,w6,w19,w158],[w143,w0,w264,w45,w2,w6,w19],[w143,w191,w0,w45,w2,w6,w19],[w191,w0,w45,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_56 : LevelN true s22_T 6 s22_d_6_56 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 210 [5976349281389325444,3170547481580539056,157068736536436486,10583394450521654575,6781851146368769946,6901715713913597433,10777202265136126461,17954774459989748053,10428415421107162669,545744340974043147,3223740479747010032,16113085575629618476,851957547092802770,851955045418327997,3311492502761909753,16071988885649669534,3310517222420381010,6619497560662007726,15125630752439385497,928550479224241115,13640767138913341689,16131381428919205965,8075023579362896,1085335484067930847,68362140068662019,17412805919379627896,2157335400765537585,3178967880926568309,6884928462227898031,19730859495925]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_57 : List (List Nat) := [[w143,w0,w45,w227,w6,w19],[w143,w0,w45,w2,w204,w19],[w0,w45,w2,w204,w19],[w143,w201,w0,w45,w2,w6],[w143,w0,w45,w160,w6,w19],[w193,w0,w45,w2,w6,w19],[w201,w0,w45,w160,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_57 : LevelN true s22_T 6 s22_d_6_57 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 253 [7052898897544228336,212477649955375872,3310419701825416696,17307556589252042815,13596419149409615405,5476556225575575302,5971496854872249568,16068872255271264062,3880470792224061521,7767481983339782623,13449384690250181536,13596590815965129228,16158121555694074787,2309047946290790529,18159076713829470208,651614991457136112,3310234756577419152,2628796459905066,17632789826378870265,9164252907857591665,10317167195034985904,8277552540800844730,5040758491772689909,6855213303998654532,8432163029635143972,7124423079727026293,8603236109528574,10424757785086396681,39177]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_58 : List (List Nat) := [[w0,w45,w160,w333,w6,w19],[w154,w0,w45,w160,w6,w19],[w154,w0,w45,w6,w19],[w0,w45,w160,w239,w6,w19],[w224,w0,w45,w160,w19],[w224,w0,w45,w19],[w28,w181,w0,w2,w6,w19],[w289,w181,w0,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_58 : LevelN true s22_T 6 s22_d_6_58 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 285 [13877197182030579968,3314300641407590159,11066252013640391006,16068854017177488139,12734385069862288114,10421269103258474384,17984547729773033813,3101741641705192493,11065872861559232779,3314561292571636447,12734538176382967807,3312277403330126512,18188400621573562118,14524866021181993695,17487673825062130367,10804943845448027437,17703784472912826553,1586457772867373,15335285138037016073,792681917288779787,22791835636174857,3312847234393713783,3310310212989718748,3312742291690676039,1170355980955103439,568262314993593840,13443519368921716117,2751130029755439775,10632468702258933235,2690453753633694431,17615080497062856642,68167453750058882]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_59 : List (List Nat) := [[w181,w0,w1,w361,w2,w6,w19],[w0,w1,w361,w2,w6,w19],[w28,w0,w1,w2,w298,w19],[w362,w0,w1,w2,w6,w19],[w28,w0,w1,w2,w204,w19],[w228,w0,w1,w2,w6,w19],[w282,w154,w0,w1,w6,w19],[w154,w224,w0,w1,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_59 : LevelN true s22_T 6 s22_d_6_59 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 180 [1695455639962119,3581787816440078338,17560574766250664179,6637123655187155488,8576486245198158875,1926339561506865439,3581769083458227471,5533693364299427267,14827192209601835018,279054300931276813,8973329605327286403,8583438895807299591,6163306932125509700,576601532936096523,9811948966302142531,1021137536782193920,2]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_60 : List (List Nat) := [[w326,w154,w0,w1,w2,w6,w19],[w154,w0,w327,w1,w2,w6,w19],[w0,w327,w1,w2,w6,w19],[w282,w0,w1,w2,w288,w19],[w363,w0,w1,w2,w6,w19],[w282,w0,w1,w2,w204,w19],[w364,w0,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_60 : LevelN true s22_T 6 s22_d_6_60 := levelStep_fast (nl := 616) (nx := s22_x_5) (decHints s22_P 121 [9259882502341900294,1982065585381629723,15353152367035971336,721882023831046274,1294327782522618884,12880765232024612932,6702205352755010332,12682625492449993696,459438403618614787,432863072281560672,558]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s22_d_6 : List (List Nat) := (((((s22_d_6_0 ++ (s22_d_6_1 ++ s22_d_6_2)) ++ ((s22_d_6_3 ++ s22_d_6_4) ++ (s22_d_6_5 ++ s22_d_6_6))) ++ (((s22_d_6_7 ++ s22_d_6_8) ++ (s22_d_6_9 ++ s22_d_6_10)) ++ ((s22_d_6_11 ++ s22_d_6_12) ++ (s22_d_6_13 ++ s22_d_6_14)))) ++ (((s22_d_6_15 ++ (s22_d_6_16 ++ s22_d_6_17)) ++ ((s22_d_6_18 ++ s22_d_6_19) ++ (s22_d_6_20 ++ s22_d_6_21))) ++ (((s22_d_6_22 ++ s22_d_6_23) ++ (s22_d_6_24 ++ s22_d_6_25)) ++ ((s22_d_6_26 ++ s22_d_6_27) ++ (s22_d_6_28 ++ s22_d_6_29))))) ++ ((((s22_d_6_30 ++ (s22_d_6_31 ++ s22_d_6_32)) ++ ((s22_d_6_33 ++ s22_d_6_34) ++ (s22_d_6_35 ++ s22_d_6_36))) ++ (((s22_d_6_37 ++ s22_d_6_38) ++ (s22_d_6_39 ++ s22_d_6_40)) ++ ((s22_d_6_41 ++ s22_d_6_42) ++ (s22_d_6_43 ++ s22_d_6_44)))) ++ ((((s22_d_6_45 ++ s22_d_6_46) ++ (s22_d_6_47 ++ s22_d_6_48)) ++ ((s22_d_6_49 ++ s22_d_6_50) ++ (s22_d_6_51 ++ s22_d_6_52))) ++ (((s22_d_6_53 ++ s22_d_6_54) ++ (s22_d_6_55 ++ s22_d_6_56)) ++ ((s22_d_6_57 ++ s22_d_6_58) ++ (s22_d_6_59 ++ s22_d_6_60))))))
set_option maxRecDepth 16384 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s22_l_6_0 (LevelN_append s22_l_6_1 s22_l_6_2)) (LevelN_append (LevelN_append s22_l_6_3 s22_l_6_4) (LevelN_append s22_l_6_5 s22_l_6_6))) (LevelN_append (LevelN_append (LevelN_append s22_l_6_7 s22_l_6_8) (LevelN_append s22_l_6_9 s22_l_6_10)) (LevelN_append (LevelN_append s22_l_6_11 s22_l_6_12) (LevelN_append s22_l_6_13 s22_l_6_14)))) (LevelN_append (LevelN_append (LevelN_append s22_l_6_15 (LevelN_append s22_l_6_16 s22_l_6_17)) (LevelN_append (LevelN_append s22_l_6_18 s22_l_6_19) (LevelN_append s22_l_6_20 s22_l_6_21))) (LevelN_append (LevelN_append (LevelN_append s22_l_6_22 s22_l_6_23) (LevelN_append s22_l_6_24 s22_l_6_25)) (LevelN_append (LevelN_append s22_l_6_26 s22_l_6_27) (LevelN_append s22_l_6_28 s22_l_6_29))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s22_l_6_30 (LevelN_append s22_l_6_31 s22_l_6_32)) (LevelN_append (LevelN_append s22_l_6_33 s22_l_6_34) (LevelN_append s22_l_6_35 s22_l_6_36))) (LevelN_append (LevelN_append (LevelN_append s22_l_6_37 s22_l_6_38) (LevelN_append s22_l_6_39 s22_l_6_40)) (LevelN_append (LevelN_append s22_l_6_41 s22_l_6_42) (LevelN_append s22_l_6_43 s22_l_6_44)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s22_l_6_45 s22_l_6_46) (LevelN_append s22_l_6_47 s22_l_6_48)) (LevelN_append (LevelN_append s22_l_6_49 s22_l_6_50) (LevelN_append s22_l_6_51 s22_l_6_52))) (LevelN_append (LevelN_append (LevelN_append s22_l_6_53 s22_l_6_54) (LevelN_append s22_l_6_55 s22_l_6_56)) (LevelN_append (LevelN_append s22_l_6_57 s22_l_6_58) (LevelN_append s22_l_6_59 s22_l_6_60))))))
def s22_x_6 := toC16 s22_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_n_6 : 480 = s22_d_6.length := by decide +kernel
def s22_d_7_0 : List (List Nat) := [[w60,w9,w0,w1,w2,w6,w19],[w60,w0,w1,w2,w6,w19],[w231,w0,w1,w2,w6,w19],[w337,w9,w0,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_0 : LevelN true s22_T 7 s22_d_7_0 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 265 [12805175552306027676,840777913073447668,5440831308219525915,13590926464870822219,13092450859784779184,12342975331624596913,9366677622171061067,12730368847588051835,6893809313689284787,17335472340689154998,11246808981838118753,17366718751396510385,16481682481770443058,12365769442998342389,6920813318997019072,12709181995888347036,809245736442725994,11814544926563872955,6610164609416803760,840953817989760432,12735154710846876427,66059393047984821,125919761085935627,840937321134819776,9830351412759366571,13884800079914369423,1971244146902784133,6161584571549506457,614771593049182043]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_1 : List (List Nat) := [[w337,w0,w1,w2,w6,w19],[w0,w1,w2,w6,w19,w272],[w300,w9,w0,w1,w2,w6,w19],[w300,w0,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_1 : LevelN true s22_T 7 s22_d_7_1 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 274 [5928803376914852898,6350730481723226427,6177130545624138373,2690220739416696098,14238505448873665829,14248199256383670411,14437233895014122939,13313755066251983979,13296236359344413573,1510537371234057349,10210838499927847983,9753490283089583963,13599670462900449615,9405868342716881723,13387444364954573704,17708629525672342977,1976054926735621163,9637157136594886109,14395410656161127356,7789938845217977783,1975994978853722988,1966931434274674207,1133705649360604987,7778760814551235518,15932447388672462427,6620561607839669213,14832538918536529336,14446570992522675911,2007916993765564663,2378043272]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_2 : List (List Nat) := [[w365,w0,w1,w2,w6,w19],[w9,w32,w0,w1,w2,w6,w19],[w9,w170,w0,w1,w2,w6,w19],[w23,w9,w0,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_2 : LevelN true s22_T 7 s22_d_7_2 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 302 [6221200709029007973,10643453381238426754,2906372230962984379,6175035816697770564,9594115646843864354,5429535014944064082,13021678280385132046,6560556598984133396,11250473121257069371,12895127030026947484,12329461234119977745,1229002768787670159,15274719800269577372,1056968547754527563,7306747813388507163,13371404671624614229,9830375403355159637,9347724362833757798,9286164394589031179,9836082467512522166,14448253931243314796,1983262543596381894,12733788168224742556,14393814880930361530,796111337128390935,3154425973349440267,9286153098932765019,7785717122630518199,56172]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_3 : List (List Nat) := [[w9,w0,w45,w2,w6,w19],[w28,w9,w0,w2,w6,w19],[w9,w0,w1,w160,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_3 : LevelN true s22_T 7 s22_d_7_3 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 244 [12759113116833986150,13094980749234916026,7713376482792027130,10312051231817415595,10086030988945335731,1925783431865768079,10312750200677051307,12734685212386420247,10355448698295261434,13387707130781692346,11289288908581026240,6595551391212350379,9321070799098043276,1960183817007591864,3394375329560382220,14684860816872488125,1956172040798677083,9803765196242275275,15806377404271414219,13598842395084057784,13311550378927459517,4253491658219291061,9344978403079162635,12370011104825269121,8285137240905508968,13452446609120435883,11280022734895033216,2827]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_4 : List (List Nat) := [[w282,w9,w0,w1,w2,w6,w19],[w0,w93,w1,w2,w6,w19],[w0,w1,w2,w6,w19,w277]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_4 : LevelN true s22_T 7 s22_d_7_4 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 223 [5024821103472800176,17446694100027945499,12370123872872298036,12401506671538146059,13669615687595394928,17648113466524966721,12731881453693442849,13313966833663363956,17085191067060474596,5428232494285114049,1230807293645600331,2322639952195539888,5417090813937843295,9055624928297987147,9076425247658002384,14393940283524705708,2238034761076542486,3128983505226613016,14323635701104471137,14323835420428126150,17761190243295741639,10366152590847647472,17906047569876218110,917591878533647600,73479950139]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_5 : List (List Nat) := [[w0,w366,w1,w2,w6,w19],[w10,w0,w45,w2,w6,w19],[w10,w0,w1,w160,w2,w6,w19],[w282,w10,w0,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_5 : LevelN true s22_T 7 s22_d_7_5 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 285 [1302974472808439477,5931542049815890964,4274557436428834390,4981562914243304377,5278878835953719333,8583322568660177989,13913615351669264753,1419033102802609658,2274104584162012945,15766771782220098654,3503548889195179838,12429219166978758611,12329449423818173565,146393459643756801,13080797136041521271,1751772845246515201,12426833010474134700,4057088288932677804,1071531086960295180,12759934633452352529,12430532445013389585,12329448943828391123,809510969644907200,2445484566831708939,17126201461003960752,237]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_6 : List (List Nat) := [[w60,w32,w0,w1,w2,w6,w19],[w61,w32,w0,w1,w2,w6,w19],[w61,w0,w1,w2,w6,w19],[w120,w32,w0,w1,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_6 : LevelN true s22_T 7 s22_d_7_6 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 262 [12683456494973635403,11458405651146452997,14048046781839442433,670942888859467793,12326353368724211055,5452534563164146603,8523989229182655307,8596088628558908235,14988454688961805131,17086096118211627783,13765092859515240620,5452922365019468223,9010236931753847280,13560139967682536631,13458080281531822340,17303308814982691587,5454691144181947148,14906592380990618926,14174440252212312778,776818698920518842,16843140238380879997,265962833458744240,17559785402511114672,670755847741062068,13890163855802171663,17496209260348219139,14115337588004265894,17564262782139660784,122410613541387446,66232453939227]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_7 : List (List Nat) := [[w120,w0,w1,w2,w19],[w194,w32,w0,w1,w2,w6,w19],[w194,w0,w1,w2,w6,w19],[w32,w0,w1,w2,w6,w19,w167]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_7 : LevelN true s22_T 7 s22_d_7_7 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 234 [1220773721082207036,17356656618810063964,13911356416536998847,13979699962258252736,17502057355018040256,136164685747654614,1324568638325424,959243634806361167,5331892586139223042,16933550757923155744,2372248014134640875,1058917684349108914,16945280732027075051,16934731417456367567,1112366569350359961,22606581500415664,2114885679693693956,7916051585507356445,18219715872569544141,2170875599209308249,17928774925613342061,7902118436540979172,15018886054814620525,2139621963949136646,41669997495]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_8 : List (List Nat) := [[w0,w1,w2,w6,w19,w167],[w283,w32,w0,w1,w2,w6,w19],[w283,w0,w1,w2,w6,w19],[w149,w32,w0,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_8 : LevelN true s22_T 7 s22_d_7_8 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 277 [15119101671853643151,13177338088609864918,1329073633126127613,994571614284508525,16122035496780209421,966541569981797905,2120388206093208861,947758230520294765,4309306083975695821,1058346458628733709,837388075925564395,12712831407056021936,202427787977121280,771647246695856,3110579978350111531,16070538943678820896,3101620058976094993,3157337742131641275,7719705460478431,3101585047697797147,3110579979174460850,49551690982097072,7863481421370798091,17415998424858302317,13381242053283225927,18428542672126870457,10380674060227057421,17438541417499654767,67570586103333596,68167106035668978,99746306]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_9 : List (List Nat) := [[w149,w0,w1,w2,w6,w19],[w32,w170,w0,w1,w2,w6,w19],[w23,w32,w0,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_9 : LevelN true s22_T 7 s22_d_7_9 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 237 [7306568288213209717,2470038733125580837,2682909207867667852,17982889960499665131,8643113978591061248,6094534565190324805,9130209975679992386,5777912118165768171,11501834921263045877,2518904778831756983,9128826454877057573,2214004920683528823,18226386682388759569,12875838763685732331,2011752992661878642,612339408810232651,11681757894985038751,3670627971017858859,12732435570250185852,2450485051248210098,14926476363052203599,17442760982652455710,987100576689668637]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_10 : List (List Nat) := [[w32,w0,w45,w1,w6,w19],[w32,w0,w45,w6,w19],[w32,w0,w285,w1,w2,w6,w19],[w28,w32,w0,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_10 : LevelN true s22_T 7 s22_d_7_10 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 272 [5409215361921103735,5433112787653279279,418724500447277727,10948554953008913656,13636700733139974783,14959578837851771620,17575780742991044383,17524032826362237725,13021650210629108509,5407399167770289337,8606917325216657166,16839351217030037039,8041736165933387251,16354681145872329215,14059669803344535025,17372065678858238385,3593823153247859177,1449578820803960318,4746549582006328987,13021706089643110914,17013277694637173797,4909252284009045359,177736074811731035,16479719668713865695,2516468900736053024,17415903661566919090,13020534279740327302,13381232944278904577,17632081534803817401,15052373234523879122,13669952042430682308,5502215443781983057,5414651327249402700,453921806]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_11 : List (List Nat) := [[w282,w32,w0,w1,w6,w19],[w66,w0,w1,w2,w6,w19],[w0,w1,w2,w6,w19,w349]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_11 : LevelN true s22_T 7 s22_d_7_11 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 240 [81629946711687680,866009443158917665,16103515486889451643,15789687340162550400,17415421623157263055,18282283223987759117,553972637436651533,8897946812193708802,337788758358693547,12734966141649880582,4746612978711477003,11247089231507141128,1565758481715868075,792891576063557979,667059803289664176,840937321134819776,12793648013622578091,1346877626461655728,3110704397855877921,12838367304859978507,6607939513943535029,12817445043671268790,12876548566154261170,12875987833888385904,12732435615722943152,4379]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_12 : List (List Nat) := [[w0,w367,w1,w2,w6,w19],[w16,w0,w285,w1,w2,w6,w19],[w28,w16,w0,w1,w2,w6,w19],[w23,w170,w0,w1,w2,w6,w19],[w23,w170,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_12 : LevelN true s22_T 7 s22_d_7_12 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 299 [16939472447758343861,2670952428506886465,16953615317824005477,12759238273318756021,12890874348915941054,6455169769413101902,5913813102686720324,15338913665587242418,2619711458822479556,12732528750402391748,13047309660156198960,6562123171998931845,3508500954249059089,13093765509194435328,5570192200669863413,5533532352598095180,4793334272903498955,9154933617306831908,2355578901356482844,4793334208724512946,2673099790561320740,12845436384968387358,14043382472387075997,2172306863620810024,4992594428751783237,5870932]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_13 : List (List Nat) := [[w271,w0,w1,w2,w6,w19],[w343,w0,w1,w2,w6,w19],[w170,w1,w2,w6,w19,w27],[w170,w0,w45,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_13 : LevelN true s22_T 7 s22_d_7_13 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 302 [2159513784128263880,13311325175601591796,1799229168552328027,13511044464618735701,368723803592409589,1956063232046695717,4805438132036379058,6944819034838484743,5454065095395713056,12682627707842072811,2602776083053694721,1058605306982871106,5671162367329698308,1826583844406750187,6075955482802790929,5278453034465465730,1264484092960986181,5899471442472911401,17590479749022817778,368723588291109412,16963771078607730693,2179483086537895697,13066140033709231896,16135083677220314814,16973703350696695377,24184768679963545]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_14 : List (List Nat) := [[w170,w0,w45,w2,w6,w19],[w69,w170,w0,w2,w6,w19],[w0,w45,w1,w2,w6,w19,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_14 : LevelN true s22_T 7 s22_d_7_14 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 224 [17448199627817102114,8739040944048080157,16975954219736820551,12800670439296594193,1232049722567497214,11437432125627896354,5674170639918948331,7298528035657280329,6825464193976984965,5671486731281413611,815361258859218775,2517147491835964395,4923819015854498395,2098134877863668565,2157467011126626333,15560221330839225285,15633434606254814177,12839992143823864273,7017134978693996021,16073496824343761249,13164421088831173217,18]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_15 : List (List Nat) := [[w0,w45,w2,w6,w19,w27],[w69,w0,w2,w6,w19,w27],[w0,w285,w1,w2,w6,w19,w27],[w28,w0,w1,w2,w6,w19,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_15 : LevelN true s22_T 7 s22_d_7_15 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 242 [952183352467729889,5052460671224188365,17501381905724301791,2157843302881392157,7706060382184545670,12757907004109951345,13583185327586110227,15048802029872597083,14305046252680129744,15050140251422381499,949738033733381328,7884990553691852061,15911448869877503773,12741735375267151056,6580345856127579568,940462997814912341,7503604057464578595,12848026799287976552,2151351215870530997,7807984475417950237,6582157874381817366,6593982509906523477,14653529131156268975,6289130016092]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_16 : List (List Nat) := [[w0,w351,w1,w2,w6,w19],[w0,w1,w160,w2,w6,w19,w27],[w282,w0,w1,w2,w6,w19,w27],[w0,w1,w297,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_16 : LevelN true s22_T 7 s22_d_7_16 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 289 [1261319886760646332,1738142159228498267,17435612118114230619,17436736831536610247,7807935243737611451,6597526619674336104,9635598432139218011,9349225994367502255,17663612455027012088,9664147017850770881,994465537264715810,15185046313618967602,12948078550644281889,1230850224225825712,3517543452632789540,8147136463535873309,1955200288757570418,10015354805642461616,12948046500689553159,2094578516090532528,1211975248125165847,7052362196520635410,30107730976900620,121632430361071725,12734978860684869905,1036354837360278747,2147380419182909143,2128778125315068368,14471378]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_17 : List (List Nat) := [[w300,w23,w0,w1,w2,w6,w19],[w23,w0,w215,w1,w2,w6,w19],[w0,w215,w1,w2,w6,w19],[w283,w23,w0,w1,w2,w6,w19],[w23,w0,w1,w24,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_17 : LevelN true s22_T 7 s22_d_7_17 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 289 [854396244460993660,12875999901743439627,9803873524957367728,12848607951852436588,16132172856413773265,2157630902767776896,14879758709383977767,14001529456112945286,17416214507151673031,17991649579323326455,1639633201703018487,17784073206073050767,12738275273817679645,9736210379559714992,6982486508848245868,15111484161040867180,13284261201316262610,2157706642159601349,13434764472406715799,4321199113093960625,16099356848102861928,15548333324812929905,3277682612767590338,13328388633929111582,2159414232618266800,15783756645532425175,2456711113139674923,15783756646017859611,15783756646018922480,15842306407189831467,12732151142883177138,3101620095557884784,17487620148044696334,9795658024071471034,14299455672482394667,17488464574870461943,804785178737854493,3855646651722507]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_18 : List (List Nat) := [[w0,w1,w24,w2,w6,w19],[w23,w0,w1,w2,w195,w19],[w0,w1,w2,w195,w19],[w23,w354,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_18 : LevelN true s22_T 7 s22_d_7_18 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 252 [3110703931930116123,12875838661093617776,2157262412882030768,7502416852781392023,3110582922692910891,194638847336906928,13187299178087910187,12685233533224026802,12732433403029160624,18283629204949807282,17712012786589968157,3168033838386503578,13478758816665427742,912011844550331916,14028924781713826271,16077301893654491328,12879593307484584833,2157452378224729586,15842496841780420361,3119057145115677151,14821560493679153631,2440683113889002160,17559749024138048187,16098431262867262663,4289993061417793425,2158853224746671196,10511167588434402473,12699934533451903675,9318474490820108979,906384131603310677,2599229154806956511,6075886216550093377,6144128786857563522,1433]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_19 : List (List Nat) := [[w23,w0,w45,w1,w2,w6,w19],[w23,w0,w45,w2,w6,w19],[w23,w69,w0,w2,w6,w19],[w23,w0,w285,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_19 : LevelN true s22_T 7 s22_d_7_19 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 299 [16134460082951667378,17411443766251618193,17974392806585608733,17755096725624679655,8586969698219624221,3110694445423009271,7574477039753694827,1697597170495205137,801942187798294892,804749238456843275,13669086903695352287,3128923652876893229,12856121031939263243,17843789399602201266,16116727174498585117,2161061378748447649,13189766960439307242,12877904454993059314,17489360501735600306,16073654460343900189,2206529693138493345,2166830702160587531,12732433378078802610,12817010472135630322,16080994233773394723,12732435568511726769,12837084257975779506,12818008749213135550,2157981444506432176,14327557593875033080,13169289225256224455,12861303906121070530,2499692074739216562,12876319866266957234,13065138990983721648,2259720981174573861,10511222150786893012,9390668578284512697,14393716274211369138,635482323534375]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_20 : List (List Nat) := [[w23,w28,w0,w1,w2,w6,w19],[w23,w0,w1,w160,w2,w6,w19],[w23,w282,w0,w1,w2,w6,w19],[w356,w0,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_20 : LevelN true s22_T 7 s22_d_7_20 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 284 [5873088073549924460,14635479399880091781,15802370564789377995,1735412553037766492,796152730722904197,17691746331473201163,6164779712668789277,536048364322521096,13083483632889965355,5848788521790807538,16081096189602507807,3101588346803238065,3102429747996701195,826176520374509746,3098951539973226871,12876557152538179447,15837222493026826160,8970285497983255218,795777085593037602,802400170556009435,1608314378926107403,13296159323783559185,7306286907350629203,1303142385191335973,10024441127913238875,5773483127855194661,140176678777803352,23762117202]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_21 : List (List Nat) := [[w356,w0,w2,w6,w19],[w315,w0,w1,w2,w6,w19],[w315,w0,w1,w6,w19],[w359,w0,w1,w2,w19],[w354,w0,w45,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_21 : LevelN true s22_T 7 s22_d_7_21 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 285 [3076485877786480987,9403550659983302530,1301574483489950760,140704511361675660,12816998747612840460,1234098587146329591,16934577739291441921,1264386700719976564,1302683849096892708,2315091130142367216,4222193019777664,2594337422790623748,1264458318376608800,2159512038382706162,9321094569001009692,9277850716566657217,12829630478533427215,16408236013425586451,12793627122916327666,13969933076244730387,2488279209219437491,2158844760957366843,7358344893888061804,1690839474301834849,17559832275117088240,3842769697660546077,880385418113028111,2610279647006773797,5583682]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_22 : List (List Nat) := [[w354,w0,w45,w2,w6,w19],[w69,w354,w0,w2,w6,w19],[w60,w0,w45,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_22 : LevelN true s22_T 7 s22_d_7_22 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 209 [2168977861428245729,1689379460299276767,7740313497453404439,16938385772857333425,4107556855488720865,4843976765406429663,16080197389263651913,1740738366634613953,8233238529298498949,2466669338961266519,5484807867585624843,16308062081322773285,5919229941689492913,409839405974493104,16072715809666950832,945751652283059905,16912337437633222687,12322036644219603712,15122808074634580447,813932235546997938,12324857166879726411]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_23 : List (List Nat) := [[w0,w45,w1,w67,w2,w6,w19],[w59,w0,w45,w1,w2,w6,w19],[w59,w0,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_23 : LevelN true s22_T 7 s22_d_7_23 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 252 [8935052798362509057,1709919600151299553,15122839803098378107,2161091980520524851,12493380191418521437,4240935074026041102,18084153588647907807,2408136328642393697,12510188270250696177,7473267795867800752,13148113385626761142,2160269727651772087,2157243471299211802,17400528589110689725,8863961411043168081,12810409669618155968,18289645284543558087,16072817104706858269,5906392647358534113,5905030411395538043,16275863347926393311,1257002066099959732,14345809207347603670,12811529036324305777,7934764604540303291,17483501029910110687,1788233751305821725,8897725011498586609,1414657036336959937,2021689128728165243,2256858482529242396,1016822978445188597,8871100728267799419,28]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_24 : List (List Nat) := [[w65,w0,w45,w1,w2,w6,w19],[w150,w0,w45,w1,w2,w19],[w150,w0,w1,w2,w19],[w0,w175,w45,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_24 : LevelN true s22_T 7 s22_d_7_24 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 226 [5425459519661846801,17419393341200427793,2004628512616599069,14051420972343471166,3869402274454362880,13456808470390705872,16627256698174578163,13816959985302617008,17428714019060167142,16072288368982089473,11024724755216202961,13236415613690130171,18181558727338922743,17273485691755383325,17428718480809647873,17428771257418112772,10312665833141301175,16073276400456371963,12737227784712600305,12747086570415173827,18427869716375608819,8897747240968190875,2157442276456069423,13343988654854048858,17302251283783848695,1945584789488618781,152841238776381472,148321778819720880,2319105313100187966,1065151899341156831,344134386697]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_25 : List (List Nat) := [[w0,w175,w1,w2,w6,w19],[w0,w45,w1,w2,w6,w19,w158],[w0,w1,w2,w6,w19,w158]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_25 : LevelN true s22_T 7 s22_d_7_25 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 251 [9225641429625344544,2328965655428858944,13478072685492707848,9044930590620457,4629702968231921696,18280623119684423744,2810210825801563421,16073913178197799391,13677710309931618721,18146113264436456637,16130504021862534941,15056310690230706946,17509429292457393661,3311556262063063085,3204026805102574944,207025193193241959,8435090880517705479,18054927609392491323,3593680087567634384,14036546925389595332,9236317355441335250,18433755723742425563,14037684704072445008,18302014202765496562,7858628584215141647,1090401967090497324,8058363791260396677,5834180689204004605,15830930851623588546,3471700052227048379]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_26 : List (List Nat) := [[w143,w0,w45,w1,w2,w6,w19],[w143,w0,w1,w2,w6,w19],[w201,w0,w45,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_26 : LevelN true s22_T 7 s22_d_7_26 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 228 [9009400696926480,721384334843883528,12682611600331223293,17636101418020523009,17438785342583889693,914314433048653869,15808180600868719618,9800431748889030913,5529025868347519920,16130732978324964063,2445458236069892866,5477728157830152735,342323864443603915,2341909244125400064,12865852623576304816,18243803772590273740,7311354732711736573,16725131928237430,17429457623927935455,717549345449172509,11599600649136124383,2160055941196259577,4925533774799851647,2604557888566673189,189419470252561394,20613]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_27 : List (List Nat) := [[w201,w0,w1,w2,w6,w19],[w0,w45,w285,w2,w6,w19],[w28,w0,w45,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_27 : LevelN true s22_T 7 s22_d_7_27 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 271 [2699082440711148069,6217033770234697302,4549290630775028027,17985704710263534933,6142669395615425952,5278872233780258137,15122836145304650789,3310728622354865654,11091277657943446561,2648805365407425772,2161386889297684084,2604244022589334671,4270277621239465764,5675211058938857145,17416714198905864777,14178478278022207544,13025749475639392388,5849600633133037452,7185611726900640588,16275865146095508326,13596841491425009139,7052396003243123916,5533600569776283120,5777540158951738571,14636719538558075615,10138389471646632780,213175474]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_28 : List (List Nat) := [[w0,w45,w1,w160,w6,w19],[w60,w0,w45,w2,w6,w19],[w0,w45,w67,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_28 : LevelN true s22_T 7 s22_d_7_28 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 250 [8284376882713796080,1359955697788813440,8599770423482789638,733964008430264327,9728583888860477999,9697947679661786496,601240823976757807,8580165828623243273,17875595591862162807,13408024236316660013,483779278080619514,13920050008073153387,2157471809146117920,17303637983208071050,1265843513759568429,12802514497004757744,2279348186266970896,16116987445638073931,4768731678765658658,8227502723906740959,9380418218730572464,1205470166318170268,12496944857467727345,18084997583060218335,3312717342901457837,2512940619838709666,4257616272211468573,3310446034817849009,16117595462457037282,3047490587385634]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_29 : List (List Nat) := [[w59,w0,w45,w2,w6,w19],[w65,w0,w45,w2,w6,w19],[w150,w0,w45,w2,w19],[w0,w175,w45,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_29 : LevelN true s22_T 7 s22_d_7_29 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 272 [12759167859347165919,8896714950985535991,13237963621646448566,3665669709757623799,4840802946657758706,16077315288609140210,3593727036897080626,17373787540212620316,5906384097624827165,3665783983957610107,3312453461222487990,3665845631755411347,8867056031429242364,13236580346301177723,12398879463482831303,12760581669117632095,1226155511963135475,1928914287790907681,16082544403427995742,234995331381526850,15023238896071935955,6065772274062801607,13816956686742773563,4818635496482910694,10533342434587454968,17384703197388878559,3428074634907606930,1953985415039229433,16110552279848567263,10591413952236616258,661883541398569695,2512728277859115298,2616083267404901882,342841067030814400,7740325717997707042,154516765436712624,17479646625913409576,2595458779713766701,316025341072]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_30 : List (List Nat) := [[w0,w45,w2,w6,w19,w158],[w143,w0,w45,w2,w6,w19],[w201,w0,w45,w2,w6,w19],[w0,w45,w160,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_30 : LevelN true s22_T 7 s22_d_7_30 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 305 [18096271796779360991,1091047562349089581,5833585574735453685,16088579647220755645,16079308559096947377,16125734350953059154,3223782098779051346,16077941788152881085,14687015612692952658,17893609808252170466,17658381390115018029,14338742986117871184,13534103936267784050,3312031129717355203,17915846015204674661,5971708432024188205,1359890159691112973,14317061324004866821,3310254437040467444,7074574820206370661,879010837954306783,13024494560523591152,4259830623266720956,17636180575624765186,8443675712180761645,14749512306951335410,12847867092374052612,7124449699155457228,8616639970990420515,2610846110634456164,15217097042174291442,17448142607512453855,2683903632626129312,14136229750302022159,10709826139093671460,5278856781441344548,3314406194125075609,6209900315907645411,11070685120002679519,11045955463687412271,11742734031767757535,16113108570080912121,16110047529477732434,3312848530148660322,13373289174119624598,506263]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_31 : List (List Nat) := [[w0,w285,w1,w368,w2,w6,w19],[w181,w0,w285,w1,w2,w6,w19],[w181,w0,w1,w2,w6,w19],[w28,w0,w285,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_31 : LevelN true s22_T 7 s22_d_7_31 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 233 [2891844808380625490,2532800759987334235,6639504191752930946,1322744795602111821,6651057282836760168,6163216933892284966,2245096289587093378,2461149197398165444,16099361960910154860,18258401521957338210,13511629827301434925,13149450811148580911,8970163770574466069,15568369632324578412,13990086661400702811,14323355303018573302,13127421633678001863,17883580987622305660,2685590266743980609,13127414718147221848,5919378736531260453,10675332759366685733,24047338580]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_32 : List (List Nat) := [[w226,w0,w1,w2,w6,w19],[w300,w28,w0,w1,w2,w6,w19],[w369,w28,w0,w1,w2,w6,w19],[w182,w0,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_32 : LevelN true s22_T 7 s22_d_7_32 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 252 [6938956465131796464,843363910540092960,2447221544087434427,13845267303660396288,1359843129097863662,2451100318954430467,4773888193919598594,13452113227735741474,15331609610045668529,6176788001829798324,1985480621728029576,9807575239860216056,17895991468875086972,5570209588580146042,2199183052876831580,9815121358814820379,7306287117582317659,13044445390847903109,6223611002424245123,2259464477119906134,6175947312348394929,6378650962230792680,1294044998674624088,1485133957]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_33 : List (List Nat) := [[w143,w28,w0,w1,w2,w6,w19],[w0,w1,w227,w2,w6,w19],[w28,w282,w0,w1,w2,w6,w19],[w0,w1,w160,w2,w333,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_33 : LevelN true s22_T 7 s22_d_7_33 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 271 [2462824363216849867,5484061961363410005,1982076279036408543,13026668293966340648,9566984504912940220,9261652856897085442,917802007500027928,153219716872915788,5849600630964226054,2328401743782086656,13311246028720065664,914453956724676355,7259949438705600715,5195889213894544231,12731873749523461380,2622894344027353091,2002917818346292562,6682415233662853560,72552314183404491,2693960890692293918,2534332463440756866,8078645244789116173,4254506621501316464,3503762215]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_34 : List (List Nat) := [[w154,w0,w1,w160,w2,w6,w19],[w154,w0,w1,w2,w6,w19],[w338,w0,w1,w2,w6,w19],[w282,w0,w1,w160,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_34 : LevelN true s22_T 7 s22_d_7_34 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 285 [12715633361922557952,182521895662432434,9405808847324627442,16080985045415943979,3107680214867686258,1011940684354319071,7523531413042228002,804784749287994079,13478071966261538999,8134259323616045867,3135908452924717759,3101584923854310187,7002519842531843874,12818001762487295787,12876319867021734064,804749290037752496,2341898267324320555,13475817371534904322,9729558634449386443,13024634195236883599,9223455623500582076,12739278191484521224,289362377954085644,8607509213632135176,2234756142781726728,650803153555274132,13355274238010852613,505239]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_35 : List (List Nat) := [[w224,w0,w1,w160,w2,w19],[w224,w0,w1,w2,w19],[w283,w282,w0,w1,w2,w6,w19],[w370,w282,w0,w1,w2,w6,w19],[w339,w0,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_35 : LevelN true s22_T 7 s22_d_7_35 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 265 [8897873715079133499,36690134288318651,4620771480342110728,9232520523895940356,22608166690106866,8886167743262864674,13097514705071311931,16078889603841898419,12722914192248274816,16079735091112232887,3310305015468257424,10439203820981156774,4616198081206192160,34633519046980576,9577648362807083,3098670242372837410,288986843116122848,3110584022263705406,15001504987465388288,4805939833609257473,8424908285645571618,13525642202839954548,18270844703675731646,17200459457968910314,4533793229933503043,16999749726203757092,4]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_36 : List (List Nat) := [[w143,w282,w0,w1,w2,w6,w19],[w0,w346,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_36 : LevelN true s22_T 7 s22_d_7_36 := levelStep_fast (nl := 480) (nx := s22_x_6) (decHints s22_P 134 [12684421394639554048,1090054925627426736,576495937212514821,288265567984427211,8277335749519258142,4949176847672930635,342841066815143972,13496074476903073282,569578279551920,288267898075221698,4545186906628]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s22_d_7 : List (List Nat) := (((((s22_d_7_0 ++ s22_d_7_1) ++ (s22_d_7_2 ++ s22_d_7_3)) ++ ((s22_d_7_4 ++ s22_d_7_5) ++ (s22_d_7_6 ++ (s22_d_7_7 ++ s22_d_7_8)))) ++ (((s22_d_7_9 ++ s22_d_7_10) ++ (s22_d_7_11 ++ s22_d_7_12)) ++ ((s22_d_7_13 ++ s22_d_7_14) ++ (s22_d_7_15 ++ (s22_d_7_16 ++ s22_d_7_17))))) ++ ((((s22_d_7_18 ++ s22_d_7_19) ++ (s22_d_7_20 ++ s22_d_7_21)) ++ ((s22_d_7_22 ++ s22_d_7_23) ++ (s22_d_7_24 ++ (s22_d_7_25 ++ s22_d_7_26)))) ++ (((s22_d_7_27 ++ s22_d_7_28) ++ (s22_d_7_29 ++ (s22_d_7_30 ++ s22_d_7_31))) ++ ((s22_d_7_32 ++ s22_d_7_33) ++ (s22_d_7_34 ++ (s22_d_7_35 ++ s22_d_7_36))))))
set_option maxRecDepth 16384 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s22_l_7_0 s22_l_7_1) (LevelN_append s22_l_7_2 s22_l_7_3)) (LevelN_append (LevelN_append s22_l_7_4 s22_l_7_5) (LevelN_append s22_l_7_6 (LevelN_append s22_l_7_7 s22_l_7_8)))) (LevelN_append (LevelN_append (LevelN_append s22_l_7_9 s22_l_7_10) (LevelN_append s22_l_7_11 s22_l_7_12)) (LevelN_append (LevelN_append s22_l_7_13 s22_l_7_14) (LevelN_append s22_l_7_15 (LevelN_append s22_l_7_16 s22_l_7_17))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s22_l_7_18 s22_l_7_19) (LevelN_append s22_l_7_20 s22_l_7_21)) (LevelN_append (LevelN_append s22_l_7_22 s22_l_7_23) (LevelN_append s22_l_7_24 (LevelN_append s22_l_7_25 s22_l_7_26)))) (LevelN_append (LevelN_append (LevelN_append s22_l_7_27 s22_l_7_28) (LevelN_append s22_l_7_29 (LevelN_append s22_l_7_30 s22_l_7_31))) (LevelN_append (LevelN_append s22_l_7_32 s22_l_7_33) (LevelN_append s22_l_7_34 (LevelN_append s22_l_7_35 s22_l_7_36))))))
def s22_x_7 := toC16 s22_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_n_7 : 139 = s22_d_7.length := by decide +kernel
def s22_d_8_0 : List (List Nat) := [[w9,w0,w1,w2,w6,w19],[w10,w0,w1,w2,w6,w19],[w32,w0,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8_0 : LevelN true s22_T 8 s22_d_8_0 := levelStep_fast (nl := 139) (nx := s22_x_7) (decHints s22_P 199 [13234693899511448038,13452409355626306426,9366676923343420091,9508706502953414491,10330038923714675686,7057298239974476016,10317289553038294875,13632148318526070368,12324376016530940922,10120004840335131110,17927618161290255167,14465874233424685325,1927976246445480184,1785890197042421644,4548262469949153676,12397473044677130956,17747389469021304695,13132324953300123435,17744107334406988793,10334623971893722916,7565554603619469555,4579103609546127679,10805894229060707318,8628746869155717004,5443713653045346094,8759323662222669967,667397240383]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
def s22_d_8_1 : List (List Nat) := [[w16,w0,w1,w2,w6,w19],[w170,w0,w1,w2,w6,w19],[w0,w1,w2,w6,w19,w27],[w23,w0,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8_1 : LevelN true s22_T 8 s22_d_8_1 := levelStep_fast (nl := 139) (nx := s22_x_7) (decHints s22_P 285 [11238088652314384247,10140729461847455943,10095768046931316959,16684835355521355660,10127495712251705538,17705822429859223745,8866565626014948148,2242862106853473036,9130695504190383752,13742049126160213995,10098637028007329467,16999846114188730252,17359352082184855436,13819568969565548472,16958601254526697147,12892435667359377643,13932753781010721582,17926791403376045336,5732110463690116280,15045610854536824309,13095728137603759324,7912091964552635893,10118751595150667213,14758515252208803263,10095858054445190352,4571990076318071757,14297911762460675571,3158134322657988454,283796548010078903,287019520645676843,2589825732754797423,17925085980424694892,10102690172709317379,14029479538601520926,17002991515900794614,3127452947287256940,193724237959313263]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
def s22_d_8_2 : List (List Nat) := [[w354,w0,w1,w2,w6,w19],[w0,w45,w1,w2,w6,w19],[w0,w45,w2,w6,w19],[w69,w0,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8_2 : LevelN true s22_T 8 s22_d_8_2 := levelStep_fast (nl := 139) (nx := s22_x_7) (decHints s22_P 210 [9662025261123160257,8614304997351341964,1120297272546476657,16108404702449481920,6582307692438419344,2378166187152949633,13040822837112783244,9811092853583640610,864959280459153650,17699019640509778418,10317289553090211628,18198798064648949618,16623321096849039188,7739988720697981873,16072779102520473503,16090508934750532559,13143310409570083329,8533317879545685606,17430815017085888363,8628754429844934508,17964795123638102814,17856660316079154868,5705628308640661494,8495605179271028350,9875821926340943646,17719194985217916303,2173257201191181]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
def s22_d_8_3 : List (List Nat) := [[w0,w285,w1,w2,w6,w19],[w28,w0,w1,w2,w6,w19],[w0,w1,w160,w2,w6,w19],[w282,w0,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8_3 : LevelN true s22_T 8 s22_d_8_3 := levelStep_fast (nl := 139) (nx := s22_x_7) (decHints s22_P 255 [3084871155774882290,1005234151629121164,17748450358699289753,8246855020034613995,12879147701504186354,7336115756760777211,14115103867774390174,16108397506788999678,14947253011922601489,1008190071611361788,17923003510418366377,9867921365026646285,5497955122511039564,8027915913645428959,14420046819206590060,3425709755304781812,14632722319030876301,17431055007962052600,6858842454846339085,1287895951874352895,16081930199258592814,5185658037028241280,13544591237037743911,9286237662677269435,13236773405797632511,14038843324857270775,9943613072638477816,17818482545254342498,13239377545803053325,2448339129836035883,1004838836053078559,17325114192742284217,17849941879001346678,5184460256404697633,13239334819109479143,7]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
def s22_d_8 : List (List Nat) := ((s22_d_8_0 ++ s22_d_8_1) ++ (s22_d_8_2 ++ s22_d_8_3))
theorem s22_l_8 : LevelN true s22_T 8 s22_d_8 := (LevelN_append (LevelN_append s22_l_8_0 s22_l_8_1) (LevelN_append s22_l_8_2 s22_l_8_3))
def s22_x_8 := toC16 s22_d_8
theorem s22_n_8 : 15 = s22_d_8.length := rfl
def s22_d_9 : List (List Nat) := [[w0,w1,w2,w6,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_9 : LevelN true s22_T 9 s22_d_9 := levelStep_fast (nl := 15) (nx := s22_x_8) (decHints s22_P 38 [15129692585976032047,7130992350978842299,13167225646727034943,8914800009189408619,33790607979311]) s22_cfg s22_l_8 s22_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 10 := lowSearch s22_B s22_l_9 (by decide +kernel)

def stop_T : Nat := 8503075370130275580
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,24,25),(1,0,2),(2,0,4),(3,17,25),(4,9,25),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,8,[4,0,5,3,2],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (12297829382473034410,8,[4,5,3,1,2],false) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (1085102592571150095,10,[4,0,3,5,1],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
def stop_Z : List SliceD := [(3689348814741910323,8,[4,0,5,3,2],false),(12297829382473034410,8,[4,5,3,1,2],false),(1085102592571150095,10,[4,0,3,5,1],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[],[2,4,11,18,19,20,26,32,33,36,40,43,45,57,58,60,61,62],[0,1,8,16,27,41,48,50,52,59,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,16,2048,262144,524288,1048576,67108864,4294967296,8589934592,68719476736,1099511627776,8796093022208,35184372088832,144115188075855872,288230376151711744,1152921504606846976,2305843009213693952,4611686018427387904]
def stop_QM : List Nat := [1,2,256,65536,134217728,2199023255552,281474976710656,1125899906842624,4503599627370496,576460752303423488,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 3 3 2047 18 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,128]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,262143]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[2,0,1]]
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w6,w19,w371]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 41 [2306408158729343009,72339137752997920,8787519930625]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 9943668703579276035
def wit : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [12, 13]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 11]⟩, ⟨.and, [17, 14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 50) (p3 := 62) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127463__k13

theorem PEqualNP.Outside.V_meta_127463__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9943668703579276035 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9943668703579276035 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127463__k13.upper, PEqualNP.Outside.V_meta_127463__k13.lower⟩
