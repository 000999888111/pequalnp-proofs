import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127354__k13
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
def w1 : Nat := 18229723555195321596
def w2 : Nat := 14757395258967641292
def w3 : Nat := 868082074056920076
def w4 : Nat := 17361641481138401520
def w5 : Nat := 18374966859414961920
def w6 : Nat := 3472328296227680304
def w7 : Nat := 11574427654092267680
def w8 : Nat := 15914838024376868060
def w9 : Nat := 18085043209519168250
def w10 : Nat := 17294086455919964160
def w11 : Nat := 18442521884633399280
def w12 : Nat := 12320347724212513530
def w13 : Nat := 13892690936171643084
def w14 : Nat := 67555025218437360
def w15 : Nat := 3674993371882992384
def w16 : Nat := 18446462603027742720
def w17 : Nat := 723401728380766730
def w18 : Nat := 18398611118241414996
def w19 : Nat := 12153149036796881064
def w20 : Nat := 17216961135462248174
def w21 : Nat := 1012762419733073422
def w22 : Nat := 18378907569219370766
def w23 : Nat := 17506321826814554866
def w24 : Nat := 18375529817958448898
def w25 : Nat := 18377781652132396810
def w26 : Nat := 17654379923751630080
def w27 : Nat := 18422818335611355050
def w28 : Nat := 47851476196393130
def w29 : Nat := 6076574518398440532
def w30 : Nat := 1083695196212432650
def w31 : Nat := 17364456273855836410
def w32 : Nat := 1084258154755919628
def w33 : Nat := 18374403900871474942
def w34 : Nat := 66992066674950382
def w35 : Nat := 144680345676153346
def w36 : Nat := 18384537154654240546
def w37 : Nat := 9570295239278626
def w38 : Nat := 2459565876494606882
def w39 : Nat := 18432388630850633676
def w40 : Nat := 3617008641903833650
def w41 : Nat := 70369817935872250
def w42 : Nat := 14902075604643794638
def w43 : Nat := 2814792717434890
def w44 : Nat := 3684563667122271010
def w45 : Nat := 14766965554206919918
def w46 : Nat := 18445899635894321148
def w47 : Nat := 70932776479359228
def w48 : Nat := 12288259087233755784
def w49 : Nat := 12295014589755599520
def w50 : Nat := 3688504376926679856
def w51 : Nat := 1152376138517843966
def w52 : Nat := 18206079296368868520
def w53 : Nat := 935637099275357436
def w54 : Nat := 18446465910152561410
def w55 : Nat := 18446462594437808126
def w56 : Nat := 18446462963804995668
def w57 : Nat := 23644258826453076
def w58 : Nat := 1128731879691390890
def w59 : Nat := 18446463685359501564
def w60 : Nat := 18375530908880142336
def w61 : Nat := 71495735022846206
def w62 : Nat := 71777201409687804
def w63 : Nat := 18374967941746720764
def w64 : Nat := 1151813179974356988
def w65 : Nat := 18446479138651836170
def w66 : Nat := 72057224687517610
def w67 : Nat := 18446740762289765628
def w68 : Nat := 278159262022908
def w69 : Nat := 17365598692207165440
def w70 : Nat := 17361376567555522560
def w71 : Nat := 1085086035472220160
def w72 : Nat := 3689067335470166834
def w73 : Nat := 12321473641299487486
def w74 : Nat := 3689348741727466274
def w75 : Nat := 12297922102227042046
def w76 : Nat := 71776119077928960
def w77 : Nat := 18446742978492890880
def w78 : Nat := 18216212550151634124
def w79 : Nat := 14770906264011328764
def w80 : Nat := 18446463633819894000
def w81 : Nat := 18229670572478745804
def w82 : Nat := 14757448241684217084
def w83 : Nat := 18446727516610621680
def w84 : Nat := 264913582878960
def w85 : Nat := 13527611216913742522
def w86 : Nat := 18084767257870336000
def w87 : Nat := 3674938396301590784
def w88 : Nat := 4991395763172212736
def w89 : Nat := 13455066839855529984
def w90 : Nat := 4629976369663638266
def w91 : Nat := 13527405908887011328
def w92 : Nat := 275951648832250
def w93 : Nat := 13455272147882261178
def w94 : Nat := 361695345157406720
def w95 : Nat := 3603160078200405760
def w96 : Nat := 4919131752989213764
def w97 : Nat := 18446738554676574970
def w98 : Nat := 4919337061015944958
def w99 : Nat := 3602935777828287232
def w100 : Nat := 4991470822020695108
def w101 : Nat := 3963173170566923520
def w102 : Nat := 6148820867675914240
def w103 : Nat := 14468089757945101050
def w104 : Nat := 12659524727630441130
def w105 : Nat := 13527593556008217258
def w106 : Nat := 3689345503322124336
def w107 : Nat := 8608404405076046386
def w108 : Nat := 3616953451574067200
def w109 : Nat := 18432332555757604044
def w110 : Nat := 14757451334060670924
def w111 : Nat := 14757450449297407742
def w112 : Nat := 18432388845598998526
def w113 : Nat := 18432333655269232076
def w114 : Nat := 18432112893950166276
def w115 : Nat := 3689347710935314994
def w116 : Nat := 4919149413894739028
def w117 : Nat := 1085097073538173450
def w118 : Nat := 17433700174704734704
def w119 : Nat := 18374762350252147968
def w120 : Nat := 205308026731194
def w121 : Nat := 17577814263302516976
def w122 : Nat := 17361644779673285616
def w123 : Nat := 13816967493039667898
def w124 : Nat := 3674937296789962752
def w125 : Nat := 5787213827046133840
def w126 : Nat := 56075093029632
def w127 : Nat := 14700029562624999168
def w128 : Nat := 1224997790627664128
def w129 : Nat := 3689292520605548544
def w130 : Nat := 12369888076039367594
def w131 : Nat := 13522808481403021994
def w132 : Nat := 12297848074170710954
def w133 : Nat := 1229764173535182848
def w134 : Nat := 6148909172203540560
def w135 : Nat := 1229781834440708112
def w136 : Nat := 17289300204493729518
def w137 : Nat := 8536140394893047414
def w138 : Nat := 14829509151453675520
def w139 : Nat := 8608424273594762308
def w140 : Nat := 18374691981507953920
def w141 : Nat := 14829734327999122636
def w142 : Nat := 18014678889141436160
def w143 : Nat := 8463724059399893040
def w144 : Nat := 14974187289516638208
def w145 : Nat := 14974412466062085324
def w146 : Nat := 18374950366740541440
def w147 : Nat := 18014673391583296000
def w148 : Nat := 18432670105827409868
def w149 : Nat := 18360331036795928524
def w150 : Nat := 15987159432502824140
def w151 : Nat := 12297917687000660730
def w152 : Nat := 18374910784321932288
def w153 : Nat := 18014398513676288000
def w154 : Nat := 18360329937284300492
def w155 : Nat := 14829453952533974476
def w156 : Nat := 18374961361856821760
def w157 : Nat := 18070974760670003148
def w158 : Nat := 18446650250148948650
def w159 : Nat := 14974339614826793610
def w160 : Nat := 14974414673675275982
def w161 : Nat := 11936211303777300720
def w162 : Nat := 3544667365259161648
def w163 : Nat := 13402992869640306432
def w164 : Nat := 18446667911054473914
def w165 : Nat := 3602934678316659200
def w166 : Nat := 72058693566333184
def w167 : Nat := 17289225145645247146
def w168 : Nat := 4557414331699900464
def w169 : Nat := 17221483504097755136
def w170 : Nat := 18230289820863627264
def w171 : Nat := 15987177093408349404
def w172 : Nat := 13402918102849600256
def w173 : Nat := 216176080698999552
def w174 : Nat := 13474975696904305408
def w175 : Nat := 12659337080509235200
def w176 : Nat := 5787125522518507520
def w177 : Nat := 11574515958619894000
def w178 : Nat := 18374702976624234240
def w179 : Nat := 18446687779573189836
def w180 : Nat := 18302908165848628736
def w181 : Nat := 14772032181098302720
def w182 : Nat := 6148895926524396612
def w183 : Nat := 18374686483949813760
def w184 : Nat := 6872299862518354000
def w185 : Nat := 3674974680185315840
def w186 : Nat := 3689330050029789730
def w187 : Nat := 17723336826295808240
def w188 : Nat := 1224979098929987584
def w189 : Nat := 2450014272953004800
def w190 : Nat := 4557361348983324672
def w191 : Nat := 12370168451504515754
def w192 : Nat := 12587190073825341102
def w193 : Nat := 17510262536618963712
def w194 : Nat := 4557374594662468620
def w195 : Nat := 216172782164115456
def w196 : Nat := 17578658688232845552
def w197 : Nat := 217017207094444032
def w198 : Nat := 3674990073348108288
def w199 : Nat := 3458820589718876928
def w200 : Nat := 12659529142856822446
def w201 : Nat := 5859552896077615184
def w202 : Nat := 2531904945526088226
def w203 : Nat := 18446550907555369040
def w204 : Nat := 4539697694678990592
def w205 : Nat := 13889313184910721216
def w206 : Nat := 18446475848706886668
def w207 : Nat := 17578393774649966592
def w208 : Nat := 14757170082422194176
def w209 : Nat := 3675217672255110912
def w210 : Nat := 1085099281151364108
def w211 : Nat := 12297904441321516782
def w212 : Nat := 17361654726817545468
def w213 : Nat := 17361429550272098352
def w214 : Nat := 18374742559042843392
def w215 : Nat := 18084954904991541930
def w216 : Nat := 14757183328101338124
def w217 : Nat := 225176545447116
def w218 : Nat := 6124988953138320640
def w219 : Nat := 17723165736273531988
def w220 : Nat := 18446687779320545472
def w221 : Nat := 1083941074500251306
def w222 : Nat := 18446744073456906480
def w223 : Nat := 1085311212017667276
def w224 : Nat := 18422799643913678506
def w225 : Nat := 1085329903715343820
def w226 : Nat := 18446706471018221760
def w227 : Nat := 17723146971477196864
def w228 : Nat := 723540808095992972
def w229 : Nat := 17723146971561411652
def w230 : Nat := 252644364
def w231 : Nat := 17723165736189317200
def w232 : Nat := 17361432861691883568
def w233 : Nat := 6148895926440181824
def w234 : Nat := 12297848147016724656
def w235 : Nat := 6148914691152302160
def w236 : Nat := 6124988953307077900
def w237 : Nat := 723578337436019370
def w238 : Nat := 18446744073709550844
def w239 : Nat := 723578337520234158
def w240 : Nat := 6124970261440644352
def w241 : Nat := 12297848147185154746
def w242 : Nat := 6148914691236516948
def w243 : Nat := 1085367506154028284
def w244 : Nat := 6124970261608419072
def w245 : Nat := 6872455499248295132
def w246 : Nat := 18422762114489438090
def w247 : Nat := 6124988953054433536
def w248 : Nat := 18422818408625799098
def w249 : Nat := 18422799643913678762
def w250 : Nat := 17361465627997393152
def w251 : Nat := 18446744069414584320
def w252 : Nat := 6124970261440644096
def w253 : Nat := 12297810544746469768
def w254 : Nat := 12297829382388491680
def w255 : Nat := 18446706471270866380
def w256 : Nat := 18446687779404432576
def w257 : Nat := 252644620
def w258 : Nat := 12297829382556921770
def w259 : Nat := 17361376567639409920
def w260 : Nat := 83887360
def w261 : Nat := 1085367505901383920
def w262 : Nat := 12321717518132545740
def w263 : Nat := 18422762114321007744
def w264 : Nat := 17723341241522189556
def w265 : Nat := 18446537661876225092
def w266 : Nat := 12297791853133008012
def w267 : Nat := 281470681805040
def w268 : Nat := 361770404005889092
def w269 : Nat := 17361376567808166924
def w270 : Nat := 12297829382557249198
def w271 : Nat := 18374948167717285376
def w272 : Nat := 12249996597974317824
def w273 : Nat := 6872474263960415982
def w274 : Nat := 12659599786478923502
def w275 : Nat := 6149102338357720308
def w276 : Nat := 18374910784321933056
def w277 : Nat := 18374910784070270976
def w278 : Nat := 71776995502918860
def w279 : Nat := 18374966859163299840
def w280 : Nat := 18374966859414961152
def w281 : Nat := 18422818335611682734
def w282 : Nat := 18422818335359038370
def w283 : Nat := 18422630688490149120
def w284 : Nat := 6149083573645602542
def w285 : Nat := 6872316419533068890
def w286 : Nat := 187647121205930
def w287 : Nat := 723672160996621050
def w288 : Nat := 12658122850304700330
def w289 : Nat := 6872297654905163342
def w290 : Nat := 17723342345244569840
def w291 : Nat := 17721880866741863616
def w292 : Nat := 17721934948970067440
def w293 : Nat := 18446556061516125440
def w294 : Nat := 18446556061263482880
def w295 : Nat := 6124988953054433280
def w296 : Nat := 17721664537829049600
def w297 : Nat := 18422818335527467690
def w298 : Nat := 18446556061516124160
def w299 : Nat := 12297791853048793224
def w300 : Nat := 12297829382304604320
def w301 : Nat := 6125164806279329008
def w302 : Nat := 18446744073540793840
def w303 : Nat := 281470681806320
def w304 : Nat := 243868243123660
def w305 : Nat := 17361606090860518860
def w306 : Nat := 1085102592402392320
def w307 : Nat := 17361641481391046140
def w308 : Nat := 4294958540
def w309 : Nat := 225176545445056
def w310 : Nat := 1085100380662992140
def w311 : Nat := 18446481294725419264
def w312 : Nat := 17361641481222288880
def w313 : Nat := 18446462603027744000
def w314 : Nat := 12321755120402473200
def w315 : Nat := 18422780806187113864
def w316 : Nat := 18422818335442924960
def w317 : Nat := 6148895926692826188
def w318 : Nat := 281470681807610
def w319 : Nat := 18446556426588344400
def w320 : Nat := 6149090196485174516
def w321 : Nat := 17361658038237327600
def w322 : Nat := 281470681808124
def w323 : Nat := 18446518897164103728
def w324 : Nat := 264915008943600
def w325 : Nat := 1085367506154025200
def w326 : Nat := 6125026336533673728
def w327 : Nat := 6124988953306095360
def w328 : Nat := 251662080
def w329 : Nat := 18446725308997431022
def w330 : Nat := 1085348741441908462
def w331 : Nat := 18446706544032665808
def w332 : Nat := 12249977906360528640
def w333 : Nat := 12297923206033636090
def w334 : Nat := 6125175870115083520
def w335 : Nat := 6149046044221359300
def w336 : Nat := 12297641735351831050
def w337 : Nat := 12297791853048793738
def w338 : Nat := 12297641735351828480
def w339 : Nat := 18446744073625336570
def w340 : Nat := 1085102592318504960
def w341 : Nat := 1080880403494997760
def w342 : Nat := 18446556426335703120
def w343 : Nat := 280375465148160
def w344 : Nat := 4126209520
def w345 : Nat := 270411141019120
def w346 : Nat := 4294954188
def w347 : Nat := 14757413950665317836
def w348 : Nat := 18446744069498471680
def w349 : Nat := 17361646978696541680
def w350 : Nat := 6125120671195385036
def w351 : Nat := 12321567108377804800
def w352 : Nat := 15982393049578527948
def w353 : Nat := 18446744070840669440
def w354 : Nat := 14757395258984418764
def w355 : Nat := 4294962926
def w356 : Nat := 15987178197198101724
def w357 : Nat := 18446744070846235716
def w358 : Nat := 1426085120
def w359 : Nat := 6148913587429921876
def w360 : Nat := 4294966524
def w361 : Nat := 14757451553104002300
def w362 : Nat := 18374966859331074560
def w363 : Nat := 18446744073456906994
def w364 : Nat := 225176545447630
def w365 : Nat := 18374929476019608832
def w366 : Nat := 18374966859247187200
def w367 : Nat := 18446462603027745290
def w368 : Nat := 18446687779573190350
def w369 : Nat := 225176545445060
def w370 : Nat := 18446687779404760260
def w371 : Nat := 168430090
def w372 : Nat := 225176713875150
def w373 : Nat := 12249977906276641280
def w374 : Nat := 262705969688302
def w375 : Nat := 17361641481306831610
def w376 : Nat := 18374966856562791680
def w377 : Nat := 12297652773417781770
def w378 : Nat := 18374686483949817600
def w379 : Nat := 11574438692158220970
def w380 : Nat := 17294089754454848256
def w381 : Nat := 12297922840961415850
def w382 : Nat := 12297922840961417130
def w383 : Nat := 18446744072109465760
def w384 : Nat := 6149008514797120170
def w385 : Nat := 18446650249896304800
def w386 : Nat := 93823560601680
def w387 : Nat := 17361652519204354810
def w388 : Nat := 18374955864298681600
def w389 : Nat := 18374779942438196480
def w390 : Nat := 18446744070762025040
def w391 : Nat := 15982374357897628876
def w392 : Nat := 18446744070756782080
def w393 : Nat := 4294923520
def w394 : Nat := 4042322160
def w395 : Nat := 93458488382720
def w396 : Nat := 17221708680643202252
def w397 : Nat := 18446744072114708720
def w398 : Nat := 11596945995831746800
def w399 : Nat := 18446744073709547760
def w400 : Nat := 18446744073456844800
def w401 : Nat := 18446744069414646000
def w402 : Nat := 18446650250148946080
def w403 : Nat := 17216961135428562156
def w404 : Nat := 18446744072277895850
def w405 : Nat := 4278255360
def w406 : Nat := 14757395259001327310
def w407 : Nat := 1431651396
def w408 : Nat := 2863311530
def w409 : Nat := 18374966859414958080
def w410 : Nat := 280375465144320
def w411 : Nat := 17654204001891144960
def w412 : Nat := 6125164874998805760
def w413 : Nat := 6125175870115086080
def w414 : Nat := 11038065953290
def w415 : Nat := 5764695485306654720

def s0_T : Nat := 6221254864074593878
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1]],[1,2,4],[0,3,5])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,16]
def s0_QM : List Nat := [1,8,32]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 3 3 8 73 511 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,1,2,5]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w2,w1],[w0,w1],[w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 240383298068939606
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (6148914691236517205,4,[3,1,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(6148914691236517205,4,[3,1,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[1,2,4,8],[0,3,5,10,12])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,16,256]
def s1_QM : List Nat := [1,8,32,1024,4096]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 31 4 5 32 33825 1048575 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_4 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [2016]) s1_cfg (LevelN_nil true s1_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 10416984888683040912
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[0]],[4,7],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [16,128]
def s2_QM : List Nat := [1,8,32,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 2 4 16 17 255 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,3,2,1]]
def s2_d_1 : List (List Nat) := [[w6,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w7,w2,w4],[w6,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 2 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 8536140394893047414
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,16,32,64]
def s3_QM : List Nat := [1,8,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,2,1,3]]
def s3_d_1 : List (List Nat) := [[w0,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w0,w2,w9],[w6,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 1 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [12321]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 16142273275945607172
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (6148914691236517205,4,[2,3,1],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (14757395258967641292,4,[2,3,0],true) := mkSlice (w := 2) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(6148914691236517205,4,[2,3,1],false),(14757395258967641292,4,[2,3,0],true)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[2]],[2,13,14],[0,1,3,5,6,9,10,12])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8192,16384]
def s4_QM : List Nat := [1,2,8,32,64,512,1024,4096]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 2 2 255 3 8 256 65793 16777215 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3,7,4]]
def s4_d_3 : List (List Nat) := [[w0,w2,w10,w11],[w12,w2,w4,w5],[w0,w13,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 3 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w0,w2,w10,w4,w5],[w0,w2,w4,w5,w11],[w14,w0,w2,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 3) (nx := s4_x_3) (decHints s4_P 6 [4260642]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 3 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 3) (nx := s4_x_4) (decHints s4_P 8 [297197771744]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 16213206052424966400
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
def s5_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[8,13,14],[0,5,6,9,10,12])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [256,8192,16384]
def s5_QM : List Nat := [1,32,64,512,1024,4096]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 63 3 6 64 4161 262143 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_4 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [2272]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 4683815081811656960
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[8,14],[0,6,9,10,12,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [256,16384]
def s6_QM : List Nat := [1,64,512,1024,4096,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 63 2 6 64 65 4095 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_4 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [2784]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 8391460049216894068
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [4,16,32,64]
def s7_QM : List Nat := [1,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 3 4 2 4 85 255 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_2 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 8232705739953566272
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (18374966859414961920,3,[1,0,2],false) := mkSlice (w := 8) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false),(18374966859414961920,3,[1,0,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[0,2]],[6,9,12],[1,2,4,7,8,11])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [64,512,4096]
def s8_QM : List Nat := [2,4,16,128,256,2048]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 63 3 6 64 4161 262143 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,3,1,2]]
def s8_d_3 : List (List Nat) := [[w15,w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 1 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 1) (nx := s8_x_3) (decHints s8_P 4 [12816]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 17212758879329321216
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,8,12),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3689348814741910323,6,[2,3,0,4],false) := mkSlice (w := 0) s9_B s4_B s4_L (by decide +kernel)
def s9_Z : List SliceD := [(3689348814741910323,6,[2,3,0,4],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[8,21,22,25,26],[0,5,6,9,10,12,17,18,20,24])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [256,2097152,4194304,33554432,67108864]
def s9_QM : List Nat := [1,32,64,512,1024,4096,131072,262144,1048576,16777216]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 1023 5 10 1024 1100586419201 1125899906842623 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_6 : List (List Nat) := [[w0,w2,w4,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [122848]) s9_cfg (LevelN_nil true s9_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 17795682518166861558
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[],[0]],[1,2,4,7],[0,3])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [2,4,16,128]
def s10_QM : List Nat := [1,8]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 3 4 2 4 85 255 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,2,1,3]]
def s10_d_1 : List (List Nat) := [[w17,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 1 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w0,w4,w1],[w17,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 1) (nx := s10_x_1) (decHints s10_P 2 [0]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 2 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 2) (nx := s10_x_2) (decHints s10_P 4 [12321]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 17822704528254236502
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s11_B s7_B s7_L (by decide +kernel)
def s11_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(1085102592571150095,4,[0,1,3],false),(3689348814741910323,4,[0,2,3],false),(12297829382473034410,3,[3,2,1],true)]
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
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(1,[]),(2,[]),(0,[]),(1,[(1,0,2)]),(3,[]),(2,[(2,0,2)]),(2,[(1,1,2)]),(2,[(2,1,2)]),(0,[(2,1,2)]),(2,[(1,0,2)]),(1,[(1,1,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,4,6,8,9,10,12,13,15],[0,3,5,7,11])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,16,64,256,512,1024,4096,8192,32768]
def s11_QM : List Nat := [1,8,32,128,2048]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 12 12 31 10 5 32 36319351833633 1125899906842623 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[1,2,3,5,0,4,12,7,18,19,20,21,13,15,16,28],[17,22,26,27,14,23,24,25,6,30,9,47,8,29,31,32],[33,34,35,36,41,42,43,44,46,55,10,37,38,39,40,45],[48,49,50,51,52,53,54,56,11,57,58,59]]
def s11_d_2 : List (List Nat) := [[w17,w1,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 1 = s11_d_2.length := rfl
def s11_d_3_0 : List (List Nat) := [[w19,w20,w4,w5],[w21,w0,w1,w5],[w0,w2,w4,w22],[w0,w23,w1,w5],[w0,w2,w4,w24],[w17,w0,w1,w25],[w17,w0,w26,w1],[w17,w1,w5,w27],[w28,w17,w1,w5],[w28,w17,w2,w11],[w17,w19,w1,w5],[w17,w29,w1,w5],[w30,w0,w1,w5],[w0,w31,w1,w5],[w28,w3,w0,w11],[w32,w0,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3_0 : LevelN true s11_T 3 s11_d_3_0 := levelStep_fast (nl := 1) (nx := s11_x_2) (decHints s11_P 5 [394308]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_d_3_1 : List (List Nat) := [[w19,w4,w33,w5],[w0,w4,w1,w24],[w0,w4,w1,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3_1 : LevelN true s11_T 3 s11_d_3_1 := levelStep_fast (nl := 1) (nx := s11_x_2) (decHints s11_P 1 [6]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_d_3 : List (List Nat) := (s11_d_3_0 ++ s11_d_3_1)
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := (LevelN_append s11_l_3_0 s11_l_3_1)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 19 = s11_d_3.length := rfl
def s11_d_4_0 : List (List Nat) := [[w0,w20,w4,w1,w5],[w21,w0,w2,w4,w5],[w34,w0,w2,w4,w5],[w0,w2,w4,w23,w5],[w35,w0,w2,w4,w5],[w0,w2,w4,w5,w36],[w37,w0,w2,w4,w5],[w38,w0,w4,w1,w5],[w38,w0,w4,w5,w39],[w28,w2,w4,w9,w5],[w40,w0,w2,w4,w5],[w41,w0,w2,w4,w5],[w0,w2,w42,w4,w5],[w17,w0,w2,w4,w25],[w0,w2,w4,w5,w25],[w0,w2,w4,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_0 : LevelN true s11_T 4 s11_d_4_0 := levelStep_fast (nl := 19) (nx := s11_x_3) (decHints s11_P 19 [4256659978482359046,366601175730]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_1 : List (List Nat) := [[w43,w0,w2,w4,w5],[w17,w0,w2,w4,w26],[w17,w2,w4,w5,w27],[w28,w17,w2,w4,w5],[w17,w0,w2,w1,w5],[w17,w0,w1,w5],[w17,w0,w2,w5,w11],[w0,w4,w1,w5,w27],[w3,w0,w4,w5,w27],[w44,w0,w2,w4,w5],[w30,w0,w2,w4,w5],[w0,w2,w45,w4,w5],[w0,w2,w4,w31,w5],[w28,w0,w4,w1,w5],[w28,w3,w0,w4,w5],[w28,w0,w2,w4,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_1 : LevelN true s11_T 4 s11_d_4_1 := levelStep_fast (nl := 19) (nx := s11_x_3) (decHints s11_P 45 [14655440421464149,12874009487014736913,14684879066993722512,3675763872]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_2 : List (List Nat) := [[w28,w0,w2,w4,w11],[w19,w0,w2,w4,w5],[w0,w4,w1,w5,w39],[w0,w2,w4,w5,w46],[w47,w0,w2,w4,w5],[w19,w0,w4,w1,w5],[w0,w4,w1,w33,w5],[w35,w0,w4,w1,w5],[w29,w0,w4,w1,w5],[w0,w4,w1,w5,w46],[w47,w0,w4,w1,w5],[w3,w0,w5,w11],[w48,w0,w2,w4,w5],[w32,w0,w2,w4,w5],[w49,w0,w2,w4,w5],[w50,w0,w2,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_2 : LevelN true s11_T 4 s11_d_4_2 := levelStep_fast (nl := 19) (nx := s11_x_3) (decHints s11_P 44 [13909095527339241648,4810602741669212417,4737813971425618689,11453681476022759]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4 : List (List Nat) := (s11_d_4_0 ++ (s11_d_4_1 ++ s11_d_4_2))
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := (LevelN_append s11_l_4_0 (LevelN_append s11_l_4_1 s11_l_4_2))
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 48 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w0,w2,w20,w4,w5],[w38,w0,w2,w4,w5],[w0,w2,w4,w9,w5],[w17,w0,w2,w4,w5],[w0,w2,w4,w5,w27],[w28,w0,w2,w4,w5],[w0,w2,w4,w1,w5],[w0,w4,w1,w5],[w3,w0,w4,w5],[w0,w2,w4,w5,w39],[w0,w2,w4,w5,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 48) (nx := s11_x_4) (decHints s11_P 248 [3603357995412362001,6566313312595808923,844537019838760,12335975565760659635,8920258882765000706,4389602468534438795,16948166928646914124,2364725758794015522,108879285810168581,2576267609291901757,10813930143727862307,72868156159118337,170305709686398401,8955927755536489502,5465914481459664028,12433588777595765729,14824770321620140283,13897301486345241475,12969746968700120320,4240549725274164,131584]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
theorem s11_n_5 : 11 = s11_d_5.length := rfl
def s11_d_6 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 11) (nx := s11_x_5) (decHints s11_P 26 [6573883452733594465,481921491536025618,2]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 7 := lowSearch s11_B s11_l_6 (by decide +kernel)

def s12_T : Nat := 6293313557640927062
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[1,2,4,8,9,10],[0,3,5,11,13])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,16,256,512,1024]
def s12_QM : List Nat := [1,8,32,2048,8192]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 31 6 5 32 34636833 1073741823 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [2272]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 9182979761359585136
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s13_B s7_B s7_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[4,5,6,8,11,13,14],[0,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [16,32,64,256,2048,8192,16384]
def s13_QM : List Nat := [1,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 3 7 2 4 5461 16383 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 17534487346174952278
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s14_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (16557098929935,4,[1,0,3],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (6148914691236517205,7,[3,1,2,4],false) := mkSlice (w := 0) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (3689348814741910323,7,[2,0,3,4],false) := mkSlice (w := 0) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SliceProp true s14_R s14_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_7 : SliceProp true s14_R s14_T (93823560602965,4,[3,1,2],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_8 : SliceProp true s14_R s14_T (18446462603027742720,5,[2,3,1,0],true) := mkSlice (w := 16) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_9 : SliceProp true s14_R s14_T (1085102592571150095,5,[1,0,3,4],false) := mkSlice (w := 0) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_10 : SliceProp true s14_R s14_T (14757170082422194176,3,[2,3,0],true) := mkSlice (w := 18) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_11 : SliceProp true s14_R s14_T (13889313184910721216,3,[4,3,0],true) := mkSlice (w := 6) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_12 : SliceProp true s14_R s14_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_13 : SliceProp true s14_R s14_T (14757395258967641292,4,[2,4,3,0],true) := mkSlice (w := 2) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(1095216660735,4,[0,1,2],false),(1229782938247303441,4,[2,3,4],false),(16557098929935,4,[1,0,3],false),(4222189076152335,4,[0,1,4],false),(6148914691236517205,7,[3,1,2,4],false),(3689348814741910323,7,[2,0,3,4],false),(361700864190383365,4,[1,3,4],false),(93823560602965,4,[3,1,2],false),(18446462603027742720,5,[2,3,1,0],true),(1085102592571150095,5,[1,0,3,4],false),(14757170082422194176,3,[2,3,0],true),(13889313184910721216,3,[4,3,0],true),(14355442858917939,4,[0,2,4],false),(14757395258967641292,4,[2,4,3,0],true)]
set_option maxRecDepth 16384 in
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_13
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(1,[]),(2,[(1,1,2)]),(3,[]),(4,[(1,1,2)]),(5,[(1,1,2),(2,0,2)]),(4,[(1,1,2),(2,0,2)]),(5,[(1,1,2)]),(5,[(1,1,2),(3,0,3)]),(2,[]),(6,[(3,1,2)]),(7,[(1,1,2)]),(5,[(1,0,3),(2,0,3)]),(8,[(1,0,2)]),(5,[]),(9,[]),(5,[(2,0,2),(1,4,3)]),(3,[(1,1,2)]),(10,[]),(11,[]),(5,[(2,1,2),(3,0,3)]),(12,[(1,0,2)]),(5,[(3,0,2)]),(4,[(0,0,2),(1,1,2)]),(5,[(2,0,2)]),(4,[]),(5,[(2,0,3)]),(5,[(3,2,3),(1,1,2)]),(13,[]),(5,[(3,0,3)]),(4,[(3,0,2),(1,4,1)]),(5,[(3,0,2),(3,4,3)]),(4,[(0,2,3),(1,4,1)]),(4,[(2,2,3),(1,4,1)]),(5,[(0,0,2)]),(4,[(0,0,2)]),(5,[(1,0,2)]),(4,[(1,0,2)]),(8,[]),(4,[(3,0,2)]),(5,[(0,0,3)]),(4,[(0,2,3)]),(4,[(1,2,3)]),(4,[(2,2,3)]),(4,[(3,0,3)]),(5,[(3,2,3)]),(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[],[0,2]],[1,2,4,8,9,16,17,18,20,24,25,28,29,30,31],[0,3,5,10,12,13,15,19,21,23,26,27])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,16,256,512,65536,131072,262144,1048576,16777216,33554432,268435456,536870912,1073741824,2147483648]
def s14_QM : List Nat := [1,8,32,1024,4096,8192,32768,524288,2097152,8388608,67108864,134217728]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 47 47 4095 15 12 4096 (ofL [281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[3,15,9,0,14,4,2,25,13,10,28,47,50,48,5,11],[18,53,49,52,23,26,51,27,38,44,55,59,12,19,24,40],[7,56,54,60,62,21,36,57,58,17,61,34,37,42,1,70],[73,78,80,16,79,22,72,76,64,65,67,35,39,41,45,6],[66,71,8,20,75,77,81,82,63,90,29,68,69,30,31,32],[33,43,46]]
def s14_d_2 : List (List Nat) := [[w51,w52,w16],[w53,w27,w54]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 2 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w53,w52,w27,w16],[w10,w52,w55,w16],[w51,w1,w27,w16],[w10,w1,w27,w56],[w57,w58,w1,w16],[w47,w30,w52,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 2) (nx := s14_x_2) (decHints s14_P 6 [763190358795]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 6 = s14_d_3.length := rfl
def s14_d_4_0 : List (List Nat) := [[w10,w52,w1,w27,w16],[w10,w1,w27,w55,w16],[w57,w10,w1,w27,w16],[w47,w4,w1,w27,w59],[w47,w4,w1,w60,w27],[w47,w30,w1,w27,w16],[w47,w4,w52,w27,w16],[w57,w30,w1,w5,w16],[w4,w52,w5,w55,w16],[w61,w4,w1,w27,w16],[w4,w1,w18,w27,w16],[w4,w1,w5,w27,w56],[w62,w4,w1,w27,w16],[w4,w1,w63,w27,w16],[w47,w64,w0,w1,w16],[w14,w30,w2,w27,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_0 : LevelN true s14_T 4 s14_d_4_0 := levelStep_fast (nl := 6) (nx := s14_x_3) (decHints s14_P 25 [1962772820612811581,3137754631503756211,50443568]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_1 : List (List Nat) := [[w66,w2,w4,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_1 : LevelN true s14_T 4 s14_d_4_1 := levelStep_fast (nl := 6) (nx := s14_x_3) (decHints s14_P 2 [102]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4 : List (List Nat) := (s14_d_4_0 ++ s14_d_4_1)
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := (LevelN_append s14_l_4_0 s14_l_4_1)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 17 = s14_d_4.length := rfl
def s14_d_5_0 : List (List Nat) := [[w10,w1,w27,w16],[w47,w4,w1,w27,w16],[w4,w52,w1,w5,w27,w16],[w4,w1,w5,w27,w55,w16],[w57,w4,w1,w5,w27,w16],[w4,w1,w5,w27,w16,w67],[w68,w4,w1,w5,w27,w16],[w0,w69,w1,w5],[w14,w30,w2,w27,w16],[w0,w70,w1,w5,w67],[w68,w71,w0,w1,w5],[w72,w2,w4,w5,w27,w16],[w0,w73,w4,w1,w5,w16],[w57,w0,w4,w1,w5,w16],[w47,w0,w4,w1,w5,w59],[w0,w4,w1,w5,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_0 : LevelN true s14_T 5 s14_d_5_0 := levelStep_fast (nl := 17) (nx := s14_x_4) (decHints s14_P 123 [12732571166472944384,5971838002367887282,3497893591705656117,7732765271379021675,14753894002409155579,13889214565796576061,13351925921782729733,14114401551424568836,15574329054747898729,4841371969482076711,12749349497607869057,557877]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_1 : List (List Nat) := [[w47,w0,w4,w1,w5,w60],[w47,w0,w4,w1,w27,w16],[w28,w4,w1,w5,w16,w67],[w74,w2,w4,w5,w27,w16],[w62,w0,w4,w1,w5,w16],[w0,w75,w4,w1,w5,w16],[w0,w4,w1,w5,w63,w16],[w68,w28,w4,w1,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_1 : LevelN true s14_T 5 s14_d_5_1 := levelStep_fast (nl := 17) (nx := s14_x_4) (decHints s14_P 25 [9291819268586584099,264895179700835244,3]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5 : List (List Nat) := (s14_d_5_0 ++ s14_d_5_1)
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := (LevelN_append s14_l_5_0 s14_l_5_1)
def s14_x_5 := toC16 s14_d_5
theorem s14_n_5 : 24 = s14_d_5.length := rfl
def s14_d_6_0 : List (List Nat) := [[w4,w1,w5,w27,w16],[w0,w10,w1,w5,w16],[w14,w2,w4,w27,w16],[w0,w70,w1,w5,w16],[w76,w2,w4,w27,w16],[w0,w4,w1,w5,w46,w16],[w47,w0,w4,w1,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_0 : LevelN true s14_T 6 s14_d_6_0 := levelStep_fast (nl := 24) (nx := s14_x_5) (decHints s14_P 228 [16194238376512084992,1133529946353950770,15231983546796837689,11168960727989068028,77617901147652272,34867842157388513,7053679217881702512,2166765912528707614,2460287163607782585,2458404718676912913,3891219355941347948,12690688416660484864,27028220660822508,1106284635256940083,16185940405911554572,4882281056011059873,9928462595591835716,265712562930330895,100058245668126]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_1 : List (List Nat) := [[w0,w4,w1,w5,w16,w67],[w68,w0,w4,w1,w5,w16],[w0,w4,w1,w5,w16,w77],[w0,w4,w78,w5,w16],[w0,w79,w4,w5,w16],[w0,w2,w4,w5,w80],[w0,w2,w4,w69,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_1 : LevelN true s14_T 6 s14_d_6_1 := levelStep_fast (nl := 24) (nx := s14_x_5) (decHints s14_P 192 [2531518737006587275,2173025238556747458,12778966096640018440,9259716402855691338,13970784704656627378,6558182583044286508,2715726654709244896,2166233628378630200,1243294635532143017,11137929773485940244,1445970094795395615,135392629694259220,16302469769382443294,2163382715555003921,17717194064927691465,62489515507826737]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_2 : List (List Nat) := [[w0,w4,w81,w5,w16],[w0,w82,w4,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_2 : LevelN true s14_T 6 s14_d_6_2 := levelStep_fast (nl := 24) (nx := s14_x_5) (decHints s14_P 49 [1288660630812398049,16149382561331941697,2171825865130744465,2801553574043325457,480]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6 : List (List Nat) := (s14_d_6_0 ++ (s14_d_6_1 ++ s14_d_6_2))
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := (LevelN_append s14_l_6_0 (LevelN_append s14_l_6_1 s14_l_6_2))
def s14_x_6 := toC16 s14_d_6
theorem s14_n_6 : 16 = s14_d_6.length := rfl
def s14_d_7_0 : List (List Nat) := [[w0,w4,w1,w5,w16],[w0,w2,w10,w4,w5,w16],[w0,w2,w4,w5,w11,w16],[w14,w0,w2,w4,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_0 : LevelN true s14_T 7 s14_d_7_0 := levelStep_fast (nl := 16) (nx := s14_x_6) (decHints s14_P 212 [1165047212209649637,7749304978742386384,980412992161807392,1663465439364230299,2441193990356221463,16231326876731261214,1288625436802879697,16213259998037348398,1153409877498666501,2097868215891817696,291537994355171346,1360105783772851232,1297051763187191824,14105577597204238103,874227205172108829,16229631911558717921,1288625461748887553,135393729205887038,30]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_1 : List (List Nat) := [[w0,w2,w70,w4,w5,w16],[w0,w2,w4,w5,w16,w83],[w84,w0,w2,w4,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_1 : LevelN true s14_T 7 s14_d_7_1 := levelStep_fast (nl := 16) (nx := s14_x_6) (decHints s14_P 185 [16244801552262141129,13925449052484419075,1951397711764913172,4472675090317574625,135428913627140368,14993082515145301054,3292820592596802514,16285515087553368615,2382421872981422658,15789622493121274385,8147400890515530240,4473272767137648961,16261260999465636112,16158372453966560769,279267024791319073]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_2 : List (List Nat) := [[w76,w0,w2,w4,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_2 : LevelN true s14_T 7 s14_d_7_2 := levelStep_fast (nl := 16) (nx := s14_x_6) (decHints s14_P 70 [2526277666473947762,61680472519935010,16933572036880413872,16351179041504960491,2170958431438103041,9009535750513632]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7 : List (List Nat) := (s14_d_7_0 ++ (s14_d_7_1 ++ s14_d_7_2))
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := (LevelN_append s14_l_7_0 (LevelN_append s14_l_7_1 s14_l_7_2))
def s14_x_7 := toC16 s14_d_7
theorem s14_n_7 : 8 = s14_d_7.length := rfl
def s14_d_8 : List (List Nat) := [[w0,w2,w4,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8 : LevelN true s14_T 8 s14_d_8 := levelStep_fast (nl := 8) (nx := s14_x_7) (decHints s14_P 24 [4662427277378613732,7749494137849326478,536812981404]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 9 := lowSearch s14_B s14_l_8 (by decide +kernel)

def s15_T : Nat := 8358808453694649344
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[10,12,13],[2,4,8,9,11,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [1024,4096,8192]
def s15_QM : List Nat := [4,16,256,512,2048,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 63 3 6 64 4161 262143 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 8232581220261691648
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,8,12),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3674993371882992384,4,[4,0,2],true) := mkSlice (w := 8) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (1229782938247303441,4,[2,4,3],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (18374966859414961920,7,[4,2,0,1],true) := mkSlice (w := 8) s16_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (217020518514230019,4,[0,4,3],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (17361376567555522560,3,[0,1,3],false) := mkSlice (w := 20) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (6148914691236517205,6,[1,3,2,4],false) := mkSlice (w := 0) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_7 : SliceProp true s16_R s16_T (1080880403494997760,4,[0,4,1],true) := mkSlice (w := 8) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_8 : SliceProp true s16_R s16_T (6124988953138320640,4,[2,4,1],true) := mkSlice (w := 8) s16_B s3_B s3_L (by decide +kernel)
def s16_Z : List SliceD := [(3674993371882992384,4,[4,0,2],true),(1229782938247303441,4,[2,4,3],false),(18374966859414961920,7,[4,2,0,1],true),(217020518514230019,4,[0,4,3],false),(17361376567555522560,3,[0,1,3],false),(6148914691236517205,6,[1,3,2,4],false),(18446462603027742720,5,[0,1,2,3],false),(1080880403494997760,4,[0,4,1],true),(6124988953138320640,4,[2,4,1],true)]
set_option maxRecDepth 16384 in
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_8
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(1,[]),(2,[(3,2,3),(1,1,2)]),(2,[(1,1,2),(0,2,3)]),(3,[]),(4,[]),(5,[]),(6,[(3,0,2)]),(3,[(0,0,2)]),(2,[(1,1,2)]),(3,[(3,0,2)]),(0,[(3,1,2)]),(2,[]),(7,[(2,1,2)]),(7,[(1,1,2)]),(7,[]),(2,[(1,0,2),(1,4,3)]),(0,[]),(1,[(0,1,2)]),(2,[(2,0,2),(2,4,3)]),(1,[(3,1,2)]),(5,[(3,2,3)]),(6,[(3,1,3)]),(2,[(1,1,2),(1,4,3)]),(2,[(1,1,2),(2,4,3)]),(5,[(0,2,3),(1,2,3)]),(5,[(3,2,3),(1,4,0)]),(5,[(3,2,3),(3,4,1)]),(2,[(1,1,2),(2,0,2)]),(5,[(1,2,3)]),(2,[(1,1,2),(1,0,3)]),(2,[(1,1,2),(2,0,3)]),(5,[(2,2,3),(1,4,0)]),(5,[(2,2,3),(3,4,1)]),(8,[]),(2,[(2,1,2),(1,2,3)]),(2,[(2,1,2),(1,0,3)]),(2,[(2,1,2),(2,0,3)]),(2,[(2,1,2),(1,1,2)]),(2,[(1,0,2),(1,0,3)]),(2,[(2,0,2),(1,4,3)]),(2,[(2,0,2),(1,0,3)]),(2,[(2,0,2),(2,0,3)]),(2,[(1,0,1),(2,4,3)]),(2,[(2,0,1),(1,4,3)]),(3,[(0,1,2)]),(2,[(1,0,1),(1,4,3)]),(2,[(2,0,1),(2,4,3)]),(2,[(2,0,2),(1,2,3)]),(2,[(1,2,3),(2,0,3)]),(6,[]),(2,[(1,1,2),(1,0,1)]),(5,[(2,2,3)]),(2,[(1,1,2),(2,0,1)]),(5,[(0,2,3)]),(2,[(1,1,2),(0,4,0)]),(2,[(2,0,1),(2,4,2)]),(2,[(1,0,2),(2,0,3)]),(2,[(1,0,2),(2,4,3)]),(2,[(1,0,2),(2,4,1)]),(2,[(2,0,2),(1,4,1)]),(2,[(1,0,3)]),(2,[(2,0,3)]),(3,[(3,1,2)]),(2,[(1,0,3),(2,4,2)]),(2,[(1,0,3),(2,4,1)]),(2,[(2,0,3),(1,4,2)]),(2,[(2,0,3),(1,4,1)]),(2,[(1,0,1),(2,4,2)]),(2,[(2,0,1),(1,4,2)]),(2,[(1,2,3)]),(2,[(2,1,2)]),(2,[(1,0,2)]),(2,[(2,0,2)]),(2,[(1,1,3)]),(2,[(2,0,1)]),(2,[(1,0,1)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[8,22,25,28,29,30],[0,1,4,6,9,10,11,12,13,14,15,16,17,18,20,21,23,24,26,27,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [256,4194304,33554432,268435456,536870912,1073741824]
def s16_QM : List Nat := [1,2,16,64,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,1048576,2097152,8388608,16777216,67108864,134217728,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 77 77 2097151 6 21 2097152 (ofL [4398048608257,35184388866056]) (ofL [1152921504606846975,1152921504606846975,63]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[1,4,5,6,0,15,12,17,50,9,22,38,21,28,7,29],[77,2,90,62,100,83,103,31,81,34,78,82,92,95,86,87],[91,10,11,121,73,89,93,94,97,99,101,119,35,75,80,88],[96,105,107,109,114,115,116,117,127,79,85,102,104,110,112,113],[123,124,125,132,139,30,52,61,84,98,108,120,131,136,141,142],[165,171,106,111,118,122,126,129,130,135,137,138,140,148,154,161],[166,169,170,234,40,54,19,128,143,144,145,146,147,151,167,168],[172,173,188,206,229,238,239,240,44,69,3,8,133,150,152,153],[155,26,162,164,175,180,181,183,185,191,192,204,209,213,228,37],[231,232,233,241,42,242,245,260,262,43,270,70,71,72,24,25],[156,158,159,163,174,176,177,178,179,182,184,186,187,189,195,197],[198,200,201,202,203,205,207,210,212,214,32,215,219,220,221,225],[227,230,236,41,243,246,255,258,259,264,267,268,269,272,273,274],[48,55,66,68,76,16,134,149,157,27,160,190,193,194,196,199],[211,217,218,33,222,224,36,235,237,244,247,248,249,250,251,252],[256,261,263,265,266,271,45,49,53,56,57,58,59,285,64,295],[74,13,14,23,208,216,223,226,253,254,257]]
def s16_d_2 : List (List Nat) := [[w15,w85,w86],[w87,w88,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 1) rfl rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 2 = s16_d_2.length := rfl
def s16_d_3_0 : List (List Nat) := [[w15,w89,w9,w16],[w15,w90,w9,w16],[w15,w91,w86,w9],[w92,w15,w91,w9],[w15,w88,w9,w16],[w15,w93,w86,w16],[w94,w15,w93,w16],[w95,w96,w9,w16],[w15,w96,w86,w97],[w15,w85,w9,w16],[w87,w96,w9,w16],[w15,w98,w9,w16],[w99,w96,w9,w16],[w15,w100,w9,w16],[w101,w96,w9,w16],[w85,w2,w86,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_0 : LevelN true s16_T 3 s16_d_3_0 := levelStep_fast (nl := 2) (nx := s16_x_2) (decHints s16_P 4 [15053284]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_1 : List (List Nat) := [[w15,w102,w103,w4],[w101,w102,w2,w4],[w40,w15,w104,w16],[w15,w105,w4,w86],[w15,w106,w0,w86],[w107,w2,w86,w5],[w108,w15,w102,w9],[w40,w15,w102,w86],[w15,w102,w9,w109],[w15,w102,w110,w9],[w15,w102,w103,w9],[w87,w102,w2,w9],[w15,w102,w111,w9],[w101,w102,w2,w9],[w102,w111,w9,w39],[w102,w111,w9,w112]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_1 : LevelN true s16_T 3 s16_d_3_1 := levelStep_fast (nl := 2) (nx := s16_x_2) (decHints s16_P 1 [91]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_2 : List (List Nat) := [[w87,w102,w111,w9],[w102,w2,w9,w113],[w102,w2,w9,w114],[w15,w105,w86,w9],[w92,w15,w105,w9],[w15,w115,w0,w86],[w87,w116,w9,w16],[w99,w100,w9,w16],[w117,w15,w93,w16],[w15,w93,w118,w16],[w15,w104,w93,w16],[w88,w111,w4,w5],[w87,w93,w4,w16],[w88,w2,w4,w119],[w120,w15,w88,w4],[w99,w93,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_2 : LevelN true s16_T 3 s16_d_3_2 := levelStep_fast (nl := 2) (nx := s16_x_2) (decHints s16_P 4 [32486491]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_3 : List (List Nat) := [[w15,w93,w121,w16],[w15,w93,w122,w16],[w15,w93,w123,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_3 : LevelN true s16_T 3 s16_d_3_3 := levelStep_fast (nl := 2) (nx := s16_x_2) (decHints s16_P 1 [4]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3 : List (List Nat) := ((s16_d_3_0 ++ s16_d_3_1) ++ (s16_d_3_2 ++ s16_d_3_3))
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := (LevelN_append (LevelN_append s16_l_3_0 s16_l_3_1) (LevelN_append s16_l_3_2 s16_l_3_3))
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 51 = s16_d_3.length := rfl
def s16_d_4_0 : List (List Nat) := [[w124,w15,w125,w20,w16],[w126,w15,w125,w20,w16],[w124,w125,w20,w5,w16],[w125,w127,w20,w5,w16],[w128,w129,w125,w5,w16],[w124,w15,w102,w20,w4],[w126,w15,w102,w20,w4],[w124,w102,w20,w4,w5],[w102,w127,w20,w4,w5],[w128,w129,w102,w4,w5],[w15,w130,w20,w4,w16],[w15,w131,w20,w4,w16],[w15,w132,w20,w4,w16],[w133,w15,w105,w4,w16],[w15,w134,w20,w4,w16],[w135,w15,w0,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_0 : LevelN true s16_T 4 s16_d_4_0 := levelStep_fast (nl := 51) (nx := s16_x_3) (decHints s16_P 3 [0]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_1 : List (List Nat) := [[w15,w104,w20,w4,w16],[w15,w0,w136,w4,w16],[w89,w2,w9,w5,w16],[w90,w2,w9,w5,w16],[w15,w91,w9,w16],[w91,w2,w86,w9,w5],[w92,w91,w2,w9,w5],[w88,w2,w9,w5,w16],[w15,w93,w9,w16],[w93,w2,w86,w5,w16],[w94,w93,w2,w5,w16],[w40,w137,w9,w5,w16],[w108,w96,w9,w5,w16],[w96,w138,w9,w5,w16],[w15,w96,w86,w9,w16],[w15,w96,w9,w16,w97]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_1 : LevelN true s16_T 4 s16_d_4_1 := levelStep_fast (nl := 51) (nx := s16_x_3) (decHints s16_P 37 [17077926155758056880,4968586108545854781,18063952034177702656,18247477239858180304]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_2 : List (List Nat) := [[w92,w15,w96,w9,w16],[w94,w15,w96,w9,w16],[w129,w139,w9,w5,w16],[w96,w103,w9,w5,w16],[w129,w96,w86,w9,w5],[w92,w129,w96,w9,w5],[w96,w2,w86,w5,w97],[w85,w2,w9,w5,w16],[w115,w96,w9,w5,w16],[w98,w2,w9,w5,w16],[w96,w111,w9,w5,w16],[w96,w2,w9,w140,w16],[w100,w2,w9,w5,w16],[w96,w141,w9,w5,w16],[w96,w2,w142,w9,w16],[w143,w2,w9,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_2 : LevelN true s16_T 4 s16_d_4_2 := levelStep_fast (nl := 51) (nx := s16_x_3) (decHints s16_P 22 [12324024257322734788,14178688165804621916,181061556]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_3 : List (List Nat) := [[w6,w15,w102,w9,w16],[w40,w15,w102,w4,w16],[w15,w129,w102,w4,w9],[w102,w103,w2,w4,w5],[w15,w0,w144,w9,w16],[w6,w15,w0,w86,w16],[w94,w6,w15,w0,w16],[w108,w15,w0,w4,w16],[w15,w0,w138,w4,w16],[w95,w0,w2,w4,w16],[w71,w40,w15,w0,w16],[w40,w104,w2,w5,w16],[w15,w130,w2,w9,w16],[w15,w105,w4,w9,w16],[w15,w0,w103,w4,w16],[w15,w129,w0,w4,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_3 : LevelN true s16_T 4 s16_d_4_3 := levelStep_fast (nl := 51) (nx := s16_x_3) (decHints s16_P 22 [926541733269586395,13573023555493042868,93]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_4 : List (List Nat) := [[w15,w134,w2,w9,w16],[w15,w106,w0,w9,w16],[w15,w0,w2,w86,w83],[w15,w104,w2,w9,w16],[w15,w0,w145,w9,w16],[w99,w0,w2,w4,w16],[w15,w0,w141,w4,w16],[w105,w2,w4,w86,w5],[w101,w0,w2,w4,w16],[w134,w2,w9,w39,w16],[w106,w0,w2,w86,w5],[w0,w2,w86,w39,w83],[w0,w2,w86,w146,w5],[w104,w2,w9,w39,w16],[w104,w2,w147,w5,w16],[w0,w141,w4,w39,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_4 : LevelN true s16_T 4 s16_d_4_4 := levelStep_fast (nl := 51) (nx := s16_x_3) (decHints s16_P 12 [14726061785711756224,901568]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_5 : List (List Nat) := [[w0,w141,w4,w148,w16],[w99,w0,w141,w4,w16],[w0,w2,w4,w149,w16],[w102,w150,w9,w39,w16],[w129,w102,w150,w9,w5],[w133,w15,w102,w9,w16],[w102,w151,w2,w86,w5],[w107,w2,w9,w5,w16],[w108,w102,w2,w9,w5],[w40,w15,w102,w9,w16],[w40,w102,w2,w86,w5],[w124,w15,w102,w2,w9],[w126,w15,w102,w2,w9],[w15,w129,w102,w9,w16],[w15,w129,w102,w9],[w15,w102,w2,w86,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_5 : LevelN true s16_T 4 s16_d_4_5 := levelStep_fast (nl := 51) (nx := s16_x_3) (decHints s16_P 28 [12820864046916907488,4629717252145144057,2743011393847300]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_6 : List (List Nat) := [[w92,w15,w102,w2,w9],[w102,w2,w9,w152,w5],[w102,w103,w2,w9,w5],[w124,w102,w2,w9,w5],[w102,w127,w2,w9,w5],[w15,w129,w102,w9,w5],[w102,w2,w86,w9,w39],[w102,w2,w153,w9,w5],[w102,w2,w147,w86,w5],[w102,w2,w111,w9,w5],[w102,w111,w9,w5],[w102,w2,w9,w140,w5],[w102,w2,w9,w140],[w92,w102,w2,w9,w39],[w40,w15,w93,w9,w16],[w108,w15,w0,w9,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_6 : LevelN true s16_T 4 s16_d_4_6 := levelStep_fast (nl := 51) (nx := s16_x_3) (decHints s16_P 23 [7889527779910668559,1090918802925007119,66445721577787634]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_7 : List (List Nat) := [[w15,w0,w138,w9,w16],[w95,w0,w2,w9,w16],[w40,w15,w0,w86,w16],[w94,w40,w15,w0,w16],[w15,w0,w9,w154,w16],[w15,w0,w155,w9,w16],[w15,w131,w2,w9,w16],[w15,w132,w2,w9,w16],[w15,w129,w105,w9,w16],[w15,w105,w9,w16],[w15,w0,w103,w9,w16],[w15,w129,w0,w86,w9],[w92,w15,w129,w0,w9],[w15,w0,w2,w86,w97],[w15,w115,w0,w9,w16],[w87,w0,w2,w9,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_7 : LevelN true s16_T 4 s16_d_4_7 := levelStep_fast (nl := 51) (nx := s16_x_3) (decHints s16_P 37 [18064717225617330139,2251635986566254852,1373522106199896065,17638862279570362132,16]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_8 : List (List Nat) := [[w15,w0,w111,w9,w16],[w99,w0,w2,w9,w16],[w15,w0,w141,w9,w16],[w15,w105,w9,w5,w16],[w105,w2,w86,w9,w5],[w92,w105,w2,w9,w5],[w101,w0,w2,w9,w16],[w0,w2,w86,w39,w97],[w115,w0,w2,w86,w5],[w0,w2,w86,w156,w5],[w0,w111,w9,w39,w16],[w116,w111,w9,w5,w16],[w0,w111,w9,w112,w16],[w87,w0,w111,w9,w16],[w0,w2,w9,w113,w16],[w0,w2,w9,w114,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_8 : LevelN true s16_T 4 s16_d_4_8 := levelStep_fast (nl := 51) (nx := s16_x_3) (decHints s16_P 17 [17709296337716692689,15771341657885973617,136257784]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_9 : List (List Nat) := [[w0,w141,w9,w39,w16],[w100,w141,w9,w5,w16],[w0,w141,w9,w148,w16],[w99,w0,w141,w9,w16],[w0,w2,w9,w149,w16],[w0,w2,w157,w9,w16],[w128,w124,w125,w2,w16],[w128,w15,w129,w125,w16],[w15,w93,w4,w16,w158],[w117,w93,w2,w5,w16],[w15,w0,w159,w4,w16],[w117,w6,w15,w0,w16],[w15,w0,w160,w4,w16],[w15,w102,w105,w4,w16],[w161,w0,w2,w5,w16],[w162,w15,w0,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_9 : LevelN true s16_T 4 s16_d_4_9 := levelStep_fast (nl := 51) (nx := s16_x_3) (decHints s16_P 8 [4166124660637117]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_10 : List (List Nat) := [[w0,w163,w2,w4,w16],[w15,w88,w0,w4,w16],[w15,w102,w93,w4,w16],[w128,w124,w102,w2,w4],[w128,w15,w129,w102,w4],[w15,w129,w102,w105,w4],[w15,w0,w89,w4,w16],[w128,w15,w93,w4,w16],[w71,w15,w0,w93,w16],[w104,w93,w2,w5,w16],[w15,w89,w93,w4,w16],[w15,w93,w4,w16,w164],[w93,w111,w4,w5,w16],[w93,w2,w4,w119,w16],[w120,w88,w2,w4,w5],[w120,w15,w93,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_10 : LevelN true s16_T 4 s16_d_4_10 := levelStep_fast (nl := 51) (nx := s16_x_3) (decHints s16_P 31 [1810277387261910452,143218377698945805,5835010360541323148,1357973700]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_11 : List (List Nat) := [[w93,w141,w4,w5,w16],[w163,w93,w2,w4,w16],[w15,w88,w93,w4,w16],[w165,w15,w93,w4,w16],[w166,w15,w93,w4,w16],[w124,w15,w93,w4,w16],[w126,w15,w93,w4,w16],[w71,w15,w93,w16],[w93,w123,w2,w5,w16],[w15,w0,w167,w4,w16],[w124,w15,w0,w144,w4],[w126,w15,w0,w144,w4],[w6,w15,w0,w118,w16],[w6,w15,w0,w121,w16],[w6,w15,w0,w122,w16],[w71,w15,w168,w0,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_11 : LevelN true s16_T 4 s16_d_4_11 := levelStep_fast (nl := 51) (nx := s16_x_3) (decHints s16_P 33 [18283119567727293967,7850179821206519888,15067564222756887327,50089836849733485]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_12 : List (List Nat) := [[w6,w15,w0,w104,w16],[w15,w129,w0,w169,w4],[w128,w15,w105,w4,w16],[w15,w129,w0,w4,w170],[w15,w0,w85,w4,w16],[w15,w100,w0,w4,w16],[w0,w171,w4,w39,w16],[w0,w172,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_12 : LevelN true s16_T 4 s16_d_4_12 := levelStep_fast (nl := 51) (nx := s16_x_3) (decHints s16_P 4 [129222157]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_d_4 : List (List Nat) := (((s16_d_4_0 ++ (s16_d_4_1 ++ s16_d_4_2)) ++ (s16_d_4_3 ++ (s16_d_4_4 ++ s16_d_4_5))) ++ ((s16_d_4_6 ++ (s16_d_4_7 ++ s16_d_4_8)) ++ ((s16_d_4_9 ++ s16_d_4_10) ++ (s16_d_4_11 ++ s16_d_4_12))))
set_option maxRecDepth 16384 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := (LevelN_append (LevelN_append (LevelN_append s16_l_4_0 (LevelN_append s16_l_4_1 s16_l_4_2)) (LevelN_append s16_l_4_3 (LevelN_append s16_l_4_4 s16_l_4_5))) (LevelN_append (LevelN_append s16_l_4_6 (LevelN_append s16_l_4_7 s16_l_4_8)) (LevelN_append (LevelN_append s16_l_4_9 s16_l_4_10) (LevelN_append s16_l_4_11 s16_l_4_12))))
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 200 = s16_d_4.length := by decide +kernel
def s16_d_5_0 : List (List Nat) := [[w15,w125,w20,w16],[w129,w125,w20,w5,w16],[w102,w150,w20,w4,w5,w16],[w15,w102,w20,w4,w16],[w129,w102,w20,w4,w5,w16],[w129,w102,w20,w4,w5],[w173,w15,w0,w20,w4,w16],[w124,w15,w0,w20,w4,w16],[w126,w15,w0,w20,w4,w16],[w133,w15,w0,w4,w16],[w15,w0,w20,w4,w16,w83],[w71,w15,w0,w20,w4,w16],[w129,w105,w20,w4,w5,w16],[w133,w105,w2,w4,w5,w16],[w133,w0,w150,w4,w5,w16],[w134,w2,w20,w4,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_0 : LevelN true s16_T 5 s16_d_5_0 := levelStep_fast (nl := 200) (nx := s16_x_4) (decHints s16_P 111 [16176080473131188705,278892434650308113,12737379317063946256,3473121950044327946,148900404377219842,12245372122314359744,3389735047267113840,555741627661679371,13888006161926578193,1621794602619148]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_1 : List (List Nat) := [[w106,w0,w20,w4,w5,w16],[w135,w0,w2,w4,w5,w16],[w104,w2,w20,w4,w5,w16],[w0,w2,w136,w4,w5,w16],[w129,w0,w174,w4,w16],[w91,w2,w9,w5,w16],[w15,w0,w91,w4,w16],[w93,w2,w9,w5,w16],[w40,w96,w9,w5,w16],[w15,w96,w9,w16],[w129,w96,w9,w5,w16],[w96,w2,w86,w9,w5,w16],[w96,w2,w9,w5,w16,w97],[w92,w96,w2,w9,w5,w16],[w94,w96,w2,w9,w5,w16],[w129,w139,w0,w4,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_1 : LevelN true s16_T 5 s16_d_5_1 := levelStep_fast (nl := 200) (nx := s16_x_4) (decHints s16_P 123 [4917381873655618579,61998026279629585,15857174418012687887,12880298443536404960,76485331654028809,1098596864693715968,17860645968780592612,3528236614621826544,68328725996101700,13621933185929383439,12685805757037088527,11668981242835763702,36576421376751280]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_2 : List (List Nat) := [[w175,w2,w9,w5,w16],[w176,w102,w2,w9,w5,w16],[w102,w177,w2,w9,w5,w16],[w6,w102,w2,w9,w5,w16],[w40,w102,w2,w4,w5,w16],[w15,w102,w2,w4,w9,w16],[w129,w102,w2,w4,w9,w5],[w0,w2,w144,w9,w5,w16],[w6,w15,w0,w9,w16],[w6,w0,w2,w86,w5,w16],[w94,w6,w0,w2,w5,w16],[w40,w15,w0,w4,w9,w16],[w108,w0,w2,w4,w5,w16],[w0,w2,w138,w4,w5,w16],[w40,w15,w0,w4,w16],[w71,w40,w0,w2,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_2 : LevelN true s16_T 5 s16_d_5_2 := levelStep_fast (nl := 200) (nx := s16_x_4) (decHints s16_P 106 [4256378983347729152,3107220012314244623,3403276224855736592,11079411109212463388,306328470988848129,2306108128182603521,1229482771818941727,100972508226945267,19144786523930113,1162489588390756624,3615]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_3 : List (List Nat) := [[w173,w15,w0,w2,w9,w16],[w165,w15,w0,w2,w4,w16],[w166,w15,w0,w2,w4,w16],[w15,w129,w0,w4,w9,w16],[w15,w0,w2,w9,w16,w83],[w71,w15,w0,w2,w9,w16],[w15,w0,w2,w4,w86,w16],[w94,w15,w0,w2,w4,w16],[w105,w2,w4,w9,w5,w16],[w0,w103,w2,w4,w5,w16],[w129,w0,w2,w4,w86,w5],[w134,w2,w9,w5,w16],[w106,w0,w2,w9,w5,w16],[w0,w2,w86,w5,w83],[w151,w2,w9,w5,w16],[w0,w82,w9,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_3 : LevelN true s16_T 5 s16_d_5_3 := levelStep_fast (nl := 200) (nx := s16_x_4) (decHints s16_P 109 [5710719308246880031,1085652233984634688,17301161745293873400,17509484134936997937,1366859035950838016,1233706193083749104,14552875058762547953,16357094677236873487,4751644855570998513,4552346702827168319,2167129790522651170,599311714952482]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_4 : List (List Nat) := [[w0,w2,w9,w178,w16],[w104,w2,w9,w5,w16],[w0,w2,w145,w9,w5,w16],[w0,w2,w141,w4,w5,w16],[w0,w141,w4,w5,w16],[w0,w2,w4,w142,w16],[w102,w2,w150,w9,w5,w16],[w133,w102,w2,w9,w5,w16],[w102,w151,w2,w9,w5,w16],[w40,w102,w2,w9,w5,w16],[w15,w102,w2,w9,w16],[w102,w2,w9,w5,w179],[w129,w102,w2,w9,w5,w16],[w129,w102,w2,w9,w5],[w102,w2,w86,w9,w5],[w92,w102,w2,w9,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_4 : LevelN true s16_T 5 s16_d_5_4 := levelStep_fast (nl := 200) (nx := s16_x_4) (decHints s16_P 156 [2383301413512028641,3612543301794853407,2323682857416863628,8574465727994132047,5692602993310892095,5906955037979062807,17306000983000805634,4793110488297283,6050057727932125936,2449960396330632767,3674980378754586354,13184973544638841347,18189790414196720368,3743144342386258785,3120759586157755759,17795097363357836466,109884576349519]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_5 : List (List Nat) := [[w0,w2,w9,w180,w5,w16],[w40,w93,w2,w9,w5,w16],[w165,w0,w2,w9,w5,w16],[w0,w2,w181,w9,w5,w16],[w108,w0,w2,w9,w5,w16],[w0,w2,w138,w9,w5,w16],[w40,w15,w0,w9,w5,w16],[w40,w15,w0,w9,w16],[w40,w0,w2,w86,w5,w16],[w94,w40,w0,w2,w5,w16],[w165,w15,w0,w2,w9,w16],[w166,w15,w0,w2,w9,w16],[w124,w15,w0,w2,w9,w16],[w126,w15,w0,w2,w9,w16],[w15,w129,w0,w9,w16],[w15,w0,w2,w86,w9,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_5 : LevelN true s16_T 5 s16_d_5_5 := levelStep_fast (nl := 200) (nx := s16_x_4) (decHints s16_P 118 [356967547884548175,8212102066799318724,1482969261063219635,9183950013741498265,18324956599824957506,17502381504079073268,17600541254565474337,4031966600078947332,14628728722283602160,17314075849398706932,4503921603051607,565060362745901808,9180585982619046897,8]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_6 : List (List Nat) := [[w15,w0,w2,w9,w16,w97],[w92,w15,w0,w2,w9,w16],[w94,w15,w0,w2,w9,w16],[w182,w2,w9,w5,w16],[w129,w105,w2,w9,w5,w16],[w105,w2,w9,w5,w16],[w0,w103,w2,w9,w5,w16],[w129,w0,w2,w86,w9,w5],[w92,w129,w0,w2,w9,w5],[w0,w2,w86,w9,w39,w16],[w0,w2,w153,w9,w5,w16],[w0,w2,w147,w86,w5,w16],[w0,w2,w86,w5,w97],[w0,w2,w86,w9,w183,w5],[w0,w2,w9,w39,w16,w97],[w115,w0,w2,w9,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_6 : LevelN true s16_T 5 s16_d_5_6 := levelStep_fast (nl := 200) (nx := s16_x_4) (decHints s16_P 104 [6865877922472918799,5151946419038842896,17650186431683033151,225778116234252595,9195491583358879728,2976651691375400437,1445409284080753401,1186691752254334962,2493674067984907631,9212097949334164591,17449569387376959272,2736358768053681956]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_7 : List (List Nat) := [[w0,w2,w9,w156,w5,w16],[w0,w2,w111,w9,w5,w16],[w0,w111,w9,w5,w16],[w0,w2,w9,w140,w5,w16],[w0,w2,w9,w140,w16],[w92,w0,w2,w9,w39,w16],[w92,w0,w2,w9,w183,w5],[w0,w2,w141,w9,w5,w16],[w0,w141,w9,w5,w16],[w0,w2,w142,w9,w5,w16],[w0,w2,w142,w9,w16],[w94,w0,w2,w9,w39,w16],[w94,w0,w2,w147,w5,w16],[w71,w184,w0,w2,w5,w16],[w128,w15,w125,w2,w16],[w124,w15,w125,w0,w2,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_7 : LevelN true s16_T 5 s16_d_5_7 := levelStep_fast (nl := 200) (nx := s16_x_4) (decHints s16_P 106 [648077524017348223,2574598800792328831,2859621920296369954,17447572786040010482,81634278304445066,5734296732627959951,4583396928448078326,13614982440575526136,2515811315561409199,256479719422118130,14321448160525798649,6408654621269233334,13082880996968677500,1989]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_8 : List (List Nat) := [[w126,w15,w125,w0,w2,w16],[w15,w129,w125,w0,w16],[w93,w2,w4,w5,w16,w158],[w0,w2,w159,w4,w5,w16],[w6,w15,w0,w4,w16,w158],[w117,w6,w0,w2,w5,w16],[w124,w15,w0,w2,w4,w158],[w185,w15,w0,w2,w4,w16],[w15,w129,w0,w4,w158],[w15,w186,w0,w4,w16],[w117,w15,w0,w2,w4,w16],[w0,w2,w160,w4,w5,w16],[w129,w102,w0,w150,w4,w5],[w6,w0,w150,w4,w5,w16],[w129,w0,w150,w4,w5,w16],[w102,w105,w2,w4,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_8 : LevelN true s16_T 5 s16_d_5_8 := levelStep_fast (nl := 200) (nx := s16_x_4) (decHints s16_P 62 [14077971719181546591,17365898859636660167,6852577946409431443,8218495784664325909,28729838869457396,6860775567619448849,8998814494503]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_9 : List (List Nat) := [[w133,w15,w102,w0,w4,w16],[w176,w0,w2,w187,w5,w16],[w162,w0,w2,w4,w5,w16],[w15,w0,w2,w4,w187,w16],[w102,w104,w2,w4,w5,w16],[w102,w0,w141,w4,w5,w16],[w102,w0,w2,w4,w142,w16],[w94,w177,w0,w2,w5,w16],[w129,w102,w0,w4,w1,w5],[w143,w0,w2,w4,w5,w16],[w88,w0,w2,w4,w5,w16],[w102,w93,w2,w4,w5,w16],[w6,w15,w102,w0,w4,w16],[w188,w15,w0,w2,w4,w16],[w189,w15,w0,w2,w4,w16],[w128,w15,w102,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_9 : LevelN true s16_T 5 s16_d_5_9 := levelStep_fast (nl := 200) (nx := s16_x_4) (decHints s16_P 46 [544720804213981936,17307932793738770319,12754655912714527328,2241455212914274875,16954134717944262897,140446783]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_10 : List (List Nat) := [[w124,w15,w102,w0,w2,w4],[w126,w15,w102,w0,w2,w4],[w15,w129,w102,w0,w4,w16],[w15,w129,w102,w0,w4],[w129,w102,w105,w2,w4,w5],[w15,w190,w0,w4,w16],[w0,w104,w2,w1,w5,w16],[w0,w191,w2,w4,w5,w16],[w129,w192,w4,w5,w16],[w129,w0,w4,w193,w16],[w129,w194,w0,w4,w5,w16],[w0,w89,w2,w4,w5,w16],[w15,w0,w93,w4,w16],[w71,w0,w93,w2,w5,w16],[w89,w93,w2,w4,w5,w16],[w93,w2,w4,w5,w16,w164]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_10 : LevelN true s16_T 5 s16_d_5_10 := levelStep_fast (nl := 200) (nx := s16_x_4) (decHints s16_P 106 [10805330728020052208,752936968477932212,1227805251558830148,8161830883509272016,225216350615830596,3175056695313375550,5710400563343038707,10660039013912543492,6852859709123245040,18082727708440897787,110035135]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_11 : List (List Nat) := [[w120,w93,w2,w4,w5,w16],[w88,w93,w2,w4,w5,w16],[w15,w93,w4,w16],[w71,w93,w2,w5,w16],[w0,w2,w167,w4,w5,w16],[w15,w0,w144,w4,w16],[w128,w6,w15,w0,w4,w16],[w6,w124,w15,w0,w4,w16],[w126,w6,w15,w0,w4,w16],[w71,w6,w15,w0,w16],[w71,w168,w0,w2,w5,w16],[w6,w0,w104,w2,w5,w16],[w15,w0,w2,w4,w118,w16],[w15,w0,w2,w169,w4,w16],[w128,w124,w0,w2,w4,w16],[w128,w15,w129,w0,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_11 : LevelN true s16_T 5 s16_d_5_11 := levelStep_fast (nl := 200) (nx := s16_x_4) (decHints s16_P 123 [5472928167684473279,4321695114976038351,4702906987545623439,4434419934087412,17501472988255223727,14264358041216794565,4599862486642216287,10084099555009348090,18198987950537894641,17938351847783382907,4904595353402071281,2044552802827628959,10084804324423043569,4564669867745808048,6893876290469489532,34291]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_12 : List (List Nat) := [[w15,w0,w130,w2,w4,w16],[w195,w15,w0,w2,w4,w16],[w15,w0,w2,w4,w170,w16],[w173,w124,w0,w2,w4,w16],[w173,w15,w129,w0,w4,w16],[w173,w71,w15,w0,w2,w16],[w15,w0,w131,w2,w4,w16],[w124,w15,w0,w4,w109,w16],[w15,w0,w2,w4,w121,w16],[w15,w0,w132,w2,w4,w16],[w15,w0,w2,w4,w122,w16],[w15,w129,w0,w105,w4,w16],[w15,w0,w105,w4,w16],[w133,w15,w129,w0,w4,w16],[w15,w129,w0,w4,w196,w16],[w197,w15,w129,w0,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_12 : LevelN true s16_T 5 s16_d_5_12 := levelStep_fast (nl := 200) (nx := s16_x_4) (decHints s16_P 73 [17657839515804311372,1669140383050199337,12997575387869168961,3403308192010116092,5185807341757370123,12750806251944807007,1261834729883184903,2065897598976]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_13 : List (List Nat) := [[w71,w15,w129,w0,w4,w16],[w198,w15,w0,w2,w4,w16],[w15,w134,w0,w2,w4,w16],[w15,w106,w0,w4,w16],[w199,w15,w0,w2,w4,w16],[w15,w0,w104,w2,w4,w16],[w71,w15,w0,w145,w4,w16],[w15,w0,w145,w4,w16],[w0,w200,w2,w4,w5,w16],[w201,w0,w2,w4,w5,w16],[w129,w0,w145,w4,w5,w16],[w0,w2,w171,w4,w5,w16],[w94,w134,w0,w2,w5,w16],[w0,w85,w2,w4,w5,w16],[w202,w0,w2,w4,w5,w16],[w100,w0,w2,w4,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_13 : LevelN true s16_T 5 s16_d_5_13 := levelStep_fast (nl := 200) (nx := s16_x_4) (decHints s16_P 58 [17708184581827399952,1449910597962393137,922727462218889758,3407532522044660208,1287803213644365855,7076175074817192755,317706211807]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_d_5 : List (List Nat) := (((s16_d_5_0 ++ (s16_d_5_1 ++ s16_d_5_2)) ++ ((s16_d_5_3 ++ s16_d_5_4) ++ (s16_d_5_5 ++ s16_d_5_6))) ++ ((s16_d_5_7 ++ (s16_d_5_8 ++ s16_d_5_9)) ++ ((s16_d_5_10 ++ s16_d_5_11) ++ (s16_d_5_12 ++ s16_d_5_13))))
set_option maxRecDepth 16384 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := (LevelN_append (LevelN_append (LevelN_append s16_l_5_0 (LevelN_append s16_l_5_1 s16_l_5_2)) (LevelN_append (LevelN_append s16_l_5_3 s16_l_5_4) (LevelN_append s16_l_5_5 s16_l_5_6))) (LevelN_append (LevelN_append s16_l_5_7 (LevelN_append s16_l_5_8 s16_l_5_9)) (LevelN_append (LevelN_append s16_l_5_10 s16_l_5_11) (LevelN_append s16_l_5_12 s16_l_5_13))))
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 224 = s16_d_5.length := by decide +kernel
def s16_d_6_0 : List (List Nat) := [[w125,w2,w20,w5,w16],[w102,w2,w20,w4,w5,w16],[w15,w0,w20,w4,w16],[w129,w0,w20,w4,w5,w16],[w0,w2,w4,w33,w5,w16],[w133,w0,w2,w4,w5,w16],[w0,w2,w20,w4,w5,w16,w83],[w71,w0,w2,w20,w4,w5,w16],[w0,w174,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_0 : LevelN true s16_T 6 s16_d_6_0 := levelStep_fast (nl := 224) (nx := s16_x_5) (decHints s16_P 205 [3690102859836031232,15195421317830661344,144131475097067009,276301774533628160,9106086616161024,6919268485106890143,1720515622555724657,4336404788348641371,3675556367207044289,12682412617764699327,76563447432618189,2305878194123706670,13869730219919614208,16191274550562005253,846760413914510068,2652904254006414338,5134456544305544705,129348591687]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_1 : List (List Nat) := [[w0,w91,w2,w4,w5,w16],[w96,w2,w9,w5,w16],[w15,w96,w0,w4,w16],[w129,w96,w0,w4,w5,w16],[w125,w2,w9,w5,w16],[w102,w2,w4,w9,w5,w16],[w0,w2,w9,w1,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_1 : LevelN true s16_T 6 s16_d_6_1 := levelStep_fast (nl := 224) (nx := s16_x_5) (decHints s16_P 229 [31526163509543683,14352417199054991363,10234908304177434638,69441722667372047,2264484818781450976,1185256951905695703,17018541545192977428,17361905832334135296,992795233006089008,76568890442842114,1227467161173229840,16190723239449788688,2382983646010875427,17302885918647091698,12914866453915693616,2501800319569242914,9025903887847424,2306690746100486176,8893143314]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_2 : List (List Nat) := [[w6,w0,w2,w9,w5,w16],[w40,w0,w2,w4,w9,w5,w16],[w40,w0,w2,w4,w5,w16],[w15,w0,w2,w4,w9,w16],[w129,w0,w2,w4,w9,w5,w16],[w0,w2,w70,w9,w5,w16],[w0,w2,w9,w5,w16,w83],[w84,w0,w2,w9,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_2 : LevelN true s16_T 6 s16_d_6_2 := levelStep_fast (nl := 224) (nx := s16_x_5) (decHints s16_P 254 [11029315569840664595,16154675814900503061,14358594709343570,4524498671902993,17754156202674094115,17298693449085783094,1163352807422562368,12822998232582866447,72358723084897748,1081413532384485533,18239327935612595973,13916706779310303761,3387272812086030888,3320033845056762140,5913957564857454626,12908199586414350882,147527191934148388,2531906044497637151,12750026004197740018,76894418756507919,1302419152569438736,2551778976286]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_3 : List (List Nat) := [[w71,w0,w2,w9,w5,w16],[w0,w2,w4,w86,w5,w16],[w94,w0,w2,w4,w5,w16],[w102,w2,w9,w5,w16],[w0,w2,w9,w33,w5,w16],[w40,w0,w2,w9,w5,w16],[w15,w0,w2,w9,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_3 : LevelN true s16_T 6 s16_d_6_3 := levelStep_fast (nl := 224) (nx := s16_x_5) (decHints s16_P 250 [203489031330143011,2585589526033538595,16346937585747496738,10516647240449368819,2170489964221480992,2319109882394055459,1955241676912355826,7053200116521250592,15139732094242779750,17294423915930577904,14551729771336838931,2661662784028326159,3815114304664023728,5702167506239571184,12876392435497234981,144117391663628290,16328321557950758914,619027647328050,8426837641239566191,16149948877247594976,373607386005341938,17601180272610631744,1152938401082831970,17501134330639151840,41932553366880097]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_4 : List (List Nat) := [[w0,w2,w9,w5,w16,w179],[w129,w0,w2,w9,w5,w16],[w0,w2,w86,w9,w5,w16],[w0,w2,w9,w5,w16,w97],[w92,w0,w2,w9,w5,w16],[w94,w0,w2,w9,w5,w16],[w0,w175,w2,w4,w5,w16],[w125,w0,w2,w5,w16,w83]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_4 : LevelN true s16_T 6 s16_d_6_4 := levelStep_fast (nl := 224) (nx := s16_x_5) (decHints s16_P 278 [3472331727634960384,17645668686617014048,895947423045200288,11294305633457677104,4967470460850539705,9114937198650159,2531886082240608847,5704423701801275923,4604637183132762629,17447676977542221605,5413466539677590262,1725475849704196973,16344955198009116223,1130669803722844145,157149945433109017,2457557262149426720,17487743581919771407,17429692461884813142,9167906090981728823,17689903598946746916,5976806788188283466,3581256875868747391,1953248397264793874,6225438208347537680,12770821032893306081,72361829308125459,4575267665]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_5 : List (List Nat) := [[w71,w125,w0,w2,w5,w16],[w125,w0,w2,w5,w16,w203],[w125,w0,w175,w2,w5,w16],[w15,w125,w0,w2,w16],[w125,w0,w2,w5,w16,w179],[w129,w125,w0,w2,w5,w16],[w6,w0,w2,w4,w5,w16,w158],[w15,w0,w2,w4,w16,w158],[w129,w0,w2,w4,w5,w158]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_5 : LevelN true s16_T 6 s16_d_6_5 := levelStep_fast (nl := 224) (nx := s16_x_5) (decHints s16_P 235 [13042723801462413439,1230134782236643504,1241607776977883477,1157789268929366869,1788405213805196560,12905963117809307963,815170231528149265,792800599524381963,3314939367025018352,9510160245096308993,3472288158950088961,12948055289973945312,5039593060424355840,76578854644157195,17608843664350515120,14921010196158591107,18039996152848389625,98808756200318167,1882082036104428032,1134902639921725583,144783673728706638,272]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_6 : List (List Nat) := [[w186,w0,w2,w4,w5,w16],[w117,w0,w2,w4,w5,w16],[w102,w0,w2,w150,w4,w5,w16],[w0,w2,w150,w4,w5,w16],[w133,w102,w0,w2,w4,w5,w16],[w176,w102,w0,w2,w4,w5,w16],[w102,w0,w2,w4,w187,w5,w16],[w0,w2,w4,w187,w5,w16],[w94,w102,w0,w2,w4,w5,w16],[w102,w177,w0,w2,w4,w5,w16],[w102,w0,w2,w4,w1,w5,w16],[w6,w102,w0,w2,w4,w5,w16],[w15,w102,w0,w2,w4,w16],[w102,w0,w2,w4,w5,w179],[w129,w102,w0,w2,w4,w5,w16],[w129,w102,w0,w2,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_6 : LevelN true s16_T 6 s16_d_6_6 := levelStep_fast (nl := 224) (nx := s16_x_5) (decHints s16_P 293 [17753417407864647683,932773061286113292,192792982065262207,2428024250766352930,2458103994094747426,17955592174532844546,17319751265244164202,1265230059767263354,216235657860935970,12836260743160267407,3612214208276568817,16122024787570734258,7404777544868363312,17487702703824113970,9466304884885827416,10660902204176695795,553721062281537777,14624457888944419025,766735289689804548,9293933265293643566,10126295937392129,4590276329989996704,14902978189197356,10342789352041711856,18280138320139793160,17510895853575800900,17296239267190157445,18072945356178522218,6853925851607597106,50169]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_7 : List (List Nat) := [[w102,w0,w2,w70,w4,w5,w16],[w71,w102,w0,w2,w4,w5,w16],[w204,w0,w2,w4,w16],[w190,w0,w2,w4,w5,w16],[w15,w0,w205,w4,w16],[w129,w0,w4,w1,w5,w16],[w71,w0,w2,w1,w5,w16],[w197,w0,w2,w4,w5,w16],[w192,w2,w4,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_7 : LevelN true s16_T 6 s16_d_6_7 := levelStep_fast (nl := 224) (nx := s16_x_5) (decHints s16_P 166 [10309639094431527473,4702046109831402036,3459641994159080773,16146777225698349536,517352197169241938,1157390226000647185,1234286614388536032,2166241587508617217,5069405483569682,1302123300063870994,16097590344290316081,6850535796527669024,18655543024697627]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_8 : List (List Nat) := [[w0,w2,w4,w193,w16],[w0,w2,w4,w5,w206],[w0,w2,w4,w207,w5,w16],[w0,w2,w4,w207,w5],[w3,w129,w0,w4,w5,w16],[w0,w93,w2,w4,w5,w16],[w93,w2,w4,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_8 : LevelN true s16_T 6 s16_d_6_8 := levelStep_fast (nl := 224) (nx := s16_x_5) (decHints s16_P 184 [17501093730848890848,18437809747938001320,216245655596974464,172950847467154947,1460258167295583344,51210920935965815,1225122080512540688,698407591252988896,3917862841008521488,13787318360774542080,13767995898520269344,6072259714204307714,72318168886670271,75311397911924752,19498034629002257]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_9 : List (List Nat) := [[w0,w2,w144,w4,w5,w16],[w6,w15,w0,w4,w16],[w71,w6,w0,w2,w5,w16],[w128,w15,w0,w2,w4,w16],[w173,w15,w0,w2,w4,w16],[w124,w15,w0,w2,w4,w16],[w126,w15,w0,w2,w4,w16],[w15,w0,w208,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_9 : LevelN true s16_T 6 s16_d_6_9 := levelStep_fast (nl := 224) (nx := s16_x_5) (decHints s16_P 265 [16213242046212996339,1542007956384288595,2013408195456881950,14479883142082665359,8961900574258597744,98798888496953023,16785333614340347743,3320770495704530957,1058416338610020645,13810995182600712683,8205698773256504329,15632127281340006400,5859426218680584688,1459471582634139460,1473030506473550495,3539249290200300017,16076741760996280367,13600747129167803665,7131398284161228668,8596350782160957535,1287756452688820404,4730769583466061990,3422690931735765236,5148858985343526903,4702047380285099514,10016023437803746423,481]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_10 : List (List Nat) := [[w15,w0,w2,w4,w16,w179],[w15,w129,w0,w2,w4,w16],[w15,w129,w0,w4,w16],[w15,w0,w2,w4,w16,w83],[w71,w15,w0,w2,w4,w16],[w209,w0,w2,w4,w16],[w182,w0,w2,w4,w5,w16],[w210,w0,w2,w4,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_10 : LevelN true s16_T 6 s16_d_6_10 := levelStep_fast (nl := 224) (nx := s16_x_5) (decHints s16_P 249 [16147903198655678991,13147819324125978785,1792465708477596684,13431857318796984336,10021528903520055404,10456786665464101495,18091486442295005663,441285632607764765,14121950335977161713,5625522691603765777,1287759021116312650,2440846548742574367,16088254184748093712,16068985247896633633,1270016280897721121,3322846274396295505,449798224279969119,1184411823764488454,7191987063682695710,751854847971769590,5917153224571473664,1445081956525084722,2387228727312384017,17]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_11 : List (List Nat) := [[w211,w2,w4,w5,w16],[w0,w2,w212,w5,w16],[w0,w2,w213,w5,w16],[w0,w2,w4,w214,w16],[w129,w0,w105,w2,w4,w5,w16],[w0,w105,w2,w4,w5,w16],[w133,w129,w0,w2,w4,w5,w16],[w129,w0,w2,w4,w196,w5,w16],[w0,w2,w4,w196,w5,w16],[w197,w129,w0,w2,w4,w5,w16],[w71,w129,w0,w2,w4,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_11 : LevelN true s16_T 6 s16_d_6_11 := levelStep_fast (nl := 224) (nx := s16_x_5) (decHints s16_P 164 [2627619572127178720,5129059297191256135,4995302619167580226,9430643198717199442,12409581096951223361,581491018042833775,11457171123262718075,8786841812979584775,16103167887871024998,11609699825528813841,1301570055879926049,2166249087611826979,1325804374807613970,2157542310831788288,14925246944620052929,2]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_12 : List (List Nat) := [[w0,w2,w4,w215,w5,w16],[w134,w0,w2,w4,w5,w16],[w106,w0,w2,w4,w5,w16],[w0,w151,w2,w4,w5,w16],[w151,w2,w4,w5,w16],[w0,w82,w4,w5,w16],[w0,w216,w4,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_12 : LevelN true s16_T 6 s16_d_6_12 := levelStep_fast (nl := 224) (nx := s16_x_5) (decHints s16_P 190 [16213241310916714769,2478757851704668723,921023365494493747,7538799904390525771,17459130964886391286,17915075818614469153,2579614936100040989,1229024643867742465,2161269591599160256,1088480563026596354,1227269041826373145,2546333763872952080,1265779644418941234,9259367308081438289,5841471030343049813,2702265198578728734,4995302619167580242,1106]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_13 : List (List Nat) := [[w0,w2,w4,w178,w16],[w71,w0,w104,w2,w4,w5,w16],[w0,w104,w2,w4,w5,w16],[w71,w0,w2,w145,w4,w5,w16],[w0,w2,w145,w4,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_13 : LevelN true s16_T 6 s16_d_6_13 := levelStep_fast (nl := 224) (nx := s16_x_5) (decHints s16_P 104 [2931595215971152865,12907969803018297730,4751890360347791907,6702639495385297330,17523983491472761311,10347285345736812259,13708926419828990974,1234867965044855731,2103112984898123343,14921588710602629409,8232485199548676,273]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_d_6 : List (List Nat) := (((s16_d_6_0 ++ (s16_d_6_1 ++ s16_d_6_2)) ++ ((s16_d_6_3 ++ s16_d_6_4) ++ (s16_d_6_5 ++ s16_d_6_6))) ++ ((s16_d_6_7 ++ (s16_d_6_8 ++ s16_d_6_9)) ++ ((s16_d_6_10 ++ s16_d_6_11) ++ (s16_d_6_12 ++ s16_d_6_13))))
set_option maxRecDepth 16384 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := (LevelN_append (LevelN_append (LevelN_append s16_l_6_0 (LevelN_append s16_l_6_1 s16_l_6_2)) (LevelN_append (LevelN_append s16_l_6_3 s16_l_6_4) (LevelN_append s16_l_6_5 s16_l_6_6))) (LevelN_append (LevelN_append s16_l_6_7 (LevelN_append s16_l_6_8 s16_l_6_9)) (LevelN_append (LevelN_append s16_l_6_10 s16_l_6_11) (LevelN_append s16_l_6_12 s16_l_6_13))))
def s16_x_6 := toC16 s16_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_6 : 119 = s16_d_6.length := by decide +kernel
def s16_d_7_0 : List (List Nat) := [[w0,w2,w20,w4,w5,w16],[w96,w0,w2,w4,w5,w16],[w0,w2,w4,w9,w5,w16],[w0,w2,w9,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_0 : LevelN true s16_T 7 s16_d_7_0 := levelStep_fast (nl := 119) (nx := s16_x_6) (decHints s16_P 219 [7941448467311952867,3318819152961156091,432346663968833597,15063414888007233286,15019453018679570193,72059668559365873,1141381444591812864,1432992625018800128,348903634906833740,8554356692302801966,3545312661309940587,52934895340641390,6742056879477755314,3318895541726593056,11054482870439096812,16365689286907003122,7854576191166166210,1085094663969337840,1094647522031430029,7828]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_1 : List (List Nat) := [[w125,w0,w2,w4,w5,w16],[w125,w0,w2,w5,w16],[w0,w2,w4,w5,w16,w158],[w102,w0,w2,w4,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_1 : LevelN true s16_T 7 s16_d_7_1 := levelStep_fast (nl := 119) (nx := s16_x_6) (decHints s16_P 244 [1230383198799659795,3719147662341379606,8502928078884401,1157443800496406545,1232527320343972638,76622435793810877,6571756748977541297,103313419185616355,12785591799276163439,590956919276639984,17469184159301377794,36592163450527824,9373084749011054840,10284007299877040658,252733118784873071,15127592025043697104,1990515259056525809,16401155890753543324,11272000859396784050,152856438714368819,13371100671024171,2277742977844705551,13386997843995261059,2]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_2 : List (List Nat) := [[w0,w205,w2,w4,w5,w16],[w0,w2,w4,w1,w5,w16],[w3,w0,w2,w4,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_2 : LevelN true s16_T 7 s16_d_7_2 := levelStep_fast (nl := 119) (nx := s16_x_6) (decHints s16_P 165 [7052655157870329904,2251856442033670,2166002004551274031,3315867936300811281,77420673262223809,4519125968080645,4544150720279020257,7016908471863934976,14925757172541381873,3594094535274156581,17798331719074524675,17532264869380874276,1239326488712437828,4554575933764]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_3 : List (List Nat) := [[w6,w0,w2,w4,w5,w16],[w15,w0,w2,w4,w16],[w0,w208,w2,w4,w5,w16],[w0,w2,w4,w5,w16,w179]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_3 : LevelN true s16_T 7 s16_d_7_3 := levelStep_fast (nl := 119) (nx := s16_x_6) (decHints s16_P 247 [3679459960742154544,1247885641283272977,1205859557166879105,1153518582890824961,463678416090042369,18011867319746683137,8031975408552470112,564586357451456632,2247031364984438993,5976366832440209168,851224203039551,7358319940699094531,72210428082978912,1459480773962037118,1085124381886412590,585680091282932209,1180497464574083832,23071104287436816,2382987049461907464,13904088835947565585,1091608405857668898,434428]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_4 : List (List Nat) := [[w217,w0,w2,w4,w5,w16],[w129,w0,w2,w4,w5,w16],[w0,w2,w70,w4,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_4 : LevelN true s16_T 7 s16_d_7_4 := levelStep_fast (nl := 119) (nx := s16_x_6) (decHints s16_P 179 [5621391599707619376,7358329076376966897,18306023080829845600,320397082227906576,9813357705538025203,3451722483914316815,13310049416556097810,638878567127395848,17321116883076450497,86395242592415632,3744942305514867595,9302380516172924928,3322733745785294609,1233439969790357267,1229503722718163429,1355888147418381840,383409951885825326]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_5 : List (List Nat) := [[w0,w2,w4,w5,w16,w83],[w84,w0,w2,w4,w5,w16],[w71,w0,w2,w4,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_5 : LevelN true s16_T 7 s16_d_7_5 := levelStep_fast (nl := 119) (nx := s16_x_6) (decHints s16_P 205 [5453035529192127153,2892238408035966805,11092816635509952387,9187369765957669951,9426739981731369488,16241530991183155752,1383134448668578097,16216037420250894608,16249302256541111908,1739146959095142835,17650492399339178238,9163400356698988975,2761501003626983203,2382893550482412246,2457607865221583612,15354863573682689055,3250559970154851602,2462766511875609106,5]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7 : List (List Nat) := ((s16_d_7_0 ++ (s16_d_7_1 ++ s16_d_7_2)) ++ (s16_d_7_3 ++ (s16_d_7_4 ++ s16_d_7_5)))
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := (LevelN_append (LevelN_append s16_l_7_0 (LevelN_append s16_l_7_1 s16_l_7_2)) (LevelN_append s16_l_7_3 (LevelN_append s16_l_7_4 s16_l_7_5)))
def s16_x_7 := toC16 s16_d_7
theorem s16_n_7 : 21 = s16_d_7.length := rfl
def s16_d_8 : List (List Nat) := [[w0,w2,w4,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8 : LevelN true s16_T 8 s16_d_8 := levelStep_fast (nl := 21) (nx := s16_x_7) (decHints s16_P 37 [926391180486981043,14109739215054136163,13554810664717804756,8564945713938918]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 9 := lowSearch s16_B s16_l_8 (by decide +kernel)

def stop_T : Nat := 6848511069200105856
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,7,23),(5,3,35)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6124988953138320640,5,[1,2,5,4],true) := mkSlice (w := 8) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (16557098929935,6,[0,3,1,5],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (361700864190383365,5,[1,4,5,3],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (217020518514230019,6,[0,3,4,5],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (858993459,5,[0,2,4,3],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18446462598732840960,3,[2,0,3],false) := mkSlice (w := 48) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (14757170082422194176,5,[0,2,3,5],false) := mkSlice (w := 18) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (12297829382473034410,5,[2,4,5,1],false) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (65535,6,[0,3,1,2],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (1229782938247303441,5,[2,5,4,3],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (93823560602965,5,[2,5,1,3],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (13889313184910721216,3,[4,0,3],false) := mkSlice (w := 6) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (1085102592571150095,7,[1,4,0,3,5],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (3674993371882992384,7,[4,5,2,0],true) := mkSlice (w := 8) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (4278255360,7,[2,1,4,0],true) := mkSlice (w := 8) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (18374966859414961920,9,[1,5,2,4,0],true) := mkSlice (w := 8) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (17361641477096079360,5,[0,4,3,1],false) := mkSlice (w := 36) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (9838263505978427528,3,[4,2,5],false) := mkSlice (w := 3) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (17294086455919964160,3,[0,4,1],false) := mkSlice (w := 12) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (47851476196393130,5,[2,4,5,1],false) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (1431655765,5,[1,4,2,3],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (1080880403494997760,5,[5,1,4,0],true) := mkSlice (w := 8) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (18374686483949813760,3,[0,2,5],false) := mkSlice (w := 24) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (12297829379609722880,3,[2,4,1],false) := mkSlice (w := 33) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (71777214277877760,4,[2,4,1,0],false) := mkSlice (w := 32) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (12249977906276641280,5,[2,4,5,1],false) := mkSlice (w := 9) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (4294967295,9,[4,0,1,3,2],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (3689348814741910323,9,[2,0,5,3,4],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (57421771435671756,4,[4,2,5,0],false) := mkSlice (w := 2) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (280375465148160,5,[1,2,5,0],true) := mkSlice (w := 8) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (3435973836,4,[4,0,3,2],false) := mkSlice (w := 2) stop_B s15_B s15_L (by decide +kernel)
def stop_Z : List SliceD := [(6124988953138320640,5,[1,2,5,4],true),(16557098929935,6,[0,3,1,5],false),(361700864190383365,5,[1,4,5,3],false),(217020518514230019,6,[0,3,4,5],false),(858993459,5,[0,2,4,3],false),(18446462598732840960,3,[2,0,3],false),(14757170082422194176,5,[0,2,3,5],false),(12297829382473034410,5,[2,4,5,1],false),(65535,6,[0,3,1,2],false),(1229782938247303441,5,[2,5,4,3],false),(93823560602965,5,[2,5,1,3],false),(13889313184910721216,3,[4,0,3],false),(1085102592571150095,7,[1,4,0,3,5],false),(3674993371882992384,7,[4,5,2,0],true),(4278255360,7,[2,1,4,0],true),(18374966859414961920,9,[1,5,2,4,0],true),(17361641477096079360,5,[0,4,3,1],false),(9838263505978427528,3,[4,2,5],false),(17294086455919964160,3,[0,4,1],false),(47851476196393130,5,[2,4,5,1],false),(1431655765,5,[1,4,2,3],false),(1080880403494997760,5,[5,1,4,0],true),(18374686483949813760,3,[0,2,5],false),(12297829379609722880,3,[2,4,1],false),(71777214277877760,4,[2,4,1,0],false),(12249977906276641280,5,[2,4,5,1],false),(4294967295,9,[4,0,1,3,2],false),(3689348814741910323,9,[2,0,5,3,4],false),(57421771435671756,4,[4,2,5,0],false),(280375465148160,5,[1,2,5,0],true),(3435973836,4,[4,0,3,2],false)]
set_option maxRecDepth 16384 in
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
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,3),(1,1,2)]),(1,[(3,0,1)]),(2,[(1,0,1),(0,4,3)]),(2,[(1,0,1),(3,4,3)]),(0,[(1,0,3)]),(3,[(3,0,1),(3,0,2)]),(4,[(3,0,3),(3,0,2)]),(4,[(3,0,3),(3,0,1)]),(2,[(1,0,1)]),(5,[]),(3,[(0,2,3),(1,2,3)]),(6,[(3,1,3)]),(7,[(1,1,3)]),(8,[(3,0,1),(3,0,2)]),(9,[(1,0,1)]),(10,[(1,0,1)]),(11,[]),(0,[(2,0,3),(1,1,2)]),(12,[(3,2,3)]),(13,[(1,1,2)]),(14,[(1,0,3),(2,0,2)]),(15,[(0,2,3),(1,1,2)]),(13,[(2,0,2),(1,0,3)]),(6,[(3,0,2)]),(13,[(0,0,2),(1,1,2)]),(0,[(1,1,2)]),(14,[(2,0,3),(2,0,2)]),(2,[(3,2,3),(1,0,1)]),(2,[]),(3,[(3,0,1),(3,0,3)]),(8,[(3,0,1),(3,0,3)]),(4,[(3,0,3)]),(13,[(2,0,2),(1,1,2)]),(4,[(3,0,2)]),(4,[(3,0,1)]),(4,[(1,0,3)]),(14,[(2,0,2),(1,1,2)]),(4,[(0,2,3)]),(2,[(0,2,3),(1,0,1)]),(3,[(1,2,3)]),(3,[(2,2,3),(1,4,0)]),(3,[(3,2,3),(3,4,1)]),(16,[(3,1,3)]),(17,[]),(6,[]),(18,[]),(7,[(1,0,2)]),(16,[(3,0,2)]),(8,[(3,0,3)]),(19,[(1,1,3)]),(1,[(3,0,2),(3,0,1)]),(14,[(3,2,3),(1,1,2)]),(20,[(1,0,1)]),(16,[]),(21,[(1,1,2)]),(3,[(0,1,2)]),(12,[(0,3,4),(1,0,1)]),(13,[(3,2,3),(1,1,2)]),(13,[]),(14,[]),(7,[(3,1,3)]),(14,[(2,1,2)]),(22,[]),(2,[(3,2,3)]),(15,[(2,2,3),(1,0,3)]),(8,[(3,0,1),(0,0,2)]),(13,[(0,0,3),(1,1,2)]),(14,[(2,1,2),(0,0,3)]),(20,[(2,0,1)]),(15,[(0,2,3),(1,0,3)]),(1,[(3,0,1),(3,0,3)]),(3,[(3,0,1)]),(13,[(3,0,2),(2,0,2)]),(23,[]),(13,[(2,0,3),(2,0,2)]),(9,[]),(24,[]),(16,[(1,1,3)]),(3,[(0,2,3)]),(4,[]),(3,[(2,2,3)]),(8,[(2,1,3)]),(1,[(1,0,1)]),(1,[(0,2,3)]),(1,[(2,2,3)]),(1,[(0,2,3),(1,2,3)]),(1,[(1,2,3)]),(1,[(2,2,3),(1,4,0)]),(1,[(3,2,3),(3,4,1)]),(14,[(2,0,2),(1,4,3)]),(1,[(1,0,3),(1,0,1)]),(7,[(3,0,2)]),(25,[(1,1,3)]),(25,[(1,0,2)]),(6,[(1,1,3)]),(0,[]),(20,[]),(10,[]),(15,[(3,2,4),(1,1,2)]),(26,[(3,1,3),(3,1,4)]),(27,[(3,1,3),(3,1,4)]),(14,[(1,2,3)]),(28,[]),(1,[(3,0,2)]),(13,[(2,0,3),(1,2,3)]),(1,[]),(14,[(2,0,2),(1,2,3)]),(14,[(1,2,3),(0,4,0)]),(19,[(1,0,2)]),(15,[(1,0,3),(0,3,4)]),(3,[]),(1,[(3,0,3)]),(26,[(3,0,1),(3,1,4)]),(15,[(2,2,4),(1,5,1)]),(13,[(2,0,3)]),(8,[(3,0,1)]),(14,[(3,2,3)]),(7,[]),(0,[(2,0,3)]),(13,[(3,0,3)]),(15,[(1,0,3),(2,3,4)]),(15,[(1,1,2),(2,3,4)]),(15,[(2,1,2),(2,3,4)]),(13,[(0,0,3)]),(14,[(0,0,3)]),(14,[(1,1,2)]),(26,[(3,1,3),(3,0,4)]),(14,[(2,0,2)]),(15,[(0,2,3),(1,5,1)]),(29,[(1,1,2)]),(30,[]),(27,[(1,0,2),(2,1,4)]),(26,[(3,0,2),(2,1,4)]),(3,[(1,0,3)]),(26,[(1,1,4),(3,0,4)]),(26,[(1,0,2),(1,1,4)]),(26,[(3,0,2),(1,1,4)]),(2,[(0,2,3)]),(27,[(3,1,4),(1,5,0)]),(8,[(3,0,2)]),(27,[(3,0,1),(3,5,4)]),(27,[(3,1,4),(3,0,4)]),(27,[(1,0,2),(3,1,4)]),(3,[(3,0,3)]),(26,[(3,0,2),(3,1,4)]),(27,[(1,0,2),(3,0,4)]),(26,[(1,0,2),(3,0,4)]),(26,[(3,0,1),(3,5,4)]),(8,[(2,2,3)]),(14,[(3,0,2)]),(1,[(0,1,3)]),(26,[(3,0,4),(1,5,1)]),(3,[(3,2,3),(1,4,0)]),(1,[(1,0,3)]),(3,[(3,2,3)]),(1,[(2,1,3)]),(19,[]),(15,[(0,3,4)]),(8,[]),(15,[(0,2,4),(1,5,1)]),(12,[]),(15,[(3,2,4)]),(26,[(3,1,4)]),(15,[(0,2,4),(1,1,2)]),(15,[(1,2,4)]),(27,[(3,1,3),(1,0,1)]),(13,[(1,0,3),(1,1,2)]),(15,[(1,3,4),(1,1,2)]),(27,[(1,0,2),(1,1,4)]),(15,[(1,2,4),(2,5,3)]),(27,[(3,0,1),(3,5,3)]),(26,[(2,1,4),(3,5,3)]),(15,[(1,0,3),(3,3,4)]),(26,[(3,0,1),(1,0,2)]),(15,[(1,1,2),(3,3,4)]),(15,[(2,2,4)]),(14,[(3,0,3)]),(15,[(2,3,4)]),(13,[(1,0,3)]),(27,[(1,0,2),(3,1,3)]),(15,[(1,2,3)]),(27,[(3,1,3),(1,0,4)]),(26,[(3,1,3),(1,0,4)]),(27,[(3,1,4)]),(26,[(2,1,4)]),(26,[(1,1,4)]),(15,[(1,0,3),(1,1,2)]),(26,[(3,0,4)]),(15,[(2,2,3),(1,5,4)]),(15,[(3,2,3),(3,5,4)]),(15,[(2,2,3),(1,5,1)]),(15,[(0,2,4)]),(26,[(0,1,4)]),(27,[(1,0,1)]),(27,[(2,1,4)]),(15,[(3,3,4)]),(15,[(1,3,4)]),(26,[(3,0,1)]),(27,[(3,1,3)]),(26,[(3,1,3)]),(27,[(1,0,2)]),(15,[(1,1,2)]),(15,[(0,2,3)]),(27,[(1,0,4)]),(26,[(1,0,4)]),(15,[(2,2,3)]),(27,[]),(15,[]),(26,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[],[1,2,3,4,1,2,3,1,2,1]],[7,8,14,15,28,35,39,42,43,46,47,49,51,56,57,58,59,60,62],[0,2,3,4,5,6,9,10,11,12,13,16,17,19,20,21,23,24,25,27,29,32,33,34,37,38,40,41,44,45,48,50,54,55,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [128,256,16384,32768,268435456,34359738368,549755813888,4398046511104,8796093022208,70368744177664,140737488355328,562949953421312,2251799813685248,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [1,4,8,16,32,64,512,1024,2048,4096,8192,65536,131072,524288,1048576,2097152,8388608,16777216,33554432,134217728,536870912,4294967296,8589934592,17179869184,137438953472,274877906944,1099511627776,2199023255552,17592186044416,35184372088832,281474976710656,1125899906842624,18014398509481984,36028797018963968,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 209 209 68719476735 19 36 68719476736 (ofL [68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,16777215]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[1,28,18,8,4,9,25,15,47,23,0,12,59,58,105,19],[97,71,16,53,14,5,44,160,94,96,45,95,46,51,52,92],[24,36,13,127,110,76,17,43,93,64,49,73,115,21,75,164],[114,180,101,50,62,117,57,100,2,72,98,126,103,175,99,209],[221,230,29,113,139,216,219,224,236,68,210,211,220,215,223,229],[226,213,108,123,212,214,218,234,235,297,116,128,227,233,39,306],[61,77,102,156,179,222,217,260,232,271,228,274,240,244,198,249],[253,225,261,238,237,242,32,268,276,329,182,199,200,206,207,246],[251,262,231,272,239,273,241,332,258,264,269,280,281,286,295,300],[304,42,66,67,84,111,154,165,181,201,247,254,250,265,11,308],[20,27,243,342,245,248,348,257,270,275,277,282,283,287,289,294],[291,303,305,301,48,65,91,158,186,195,208,252,309,318,26,325],[331,322,333,354,266,263,259,363,278,379,288,292,299,285,317,321],[346,352,80,373,82,86,131,143,162,167,310,319,324,30,327,334],[343,360,362,364,365,366,369,267,378,284,384,290,296,40,41,404],[307,399,55,63,293,311,328,335,337,349,350,351,368,374,381,382],[386,125,133,172,194,3,10,313,316,312,31]]
def stop_d_2 : List (List Nat) := [[w218,w219,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
theorem stop_n_2 : 1 = stop_d_2.length := rfl
def stop_d_3_0 : List (List Nat) := [[w221,w218,w179,w222],[w223,w218,w224,w222],[w225,w218,w182,w222],[w218,w182,w70,w226],[w223,w218,w132,w222],[w218,w227,w179,w222],[w228,w218,w179,w222],[w218,w229,w220,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3_0 : LevelN true stop_T 3 stop_d_3_0 := levelStep_fast (nl := 1) (nx := stop_x_2) (decHints stop_P 3 [2730]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_d_3_1 : List (List Nat) := [[w230,w218,w231,w179],[w218,w182,w232,w222],[w223,w218,w233,w222],[w223,w218,w234,w222],[w223,w218,w235,w220],[w236,w235,w70,w179],[w237,w218,w220,w238],[w218,w219,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3_1 : LevelN true stop_T 3 stop_d_3_1 := levelStep_fast (nl := 1) (nx := stop_x_2) (decHints stop_P 4 [1089736618]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_d_3_2 : List (List Nat) := [[w239,w218,w179,w222],[w237,w240,w179,w222],[w223,w240,w0,w222],[w223,w218,w241,w222],[w218,w242,w70,w220],[w243,w218,w0,w220],[w237,w244,w179,w222],[w223,w244,w0,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3_2 : LevelN true stop_T 3 stop_d_3_2 := levelStep_fast (nl := 1) (nx := stop_x_2) (decHints stop_P 1 [1039]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_d_3_3 : List (List Nat) := [[w245,w0,w5,w220],[w0,w219,w5,w220],[w237,w242,w5,w220],[w243,w0,w27,w220],[w223,w241,w27,w222],[w223,w0,w246,w222],[w239,w247,w179,w222],[w223,w241,w248,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3_3 : LevelN true stop_T 3 stop_d_3_3 := levelStep_fast (nl := 1) (nx := stop_x_2) (decHints stop_P 1 [1039]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_d_3_4 : List (List Nat) := [[w223,w240,w241,w222],[w223,w0,w249,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3_4 : LevelN true stop_T 3 stop_d_3_4 := levelStep_fast (nl := 1) (nx := stop_x_2) (decHints stop_P 0 []) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_d_3 : List (List Nat) := ((stop_d_3_0 ++ stop_d_3_1) ++ (stop_d_3_2 ++ (stop_d_3_3 ++ stop_d_3_4)))
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := (LevelN_append (LevelN_append stop_l_3_0 stop_l_3_1) (LevelN_append stop_l_3_2 (LevelN_append stop_l_3_3 stop_l_3_4)))
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 34 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w218,w0,w250,w179,w222],[w218,w70,w224,w179,w222],[w221,w218,w4,w179,w251],[w223,w252,w218,w0,w222],[w218,w253,w4,w16,w222],[w217,w218,w254,w4,w16],[w225,w218,w182,w4,w251],[w218,w182,w70,w255,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 34) (nx := stop_x_3) (decHints stop_P 15 [1125971365955846384,17302738483155348735,145]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w218,w182,w4,w16,w226],[w225,w218,w0,w179,w222],[w218,w0,w70,w256,w222],[w257,w218,w0,w70,w179],[w218,w258,w70,w179,w222],[w218,w0,w259,w179,w222],[w260,w261,w218,w0,w179],[w218,w182,w262,w70,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 34) (nx := stop_x_3) (decHints stop_P 12 [17724659945365809439,32175600]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w218,w4,w263,w16,w222],[w218,w264,w265,w179,w222],[w218,w182,w229,w179,w222],[w218,w229,w179,w222],[w223,w218,w182,w179,w222],[w223,w218,w182,w222],[w218,w233,w70,w179,w222],[w218,w266,w70,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 34) (nx := stop_x_3) (decHints stop_P 22 [11597964905233951709,2260822383213061455,6051447712511930619,455199]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_3 : List (List Nat) := [[w223,w218,w235,w179,w222],[w218,w182,w70,w220,w222],[w230,w218,w235,w70,w179],[w267,w218,w182,w4,w220],[w236,w235,w4,w16,w179],[w237,w218,w220,w179,w222],[w237,w218,w179,w222,w238],[w230,w237,w218,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3 : LevelN true stop_T 4 stop_d_4_3 := levelStep_fast (nl := 34) (nx := stop_x_3) (decHints stop_P 24 [1103657952428814879,10350116303655669242,8043703948389888752,12277924326849262065,11729967]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_4 : List (List Nat) := [[w268,w223,w218,w179,w222],[w218,w0,w269,w179,w222],[w223,w218,w0,w220,w222],[w230,w261,w218,w0,w179],[w218,w0,w70,w220,w238],[w218,w242,w70,w179,w222],[w243,w218,w0,w179,w222],[w236,w0,w70,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_4 : LevelN true stop_T 4 stop_d_4_4 := levelStep_fast (nl := 34) (nx := stop_x_3) (decHints stop_P 17 [17816047690120231482,2288099156095606628,43749085092]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_5 : List (List Nat) := [[w240,w0,w70,w179,w222],[w218,w270,w70,w179,w222],[w267,w210,w218,w0,w220],[w218,w242,w4,w16,w220],[w223,w0,w271,w5,w222],[w223,w252,w0,w5,w222],[w223,w272,w0,w5,w222],[w223,w218,w182,w5,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_5 : LevelN true stop_T 4 stop_d_4_5 := levelStep_fast (nl := 34) (nx := stop_x_3) (decHints stop_P 7 [17730501266763871519,65]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_6 : List (List Nat) := [[w182,w273,w5,w179,w222],[w237,w233,w5,w179,w222],[w237,w266,w5,w179,w222],[w237,w182,w5,w220,w222],[w230,w237,w235,w5,w179],[w0,w227,w5,w179,w222],[w228,w0,w5,w179,w222],[w0,w229,w5,w220,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_6 : LevelN true stop_T 4 stop_d_4_6 := levelStep_fast (nl := 34) (nx := stop_x_3) (decHints stop_P 5 [2831388371821167]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_7 : List (List Nat) := [[w230,w0,w231,w5,w179],[w223,w233,w0,w5,w222],[w244,w0,w70,w179,w222],[w223,w0,w234,w5,w222],[w223,w182,w274,w5,w222],[w182,w0,w232,w5,w222],[w245,w0,w5,w179,w222],[w223,w235,w0,w5,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_7 : LevelN true stop_T 4 stop_d_4_7 := levelStep_fast (nl := 34) (nx := stop_x_3) (decHints stop_P 16 [17713492206044623610,3396551994673803025,20722]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_8 : List (List Nat) := [[w275,w0,w4,w5,w220],[w237,w0,w5,w220,w238],[w0,w219,w5,w179,w222],[w237,w242,w5,w179,w222],[w239,w0,w5,w179,w222],[w237,w270,w5,w179,w222],[w237,w0,w276,w179,w222],[w223,w0,w27,w220,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_8 : LevelN true stop_T 4 stop_d_4_8 := levelStep_fast (nl := 34) (nx := stop_x_3) (decHints stop_P 9 [18167451615218498591,5633973043153]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_9 : List (List Nat) := [[w0,w70,w27,w220,w238],[w243,w0,w27,w179,w222],[w270,w70,w27,w179,w222],[w0,w269,w27,w179,w222],[w0,w70,w246,w179,w222],[w230,w261,w0,w27,w179],[w221,w0,w5,w179,w222],[w223,w0,w5,w224,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_9 : LevelN true stop_T 4 stop_d_4_9 := levelStep_fast (nl := 34) (nx := stop_x_3) (decHints stop_P 10 [16354892290936777999,1034990712911]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_10 : List (List Nat) := [[w223,w0,w277,w5,w222],[w278,w261,w0,w5,w179],[w223,w0,w279,w5,w220],[w0,w269,w279,w5,w179],[w223,w0,w132,w5,w222],[w223,w0,w232,w5,w220],[w242,w0,w70,w5,w220],[w243,w0,w5,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_10 : LevelN true stop_T 4 stop_d_4_10 := levelStep_fast (nl := 34) (nx := stop_x_3) (decHints stop_P 10 [14934496152177221541,1627197275]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_11 : List (List Nat) := [[w0,w70,w280,w5,w220],[w223,w0,w241,w5,w222],[w239,w270,w5,w179,w222],[w270,w70,w281,w179,w222],[w240,w241,w70,w179,w222],[w223,w241,w5,w222],[w223,w0,w276,w5,w222],[w0,w70,w249,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_11 : LevelN true stop_T 4 stop_d_4_11 := levelStep_fast (nl := 34) (nx := stop_x_3) (decHints stop_P 12 [17311719256247957823,18108714570590408612,163]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_12 : List (List Nat) := [[w223,w0,w276,w222],[w267,w210,w0,w27,w220],[w267,w0,w4,w282,w179]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_12 : LevelN true stop_T 4 stop_d_4_12 := levelStep_fast (nl := 34) (nx := stop_x_3) (decHints stop_P 5 [3675748879520623]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_4 : List (List Nat) := (((stop_d_4_0 ++ (stop_d_4_1 ++ stop_d_4_2)) ++ (stop_d_4_3 ++ (stop_d_4_4 ++ stop_d_4_5))) ++ ((stop_d_4_6 ++ (stop_d_4_7 ++ stop_d_4_8)) ++ ((stop_d_4_9 ++ stop_d_4_10) ++ (stop_d_4_11 ++ stop_d_4_12))))
set_option maxRecDepth 16384 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append (LevelN_append stop_l_4_0 (LevelN_append stop_l_4_1 stop_l_4_2)) (LevelN_append stop_l_4_3 (LevelN_append stop_l_4_4 stop_l_4_5))) (LevelN_append (LevelN_append stop_l_4_6 (LevelN_append stop_l_4_7 stop_l_4_8)) (LevelN_append (LevelN_append stop_l_4_9 stop_l_4_10) (LevelN_append stop_l_4_11 stop_l_4_12))))
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 99 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w182,w4,w283,w179,w251],[w284,w4,w27,w179,w251],[w182,w284,w4,w5,w179,w222],[w217,w235,w285,w5,w16,w222],[w286,w182,w264,w5,w179,w222],[w267,w287,w0,w5,w179,w222],[w287,w0,w5,w179,w222],[w286,w210,w288,w5,w179,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 99) (nx := stop_x_4) (decHints stop_P 23 [2164880250016379915,8896781310632893184,14]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w182,w289,w5,w16,w179,w222],[w286,w235,w290,w5,w179,w222],[w218,w0,w2,w291,w16,w222],[w252,w0,w292,w16,w179,w222],[w218,w182,w292,w16,w179,w222],[w252,w0,w4,w293,w179,w222],[w218,w182,w4,w293,w179,w222],[w267,w218,w0,w292,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 99) (nx := stop_x_4) (decHints stop_P 7 [4877667781290]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w218,w0,w4,w294,w179,w222],[w217,w295,w0,w292,w16,w222],[w217,w218,w235,w292,w16,w222],[w218,w0,w2,w296,w16,w222],[w218,w4,w224,w16,w179,w222],[w217,w218,w4,w297,w16,w222],[w218,w2,w70,w297,w16,w222],[w218,w0,w4,w298,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 99) (nx := stop_x_4) (decHints stop_P 13 [17632928513398062090,194733121304]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w252,w218,w299,w4,w16,w222],[w217,w295,w218,w300,w4,w16],[w223,w252,w218,w0,w4,w251],[w252,w218,w0,w70,w179,w222],[w218,w301,w0,w4,w179,w251],[w218,w253,w4,w16,w251],[w218,w182,w70,w4,w255,w251],[w218,w182,w4,w16,w255,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 99) (nx := stop_x_4) (decHints stop_P 31 [1215761601884170827,10519804688274002422,5534750192038055435,18018728360756247247,178]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w217,w218,w235,w4,w16,w302],[w218,w0,w70,w179,w255,w222],[w303,w218,w0,w4,w179,w222],[w304,w218,w0,w4,w179,w222],[w218,w0,w4,w16,w256,w222],[w257,w218,w0,w4,w16,w179],[w218,w0,w305,w4,w16,w179],[w217,w306,w218,w0,w16,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 99) (nx := stop_x_4) (decHints stop_P 13 [2952988461643049503,5061120153878815]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w217,w303,w218,w0,w4,w222],[w218,w0,w4,w307,w16,w179],[w308,w218,w0,w70,w4,w179],[w225,w218,w0,w4,w179,w251],[w303,w218,w0,w2,w70,w222],[w309,w303,w218,w0,w4,w222],[w257,w310,w218,w0,w16,w179],[w218,w258,w4,w16,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 99) (nx := stop_x_4) (decHints stop_P 9 [17729258994229592351,331537]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w217,w218,w258,w4,w16,w222],[w218,w258,w2,w70,w16,w222],[w218,w0,w4,w311,w179,w222],[w217,w218,w0,w312,w16,w222],[w218,w0,w4,w313,w179,w222],[w260,w218,w300,w4,w16,w179],[w260,w217,w218,w300,w4,w16],[w260,w218,w0,w70,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 99) (nx := stop_x_4) (decHints stop_P 13 [17757672371341185270,225011733053640609]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w218,w0,w2,w259,w16,w222],[w260,w261,w218,w0,w2,w16],[w218,w182,w262,w70,w4,w251],[w84,w218,w182,w262,w4,w251],[w218,w182,w262,w4,w16,w222],[w217,w218,w235,w314,w4,w16],[w218,w0,w262,w70,w179,w222],[w218,w4,w315,w16,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 99) (nx := stop_x_4) (decHints stop_P 26 [1100078011078648562,1127522424356579916,1852393040396]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w217,w218,w4,w316,w16,w222],[w267,w218,w300,w4,w179,w222],[w218,w317,w4,w16,w179,w222],[w267,w218,w299,w4,w179,w222],[w318,w218,w0,w4,w179,w222],[w218,w0,w4,w319,w179,w222],[w218,w2,w290,w16,w319,w222],[w218,w182,w264,w16,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 99) (nx := stop_x_4) (decHints stop_P 12 [2239572174991215548,1989]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w218,w182,w4,w229,w179,w251],[w218,w2,w231,w16,w222],[w223,w218,w182,w4,w179,w251],[w223,w218,w182,w4,w251],[w218,w182,w70,w179,w222],[w218,w182,w320,w4,w179,w251],[w267,w218,w235,w4,w179,w222],[w218,w266,w2,w4,w16,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 99) (nx := stop_x_4) (decHints stop_P 45 [12622172549965681396,2180902483974385907,11945176489937304747,17508501320015417259,2282015455402240939,3796466300309168372,687]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w218,w182,w4,w16,w220,w251],[w218,w182,w4,w265,w179,w222],[w218,w233,w4,w16,w179,w222],[w218,w266,w4,w16,w179,w222],[w267,w218,w182,w4,w179,w222],[w218,w182,w4,w16,w220,w222],[w230,w218,w235,w4,w16,w179],[w217,w218,w235,w290,w16,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 99) (nx := stop_x_4) (decHints stop_P 12 [1129228091221845279,850370625109213693]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w237,w218,w179,w222],[w223,w218,w0,w179,w222],[w218,w0,w70,w220,w179,w222],[w218,w0,w70,w179,w222,w238],[w230,w218,w0,w70,w179,w222],[w267,w218,w0,w321,w179,w222],[w267,w210,w218,w0,w179,w222],[w267,w218,w0,w4,w220,w179]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 99) (nx := stop_x_4) (decHints stop_P 64 [17720040498840925674,4225310893958320003,6133339532083023786,4752198557755194175,9508699113666852367,8574800334069658867,17722877541176768623,11813811516688759151,5761775190741741887,89116917]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w230,w267,w218,w0,w4,w179],[w218,w0,w4,w16,w220,w238],[w218,w242,w4,w16,w179,w222],[w322,w218,w0,w4,w179,w222],[w236,w0,w4,w16,w179,w222],[w240,w0,w4,w16,w179,w222],[w218,w270,w4,w16,w179,w222],[w218,w0,w4,w323,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 99) (nx := stop_x_4) (decHints stop_P 10 [10660030163386298511,5160122448495]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w304,w71,w218,w0,w2,w222],[w324,w218,w0,w4,w179,w251],[w267,w325,w218,w0,w2,w222],[w267,w326,w0,w4,w179,w222],[w267,w327,w0,w4,w179,w222],[w218,w299,w4,w152,w16,w222],[w328,w218,w300,w4,w16,w179],[w217,w218,w300,w4,w279,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 99) (nx := stop_x_4) (decHints stop_P 7 [82905717324339]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14 : List (List Nat) := [[w328,w217,w218,w300,w4,w16],[w318,w0,w4,w27,w179,w222],[w223,w0,w5,w329,w222],[w330,w0,w5,w179,w222],[w0,w70,w271,w5,w179,w222],[w0,w4,w152,w5,w16,w331],[w0,w264,w5,w265,w179,w222],[w0,w4,w27,w319,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 99) (nx := stop_x_4) (decHints stop_P 35 [4563082327394331251,6139869971089478997,11704320480245]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_15 : List (List Nat) := [[w252,w0,w70,w5,w179,w222],[w301,w0,w4,w5,w179,w251],[w332,w0,w70,w5,w179,w222],[w218,w182,w70,w5,w179,w222],[w182,w0,w229,w5,w179,w222],[w182,w273,w4,w5,w179,w251],[w237,w182,w5,w179,w222],[w0,w229,w5,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_15 : LevelN true stop_T 5 stop_d_5_15 := levelStep_fast (nl := 99) (nx := stop_x_4) (decHints stop_P 36 [6677251140910250506,12425327123026149855,3415450341202635887,17432012428517862140,9551553736548]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_16 : List (List Nat) := [[w233,w0,w70,w5,w179,w222],[w266,w0,w70,w5,w179,w222],[w223,w182,w0,w5,w179,w222],[w223,w182,w0,w5,w222],[w223,w235,w0,w5,w179,w222],[w182,w0,w70,w5,w220,w222],[w230,w235,w0,w70,w5,w179],[w244,w0,w4,w16,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_16 : LevelN true stop_T 5 stop_d_5_16 := levelStep_fast (nl := 99) (nx := stop_x_4) (decHints stop_P 67 [11167114483670648399,15202902931550146309,721512860283265503,15488196738404383242,14121476432210194229,16353509294338863923,2519087732284697231,6638238734335575285,8051014701929275615,871830090738]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_17 : List (List Nat) := [[w275,w0,w4,w5,w179,w222],[w267,w182,w0,w4,w5,w220],[w237,w0,w5,w220,w179,w222],[w237,w0,w5,w179,w222,w238],[w230,w237,w0,w5,w179,w222],[w0,w70,w27,w220,w179,w222],[w0,w70,w27,w179,w222,w238],[w230,w0,w70,w27,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_17 : LevelN true stop_T 5 stop_d_5_17 := levelStep_fast (nl := 99) (nx := stop_x_4) (decHints stop_P 43 [18073217673114658032,18252992806664425316,5757564068581990338,12506407581574315945,1006342396644940538,6847707152672382770,2738099912078202865]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_18 : List (List Nat) := [[w0,w262,w70,w5,w179,w222],[w218,w0,w70,w152,w179,w222],[w328,w218,w0,w70,w179,w222],[w0,w70,w5,w224,w179,w222],[w0,w70,w277,w5,w179,w222],[w278,w0,w70,w5,w179,w222],[w0,w70,w152,w5,w220,w222],[w230,w0,w70,w279,w5,w179]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_18 : LevelN true stop_T 5 stop_d_5_18 := levelStep_fast (nl := 99) (nx := stop_x_4) (decHints stop_P 36 [4269374998830529034,17364310502824228111,2158209234671446000,7502422075798975816,25906650575492444]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_19 : List (List Nat) := [[w0,w258,w70,w5,w179,w222],[w223,w0,w5,w220,w222],[w0,w70,w5,w220,w238],[w242,w0,w70,w5,w179,w222],[w243,w0,w5,w179,w222],[w0,w70,w280,w5,w179,w222],[w0,w270,w70,w5,w179,w222],[w270,w70,w5,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_19 : LevelN true stop_T 5 stop_d_5_19 := levelStep_fast (nl := 99) (nx := stop_x_4) (decHints stop_P 81 [38313538218905850,17697164626940086261,18144815249395777412,6615565706546208515,16642302426929388495,229589254728045552,6194121290853592837,9212379943729975743,2160442891324888817,656949809960370136,383247831655207615]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_20 : List (List Nat) := [[w0,w269,w5,w179,w222],[w0,w70,w276,w5,w179,w222],[w0,w70,w276,w179,w222],[w230,w261,w0,w5,w179],[w267,w333,w4,w27,w179,w222],[w267,w334,w0,w4,w179,w222],[w267,w335,w0,w4,w5,w222],[w267,w336,w4,w27,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_20 : LevelN true stop_T 5 stop_d_5_20 := levelStep_fast (nl := 99) (nx := stop_x_4) (decHints stop_P 45 [18433157364031860650,4320780896910115068,17670986115780645343,9358290012536532855,13774573864352292349,4008836050576602452,887]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_21 : List (List Nat) := [[w267,w210,w0,w27,w179,w222],[w267,w0,w4,w27,w220,w179],[w230,w267,w0,w4,w27,w179],[w267,w210,w0,w5,w220],[w267,w0,w4,w152,w5,w220],[w0,w4,w27,w16,w220,w238],[w242,w0,w4,w5,w16,w220],[w0,w4,w280,w5,w16,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_21 : LevelN true stop_T 5 stop_d_5_21 := levelStep_fast (nl := 99) (nx := stop_x_4) (decHints stop_P 19 [13068307227569762431,12781027675243617271,15527211732823]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_22 : List (List Nat) := [[w322,w0,w4,w27,w179,w222],[w270,w4,w27,w16,w179,w222],[w270,w4,w281,w16,w179,w222],[w240,w241,w4,w16,w179,w222],[w337,w4,w152,w5,w16,w222],[w0,w4,w27,w323,w179,w222],[w0,w4,w249,w16,w179,w222],[w0,w4,w246,w16,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_22 : LevelN true stop_T 5 stop_d_5_22 := levelStep_fast (nl := 99) (nx := stop_x_4) (decHints stop_P 10 [17635489756998631226,451474005845]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_23 : List (List Nat) := [[w267,w325,w0,w2,w27,w222],[w84,w210,w200,w27,w179,w251],[w0,w2,w4,w246,w16,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_23 : LevelN true stop_T 5 stop_d_5_23 := levelStep_fast (nl := 99) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := ((((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ (stop_d_5_3 ++ (stop_d_5_4 ++ stop_d_5_5))) ++ ((stop_d_5_6 ++ (stop_d_5_7 ++ stop_d_5_8)) ++ (stop_d_5_9 ++ (stop_d_5_10 ++ stop_d_5_11)))) ++ (((stop_d_5_12 ++ (stop_d_5_13 ++ stop_d_5_14)) ++ (stop_d_5_15 ++ (stop_d_5_16 ++ stop_d_5_17))) ++ ((stop_d_5_18 ++ (stop_d_5_19 ++ stop_d_5_20)) ++ (stop_d_5_21 ++ (stop_d_5_22 ++ stop_d_5_23)))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append stop_l_5_3 (LevelN_append stop_l_5_4 stop_l_5_5))) (LevelN_append (LevelN_append stop_l_5_6 (LevelN_append stop_l_5_7 stop_l_5_8)) (LevelN_append stop_l_5_9 (LevelN_append stop_l_5_10 stop_l_5_11)))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_12 (LevelN_append stop_l_5_13 stop_l_5_14)) (LevelN_append stop_l_5_15 (LevelN_append stop_l_5_16 stop_l_5_17))) (LevelN_append (LevelN_append stop_l_5_18 (LevelN_append stop_l_5_19 stop_l_5_20)) (LevelN_append stop_l_5_21 (LevelN_append stop_l_5_22 stop_l_5_23)))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 187 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w218,w182,w338,w4,w179,w251],[w284,w0,w4,w5,w179,w251],[w7,w2,w27,w16,w222,w339],[w267,w300,w2,w4,w5,w158,w222],[w267,w235,w2,w4,w5,w158,w222],[w182,w4,w26,w16,w179,w251],[w286,w218,w182,w4,w179,w251],[w286,w182,w4,w27,w179,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 107 [4662366955732471307,3290047017929396,4918129740068094980,16076759616777696187,2035180293894598017,4922374467186331927,4662540267537935275,4661422624667776011,17344752981516692491,3678045893953784640,7691]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w182,w284,w4,w5,w179,w251],[w286,w182,w4,w264,w5,w179,w251],[w286,w182,w4,w5,w179,w222],[w286,w340,w182,w4,w5,w179],[w267,w287,w0,w2,w5,w16,w222],[w287,w0,w2,w5,w16,w222],[w286,w341,w210,w0,w5,w179,w251],[w286,w210,w0,w5,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 75 [140563725773042660,4338432479445774819,86469731380310844,8626846808460634655,17555300053763453471,3688451610547001629,3689225174837967679,349493]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w0,w4,w5,w342,w179,w222],[w286,w235,w4,w5,w179,w222],[w286,w0,w4,w152,w5,w179,w222],[w286,w0,w4,w279,w5,w179,w222],[w0,w2,w4,w5,w342,w179,w222],[w343,w0,w2,w4,w5,w342,w222],[w182,w289,w4,w5,w16,w179,w251],[w286,w235,w2,w4,w5,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 48 [5997669012761228202,2176574755801748419,17677687726466771743,17945072903390100091,178]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w218,w0,w2,w292,w16,w179,w222],[w218,w0,w2,w4,w291,w16,w251],[w252,w0,w4,w292,w16,w179,w251],[w218,w182,w4,w292,w16,w179,w251],[w218,w0,w2,w4,w293,w179,w222],[w218,w0,w4,w293,w179,w222],[w344,w218,w0,w4,w16,w179,w251],[w345,w218,w0,w4,w179,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 62 [1082747308440557084,12810907302174465867,16116745893724179204,2160093921099687825,12880498472521949321,4912067364039947444,37961]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w218,w0,w2,w4,w16,w294,w222],[w217,w218,w0,w292,w16,w251,w222],[w217,w218,w0,w292,w16,w222],[w344,w217,w218,w0,w4,w16,w251],[w252,w0,w4,w293,w179,w251],[w218,w182,w4,w293,w179,w251],[w346,w218,w0,w4,w293,w179,w251],[w267,w218,w0,w2,w292,w16,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 55 [8988273420981658614,13569891085967167165,845642020804344832,10511299210006017038,1011977368383971517,795986074003262132,51807188548]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w218,w0,w2,w347,w4,w16,w222],[w217,w218,w0,w4,w16,w251,w348],[w218,w0,w2,w349,w16,w222],[w218,w350,w0,w4,w179,w251],[w218,w182,w351,w4,w179,w251],[w218,w2,w4,w297,w16,w222],[w218,w0,w2,w4,w16,w298,w222],[w218,w0,w2,w352,w4,w16,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 67 [2450107879183752220,12876323683693501211,8970077597956578818,14720776531344625163,11664153826522725517,6268930756724941040,3255851162019153263,8]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w252,w0,w4,w16,w179,w251,w353],[w252,w218,w299,w4,w16,w251],[w252,w218,w0,w70,w4,w179,w251],[w84,w252,w218,w0,w4,w179,w251],[w252,w218,w0,w4,w16,w179,w222],[w217,w295,w218,w0,w4,w16,w222],[w218,w182,w4,w16,w255,w251],[w218,w0,w4,w16,w179,w255,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 78 [1011977356035809460,795800886840068932,2158809576130862548,4598453532843312170,261735727888978953,18234831874173300811,1012115799806390112,17602764412488310964,12903925932869410579,2157857446221095924,282379]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w217,w218,w0,w4,w16,w222,w302],[w308,w218,w0,w4,w16,w179,w251],[w308,w218,w0,w4,w16,w179],[w218,w0,w2,w70,w16,w222,w302],[w304,w218,w0,w4,w179,w251],[w303,w218,w0,w2,w4,w16,w222],[w303,w218,w0,w2,w4,w222],[w218,w258,w2,w4,w16,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 79 [12030442492407177035,16470196297030124528,15107920844943609745,2159108645589753330,3110580097205399675,5420959502756497732,6049529979572695519,2190226658707834616,7507045044806229608,9859783037894390145,8]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w218,w0,w2,w354,w4,w16,w222],[w218,w0,w2,w312,w16,w222],[w218,w0,w2,w4,w16,w313,w222],[w260,w218,w300,w2,w4,w16],[w260,w218,w0,w4,w16,w179,w222],[w260,w217,w218,w0,w4,w16,w222],[w260,w218,w0,w2,w70,w16,w222],[w218,w182,w262,w4,w16,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 67 [12817112746413923356,9405555732436271870,5710116317887948904,2157226281094064374,18190009166511685611,17924153274411945922,4661423805069627364,18207846920469131444,670518169539]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w218,w0,w262,w70,w4,w179,w251],[w84,w218,w0,w262,w4,w179,w251],[w218,w0,w262,w4,w16,w179,w222],[w217,w218,w0,w314,w4,w16,w222],[w218,w2,w4,w316,w16,w222],[w267,w218,w300,w2,w4,w16,w222],[w218,w299,w4,w16,w179,w251,w222],[w218,w299,w4,w16,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 88 [3120483547143756852,1103183149099117716,968075440020212490,17430895825216692668,7420550194721176605,14159386601223991734,3395330960600497980,2158223891961224690,12102258644871144428,3556210167]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w217,w218,w300,w4,w16,w222],[w346,w218,w299,w4,w16,w179,w251],[w218,w0,w4,w16,w179,w329,w222],[w217,w218,w0,w4,w16,w222,w339],[w355,w218,w0,w4,w16,w179,w251],[w318,w218,w0,w2,w4,w16,w222],[w218,w0,w2,w4,w16,w319,w222],[w218,w0,w2,w356,w4,w16,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 36 [13977989926800789147,9653315234677115535,8768739230257854559,10342392776869607183,34861]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w218,w182,w0,w4,w16,w179,w222],[w217,w218,w235,w0,w4,w16,w222],[w218,w182,w4,w16,w179,w251,w353],[w218,w182,w4,w264,w16,w179,w251],[w218,w182,w4,w16,w179,w251,w357],[w218,w182,w70,w4,w179,w251],[w84,w218,w182,w4,w179,w251],[w267,w218,w235,w2,w4,w16,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 64 [3395212124518207967,428635671460515589,10733280525430008700,5383439688169553071,1057196860488198963,12332531756420996988,4341363176810133790,12646810447545866937,2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w218,w182,w4,w16,w179,w251,w222],[w218,w182,w4,w16,w179,w222],[w217,w218,w235,w4,w16,w222],[w346,w218,w182,w4,w16,w179,w251],[w218,w0,w70,w179,w222],[w267,w218,w0,w4,w179,w222],[w218,w0,w4,w16,w220,w179,w222],[w218,w0,w4,w16,w179,w222,w238]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 139 [10628372970849033995,4579371340901862219,17524363738304476401,12333661504704470871,13454442085711056252,1093844695447763162,17379192274219299047,8606644694152859504,3873987345068521231,13970064876400282112,5753944423329161971,3522360965925182974,17296305125399371566,6852778658478727709,2157257932203329524,17782111305162817762,9152433470037229760,17543760663628119810,3170990564345937751,17528842489309159903,4824604238035574619]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w230,w218,w0,w4,w16,w179,w222],[w237,w218,w2,w16,w222],[w84,w218,w0,w4,w179,w251,w353],[w358,w84,w218,w0,w4,w179,w251],[w84,w210,w218,w0,w179,w251],[w346,w84,w218,w0,w4,w179,w251],[w218,w359,w4,w16,w179,w251],[w360,w218,w0,w4,w16,w179,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 64 [17428713675482329487,6996200768023758003,136805578421699041,2165702584394966558,5700979749013908395,16172177705352704479,12983327055798681297,3020052841994938]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w218,w0,w2,w361,w4,w16,w222],[w230,w218,w0,w4,w16,w179,w251],[w267,w218,w0,w2,w4,w179,w222],[w100,w218,w145,w4,w16,w251],[w327,w0,w4,w5,w16,w179,w222],[w217,w327,w0,w4,w5,w16,w222],[w327,w0,w2,w4,w16,w179,w222],[w327,w0,w4,w16,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 50 [957864500432777396,12325169757523537304,11172237748515671310,17542052019214530579,16316320706690845]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w217,w327,w0,w4,w16,w222],[w346,w326,w0,w4,w16,w179,w251],[w267,w327,w0,w2,w4,w16,w222],[w218,w299,w4,w5,w16,w179,w222],[w217,w218,w300,w4,w5,w16,w222],[w218,w299,w4,w152,w16,w251],[w328,w218,w300,w2,w4,w16],[w299,w200,w4,w5,w16,w179,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 65 [17830291629814255259,3799534202459283333,4746595806035702415,5263371781888297456,15943880736281805972,7522863776131092445,14450912793269102216,156]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w267,w300,w0,w4,w5,w179,w222],[w317,w0,w2,w4,w5,w16,w222],[w317,w0,w4,w5,w16,w179,w222],[w299,w0,w4,w152,w5,w16,w222],[w328,w300,w0,w4,w5,w16,w179],[w267,w299,w0,w4,w5,w179,w222],[w217,w300,w0,w4,w279,w5,w16],[w328,w217,w300,w0,w4,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 52 [285760833420540426,337905421753460737,13680291873559930615,8086957184360951716,2160536763347357548,19859786500]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w0,w4,w27,w16,w179,w329,w222],[w217,w0,w4,w27,w16,w222,w339],[w355,w0,w4,w27,w16,w179,w251],[w318,w0,w2,w4,w27,w16,w222],[w0,w70,w5,w179,w329,w222],[w318,w0,w4,w5,w179,w222],[w0,w4,w271,w5,w16,w179,w222],[w217,w0,w4,w362,w5,w16,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 62 [14848220353177531191,5972804957012849091,1942515172292907859,280687023449476947,10337731793033131264,328575132990043894]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w330,w0,w4,w5,w179,w251],[w0,w2,w70,w362,w5,w16,w222],[w0,w4,w5,w16,w179,w363],[w364,w0,w4,w5,w16,w222],[w0,w4,w365,w5,w16,w179,w222],[w217,w0,w4,w366,w5,w16,w222],[w0,w4,w365,w16,w179,w222],[w217,w0,w4,w366,w16,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 82 [17523980399233151968,3835557504938344493,13076684462265671221,1114455604576661737,3835559128791769342,13076684462265671221,8599424802148331753,14745103]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w0,w4,w5,w367,w179,w222],[w217,w0,w4,w5,w367,w222],[w0,w4,w5,w367,w368,w222],[w369,w0,w4,w5,w367,w222],[w0,w4,w5,w16,w370,w222],[w371,w0,w4,w279,w5,w16,w179],[w372,w0,w4,w5,w16,w222],[w371,w217,w0,w4,w279,w5,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 114 [3963220806530118570,1052435261978000437,16210554539781900147,2176704520866409999,3524547717763970359,16212412713823354044,17564974728880993194,5428978623505043501,8290734809478660831,1144186389239942087,1214]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w182,w0,w264,w5,w16,w179,w222],[w0,w2,w4,w27,w16,w319,w222],[w0,w4,w5,w319,w179,w222],[w252,w0,w70,w4,w5,w179,w251],[w84,w252,w0,w4,w5,w179,w251],[w252,w0,w4,w5,w16,w179,w222],[w217,w295,w0,w4,w5,w16,w222],[w332,w0,w4,w5,w16,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 46 [13544402089361488624,360302881174683569,6170858701322147152,11825887745833563140,10305695978342778800,5]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w217,w332,w0,w4,w5,w16,w222],[w332,w0,w2,w70,w5,w16,w222],[w84,w272,w0,w4,w5,w179,w251],[w0,w2,w356,w4,w27,w16,w222],[w182,w373,w4,w5,w16,w179,w222],[w217,w235,w373,w4,w5,w16,w222],[w182,w0,w4,w27,w16,w179,w222],[w217,w235,w0,w4,w27,w16,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 18 [3312132787696261366,13570176052682339120,28919]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w182,w4,w292,w5,w16,w179,w251],[w218,w182,w70,w4,w5,w179,w251],[w84,w218,w182,w4,w5,w179,w251],[w218,w182,w4,w5,w16,w179,w222],[w217,w218,w235,w4,w5,w16,w222],[w374,w235,w2,w4,w5,w16,w222],[w182,w4,w375,w5,w16,w179,w251],[w182,w4,w376,w16,w179,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 35 [11821374820250652027,17633135482066717775,5013972604258569156,67604871085124]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w182,w0,w4,w229,w5,w179,w251],[w237,w182,w4,w5,w179,w251],[w182,w0,w70,w5,w179,w222],[w182,w320,w0,w4,w5,w179,w251],[w320,w0,w4,w5,w179,w251],[w182,w377,w4,w5,w179,w251],[w267,w235,w0,w4,w5,w179,w222],[w266,w0,w2,w4,w5,w16,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 100 [16450229177104593984,3833631955633455105,4539807666762119408,6755174454259992014,3692036051352694261,2158127140995464271,9723292345357688629,3765537217070633695,230778695805287219,619230103125541690,17108929616770]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w182,w0,w4,w5,w16,w220,w251],[w233,w0,w4,w5,w16,w179,w222],[w266,w0,w4,w5,w16,w179,w222],[w267,w182,w0,w4,w5,w179,w222],[w182,w0,w4,w5,w16,w220,w222],[w230,w235,w0,w4,w5,w16,w179],[w237,w0,w5,w179,w222],[w0,w70,w27,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 97 [337818709182928431,17633756782680964987,2158642555887038765,17847900783741361957,6088720819112222619,12633546209980184687,17503808528017129477,14696066790277689389,13050857683248083690,11761775030548822895,4269187444923285555,7633830049529317059,725727]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w218,w0,w70,w5,w179,w222],[w0,w70,w152,w5,w179,w222],[w328,w0,w70,w5,w179,w222],[w0,w70,w5,w220,w179,w222],[w0,w70,w5,w179,w222,w238],[w230,w0,w70,w5,w179,w222],[w267,w0,w333,w4,w5,w179,w222],[w267,w336,w0,w4,w5,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 219 [6791202967208461148,3311645472310304245,3690072911983018177,810417065597811791,16094986755828649836,17557947484757937426,15985684506475709981,8932818789849914381,1034797430303095615,6655214337945592287,3615818075579205061,14281160074240335347,17711150753368071254,17739924565526525469,14221337135057788851,18109501747213193445,6372415073565122555,17585982479786906335,17718302191432646879,16094833474554253869,6669635687838340961,3833793692161749749,17668453887338805423,6669643428223692698,3698894552138994494,16091614104404326901,13797324903070694690,17688439144927160830,8804069632368309625,3239995799693363359,9285173452277]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w267,w0,w4,w378,w5,w179,w222],[w267,w373,w0,w4,w5,w179,w222],[w267,w0,w4,w27,w179,w222],[w267,w218,w0,w4,w5,w179,w222],[w267,w210,w0,w5,w179,w222],[w267,w0,w4,w152,w5,w179,w222],[w267,w0,w4,w279,w5,w179,w222],[w267,w0,w4,w5,w220,w179]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 91 [9736211333915955423,13021813914339142714,8205446306034884212,8866090749309216457,7733583644437731008,14225880564883305461,14347893739728870902,5766110305311480917,17678314842440928757,2158767202852324697,1431556039]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w230,w267,w0,w4,w5,w179],[w0,w4,w27,w16,w220,w179,w222],[w0,w4,w277,w5,w16,w179,w222],[w0,w4,w152,w5,w16,w220,w222],[w0,w4,w5,w16,w220,w238],[w0,w4,w27,w16,w179,w222,w238],[w242,w0,w4,w5,w16,w179,w222],[w322,w0,w4,w5,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 77 [16787089954765779685,5993713602659702655,16093083255751505079,13065187971908810593,16092862361898011895,17688765344318472049,2160657854807467514,6178792475309952792,12683632620779468975,17402436157361358004,22908982598]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w0,w4,w280,w5,w16,w179,w222],[w0,w270,w4,w5,w16,w179,w222],[w270,w4,w5,w16,w179,w222],[w337,w4,w5,w16,w179,w222],[w0,w4,w5,w323,w179,w222],[w0,w4,w276,w5,w16,w179,w222],[w0,w4,w276,w16,w179,w222],[w230,w0,w4,w27,w16,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 91 [6699024528719936175,16090089357080132287,8434678472963195377,5827643821525163899,5645176255523683159,17564974728880993194,17848661801516226589,5425523336871372829,8205370634693752149,18012008031541595634,16516703098578161887,12773016915380426673,1049173749040164340]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w230,w0,w4,w279,w5,w16,w179],[w379,w2,w27,w16,w222],[w267,w325,w0,w2,w5,w222],[w84,w210,w0,w200,w5,w179,w251],[w84,w210,w0,w380,w5,w179,w251],[w84,w210,w0,w27,w179,w251],[w84,w210,w218,w0,w5,w179,w251],[w360,w0,w4,w27,w16,w179,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 45 [1586077868275811039,8783741775349278302,17978896380604383262,3765817680815174429,17144423685939260723,65982515]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30 : List (List Nat) := [[w267,w333,w2,w4,w27,w16,w222],[w333,w2,w4,w27,w16,w222],[w267,w334,w0,w2,w4,w16,w222],[w267,w336,w2,w4,w27,w16,w222],[w0,w2,w361,w4,w27,w16,w222],[w270,w4,w5,w16,w179,w251],[w0,w2,w4,w276,w16,w222],[w230,w0,w4,w27,w16,w179,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 51 [14214169157591961073,13964062516092728289,14922428996153505649,795862189630495858,4320455853820824652,12747354904643509371,126127131536192]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31 : List (List Nat) := [[w381,w2,w4,w5,w16,w222],[w267,w0,w2,w4,w27,w179,w222],[w267,w182,w0,w2,w4,w5,w222],[w267,w0,w382,w2,w4,w5,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 187) (nx := stop_x_5) (decHints stop_P 25 [8060277116699991260,8899182909018815171,2387096536741389]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ stop_d_6_7))) ++ (((stop_d_6_8 ++ stop_d_6_9) ++ (stop_d_6_10 ++ stop_d_6_11)) ++ ((stop_d_6_12 ++ stop_d_6_13) ++ (stop_d_6_14 ++ stop_d_6_15)))) ++ ((((stop_d_6_16 ++ stop_d_6_17) ++ (stop_d_6_18 ++ stop_d_6_19)) ++ ((stop_d_6_20 ++ stop_d_6_21) ++ (stop_d_6_22 ++ stop_d_6_23))) ++ (((stop_d_6_24 ++ stop_d_6_25) ++ (stop_d_6_26 ++ stop_d_6_27)) ++ ((stop_d_6_28 ++ stop_d_6_29) ++ (stop_d_6_30 ++ stop_d_6_31)))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 stop_l_6_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_8 stop_l_6_9) (LevelN_append stop_l_6_10 stop_l_6_11)) (LevelN_append (LevelN_append stop_l_6_12 stop_l_6_13) (LevelN_append stop_l_6_14 stop_l_6_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_16 stop_l_6_17) (LevelN_append stop_l_6_18 stop_l_6_19)) (LevelN_append (LevelN_append stop_l_6_20 stop_l_6_21) (LevelN_append stop_l_6_22 stop_l_6_23))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_24 stop_l_6_25) (LevelN_append stop_l_6_26 stop_l_6_27)) (LevelN_append (LevelN_append stop_l_6_28 stop_l_6_29) (LevelN_append stop_l_6_30 stop_l_6_31)))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 252 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w218,w0,w2,w4,w16,w383],[w384,w0,w2,w4,w5,w251],[w218,w7,w0,w2,w16,w222],[w7,w0,w2,w5,w16,w222,w339],[w182,w338,w0,w4,w5,w179,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 252) (nx := stop_x_6) (decHints stop_P 200 [2162258205687353537,16221404978514134556,2790132474319875762,8070751661450206014,13212266563329701723,1188405016904424309,4367343314826337025,7977629833663352848,7052670420066840530,16226735678516437534,12961601748759289345,12786529811136427706,16213510745472600856,11217230457643669682,13486957970009293286,8952096663623709444,811840715208571716,3694011948799685643]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w218,w0,w2,w4,w16,w158,w222],[w299,w4,w9,w5,w16,w179,w251],[w182,w4,w9,w5,w16,w179,w251],[w92,w0,w4,w5,w179,w251],[w267,w0,w2,w4,w5,w158,w222],[w0,w2,w4,w5,w16,w385,w222],[w386,w0,w2,w4,w5,w16,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 252) (nx := stop_x_6) (decHints stop_P 284 [1153396609600479516,14172829955775332464,512286665260168369,289387648392368253,2158125014869885411,6454664952450069261,21475677584740291,3700651794301455289,5497905013812228367,1221967070623404947,10378882754788483295,257710929526625171,3467274405680132147,15217719266226286640,13383463726993758617,1781199882489278875,2274863173093257217,1005350240241825718,1157961148496850086,2821354857645678192,1007505453001847323,513254165577840566,8884437526756421889,15790307358366911355,13961695251297737499,10441987683665]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w0,w2,w387,w5,w16,w222],[w0,w2,w4,w388,w16,w251],[w286,w0,w4,w389,w179,w251],[w0,w2,w4,w389,w16,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 252) (nx := stop_x_6) (decHints stop_P 168 [3319171633729504481,4268013551902384523,2314314439378090907,4278449406127177745,16149366962586677168,16149364968288955154,16183836666615982513,4612889847972216847,13250716295720385374,229736977107263051,2167009639518847788,2162202817425576416,13144232563845231329,13393946754250653197,528224181034510]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w0,w2,w4,w26,w16,w222],[w286,w218,w0,w4,w179,w251],[w286,w0,w150,w4,w5,w251],[w286,w299,w4,w5,w179,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 252) (nx := stop_x_6) (decHints stop_P 167 [1955154952911200737,13649233866604286432,18240259902642839659,7525429081935054306,4912878953221603808,801151125665526784,4662363886694645828,12973537936666199051,649293175810433520,199224000201634563,306453957889352704,10649108894518413284,16431071198255792192,16451149793935995119,154964935]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w286,w182,w0,w4,w5,w179,w251],[w286,w182,w4,w5,w179,w251],[w286,w210,w0,w4,w5,w179,w251],[w286,w0,w4,w5,w179,w222],[w0,w2,w4,w5,w16,w342,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 252) (nx := stop_x_6) (decHints stop_P 274 [11300345328172070084,3187488796992090884,17585230599368750132,3691900304780182561,5455059004955802555,2248356402194631604,6036024494937355467,6033584624947641420,4344084478096587535,11321472536284480596,12696491788501438943,4971016602634695475,4301750373639258364,16155468447764513567,11793303048933122866,450142481241318219,4193875629535439418,218993163559480079,6490514869871128627,73149539449238266,5451032733667160337,12831443201474382715,1127587318357236513,17127430183364704966,272]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w286,w235,w2,w4,w5,w16,w222],[w218,w0,w2,w4,w16,w390],[w218,w0,w2,w391,w4,w16,w251],[w218,w0,w2,w4,w16,w392],[w393,w218,w0,w2,w4,w16,w251],[w218,w0,w2,w4,w292,w16,w179,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 252) (nx := stop_x_6) (decHints stop_P 216 [3321599413825969649,8133246785542021036,6869431291705622544,9291332812448405274,2162328576031678641,2162310433956333067,9848033187986469601,14708195297619862123,3101620095704894412,804749237916054532,2306542700587376704,17365910434523296432,153793252823183744,149148881534716702,13297638624924393758,122125072056663590,9883994360737431984,3199274860973425195,10513919351006029356,3416986044815185581,28299098370]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w218,w0,w2,w4,w16,w293,w222],[w217,w218,w0,w4,w292,w16,w251],[w218,w0,w2,w4,w292,w16,w222],[w218,w0,w2,w4,w293,w179,w251],[w218,w0,w2,w292,w16,w222],[w394,w218,w0,w2,w292,w16,w251],[w217,w218,w0,w4,w16,w293,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 252) (nx := stop_x_6) (decHints stop_P 286 [7485509246860133990,10240611723563239008,16090064800926599487,16275833269434452961,12877628296292933388,16069052090017034934,193661865824355952,535827133596823595,18265513730070510654,1955144045334520353,13021678024270549426,1954008222396719110,792704676444511110,12732872463557607609,4912027999946190224,8578786832588911659,12877179047062208556,3158830733767913650,1289752556830351394,99357445505334550,7770606217138148961,15021470524651807472,6919323447560486283,804577563618207259,135689492493402657,3139769843547052830,3098634875721865689,34935434866721456]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w345,w218,w0,w2,w4,w16,w251],[w344,w218,w0,w2,w4,w16,w251],[w218,w0,w2,w347,w4,w16,w251],[w218,w0,w2,w4,w349,w16,w251],[w218,w0,w2,w155,w4,w16,w251],[w395,w218,w0,w4,w16,w179,w251],[w395,w217,w218,w0,w4,w16,w251],[w395,w218,w0,w2,w4,w16,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 252) (nx := stop_x_6) (decHints stop_P 278 [2502192361194521120,6971785221363491328,2457721711788856832,1957809281364505115,16576920535302151048,16096161904187118833,14741038229078717968,13388088071764511499,12878433128370770096,15769057086504286337,9417070940916942858,23916577061603627,850278848285843458,804749101012005387,196015132946991915,12684026274956554393,12970562504723656880,805030652761803586,833360066538156043,15400340588023485152,11067535737758490117,661476091026332112,14141104467112739264,441916078241359025,27028315563722780,15195175986525113628,3335]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w395,w340,w218,w0,w2,w4,w16],[w218,w0,w2,w396,w4,w16,w251],[w218,w0,w2,w4,w16,w397],[w218,w398,w0,w2,w16,w251,w222],[w218,w398,w0,w2,w16,w222],[w252,w218,w0,w4,w16,w179,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 252) (nx := stop_x_6) (decHints stop_P 227 [13257329566533123355,13510639581686034655,9042392219850506282,17824966640161306608,13142266960042920821,196235418055805792,12691146483709869182,1207246293359592114,9663631893872101035,1005113185853906454,16315284344140849863,7017449474715951539,1953192391510987326,7758295526328373458,1590611941454277547,7935674741533049318,16221404976115479072,13454146218546372082,16071924160809082374,49788844396035057,12880502681294815408,835128606762070192,14708206382108162318,8357607479851400527,54858482399]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w218,w0,w2,w4,w16,w222,w302],[w260,w218,w0,w2,w4,w16,w222],[w218,w0,w262,w4,w16,w179,w251],[w218,w299,w4,w16,w179,w251],[w218,w0,w2,w4,w16,w222,w339],[w218,w182,w0,w4,w16,w179,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 252) (nx := stop_x_6) (decHints stop_P 285 [1590618252456133350,2806871625019011355,16097557076148270667,649326907904751362,2055486614291809798,9821095485585551816,7044129410192965695,8036343648912696966,14043499651749894399,5531705345275675724,811847174420870580,12683267724808277003,14180780454296890178,17875595164899022322,14718708686276316289,16110735949101089908,4846793268194656274,17639558321382311060,11614213425753306023,15072978952313055219,13806487896716342713,1982060776615124112,11525043443378258913,1736156497824154800,12875986036240944824,50422362102870704,810841449940824240,13092167332081705695,2448000015415099568,13243128322672298763,15430141434865431984,3276]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w218,w182,w4,w16,w179,w251],[w218,w0,w4,w16,w179,w222],[w218,w0,w2,w70,w16,w222],[w84,w218,w0,w4,w179,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 252) (nx := stop_x_6) (decHints stop_P 223 [1084007461744741131,17852467176720093373,12709101023914429267,15038749558627310064,13602013800014123192,16103882756537234869,16112064707354533409,17854754023051611170,8039743151874372141,16189910627087857604,3314173735157662706,17582861155791109905,229128456591564790,17528852109674412275,17663926150493094189,3312362448664715821,11470106283278794787,1527529295173364735,2477589709245296941,1287963522493259266,16078182867738373623,3036234487762528817,13452779959649763390,4467587469090929334,193654969164127748,9194594458355559486,2163642962945111744,16171356902674110771,41253224293874162]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w218,w0,w2,w4,w16,w222,w399],[w267,w218,w0,w2,w4,w16,w222],[w218,w2,w4,w215,w16,w251],[w237,w218,w2,w4,w16,w251],[w218,w0,w2,w4,w16,w400]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 252) (nx := stop_x_6) (decHints stop_P 206 [1767670026808654843,5404516562862086168,2125839764881798328,13915109219121528832,5468264901225681345,13835201129469378802,17297604944947771592,16211252440328396581,792774275941740019,3108094052951329643,16221446616388776416,856383954841452033,2441245740668936478,16313927546256351262,12682666990787894785,12352154548435083014,135850287997182588,3077848308304245022,16293486651911561246,9994578418087304705,135137822121011144]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w218,w0,w2,w4,w16,w401],[w0,w2,w4,w5,w16,w402,w222],[w327,w0,w2,w4,w5,w16,w222],[w327,w0,w2,w4,w16,w222],[w0,w2,w403,w4,w5,w16,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 252) (nx := stop_x_6) (decHints stop_P 206 [2162258522759960769,1288062624286476301,9994578418060156718,16148538388797121176,8410389529089822225,1981216011051995761,12815837704555142107,16264227475751113137,12807604963753665040,16089385398864961889,7693969363215193665,7615898207659656876,964006101368509965,13528596638259353222,16241156701690520569,12759077043772789106,1709601732211854100,12804219392348500258,1708188868305189639,60183]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w218,w299,w4,w5,w16,w179,w251],[w299,w4,w5,w16,w179,w251,w404],[w343,w300,w0,w2,w4,w5,w16,w222],[w267,w300,w0,w2,w4,w5,w16,w222],[w299,w0,w4,w5,w16,w179,w251,w222],[w299,w0,w4,w5,w16,w179,w222],[w217,w300,w0,w4,w5,w16,w222],[w299,w0,w4,w152,w5,w16,w179,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 252) (nx := stop_x_6) (decHints stop_P 272 [6093903090358088772,4885594442606259012,5157798034929840884,4818733149031953481,8500367581025828683,3189327318359526604,14266344050091310171,10740588790683622227,13457069809768272969,17774694025709858840,104079967999689073,2244471627566779500,12696823778530286585,9098079685807657668,3727700399096148607,17514018683427106826,13423823819804447789,17594986857298592948,8861109683943324218,3311116471726584634,8165834562324382676,11201782359016830815,14208576158830750135,17802249351602328315,14582497775091409949,8322503621069268475,17703515962010924407,5747355991024108829,6898188431058574635,7]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w299,w0,w4,w152,w5,w16,w251],[w328,w300,w0,w2,w4,w5,w16],[w405,w299,w0,w4,w5,w16,w179,w251],[w346,w299,w0,w4,w5,w16,w179,w251],[w0,w2,w4,w27,w16,w222,w339],[w0,w4,w5,w16,w179,w329,w222],[w217,w0,w4,w5,w16,w222,w339],[w355,w0,w4,w5,w16,w179,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 252) (nx := stop_x_6) (decHints stop_P 261 [12989140762542388292,5400911742265731906,15987211625455438292,6864817569098125791,6874857431261035335,13122189355979082744,18212361628412502241,10085901385143809649,3120927150582187147,17603493764591464260,4340524589412263949,1225525647125508805,1016707136792302017,16089985203668603615,12808614410203174738,2025618940682756558,3854963761990409071,17003117557633594675,5971588045689869683,17430420759923087290,8451942274491962809,8477451758344296951,11477438997982438903,14178588713697367222,1135666546599981124,13050861703948058777,17637446047724980671,11221762992120380258,30]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w0,w2,w70,w5,w16,w222,w339],[w0,w2,w4,w362,w5,w16,w222],[w318,w0,w2,w4,w5,w16,w222],[w0,w2,w406,w4,w5,w16,w222],[w0,w406,w4,w5,w16,w222],[w0,w2,w4,w366,w5,w16,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 252) (nx := stop_x_6) (decHints stop_P 251 [3312251366232601825,1736084517064243093,18253898028157034379,7354783293575474568,8049864358259063579,16103741399567649787,10342659171990240082,15851272682652237752,15855075112801866160,13297762696221208795,615517268225435528,13676786104017580049,8685046057569597624,1491502404530343563,8891965205294276939,1246243140738332599,700222309861661515,575931549808822347,16103596517934358923,13297360886566600530,18117337531234610712,1950534802541672070,7393638777001849569,12761906247874305915,12743885200918265361,470339647121242209]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w0,w2,w4,w366,w16,w222],[w0,w2,w4,w5,w16,w367,w222],[w0,w2,w4,w5,w367,w222],[w371,w0,w4,w5,w16,w179,w222],[w371,w217,w0,w4,w5,w16,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 252) (nx := stop_x_6) (decHints stop_P 232 [16252204702560795105,12926139601889159601,1688314091174062841,9833195250796363441,17832979851125383563,8625720925089404445,8592330751918166751,7905645496567468562,9262647077827883447,7393536304648020232,11202897156710578043,15809863477148879752,16077350084956155830,17393710111946651520,14520279257593389,6024397055067026739,8206494425911276458,5428978805500003155,8596047292369074615,8134828555124041207,8609465699875054047,3349494786504218368,1439252397225845]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w371,w0,w2,w4,w279,w5,w16],[w182,w0,w4,w264,w5,w16,w179,w251],[w0,w2,w4,w5,w16,w319,w222],[w252,w0,w4,w5,w16,w179,w251],[w332,w0,w2,w4,w5,w16,w222],[w182,w0,w4,w5,w16,w179,w251,w357],[w0,w2,w356,w4,w5,w16,w222],[w407,w0,w4,w5,w16,w179,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 252) (nx := stop_x_6) (decHints stop_P 232 [9106526622561841894,9286288867231182715,1004386609097248697,12660168717910721448,12925092465236227515,3971600769689849293,15791722236457827765,17978148649850339970,15842286742081952625,3389479686246349407,4675499269687084230,4661422172519810048,14954752807586782494,15411253955236670962,5439076537494712757,990141955723866546,16097796757245768113,8587798995061831793,14178393603465343887,15887392805006865092,14347898563935385675,15815370245859160511,8870714317264288635,8924749852861904816,13024494110177512462,16904077724402354,17565094836863515708,22969013648]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w182,w373,w4,w5,w16,w179,w251],[w182,w0,w4,w27,w16,w179,w251],[w218,w182,w4,w5,w16,w179,w251],[w182,w4,w5,w16,w179,w251,w404],[w408,w182,w4,w5,w16,w179,w251],[w182,w0,w70,w4,w5,w179,w251],[w84,w182,w0,w4,w5,w179,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 252) (nx := stop_x_6) (decHints stop_P 279 [13025611189209243037,3700635213179442613,1012005189503022031,804784285478183647,17344500451781782286,795829862702745389,15051234530894416845,17806655892141486265,15185229419946734303,13093302780211991221,814118649905002821,4957702513094241117,9358300804355053780,14526291890942778867,15550865568861626311,14178111961111514332,6417396564663386820,6108220861969109237,14525170220849009605,13223095344062064051,14245423867177714149,14487890003755287636,4143838339276823391,2157280296674558175,17853173214828321863,12114106042989219728,3727641431781470947,15568378216830613775,17510905205134258995,3693799475922323485,689962045724433908,14068840533695524915,7490473400800298326,3554944586643]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w267,w235,w0,w2,w4,w5,w16,w222],[w182,w0,w4,w5,w16,w179,w251,w222],[w182,w0,w4,w5,w16,w179,w222],[w217,w235,w0,w4,w5,w16,w222],[w346,w182,w0,w4,w5,w16,w179,w251],[w0,w70,w5,w179,w222],[w267,w0,w4,w5,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 252) (nx := stop_x_6) (decHints stop_P 278 [4243080295223515,10046394008226803931,3194507909340001167,17645630865871783244,13335036406641546615,13470360747533794229,14915940622104977275,16721285180000875698,6136468897588776523,17086084928736559839,5196588958298797007,6148349935784113199,9430274798778441587,18338902946643644667,12867592659198590736,11503866821774920180,16514428314062267900,2158548821399765104,7347453430606418071,11681774136844669407,8599438037613904351,13025188766851529087,12707949163134045109,10511221418566218547,17576409259335343928,8659845480549955613,12948289691357742528,3311775828863946227,13339087904557718649,10511358778120724316,16095743981109456382,487110998151409825,5882228245089464379,16072849120245929291,4187774544324267217,17679003456584671084,4253298468008607563,16628875179275301808,8799460574739701232,2158729048654005612,1434]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w0,w4,w5,w16,w220,w179,w222],[w0,w4,w5,w16,w179,w222,w238],[w230,w0,w4,w5,w16,w179,w222],[w237,w0,w2,w5,w16,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 252) (nx := stop_x_6) (decHints stop_P 190 [18068347275720216799,16092084806404617485,10511216475490964881,5964221689276728668,11664137993251149749,11736201004256548027,4491414062201065560,17680465692322210271,6530198563092134825,15644930593381020499,16125751948113064421,801064474878718385,12817054591843688277,13045571268739014130,3311568817714048503,22769464239120171,14769750551370789349,2158767287798421855,5645739180692727273,35485784812921311,7557384381776592913,16081808916136735199,8727403899886921346,7352608775409698667,1886396000]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w379,w0,w2,w5,w16,w222],[w84,w210,w0,w5,w179,w251],[w0,w2,w4,w27,w16,w222,w399],[w359,w0,w4,w5,w16,w179,w251],[w360,w0,w4,w5,w16,w179,w251],[w0,w2,w4,w409,w5,w16,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 252) (nx := stop_x_6) (decHints stop_P 275 [17501269700498034688,8473600560783664,136981753983205393,136803848581480935,3472410749995038471,266750937892982480,3401959117952334651,7129199151228575446,16086490494329565013,16083827312448634801,17098212848512390288,13977774087894449877,5447659689803979793,13222497848158800891,18094107584956854767,11058583992964986651,343033011023646960,3188562623731452347,795813394870617285,6109585589335535436,13527424533274540851,12877204851075105988,17983647380097535938,17706911219067063325,17969170011559766029,2285329552236066162,13024327361821000187,13155260153848119223,1079482983968676737,1945584844167388040,1082256841723]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w267,w0,w333,w2,w4,w5,w16,w222],[w0,w333,w2,w4,w5,w16,w222],[w267,w336,w0,w2,w4,w5,w16,w222],[w0,w2,w361,w4,w5,w16,w222],[w230,w0,w4,w5,w16,w179,w251],[w410,w0,w2,w4,w5,w16,w222],[w267,w0,w2,w4,w378,w5,w16,w222],[w0,w2,w4,w378,w5,w16,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 252) (nx := stop_x_6) (decHints stop_P 229 [2026047506683648987,12889294565542506715,2051350636493913528,18283965559487979484,15873917081081398317,13957145365071120418,17983118507747358733,10740515086968264973,10119788463910662620,18281449951071551967,8910932345164859933,13447482935036199391,13236556195504334775,13447472186449955716,4993484962763456743,18430152629365896539,2184251377689050157,1005808358105072095,16521752065535876937,2143073240033843988,1016560230231159985,12455826252241773275,15842350313784866591,14821822809559034988,18282373351162387960,13459233718901612401,10439216650454874036,5827406274387054075,1985202794479816177,14823809396139735180,2250]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w267,w373,w0,w2,w4,w5,w16,w222],[w267,w0,w2,w4,w27,w16,w222],[w267,w218,w0,w2,w4,w5,w16,w222],[w267,w0,w2,w4,w5,w179,w222],[w343,w267,w0,w2,w4,w5,w222],[w267,w0,w2,w4,w279,w5,w16,w222],[w0,w2,w4,w411,w16,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 252) (nx := stop_x_6) (decHints stop_P 228 [2157465019306851777,3178962726477043498,6637730467208617756,1661295601003053791,2197685943424628929,12402342489960274112,10131403299016800671,14324458237796005772,14298295188889659590,39314254191141309,13887744404638108891,341628687898858298,5425583578214841211,8879891165835124480,13970020032898056671,8893602892825180939,10050776782461041408,1983757001375378540,8924951515546262412,9861476064754719611,15788243207785834203,14324482342530267904,122081811797428934,1132320743932013595,194255878308880812,16171131772134875422,13970375122217253555,503769959]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w412,w0,w2,w4,w16,w251],[w100,w0,w145,w4,w5,w16,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 252) (nx := stop_x_6) (decHints stop_P 79 [7596079583601560594,2441354201983222242,12339302099720462366,9237895614927379129,11218593110765809416,10633980070789659036,6582884929293306971,284233523]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := ((((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5))) ++ ((stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)) ++ (stop_d_7_9 ++ (stop_d_7_10 ++ stop_d_7_11)))) ++ (((stop_d_7_12 ++ (stop_d_7_13 ++ stop_d_7_14)) ++ (stop_d_7_15 ++ (stop_d_7_16 ++ stop_d_7_17))) ++ ((stop_d_7_18 ++ (stop_d_7_19 ++ stop_d_7_20)) ++ ((stop_d_7_21 ++ stop_d_7_22) ++ (stop_d_7_23 ++ stop_d_7_24)))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5))) (LevelN_append (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8)) (LevelN_append stop_l_7_9 (LevelN_append stop_l_7_10 stop_l_7_11)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_12 (LevelN_append stop_l_7_13 stop_l_7_14)) (LevelN_append stop_l_7_15 (LevelN_append stop_l_7_16 stop_l_7_17))) (LevelN_append (LevelN_append stop_l_7_18 (LevelN_append stop_l_7_19 stop_l_7_20)) (LevelN_append (LevelN_append stop_l_7_21 stop_l_7_22) (LevelN_append stop_l_7_23 stop_l_7_24)))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 148 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w413,w0,w2,w4,w16,w251],[w0,w2,w4,w5,w16,w383],[w7,w0,w2,w9,w5,w16,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 148) (nx := stop_x_7) (decHints stop_P 204 [901266567640875505,9362987682982131759,2214784810219311327,1159025997736177981,12947857858918003179,9366501521081729523,15004844984647213291,13916424574654868225,1562820473488215536,14317624273453312784,12698861476438984368,2318423673582041542,4254777666501856032,2211332351453089456,1235782758669881873,2467429510608331026,14296314045124328978,13742365219657308928,16938320841952596934,12713299167023595793,23301]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w218,w7,w0,w2,w4,w16,w251],[w7,w0,w2,w5,w16,w222],[w286,w0,w2,w4,w5,w158,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 148) (nx := stop_x_7) (decHints stop_P 181 [7687939308751102146,13131403607647594091,3108089239508689518,18352768479911871458,16290115863497007680,12961392913490714114,2314827454381471418,7721055414276710430,4251974960247130978,17732555862592965579,2238314304097040909,4183270549954354969,7754190322119455664,1006055398303293596,6557801892942644794,7393606660502053163,1845237478119954841,7977630176326825918,38807]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w218,w0,w2,w4,w9,w16,w251],[w0,w2,w4,w5,w16,w158,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 148) (nx := stop_x_7) (decHints stop_P 212 [869875376448017617,13847184367884050721,2788538567529005232,16213269618509353249,1237112008316424481,9829964215630888128,77142973294383564,1273693721523760400,11592016615864533425,11465777060827436806,14479404859072225790,16069885466215563740,8078959711654237856,16101703168427023179,13159764244646721696,8216536075287428365,15685883257511689163,13249202458153779431,11492599048501329329,2250396509089634270,2295581785770889083,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w0,w2,w4,w9,w5,w16,w222],[w0,w2,w4,w5,w16,w97,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 148) (nx := stop_x_7) (decHints stop_P 192 [1170393715322200545,13928246137479946497,12726165374619437849,1269039188216820659,1241588326144749521,1155368034239582603,12759132127417602363,580885804230638337,12487373532188217659,10022780624903525569,13347420919152969856,10068802713229113603,411437380097542536,9437487190393750456,10054439187245662904,10054488596507263249,440]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w92,w0,w2,w4,w5,w16,w251],[w0,w2,w4,w387,w5,w16,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 148) (nx := stop_x_7) (decHints stop_P 207 [1232773721526239713,12766316337750417451,1779233099177537298,1170390618394925841,11221205559811117073,12947914466388589456,72075190536342427,9435247486135504913,2168774632513964939,279539836750142992,3103047286752415761,13478161241233627313,16972073596880139184,1153207034049528081,1346905309122197681,12761811565895819403,9865983466357330200,246448363]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w414,w0,w2,w4,w5,w16,w251],[w286,w0,w2,w4,w389,w16,w251],[w0,w2,w4,w26,w16,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 148) (nx := stop_x_7) (decHints stop_P 249 [16225080859343654912,1886740036768150196,16220577306423006641,135390633070170369,412461517438038033,1157757161058175131,40673582484854273,2166235617237471504,1231084767229710592,1153220701133541867,76594248003158062,13344717323664713371,16145422916553235205,4323677080858460434,1327176305985220278,1562796401551725089,14317624273453312784,8205464022938744496,13166474380501186228,4578788768646040622,589703320292027174,66156175486029035]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w286,w218,w0,w2,w4,w16,w251],[w286,w102,w0,w2,w4,w5,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 148) (nx := stop_x_7) (decHints stop_P 168 [1346857821825600529,1234019360602919229,2238765180296212827,10834253401694837535,2166264504552505356,1229116427772956672,6558852194000689408,10381079796654913947,135389528479961488,4421227520583405585,7328166227738296623,1161389601093371312,12737984800984916225,1157707683081076409,116089793]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w286,w0,w4,w5,w16,w179,w251],[w286,w0,w4,w5,w179,w251],[w286,w0,w2,w4,w5,w16,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 148) (nx := stop_x_7) (decHints stop_P 301 [12996051542950490848,11496834102938743477,10787453246224685976,14246251274771285035,411030106472121026,5285889347331635972,265782936907070299,12698753494336682755,13516505004855002035,6598948019282156864,10440124249050103869,3725838147153833147,12984427794238028596,3759454298773867442,17506707761131373620,3658115068933043387,16081356959600136004,14977298847092637088,18136774343752203080,13398572898498435597,77985134540009745,1232598377907211041,12759044166755721439,1161383475248304408,873467499257069630,13399247629106917393,11500850960607817531,8070468193434073531,1054087758973299473,265834015237251295,59]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w0,w2,w4,w5,w16,w390],[w125,w218,w0,w2,w4,w16,w251],[w415,w218,w0,w2,w4,w16,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 148) (nx := stop_x_7) (decHints stop_P 215 [8583281570392775105,945616221510307602,7740330545903632699,4268013934184822450,1092622885818743659,17445760920388636456,16721592804130691888,2500108168771681025,3108089239508689485,3526918506608198626,12763466442689359135,16150507232015988400,16293481457206227121,135724758491595282,2163947098040150846,2788338556423261474,2428005494223416098,17373509803866847986,16288440890759885088,2441246814126153218,4468100924105040158,8452918351719339]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w218,w0,w2,w4,w292,w16,w251],[w395,w218,w0,w2,w4,w16,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 148) (nx := stop_x_7) (decHints stop_P 204 [14420739727741882109,13936495424855617056,18240154776879917840,13943427072412487979,14030415307230840864,17776976426414660848,14184099181035434164,17834781894699393056,14267588466187891235,17873768464044650688,194471958525606,10570143698663615755,8047123480833995839,1948664511897194673,15038002781199187725,49751578500970455,15037748610324285696,13836659700320484551,51141265173811376,6050877439891672569,31258213786425296,9934526799741]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w218,w398,w0,w2,w4,w16,w251],[w218,w0,w2,w4,w16,w222],[w218,w0,w2,w70,w4,w16,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 148) (nx := stop_x_7) (decHints stop_P 233 [16313927546032955586,2460667856113639618,2460850144713814571,17447422153640370731,2441262276295814987,16149382564551991826,18252893743004170931,3407833052666258104,2157857144841147129,16068965601891643913,5456425367268227217,14920709180616800559,8055002329480556578,3408091450256252690,5459481154829874361,10589292236637403439,1016452448973288690,7758315474163655408,279976483058002795,2459494794701667358,16158387968563367713,8799455788909338129,16070725851044061874,16320107628604555681,12818061415736783362,16353962043516264881,7681]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w218,w0,w2,w4,w16,w83,w251],[w84,w218,w0,w2,w4,w16,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 148) (nx := stop_x_7) (decHints stop_P 160 [16149910924909284973,10456663567970926788,4694150179989169,17306011763600380289,2315580862667862229,3315249659630464514,874298317477244955,3107802743564849698,2428006319515641522,13914745290113351922,1089310232923450142,2441265466448941536,11146937766479855646,528032410249643]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w299,w0,w4,w5,w16,w179,w251],[w0,w2,w4,w5,w16,w222,w339]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 148) (nx := stop_x_7) (decHints stop_P 230 [6577966710710973876,4806514167526044675,17313167505440759643,12714421185303533069,2158828153341867445,12979923069168891082,17392720635075343413,13254926807917348068,573562501313836469,12916220236616021428,11470863823250092853,6577290780627641842,5094098648917080308,13223120141700035644,8868643883496266613,18091394085703220465,2144236869349284287,9334794281374783665,8898259366704566040,9851539932596318687,17921151726580709560,13265601129795930909,10019938218223045512,18157256938514873260,12808158966140510687,17919973241308887176,69913]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w371,w0,w2,w4,w5,w16,w222],[w182,w0,w4,w5,w16,w179,w251],[w0,w4,w5,w16,w179,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 148) (nx := stop_x_7) (decHints stop_P 263 [2168623158953030113,12817696498654464843,7493464071939494321,4251927428548464897,11177398471787383569,8484670934915447654,7488098007721412763,9833200245243098796,13969911989473819531,15762400788252259530,6614694889776337589,3156226379604687792,13899724048705134427,2158577453496070852,6602546183670402995,12943167057682547919,2259622781196498117,13118910131523532214,14248181638260044005,16124223955045911284,10357077694398580181,17857299994891056566,16109640915054866192,13105410850671672017,12748799802253231579,12947773685086141365,13654646278423722763,16406828936040536052,7790651757355389680,4826365522740114575,12947914123257696735,4268009127302708211,5404573333286941616,9172662512221375291,266750447112942781,14192407735768596283,57823]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w0,w2,w70,w5,w16,w222],[w84,w0,w4,w5,w179,w251],[w0,w2,w4,w5,w16,w222,w399]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 148) (nx := stop_x_7) (decHints stop_P 229 [1331078795442723265,17366285835465469229,13167600287707165153,13543372754557742380,3010297664013089643,16126206348399661613,4251928906953460656,12695117329172464560,12876050882752679411,4281801416012151555,17562698719599264560,1062968476494163048,4254986008144359660,18137902178557673531,3672606001366575373,5899710753177895856,10017047568505819056,16107995479673637768,8934010482021893601,5443597993171346352,578397952394627256,17581841305103776520,18087511294440158136,13266341515023350664,13309174853694242744,570291]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w267,w0,w2,w4,w5,w16,w222],[w0,w2,w4,w215,w5,w16,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 148) (nx := stop_x_7) (decHints stop_P 221 [18281608281759543771,13091923760634162961,16085486004266212861,2571585078097460144,13313125148285459245,268161794942392817,16406813543925243648,17928477777694091504,4252448215976660987,12947906232021728943,14932544076770926339,13111016708659999664,265777286796249995,68646768228368443,2157340717008269326,39189895306775574,17645435534587322683,1305498538734145410,14317245244424499489,12707868813669549753,2383003514593262022,3111444257322311969,4885199018988209,6582857140347277745,409927629698023888]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w237,w0,w2,w4,w5,w16,w251],[w0,w2,w4,w5,w16,w400],[w0,w151,w2,w4,w5,w16,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 148) (nx := stop_x_7) (decHints stop_P 287 [2462080398099419682,1346905227748581857,1153226829545926849,1306572873281745179,76561464454681121,12685626860698213904,12707868550651818965,2315168120987104949,13114782451495538976,13932736127530580997,1166154063177476889,15099179861038002223,3416828000869247777,13386580711653980928,2314885595243946454,211720866811222987,14996144327867167184,1306345324333310497,135612724675665681,1268909754500060081,1346876601791554225,1153224630522278187,7719471143749988635,267598812218682268,144698009172286571,5547312911301550354,253464956156]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w379,w0,w2,w4,w5,w16,w251],[w0,w2,w4,w5,w16,w401]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 148) (nx := stop_x_7) (decHints stop_P 177 [2317965210023563264,1346905227748573665,78163321678590145,135419224141142800,16274617006115848673,76819776734826497,412560632828421787,1360104749388262299,13860777904566894257,12798128088265714531,16077482193933439270,17405022861660520112,7749686872815865629,11271106575658627228,147689473428331627,10088538219323634235,12721696484770050107,15107]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := ((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3)) ++ ((stop_d_8_4 ++ stop_d_8_5) ++ (stop_d_8_6 ++ (stop_d_8_7 ++ stop_d_8_8)))) ++ (((stop_d_8_9 ++ stop_d_8_10) ++ (stop_d_8_11 ++ stop_d_8_12)) ++ ((stop_d_8_13 ++ stop_d_8_14) ++ (stop_d_8_15 ++ (stop_d_8_16 ++ stop_d_8_17)))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3)) (LevelN_append (LevelN_append stop_l_8_4 stop_l_8_5) (LevelN_append stop_l_8_6 (LevelN_append stop_l_8_7 stop_l_8_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_9 stop_l_8_10) (LevelN_append stop_l_8_11 stop_l_8_12)) (LevelN_append (LevelN_append stop_l_8_13 stop_l_8_14) (LevelN_append stop_l_8_15 (LevelN_append stop_l_8_16 stop_l_8_17)))))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 45 = stop_d_8.length := rfl
def stop_d_9_0 : List (List Nat) := [[w7,w0,w2,w4,w5,w16,w251],[w0,w2,w4,w9,w5,w16,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 45) (nx := stop_x_8) (decHints stop_P 219 [3010289878954802353,14749887999284833227,16125996270135458992,914858600022081456,1084256989471683131,1427952363052452655,13964304211719090539,1562909533930196464,14317624273453312784,12698861476438984368,18208630310213958086,1007887889348098829,12736403959789788940,4255545890876222211,12690893469706559152,15117212797065989916,4258205202559866068,2044524380609779889,1350058562402431665,13898044617805381855,6862109303623349233,11592009808152492220,4256941017415137521,15103681137101437105,12948215397497353428,12804080343148769784,1984850544977186296,540677402116447821]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w286,w0,w2,w4,w5,w16,w251],[w125,w0,w2,w4,w5,w16,w251],[w218,w0,w2,w4,w16,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 45) (nx := stop_x_8) (decHints stop_P 285 [11309614750550062001,1233736370183052529,16717115422877095183,18338555362618190635,12804098838505675715,2011802873504730622,2197741168643347409,17706499361654705932,1430932930010626915,13094058548743053117,13388987368826969339,17433974282906213621,6633223199661352945,16714465432050540335,18383670983916240671,15902750538439846897,2501394118365358884,3108242470886099915,914858600023781903,2603038789164184123,12798123696152842187,1088953494837250854,88671279710806258,7721059487614884337,13165063704782746127,2374013789879102211,1093456282268082418,1094638733741722803,3112251478758072562,15201706114186166046,17451438648640798095,3106081798167949597,5702112515491885887,16644195652987740415,12916089651368840987,4551738390683005938,15056011512204964851,2235177059733469503,5693941568446858493,432]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w0,w2,w4,w5,w16,w222],[w0,w2,w70,w4,w5,w16,w251],[w0,w2,w4,w5,w16,w83,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 45) (nx := stop_x_8) (decHints stop_P 287 [17735117380942647115,17419465736429907890,18018686407234493413,2880983333929434098,1953237416771931979,17388199660527504203,2002717500475656980,4308602494260240155,13717713664396603583,4968510245117355505,17423062127683264315,3247677164954579366,12740959052114870495,14317702003466113045,12838578550092463289,703356311381437228,4252443355217894459,14640283961858432107,12730565625650490157,1656339273308906428,12838955159961853106,13597153480375257868,15045151738451445756,2090475615829164978,4255162482849870288,266750952426885179,4252822172184327088,15416860511315738431,269476260709787344,197419219966735024,7858570063018549051,12698757525358184144,15004854796626363315,492812891973486294,17310443597276802347,17559759307412713715,7155]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w84,w0,w2,w4,w5,w16,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 45) (nx := stop_x_8) (decHints stop_P 114 [12889849463317666994,13596977966954956466,1007876894935010092,16126206208206745820,2002695544619924400,18356989919128830235,4253720062410742797,13164585698982752513,13385736705511549734,13386584511897900787,14631265875152470262,14627958546799770800,1065328636154068672,61499]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ stop_d_9_1) ++ (stop_d_9_2 ++ stop_d_9_3))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) (LevelN_append stop_l_9_2 stop_l_9_3))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 9 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w2,w4,w5,w16,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 9) (nx := stop_x_9) (decHints stop_P 63 [17362519141397974827,3113380094367887647,17302742885990527823,5704684104952257360,3599026111933379250,17488127349755105067,17446721698441416484,11673188514483875744,3815308990379835263,9158961773598166827,1832959]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 6848511069200105856
def wit : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [5, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [11, 0]⟩, ⟨.or, [12, 3]⟩, ⟨.and, [10, 12]⟩, ⟨.not, [14]⟩, ⟨.or, [10, 6]⟩, ⟨.and, [16, 13]⟩, ⟨.and, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 8) (p1 := 9) (p2 := 15) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127354__k13

theorem PEqualNP.Outside.V_meta_127354__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6848511069200105856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6848511069200105856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127354__k13.upper, PEqualNP.Outside.V_meta_127354__k13.lower⟩
