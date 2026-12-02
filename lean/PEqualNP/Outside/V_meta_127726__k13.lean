import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127726__k13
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


def w0 : Nat := 0xaaaaaaaaaaaa

def w1 : Nat := 0xf0f00000f0f0

def w2 : Nat := 0xf0f0f0f0f0f0

def w3 : Nat := 0xfafafafafafa

def w4 : Nat := 0xff000000ff00

def w5 : Nat := 0xfff00000fff0

def w6 : Nat := 0xffff00000000

def w7 : Nat := 0xe000e000e000e

def w8 : Nat := 0x50005000500050

def w9 : Nat := 0xaa00aa00aa00aa

def w10 : Nat := 0xc800c800c800c8

def w11 : Nat := 0xcc00cc00cc00cc

def w12 : Nat := 0xee00ee00ee00ee

def w13 : Nat := 0xf000f000000000

def w14 : Nat := 0xf000f000f000f0

def w15 : Nat := 0xf800f800f800f8

def w16 : Nat := 0xfa00fa00000000

def w17 : Nat := 0xfa00fa00aa00aa

def w18 : Nat := 0xfa00fa00fa00fa

def w19 : Nat := 0xfc00fc00fc00fc

def w20 : Nat := 0xff000000ff0000

def w21 : Nat := 0xff00f000ff00f0

def w22 : Nat := 0xff00ff00000000

def w23 : Nat := 0xa0a0a0a0a0a0a0a

def w24 : Nat := 0xaaa0aaa0aaa0aaa

def w25 : Nat := 0xc0c0c0c0c0c0c0c

def w26 : Nat := 0xe0e0e0e0e0e0e0e

def w27 : Nat := 0xf000f000f000f00

def w28 : Nat := 0xf0f00000f0f0000

def w29 : Nat := 0xf0f0a0a0a0a0a0a

def w30 : Nat := 0xf0f0f0f00000000

def w31 : Nat := 0xf0ff0f00f0ff0f0

def w32 : Nat := 0xf0fffff00000000

def w33 : Nat := 0xfff00000fff0000

def w34 : Nat := 0x2222222222222222

def w35 : Nat := 0x222a222a222a222a

def w36 : Nat := 0x2a2a2a2a2a2a2a2a

def w37 : Nat := 0x3030303030303030

def w38 : Nat := 0x3232323232323232

def w39 : Nat := 0x3300330033003300

def w40 : Nat := 0x4444444444444444

def w41 : Nat := 0x4c4c4c4c4c4c4c4c

def w42 : Nat := 0x5050505050505050

def w43 : Nat := 0x50505050f0f0f0f0

def w44 : Nat := 0x5050f0f05050f0f0

def w45 : Nat := 0x5500550055005500

def w46 : Nat := 0x5550555055505550

def w47 : Nat := 0x5555000055550000

def w48 : Nat := 0x5555505050505050

def w49 : Nat := 0x5555555500000000

def w50 : Nat := 0x5555ffff00000000

def w51 : Nat := 0x5f005f005f005f00

def w52 : Nat := 0x5f5f5f5f00000000

def w53 : Nat := 0x8888888888888888

def w54 : Nat := 0xa0a0a0a0a0a0a0a0

def w55 : Nat := 0xa0a0a0a0f0f0f0f0

def w56 : Nat := 0xa0a0f0f0a0a0f0f0

def w57 : Nat := 0xa0eca0eca0eca0ec

def w58 : Nat := 0xa0f0a0f0a0f0a0f0

def w59 : Nat := 0xa2a2a2a2a2a2a2a2

def w60 : Nat := 0xaa00aa00aa00aa00

def w61 : Nat := 0xaa22aa22aa22aa22

def w62 : Nat := 0xaaa0aaa0aaa0aaa0

def w63 : Nat := 0xaaaa0000aaaa0000

def w64 : Nat := 0xaaaa0a0a0a0a0a0a

def w65 : Nat := 0xaaaaa0a0a0a0a0a0

def w66 : Nat := 0xaaaaaaaa00000000

def w67 : Nat := 0xaaaaaaaaaaaaaaaa

def w68 : Nat := 0xaaaafafafafafafa

def w69 : Nat := 0xaaaaffff00000000

def w70 : Nat := 0xaafaaafaaafaaafa

def w71 : Nat := 0xaaffaaaaaaffaaaa

def w72 : Nat := 0xaaffaaffaaaaaaaa

def w73 : Nat := 0xafafaaaaafafaaaa

def w74 : Nat := 0xafafafaf00000000

def w75 : Nat := 0xafafafafaaaaaaaa

def w76 : Nat := 0xb0b0b0b0b0b0b0b0

def w77 : Nat := 0xc0c0c0c0c0c0c0c0

def w78 : Nat := 0xc4c4c4c4c4c4c4c4

def w79 : Nat := 0xc8c8c8c8c8c8c8c8

def w80 : Nat := 0xcc00cc00cc00cc00

def w81 : Nat := 0xccc0ccc0ccc0ccc0

def w82 : Nat := 0xcccccccccccccccc

def w83 : Nat := 0xdcdcdcdcdcdcdcdc

def w84 : Nat := 0xe0e0e0e0e0e0e0e0

def w85 : Nat := 0xeaeaeaeaeaeaeaea

def w86 : Nat := 0xeeeeeeeeeeeeeeee

def w87 : Nat := 0xf000f000f000f000

def w88 : Nat := 0xf000f000f0f0f0f0

def w89 : Nat := 0xf000f0f0f000f0f0

def w90 : Nat := 0xf050f050f050f050

def w91 : Nat := 0xf0a0f0a0f0a0f0a0

def w92 : Nat := 0xf0f00000f0f00000

def w93 : Nat := 0xf0f0505050505050

def w94 : Nat := 0xf0f0a0a0a0a0a0a0

def w95 : Nat := 0xf0f0f000f0f0f000

def w96 : Nat := 0xf0f0f0f000000000

def w97 : Nat := 0xf0f0f0f0f0f0f0f0

def w98 : Nat := 0xf0f0fafaaaaaaaaa

def w99 : Nat := 0xf0f0fafafafafafa

def w100 : Nat := 0xf0f0ffff00000000

def w101 : Nat := 0xf0faf0faf0faf0fa

def w102 : Nat := 0xf0fcf0fcf0fcf0fc

def w103 : Nat := 0xf2f2f2f2f2f2f2f2

def w104 : Nat := 0xf5f0f5f0f5f0f5f0

def w105 : Nat := 0xf5f5f5f500000000

def w106 : Nat := 0xf8f8f8f8f8f8f8f8

def w107 : Nat := 0xfa00fa00fa00fa00

def w108 : Nat := 0xfa32fa32fa32fa32

def w109 : Nat := 0xfaaafaaafaaafaaa

def w110 : Nat := 0xfafaaaaafafaaaaa

def w111 : Nat := 0xfafafafa00000000

def w112 : Nat := 0xfafafafaaaaaaaaa

def w113 : Nat := 0xfafafafafafafafa

def w114 : Nat := 0xfc00fc00fc00fc00

def w115 : Nat := 0xfcccfcccfcccfccc

def w116 : Nat := 0xfcfcfcfcfcfcfcfc

def w117 : Nat := 0xff000000ff000000

def w118 : Nat := 0xff00ff00ff00ff00

def w119 : Nat := 0xff00ffff00000000

def w120 : Nat := 0xff0aff0aff0aff0a

def w121 : Nat := 0xff0fff0f00000000

def w122 : Nat := 0xff0fff0fff00ff00

def w123 : Nat := 0xff50ff50ff50ff50

def w124 : Nat := 0xff55ff5500000000

def w125 : Nat := 0xff55ff55ff00ff00

def w126 : Nat := 0xff88ff88ff88ff88

def w127 : Nat := 0xffa0ffa0ffa0ffa0

def w128 : Nat := 0xffaaffaa00000000

def w129 : Nat := 0xffaaffaaff00ff00

def w130 : Nat := 0xffaaffaaffaaffaa

def w131 : Nat := 0xffccffccffccffcc

def w132 : Nat := 0xfff0ff00fff0ff00

def w133 : Nat := 0xfff0fff000000000

def w134 : Nat := 0xfff0fff0ff00ff00

def w135 : Nat := 0xfff0fff0fff0fff0

def w136 : Nat := 0xffff000000000000

def w137 : Nat := 0xffff0000ffff0000

def w138 : Nat := 0xffff00f0ffff00f0

def w139 : Nat := 0xffff0a0a0a0a0a0a

def w140 : Nat := 0xffff505050505050

def w141 : Nat := 0xffff555500000000

def w142 : Nat := 0xffffa0a0a0a0a0a0

def w143 : Nat := 0xffffaaaaaaaaaaaa

def w144 : Nat := 0xffffcccccccccccc

def w145 : Nat := 0xfffff000fffff000

def w146 : Nat := 0xfffff0f000000000

def w147 : Nat := 0xfffff0f0f0f0f0f0

def w148 : Nat := 0xfffff0f0fffff0f0

def w149 : Nat := 0xffffff00ffffff00

def w150 : Nat := 0xffffffff00000000

def n4_T : Nat := 0x9898989898989898
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t :=
  mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [8,16,0x80]
def n4_QM : List Nat := [1,2,4,32,64]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 31 3 5 32 0x421 0x7fff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_d1_0 : List (List Nat) := [[w38,w67]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l1_0 : LevelN true n4_T 1 n4_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n4_cfg (LevelN_nil true n4_T 0) rfl rfl (by decide +kernel)
def n4_d1 : List (List Nat) := n4_d1_0
theorem n4_l1 : LevelN true n4_T 1 n4_d1 := n4_l1_0
def n4_x1 := toC16 n4_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len1 : 1 = n4_d1.length := by decide +kernel
def n4_d2_0 : List (List Nat) := [[w67,w82,w113],[w37,w67,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2_0 : LevelN true n4_T 2 n4_d2_0 :=
  levelStep_fast (nl := 1) (nx := n4_x1) (hintWords 2 64 [0]) n4_cfg n4_l1 n4_len1 rfl (by decide +kernel)
def n4_d2 : List (List Nat) := n4_d2_0
theorem n4_l2 : LevelN true n4_T 2 n4_d2 := n4_l2_0
def n4_x2 := toC16 n4_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len2 : 2 = n4_d2.length := by decide +kernel
def n4_d3_0 : List (List Nat) := [[w67,w82,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3_0 : LevelN true n4_T 3 n4_d3_0 :=
  levelStep_fast (nl := 2) (nx := n4_x2) (hintWords 4 32 [0x6c]) n4_cfg n4_l2 n4_len2 rfl (by decide +kernel)
def n4_d3 : List (List Nat) := n4_d3_0
theorem n4_l3 : LevelN true n4_T 3 n4_d3 := n4_l3_0
def n4_x3 := toC16 n4_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len3 : 1 = n4_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 4 :=
  lowSearch n4_B n4_l3 (by decide +kernel)

def n6_T : Nat := 0x8282828282828282
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,0x80]
def n6_QM : List Nat := [1,4,8,16,32,64]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 63 2 6 64 65 0xfff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_d1_0 : List (List Nat) := [[w23,w53]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l1_0 : LevelN true n6_T 1 n6_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n6_cfg (LevelN_nil true n6_T 0) rfl rfl (by decide +kernel)
def n6_d1 : List (List Nat) := n6_d1_0
theorem n6_l1 : LevelN true n6_T 1 n6_d1 := n6_l1_0
def n6_x1 := toC16 n6_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len1 : 1 = n6_d1.length := by decide +kernel
def n6_d2_0 : List (List Nat) := [[w53,w67,w97],[w23,w67,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l2_0 : LevelN true n6_T 2 n6_d2_0 :=
  levelStep_fast (nl := 1) (nx := n6_x1) (hintWords 2 64 [0]) n6_cfg n6_l1 n6_len1 rfl (by decide +kernel)
def n6_d2 : List (List Nat) := n6_d2_0
theorem n6_l2 : LevelN true n6_T 2 n6_d2 := n6_l2_0
def n6_x2 := toC16 n6_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len2 : 2 = n6_d2.length := by decide +kernel
def n6_d3_0 : List (List Nat) := [[w67,w82,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 :=
  levelStep_fast (nl := 2) (nx := n6_x2) (hintWords 4 32 [0x6c]) n6_cfg n6_l2 n6_len2 rfl (by decide +kernel)
def n6_d3 : List (List Nat) := n6_d3_0
theorem n6_l3 : LevelN true n6_T 3 n6_d3 := n6_l3_0
def n6_x3 := toC16 n6_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len3 : 1 = n6_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 :=
  lowSearch n6_B n6_l3 (by decide +kernel)

def n7_T : Nat := 0x8280828082808280
def n7_R : List Nat := [0,1,2,3]
def n7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s0 : SliceProp true n7_R n7_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n7_B n4_B n4_L (by decide +kernel)
def n7_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n7_s0
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[],[7,9,15],[0,1,2,3,4,5,6,8,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [0x80,0x200,0x8000]
def n7_QM : List Nat := [1,2,4,8,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_d4_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l4_0 : LevelN true n7_T 4 n7_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n7_cfg (LevelN_nil true n7_T 3) rfl rfl (by decide +kernel)
def n7_d4 : List (List Nat) := n7_d4_0
theorem n7_l4 : LevelN true n7_T 4 n7_d4 := n7_l4_0
def n7_x4 := toC16 n7_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len4 : 1 = n7_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 5 :=
  lowSearch n7_B n7_l4 (by decide +kernel)

def n9_T : Nat := 0x2e2e2e2e2e2e2e2e
def n9_R : List Nat := [0,1,2]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,4,8,32]
def n9_QM : List Nat := [1,16,64,0x80]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 15 4 4 16 0x1111 0xffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_d2_0 : List (List Nat) := [[w67,w82,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l2_0 : LevelN true n9_T 2 n9_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n9_cfg (LevelN_nil true n9_T 1) rfl rfl (by decide +kernel)
def n9_d2 : List (List Nat) := n9_d2_0
theorem n9_l2 : LevelN true n9_T 2 n9_d2 := n9_l2_0
def n9_x2 := toC16 n9_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len2 : 1 = n9_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 3 :=
  lowSearch n9_B n9_l2 (by decide +kernel)

def n12_T : Nat := 0x2aea2aea2aea2aea
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s0 : SliceProp true n12_R n12_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n12_B n9_B n9_L (by decide +kernel)
def n12_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n12_s0
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,8,32,64,0x80,0x200,0x800,0x2000]
def n12_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_d3_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_0 : LevelN true n12_T 3 n12_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n12_cfg (LevelN_nil true n12_T 2) rfl rfl (by decide +kernel)
def n12_d3 : List (List Nat) := n12_d3_0
theorem n12_l3 : LevelN true n12_T 3 n12_d3 := n12_l3_0
def n12_x3 := toC16 n12_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len3 : 1 = n12_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 4 :=
  lowSearch n12_B n12_l3 (by decide +kernel)

def n14_T : Nat := 0x2c2c2c2c2c2c2c2c
def n14_R : List Nat := [0,1,2]
def n14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [4,8,32]
def n14_QM : List Nat := [1,2,16,64,0x80]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 31 3 5 32 0x421 0x7fff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_d1_0 : List (List Nat) := [[w82,w84],[w83,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l1_0 : LevelN true n14_T 1 n14_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n14_cfg (LevelN_nil true n14_T 0) rfl rfl (by decide +kernel)
def n14_d1 : List (List Nat) := n14_d1_0
theorem n14_l1 : LevelN true n14_T 1 n14_d1 := n14_l1_0
def n14_x1 := toC16 n14_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len1 : 2 = n14_d1.length := by decide +kernel
def n14_d2_0 : List (List Nat) := [[w82,w86,w97],[w34,w82,w97],[w54,w82,w97],[w42,w82,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l2_0 : LevelN true n14_T 2 n14_d2_0 :=
  levelStep_fast (nl := 2) (nx := n14_x1) (hintWords 2 64 [2]) n14_cfg n14_l1 n14_len1 rfl (by decide +kernel)
def n14_d2 : List (List Nat) := n14_d2_0
theorem n14_l2 : LevelN true n14_T 2 n14_d2 := n14_l2_0
def n14_x2 := toC16 n14_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len2 : 4 = n14_d2.length := by decide +kernel
def n14_d3_0 : List (List Nat) := [[w67,w82,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3_0 : LevelN true n14_T 3 n14_d3_0 :=
  levelStep_fast (nl := 4) (nx := n14_x2) (hintWords 4 32 [0xe4]) n14_cfg n14_l2 n14_len2 rfl (by decide +kernel)
def n14_d3 : List (List Nat) := n14_d3_0
theorem n14_l3 : LevelN true n14_T 3 n14_d3 := n14_l3_0
def n14_x3 := toC16 n14_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len3 : 1 = n14_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 4 :=
  lowSearch n14_B n14_l3 (by decide +kernel)

def n15_T : Nat := 0xacacacacacacacac
def n15_R : List Nat := [0,1,2]
def n15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := []
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by simp [n15_Z]
def n15_C : List (Nat × List (Nat × Nat × Nat)) := []
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [4,8,32,0x80]
def n15_QM : List Nat := [1,2,16,64]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 0 0 15 4 4 16 0x1111 0xffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_d2_0 : List (List Nat) := [[w67,w82,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l2_0 : LevelN true n15_T 2 n15_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n15_cfg (LevelN_nil true n15_T 1) rfl rfl (by decide +kernel)
def n15_d2 : List (List Nat) := n15_d2_0
theorem n15_l2 : LevelN true n15_T 2 n15_d2 := n15_l2_0
def n15_x2 := toC16 n15_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len2 : 1 = n15_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 3 :=
  lowSearch n15_B n15_l2 (by decide +kernel)

def n16_T : Nat := 0x2aca2aca2aca2aca
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s0 : SliceProp true n16_R n16_T (0xaaaa,4,[2,1,3],true) :=
  mkSlice (w := 1) n16_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s1 : SliceProp true n16_R n16_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n16_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s2 : SliceProp true n16_R n16_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n16_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s3 : SliceProp true n16_R n16_T (0xff,3,[1,0,2],false) :=
  mkSlice (w := 0) n16_B n15_B n15_L (by decide +kernel)
def n16_Z : List SliceD := [(0xaaaa,4,[2,1,3],true),(0xcccc,3,[0,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff,3,[1,0,2],false)]
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n16_s0
  · exact n16_s1
  · exact n16_s2
  · exact n16_s3
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(3,[]),(0,[])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[]],[1,3,6,7,9,11,13],[0,2,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,8,64,0x80,0x200,0x800,0x2000]
def n16_QM : List Nat := [1,4,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_d4_0 : List (List Nat) := [[w11,w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4_0 : LevelN true n16_T 4 n16_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [1]) n16_cfg (LevelN_nil true n16_T 3) rfl rfl (by decide +kernel)
def n16_d4 : List (List Nat) := n16_d4_0
theorem n16_l4 : LevelN true n16_T 4 n16_d4 := n16_l4_0
def n16_x4 := toC16 n16_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len4 : 1 = n16_d4.length := by decide +kernel
def n16_d5_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l5_0 : LevelN true n16_T 5 n16_d5_0 :=
  levelStep_fast (nl := 1) (nx := n16_x4) (hintWords 8 21 [0x42810404da00064b,0x80011]) n16_cfg n16_l4 n16_len4 rfl (by decide +kernel)
def n16_d5 : List (List Nat) := n16_d5_0
theorem n16_l5 : LevelN true n16_T 5 n16_d5 := n16_l5_0
def n16_x5 := toC16 n16_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len5 : 1 = n16_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 6 :=
  lowSearch n16_B n16_l5 (by decide +kernel)

def n19_T : Nat := 0xaf20af20af20af2
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s0 : SliceProp true n19_R n19_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n19_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s1 : SliceProp true n19_R n19_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n19_B n9_B n9_L (by decide +kernel)
def n19_Z : List SliceD := [(0xaaaa,4,[2,3,1],true),(0x3333,3,[0,2,3],false)]
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n19_s0
  · exact n19_s1
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(1,0,2)]),(0,[(1,1,2)])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[],[1,4,5,6,7,9,11],[0,2,3,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,16,32,64,0x80,0x200,0x800]
def n19_QM : List Nat := [1,4,8,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_d4_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4_0 : LevelN true n19_T 4 n19_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x3254]) n19_cfg (LevelN_nil true n19_T 3) rfl rfl (by decide +kernel)
def n19_d4 : List (List Nat) := n19_d4_0
theorem n19_l4 : LevelN true n19_T 4 n19_d4 := n19_l4_0
def n19_x4 := toC16 n19_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len4 : 1 = n19_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 5 :=
  lowSearch n19_B n19_l4 (by decide +kernel)

def n20_T : Nat := 0xacecacecacecacec
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := []
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by simp [n20_Z]
def n20_C : List (Nat × List (Nat × Nat × Nat)) := []
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000,0x8000]
def n20_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x4000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_d3_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3_0 : LevelN true n20_T 3 n20_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n20_cfg (LevelN_nil true n20_T 2) rfl rfl (by decide +kernel)
def n20_d3 : List (List Nat) := n20_d3_0
theorem n20_l3 : LevelN true n20_T 3 n20_d3 := n20_l3_0
def n20_x3 := toC16 n20_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len3 : 1 = n20_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 4 :=
  lowSearch n20_B n20_l3 (by decide +kernel)

def n23_T : Nat := 0x9998999899989998
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n23_B n4_B n4_L (by decide +kernel)
def n23_Z : List SliceD := [(0xf0f,4,[0,1,3],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n23_s0
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[3,4,7,8,11,12,15],[0,1,2,5,6,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [8,16,0x80,0x100,0x800,0x1000,0x8000]
def n23_QM : List Nat := [1,2,4,32,64,0x200,0x400,0x2000,0x4000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_d4_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_0 : LevelN true n23_T 4 n23_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8c0440]) n23_cfg (LevelN_nil true n23_T 3) rfl rfl (by decide +kernel)
def n23_d4 : List (List Nat) := n23_d4_0
theorem n23_l4 : LevelN true n23_T 4 n23_d4 := n23_l4_0
def n23_x4 := toC16 n23_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len4 : 1 = n23_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 5 :=
  lowSearch n23_B n23_l4 (by decide +kernel)

def n25_T : Nat := 0x6a6a6a6a6a6a6a6a
def n25_R : List Nat := [0,1,2]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,8,32,64]
def n25_QM : List Nat := [1,4,16,0x80]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 0 15 4 4 16 0x1111 0xffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d1_0 : List (List Nat) := [[w67,w77]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l1_0 : LevelN true n25_T 1 n25_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n25_cfg (LevelN_nil true n25_T 0) rfl rfl (by decide +kernel)
def n25_d1 : List (List Nat) := n25_d1_0
theorem n25_l1 : LevelN true n25_T 1 n25_d1 := n25_l1_0
def n25_x1 := toC16 n25_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len1 : 1 = n25_d1.length := by decide +kernel
def n25_d2_0 : List (List Nat) := [[w67,w77,w82],[w67,w77],[w25,w67,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l2_0 : LevelN true n25_T 2 n25_d2_0 :=
  levelStep_fast (nl := 1) (nx := n25_x1) (hintWords 2 64 [0]) n25_cfg n25_l1 n25_len1 rfl (by decide +kernel)
def n25_d2 : List (List Nat) := n25_d2_0
theorem n25_l2 : LevelN true n25_T 2 n25_d2 := n25_l2_0
def n25_x2 := toC16 n25_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len2 : 3 = n25_d2.length := by decide +kernel
def n25_d3_0 : List (List Nat) := [[w67,w82,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 :=
  levelStep_fast (nl := 3) (nx := n25_x2) (hintWords 8 21 [0x5458]) n25_cfg n25_l2 n25_len2 rfl (by decide +kernel)
def n25_d3 : List (List Nat) := n25_d3_0
theorem n25_l3 : LevelN true n25_T 3 n25_d3 := n25_l3_0
def n25_x3 := toC16 n25_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len3 : 1 = n25_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 4 :=
  lowSearch n25_B n25_l3 (by decide +kernel)

def n26_T : Nat := 0x8780878087808780
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n26_B n4_B n4_L (by decide +kernel)
def n26_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n26_s0
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[7,8,9,10,15],[0,1,2,3,4,5,6,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [0x80,0x100,0x200,0x400,0x8000]
def n26_QM : List Nat := [1,2,4,8,16,32,64,0x800,0x1000,0x2000,0x4000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d4_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_0 : LevelN true n26_T 4 n26_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x2400]) n26_cfg (LevelN_nil true n26_T 3) rfl rfl (by decide +kernel)
def n26_d4 : List (List Nat) := n26_d4_0
theorem n26_l4 : LevelN true n26_T 4 n26_d4 := n26_l4_0
def n26_x4 := toC16 n26_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len4 : 1 = n26_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 5 :=
  lowSearch n26_B n26_l4 (by decide +kernel)

def n27_T : Nat := 0x8787878087878780
def n27_R : List Nat := [0,1,2,3,4]
def n27_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0xff00ff,5,[0,1,2,4],false) :=
  mkSlice (w := 0) n27_B n26_B n26_L (by decide +kernel)
def n27_Z : List SliceD := [(0xff00ff,5,[0,1,2,4],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n27_s0
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(1,2,3)]),(0,[(3,2,3)])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[7,8,9,10,15,16,17,18,23,24,25,26,31],[0,1,2,3,4,5,6,11,12,13,14,19,20,21,22,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [0x80,0x100,0x200,0x400,0x8000,0x10000,0x20000,0x40000,0x800000,0x1000000,0x2000000,0x4000000,0x80000000]
def n27_QM : List Nat := [1,2,4,8,16,32,64,0x800,0x1000,0x2000,0x4000,0x80000,0x100000,0x200000,0x400000,0x8000000,0x10000000,0x20000000,0x40000000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 6 6 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d5_0 : List (List Nat) := [[w67,w82,w97,w118,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l5_0 : LevelN true n27_T 5 n27_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x924d84b400]) n27_cfg (LevelN_nil true n27_T 4) rfl rfl (by decide +kernel)
def n27_d5 : List (List Nat) := n27_d5_0
theorem n27_l5 : LevelN true n27_T 5 n27_d5 := n27_l5_0
def n27_x5 := toC16 n27_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len5 : 1 = n27_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 6 :=
  lowSearch n27_B n27_l5 (by decide +kernel)

def n28_T : Nat := 0xbcbcbcbcbcbcbcbc
def n28_R : List Nat := [0,1,2]
def n28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := []
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by simp [n28_Z]
def n28_C : List (Nat × List (Nat × Nat × Nat)) := []
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [4,8,16,32,0x80]
def n28_QM : List Nat := [1,2,64]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 0 0 7 5 3 8 0x1249 0x7fff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d1_0 : List (List Nat) := [[w41,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l1_0 : LevelN true n28_T 1 n28_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n28_cfg (LevelN_nil true n28_T 0) rfl rfl (by decide +kernel)
def n28_d1 : List (List Nat) := n28_d1_0
theorem n28_l1 : LevelN true n28_T 1 n28_d1 := n28_l1_0
def n28_x1 := toC16 n28_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len1 : 1 = n28_d1.length := by decide +kernel
def n28_d2_0 : List (List Nat) := [[w53,w82,w97],[w40,w82,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l2_0 : LevelN true n28_T 2 n28_d2_0 :=
  levelStep_fast (nl := 1) (nx := n28_x1) (hintWords 2 64 [1]) n28_cfg n28_l1 n28_len1 rfl (by decide +kernel)
def n28_d2 : List (List Nat) := n28_d2_0
theorem n28_l2 : LevelN true n28_T 2 n28_d2 := n28_l2_0
def n28_x2 := toC16 n28_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len2 : 2 = n28_d2.length := by decide +kernel
def n28_d3_0 : List (List Nat) := [[w67,w82,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3_0 : LevelN true n28_T 3 n28_d3_0 :=
  levelStep_fast (nl := 2) (nx := n28_x2) (hintWords 4 32 [0xe4]) n28_cfg n28_l2 n28_len2 rfl (by decide +kernel)
def n28_d3 : List (List Nat) := n28_d3_0
theorem n28_l3 : LevelN true n28_T 3 n28_d3 := n28_l3_0
def n28_x3 := toC16 n28_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len3 : 1 = n28_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 4 :=
  lowSearch n28_B n28_l3 (by decide +kernel)

def n29_T : Nat := 0xbebebebebebebebe
def n29_R : List Nat := [0,1,2]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := []
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by simp [n29_Z]
def n29_C : List (Nat × List (Nat × Nat × Nat)) := []
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,4,8,16,32,0x80]
def n29_QM : List Nat := [1,64]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 0 0 3 6 2 4 0x555 0xfff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_d1_0 : List (List Nat) := [[w40,w113]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l1_0 : LevelN true n29_T 1 n29_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n29_cfg (LevelN_nil true n29_T 0) rfl rfl (by decide +kernel)
def n29_d1 : List (List Nat) := n29_d1_0
theorem n29_l1 : LevelN true n29_T 1 n29_d1 := n29_l1_0
def n29_x1 := toC16 n29_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len1 : 1 = n29_d1.length := by decide +kernel
def n29_d2_0 : List (List Nat) := [[w67,w82,w113],[w40,w67,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l2_0 : LevelN true n29_T 2 n29_d2_0 :=
  levelStep_fast (nl := 1) (nx := n29_x1) (hintWords 2 64 [0]) n29_cfg n29_l1 n29_len1 rfl (by decide +kernel)
def n29_d2 : List (List Nat) := n29_d2_0
theorem n29_l2 : LevelN true n29_T 2 n29_d2 := n29_l2_0
def n29_x2 := toC16 n29_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len2 : 2 = n29_d2.length := by decide +kernel
def n29_d3_0 : List (List Nat) := [[w67,w82,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_0 : LevelN true n29_T 3 n29_d3_0 :=
  levelStep_fast (nl := 2) (nx := n29_x2) (hintWords 4 32 [0xc6]) n29_cfg n29_l2 n29_len2 rfl (by decide +kernel)
def n29_d3 : List (List Nat) := n29_d3_0
theorem n29_l3 : LevelN true n29_T 3 n29_d3 := n29_l3_0
def n29_x3 := toC16 n29_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len3 : 1 = n29_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 4 :=
  lowSearch n29_B n29_l3 (by decide +kernel)

def n30_T : Nat := 0xef60ef60ef60ef6
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n30_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s1 : SliceProp true n30_R n30_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n30_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s2 : SliceProp true n30_R n30_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n30_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s3 : SliceProp true n30_R n30_T (0xcccc,4,[2,3,0],true) :=
  mkSlice (w := 2) n30_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s4 : SliceProp true n30_R n30_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n30_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s5 : SliceProp true n30_R n30_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n30_B n29_B n29_L (by decide +kernel)
def n30_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0xaaaa,4,[2,3,1],true),(0x3333,3,[0,2,3],false),(0xcccc,4,[2,3,0],true),(0xf0f,4,[3,0,1],false),(0xff,4,[2,0,1],false)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n30_s0
  · exact n30_s1
  · exact n30_s2
  · exact n30_s3
  · exact n30_s4
  · exact n30_s5
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,2)]),(2,[]),(4,[]),(3,[]),(5,[]),(1,[(1,0,2),(3,1,3)]),(1,[(1,1,2)]),(5,[(1,0,2)]),(3,[(3,0,2)]),(5,[(3,0,1)]),(4,[(3,0,1)])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[],[0]],[1,2,4,5,6,7,9,10,11],[0,3,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,4,16,32,64,0x80,0x200,0x400,0x800]
def n30_QM : List Nat := [1,8,0x100,0x1000,0x2000,0x4000,0x8000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 13 13 127 9 7 128 0x102040810204081 0x7fffffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_d3_0 : List (List Nat) := [[w15,w67,w82,w97],[w23,w82,w102,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3_0 : LevelN true n30_T 3 n30_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [7]) n30_cfg (LevelN_nil true n30_T 2) rfl rfl (by decide +kernel)
def n30_d3 : List (List Nat) := n30_d3_0
theorem n30_l3 : LevelN true n30_T 3 n30_d3 := n30_l3_0
def n30_x3 := toC16 n30_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len3 : 2 = n30_d3.length := by decide +kernel
def n30_d4_0 : List (List Nat) := [[w67,w82,w97,w106,w118],[w67,w82,w97,w118,w126],[w9,w67,w97,w116,w118],[w67,w82,w97,w118,w120],[w23,w78,w82,w97,w118],[w23,w82,w97,w118,w120],[w9,w25,w67,w97,w118],[w67,w82,w97,w101,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4_0 : LevelN true n30_T 4 n30_d4_0 :=
  levelStep_fast (nl := 2) (nx := n30_x3) (hintWords 32 12 [0x9201434c218022,0x200]) n30_cfg n30_l3 n30_len3 rfl (by decide +kernel)
def n30_d4 : List (List Nat) := n30_d4_0
theorem n30_l4 : LevelN true n30_T 4 n30_d4 := n30_l4_0
def n30_x4 := toC16 n30_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len4 : 8 = n30_d4.length := by decide +kernel
def n30_d5_0 : List (List Nat) := [[w53,w67,w82,w97,w118],[w67,w97,w116,w118],[w23,w67,w82,w97,w118],[w23,w82,w97,w118],[w9,w67,w82,w97,w118],[w67,w82,w97,w118,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5_0 : LevelN true n30_T 5 n30_d5_0 :=
  levelStep_fast (nl := 8) (nx := n30_x4) (hintWords 32 12 [0x305c1205a118421,0x208832840108061,0x289e2488a228884,0x294a529484210a4,0x306010046128421,0x4010002100401,0x80008854121001,0xda96a2108a22c32,0x8c25084242108a,0x84210040009034,0x200200908c64de0,0x218862108519464,4]) n30_cfg n30_l4 n30_len4 rfl (by decide +kernel)
def n30_d5 : List (List Nat) := n30_d5_0
theorem n30_l5 : LevelN true n30_T 5 n30_d5 := n30_l5_0
def n30_x5 := toC16 n30_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len5 : 6 = n30_d5.length := by decide +kernel
def n30_d6_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6_0 : LevelN true n30_T 6 n30_d6_0 :=
  levelStep_fast (nl := 6) (nx := n30_x5) (hintWords 32 12 [0x18107d0040140d,0x2dca62daae29011,0x31244]) n30_cfg n30_l5 n30_len5 rfl (by decide +kernel)
def n30_d6 : List (List Nat) := n30_d6_0
theorem n30_l6 : LevelN true n30_T 6 n30_d6 := n30_l6_0
def n30_x6 := toC16 n30_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len6 : 1 = n30_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 7 :=
  lowSearch n30_B n30_l6 (by decide +kernel)

def n31_T : Nat := 0x8ff88ff88ff88ff8
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n31_B n29_B n29_L (by decide +kernel)
def n31_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n31_s0
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[3,4,5,6,7,8,9,10,11,15],[0,1,2,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x8000]
def n31_QM : List Nat := [1,2,4,0x1000,0x2000,0x4000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d4_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4_0 : LevelN true n31_T 4 n31_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n31_cfg (LevelN_nil true n31_T 3) rfl rfl (by decide +kernel)
def n31_d4 : List (List Nat) := n31_d4_0
theorem n31_l4 : LevelN true n31_T 4 n31_d4 := n31_l4_0
def n31_x4 := toC16 n31_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len4 : 1 = n31_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 5 :=
  lowSearch n31_B n31_l4 (by decide +kernel)

def n32_T : Nat := 0xeeef6660eeef666
def n32_R : List Nat := [0,1,2,3,4]
def n32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0xaaaaaaaa,5,[2,3,4,1],true) :=
  mkSlice (w := 1) n32_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s1 : SliceProp true n32_R n32_T (0xcccccccc,5,[2,3,4,0],true) :=
  mkSlice (w := 2) n32_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s2 : SliceProp true n32_R n32_T (0xf000f,4,[4,0,1],false) :=
  mkSlice (w := 0) n32_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s3 : SliceProp true n32_R n32_T (0xf0f0f0f0,7,[0,1,3,4],false) :=
  mkSlice (w := 4) n32_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s4 : SliceProp true n32_R n32_T (0xffff,5,[2,3,0,1],false) :=
  mkSlice (w := 0) n32_B n31_B n31_L (by decide +kernel)
def n32_Z : List SliceD := [(0xaaaaaaaa,5,[2,3,4,1],true),(0xcccccccc,5,[2,3,4,0],true),(0xf000f,4,[4,0,1],false),(0xf0f0f0f0,7,[0,1,3,4],false),(0xffff,5,[2,3,0,1],false)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n32_s0
  · exact n32_s1
  · exact n32_s2
  · exact n32_s3
  · exact n32_s4
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(0,0,1)]),(3,[(2,0,2)]),(4,[]),(3,[(2,0,3)]),(3,[(2,1,2)]),(3,[(2,1,3)]),(3,[(1,2,3)])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[1,2,5,6,9,10,12,13,14,15,17,18,19,21,22,23,25,26,27],[0,3,4,7,8,11,16,20,24,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [2,4,32,64,0x200,0x400,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000]
def n32_QM : List Nat := [1,8,16,0x80,0x100,0x800,0x10000,0x100000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 11 11 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d7_0 : List (List Nat) := [[w67,w82,w97,w118,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_0 : LevelN true n32_T 7 n32_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x706050203020104,0x3332191618121312,0x62a2623232322]) n32_cfg (LevelN_nil true n32_T 6) rfl rfl (by decide +kernel)
def n32_d7 : List (List Nat) := n32_d7_0
theorem n32_l7 : LevelN true n32_T 7 n32_d7 := n32_l7_0
def n32_x7 := toC16 n32_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len7 : 1 = n32_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 8 :=
  lowSearch n32_B n32_l7 (by decide +kernel)

def n33_T : Nat := 0x2ac02ac02ac02ac0
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n33_B n14_B n14_L (by decide +kernel)
def n33_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n33_s0
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [64,0x80,0x200,0x800,0x2000]
def n33_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d4_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4_0 : LevelN true n33_T 4 n33_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n33_cfg (LevelN_nil true n33_T 3) rfl rfl (by decide +kernel)
def n33_d4 : List (List Nat) := n33_d4_0
theorem n33_l4 : LevelN true n33_T 4 n33_d4 := n33_l4_0
def n33_x4 := toC16 n33_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len4 : 1 = n33_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 5 :=
  lowSearch n33_B n33_l4 (by decide +kernel)

def n34_T : Nat := 0x8782878287828782
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n34_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s1 : SliceProp true n34_R n34_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n34_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s2 : SliceProp true n34_R n34_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n34_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s3 : SliceProp true n34_R n34_T (0xff00,4,[2,0,1],true) :=
  mkSlice (w := 8) n34_B n25_B n25_L (by decide +kernel)
def n34_Z : List SliceD := [(0xcccc,4,[0,2,3],false),(0xf0f,3,[3,0,1],false),(0xff,4,[0,1,2],false),(0xff00,4,[2,0,1],true)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n34_s0
  · exact n34_s1
  · exact n34_s2
  · exact n34_s3
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[(0,1,2)]),(2,[(0,0,1)]),(2,[(2,0,2),(0,0,1)]),(3,[]),(2,[]),(2,[(2,0,2)])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[[]],[1,7,8,9,10,15],[0,2,3,4,5,6,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [2,0x80,0x100,0x200,0x400,0x8000]
def n34_QM : List Nat := [1,4,8,16,32,64,0x800,0x1000,0x2000,0x4000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 8 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d3_0 : List (List Nat) := [[w53,w97,w113,w118],[w23,w53,w97,w118],[w67,w79,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3_0 : LevelN true n34_T 3 n34_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x112]) n34_cfg (LevelN_nil true n34_T 2) rfl rfl (by decide +kernel)
def n34_d3 : List (List Nat) := n34_d3_0
theorem n34_l3 : LevelN true n34_T 3 n34_d3 := n34_l3_0
def n34_x3 := toC16 n34_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len3 : 3 = n34_d3.length := by decide +kernel
def n34_d4_0 : List (List Nat) := [[w53,w67,w97,w118],[w67,w82,w97,w113,w118],[w23,w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4_0 : LevelN true n34_T 4 n34_d4_0 :=
  levelStep_fast (nl := 3) (nx := n34_x3) (hintWords 16 16 [0xa83232222983200,0x796565]) n34_cfg n34_l3 n34_len3 rfl (by decide +kernel)
def n34_d4 : List (List Nat) := n34_d4_0
theorem n34_l4 : LevelN true n34_T 4 n34_d4 := n34_l4_0
def n34_x4 := toC16 n34_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len4 : 3 = n34_d4.length := by decide +kernel
def n34_d5_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l5_0 : LevelN true n34_T 5 n34_d5_0 :=
  levelStep_fast (nl := 3) (nx := n34_x4) (hintWords 16 16 [0x6555551a91000080,0x65155100001001]) n34_cfg n34_l4 n34_len4 rfl (by decide +kernel)
def n34_d5 : List (List Nat) := n34_d5_0
theorem n34_l5 : LevelN true n34_T 5 n34_d5 := n34_l5_0
def n34_x5 := toC16 n34_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len5 : 1 = n34_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 6 :=
  lowSearch n34_B n34_l5 (by decide +kernel)

def n37_T : Nat := 0xa8aca8aca8aca8ac
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
def n37_Z : List SliceD := []
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by simp [n37_Z]
def n37_C : List (Nat × List (Nat × Nat × Nat)) := []
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [4,8,32,0x80,0x800,0x2000,0x8000]
def n37_QM : List Nat := [1,2,16,64,0x100,0x200,0x400,0x1000,0x4000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d3_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3_0 : LevelN true n37_T 3 n37_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n37_cfg (LevelN_nil true n37_T 2) rfl rfl (by decide +kernel)
def n37_d3 : List (List Nat) := n37_d3_0
theorem n37_l3 : LevelN true n37_T 3 n37_d3 := n37_l3_0
def n37_x3 := toC16 n37_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len3 : 1 = n37_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 4 :=
  lowSearch n37_B n37_l3 (by decide +kernel)

def n38_T : Nat := 0xef20ef20ef20ef2
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n38_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s1 : SliceProp true n38_R n38_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n38_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s2 : SliceProp true n38_R n38_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n38_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s3 : SliceProp true n38_R n38_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n38_B n15_B n15_L (by decide +kernel)
def n38_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,3,1],true),(0x3333,3,[0,2,3],false),(0xf0f,3,[3,0,1],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n38_s0
  · exact n38_s1
  · exact n38_s2
  · exact n38_s3
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(1,[(1,0,2)]),(0,[(1,0,1)]),(0,[(1,0,1),(0,2,3)]),(1,[(1,0,2),(3,1,3)]),(1,[(1,1,2)]),(0,[(3,0,2)])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[]],[1,4,5,6,7,9,10,11],[0,2,3,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,16,32,64,0x80,0x200,0x400,0x800]
def n38_QM : List Nat := [1,4,8,0x100,0x1000,0x2000,0x4000,0x8000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d3_0 : List (List Nat) := [[w67,w82,w97,w114],[w19,w67,w82,w97],[w67,w97,w114,w116],[w19,w67,w97,w116]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3_0 : LevelN true n38_T 3 n38_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xfbe]) n38_cfg (LevelN_nil true n38_T 2) rfl rfl (by decide +kernel)
def n38_d3 : List (List Nat) := n38_d3_0
theorem n38_l3 : LevelN true n38_T 3 n38_d3 := n38_l3_0
def n38_x3 := toC16 n38_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len3 : 4 = n38_d3.length := by decide +kernel
def n38_d4_0 : List (List Nat) := [[w67,w82,w97,w116,w118],[w67,w97,w116,w118],[w25,w67,w97,w118],[w67,w82,w97,w118,w131],[w39,w67,w82,w97,w118],[w67,w82,w97,w118,w135],[w27,w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_0 : LevelN true n38_T 4 n38_d4_0 :=
  levelStep_fast (nl := 4) (nx := n38_x3) (hintWords 16 16 [0xdc005411ba03254,0x9811100]) n38_cfg n38_l3 n38_len3 rfl (by decide +kernel)
def n38_d4 : List (List Nat) := n38_d4_0
theorem n38_l4 : LevelN true n38_T 4 n38_d4 := n38_l4_0
def n38_x4 := toC16 n38_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len4 : 7 = n38_d4.length := by decide +kernel
def n38_d5_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_0 : LevelN true n38_T 5 n38_d5_0 :=
  levelStep_fast (nl := 7) (nx := n38_x4) (hintWords 32 12 [0x8c421040310840,0x6802c02d4010842,0x201785c0]) n38_cfg n38_l4 n38_len4 rfl (by decide +kernel)
def n38_d5 : List (List Nat) := n38_d5_0
theorem n38_l5 : LevelN true n38_T 5 n38_d5 := n38_l5_0
def n38_x5 := toC16 n38_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len5 : 1 = n38_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 6 :=
  lowSearch n38_B n38_l5 (by decide +kernel)

def n39_T : Nat := 0xef00ef00ef00ef0
def n39_R : List Nat := [0,1,2,3]
def n39_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n39_B n14_B n14_L (by decide +kernel)
def n39_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n39_s0
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[4,5,6,7,9,10,11],[0,1,2,3,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [16,32,64,0x80,0x200,0x400,0x800]
def n39_QM : List Nat := [1,2,4,8,0x100,0x1000,0x2000,0x4000,0x8000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d4_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l4_0 : LevelN true n39_T 4 n39_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n39_cfg (LevelN_nil true n39_T 3) rfl rfl (by decide +kernel)
def n39_d4 : List (List Nat) := n39_d4_0
theorem n39_l4 : LevelN true n39_T 4 n39_d4 := n39_l4_0
def n39_x4 := toC16 n39_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len4 : 1 = n39_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 5 :=
  lowSearch n39_B n39_l4 (by decide +kernel)

def n40_T : Nat := 0x88b888b888b888b8
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n40_B n9_B n9_L (by decide +kernel)
def n40_Z : List SliceD := [(0xf0f0,3,[3,1,0],true)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n40_s0
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [8,16,32,0x80,0x800,0x8000]
def n40_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d3_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3_0 : LevelN true n40_T 3 n40_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n40_cfg (LevelN_nil true n40_T 2) rfl rfl (by decide +kernel)
def n40_d3 : List (List Nat) := n40_d3_0
theorem n40_l3 : LevelN true n40_T 3 n40_d3 := n40_l3_0
def n40_x3 := toC16 n40_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len3 : 1 = n40_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 4 :=
  lowSearch n40_B n40_l3 (by decide +kernel)

def n41_T : Nat := 0xeeef0220eeef022
def n41_R : List Nat := [0,1,2,3,4]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,8,12),(3,1,9),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n41_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s1 : SliceProp true n41_R n41_T (0xaaaaaaaa,6,[3,2,4,1],true) :=
  mkSlice (w := 1) n41_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s2 : SliceProp true n41_R n41_T (0x33333333,6,[0,2,3,4],false) :=
  mkSlice (w := 0) n41_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s3 : SliceProp true n41_R n41_T (0x44444444,4,[4,2,3],false) :=
  mkSlice (w := 2) n41_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s4 : SliceProp true n41_R n41_T (0xf0f0f0f0,6,[0,1,3,4],false) :=
  mkSlice (w := 4) n41_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s5 : SliceProp true n41_R n41_T (0xf000f,3,[4,0,1],false) :=
  mkSlice (w := 0) n41_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s6 : SliceProp true n41_R n41_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n41_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s7 : SliceProp true n41_R n41_T (0xffff,4,[2,3,0,1],false) :=
  mkSlice (w := 0) n41_B n40_B n40_L (by decide +kernel)
def n41_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,6,[3,2,4,1],true),(0x33333333,6,[0,2,3,4],false),(0x44444444,4,[4,2,3],false),(0xf0f0f0f0,6,[0,1,3,4],false),(0xf000f,3,[4,0,1],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff,4,[2,3,0,1],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n41_s0
  · exact n41_s1
  · exact n41_s2
  · exact n41_s3
  · exact n41_s4
  · exact n41_s5
  · exact n41_s6
  · exact n41_s7
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(5,[]),(3,[]),(7,[]),(6,[]),(4,[]),(1,[]),(2,[]),(0,[(0,1,2)]),(3,[(0,1,2)]),(1,[(0,0,1)]),(2,[(0,1,2)]),(6,[(2,0,2)]),(0,[(0,1,2),(1,0,4)]),(6,[(1,1,2)]),(1,[(2,0,2),(0,0,1)]),(2,[(2,2,3),(0,1,2)]),(1,[(0,0,2)]),(2,[(0,2,3)]),(1,[(2,0,2)]),(2,[(2,2,3)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[]],[1,5,12,13,14,15,17,18,19,21,22,23,25,26,27],[0,2,3,4,6,7,8,9,10,11,16,20,24,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,32,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000]
def n41_QM : List Nat := [1,4,8,16,64,0x80,0x100,0x200,0x400,0x800,0x10000,0x100000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 21 21 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d5_0 : List (List Nat) := [[w24,w82,w87,w118,w137],[w67,w87,w115,w118,w137],[w67,w82,w87,w118,w137,w145],[w33,w67,w82,w87,w118,w137],[w4,w67,w82,w87,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_0 : LevelN true n41_T 5 n41_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [0x842c085010a109,0x8521685290842c,0x8421204810b82e,0x84210a52142021,0x430804210c1e4]) n41_cfg (LevelN_nil true n41_T 4) rfl rfl (by decide +kernel)
def n41_d5 : List (List Nat) := n41_d5_0
theorem n41_l5 : LevelN true n41_T 5 n41_d5 := n41_l5_0
def n41_x5 := toC16 n41_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len5 : 5 = n41_d5.length := by decide +kernel
def n41_d6_0 : List (List Nat) := [[w67,w82,w87,w118,w137],[w67,w82,w97,w117,w118,w137],[w4,w67,w82,w97,w118,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_0 : LevelN true n41_T 6 n41_d6_0 :=
  levelStep_fast (nl := 5) (nx := n41_x5) (hintWords 32 12 [0xd50a5052b42928,0x485485202841101,0x4ad21210810ad76,0x210380dc242852b,0x388630187289321,0x1846108c211c863,0x4263042318c23,0x84273842210420,0xc8434a526408c61,0x6108c21]) n41_cfg n41_l5 n41_len5 rfl (by decide +kernel)
def n41_d6 : List (List Nat) := n41_d6_0
theorem n41_l6 : LevelN true n41_T 6 n41_d6 := n41_l6_0
def n41_x6 := toC16 n41_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len6 : 3 = n41_d6.length := by decide +kernel
def n41_d7_0 : List (List Nat) := [[w67,w82,w97,w118,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_0 : LevelN true n41_T 7 n41_d7_0 :=
  levelStep_fast (nl := 3) (nx := n41_x6) (hintWords 32 12 [0x200a02804701840,0x21c45114c0300c0,0x29484a944711c44,0x25c96294a5]) n41_cfg n41_l6 n41_len6 rfl (by decide +kernel)
def n41_d7 : List (List Nat) := n41_d7_0
theorem n41_l7 : LevelN true n41_T 7 n41_d7 := n41_l7_0
def n41_x7 := toC16 n41_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len7 : 1 = n41_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 8 :=
  lowSearch n41_B n41_l7 (by decide +kernel)

def n43_T : Nat := 0xaaaf2220aaaf222
def n43_R : List Nat := [0,1,2,3,4]
def n43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,8,12),(3,4,12),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n43_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s1 : SliceProp true n43_R n43_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n43_B n33_B n33_L (by decide +kernel)
def n43_Z : List SliceD := [(0x33333333,4,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n43_s0
  · exact n43_s1
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,1,2)]),(1,[(2,1,2)]),(1,[(3,1,2)])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[],[1,5,9,12,13,14,15,17,19,21,23,25,27],[0,2,3,4,6,7,8,10,11,16,18,20,22,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [2,32,0x200,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x2000000,0x8000000]
def n43_QM : List Nat := [1,4,8,16,64,0x80,0x100,0x400,0x800,0x10000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n43_C16 := toC16 n43_t.cuts
def n43_K16 := toC16 (n43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 5 5 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n43_PM n43_QM n43_C16 n43_K16 := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_d5_0 : List (List Nat) := [[w67,w82,w97,w118,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l5_0 : LevelN true n43_T 5 n43_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4692048]) n43_cfg (LevelN_nil true n43_T 4) rfl rfl (by decide +kernel)
def n43_d5 : List (List Nat) := n43_d5_0
theorem n43_l5 : LevelN true n43_T 5 n43_d5 := n43_l5_0
def n43_x5 := toC16 n43_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len5 : 1 = n43_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 6 :=
  lowSearch n43_B n43_l5 (by decide +kernel)

def n45_T : Nat := 0xaea0aea0aea0aea
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
def n45_Z : List SliceD := []
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by simp [n45_Z]
def n45_C : List (Nat × List (Nat × Nat × Nat)) := []
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [2,8,32,64,0x80,0x200,0x800]
def n45_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_d3_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l3_0 : LevelN true n45_T 3 n45_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n45_cfg (LevelN_nil true n45_T 2) rfl rfl (by decide +kernel)
def n45_d3 : List (List Nat) := n45_d3_0
theorem n45_l3 : LevelN true n45_T 3 n45_d3 := n45_l3_0
def n45_x3 := toC16 n45_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len3 : 1 = n45_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 4 :=
  lowSearch n45_B n45_l3 (by decide +kernel)

def n46_T : Nat := 0x8782878087828780
def n46_R : List Nat := [0,1,2,3,4]
def n46_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n46_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s1 : SliceProp true n46_R n46_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n46_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s2 : SliceProp true n46_R n46_T (0xf0f0f0f,4,[3,4,0,1],false) :=
  mkSlice (w := 0) n46_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s3 : SliceProp true n46_R n46_T (0xff00ff,5,[0,1,2,4],false) :=
  mkSlice (w := 0) n46_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s4 : SliceProp true n46_R n46_T (0xff00,4,[2,0,1],true) :=
  mkSlice (w := 8) n46_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s5 : SliceProp true n46_R n46_T (0xffff,5,[0,1,2,3],false) :=
  mkSlice (w := 0) n46_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s6 : SliceProp true n46_R n46_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n46_B n34_B n34_L (by decide +kernel)
def n46_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false),(0xcccc,4,[0,2,3],false),(0xf0f0f0f,4,[3,4,0,1],false),(0xff00ff,5,[0,1,2,4],false),(0xff00,4,[2,0,1],true),(0xffff,5,[0,1,2,3],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n46_s0
  · exact n46_s1
  · exact n46_s2
  · exact n46_s3
  · exact n46_s4
  · exact n46_s5
  · exact n46_s6
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(5,[]),(1,[]),(4,[]),(6,[])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[7,8,9,10,15,17,23,24,25,26,31],[0,1,2,3,4,5,6,11,12,13,14,16,18,19,20,21,22,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [0x80,0x100,0x200,0x400,0x8000,0x20000,0x800000,0x1000000,0x2000000,0x4000000,0x80000000]
def n46_QM : List Nat := [1,2,4,8,16,32,64,0x800,0x1000,0x2000,0x4000,0x10000,0x40000,0x80000,0x100000,0x200000,0x400000,0x8000000,0x10000000,0x20000000,0x40000000]
def n46_C16 := toC16 n46_t.cuts
def n46_K16 := toC16 (n46_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 7 7 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n46_PM n46_QM n46_C16 n46_K16 := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_d6_0 : List (List Nat) := [[w67,w82,w97,w118,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l6_0 : LevelN true n46_T 6 n46_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x69b6c9242412492,0x3048a436e3649224,0x92496c6]) n46_cfg (LevelN_nil true n46_T 5) rfl rfl (by decide +kernel)
def n46_d6 : List (List Nat) := n46_d6_0
theorem n46_l6 : LevelN true n46_T 6 n46_d6 := n46_l6_0
def n46_x6 := toC16 n46_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len6 : 1 = n46_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 7 :=
  lowSearch n46_B n46_l6 (by decide +kernel)

def n47_T : Nat := 0x1a1a1a1a1a1a1a1a
def n47_R : List Nat := [0,1,2]
def n47_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
def n47_Z : List SliceD := []
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by simp [n47_Z]
def n47_C : List (Nat × List (Nat × Nat × Nat)) := []
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [2,8,16]
def n47_QM : List Nat := [1,4,32,64,0x80]
def n47_C16 := toC16 n47_t.cuts
def n47_K16 := toC16 (n47_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 0 0 31 3 5 32 0x421 0x7fff n47_PM n47_QM n47_C16 n47_K16 := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_d1_0 : List (List Nat) := [[w67,w76],[w85,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l1_0 : LevelN true n47_T 1 n47_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n47_cfg (LevelN_nil true n47_T 0) rfl rfl (by decide +kernel)
def n47_d1 : List (List Nat) := n47_d1_0
theorem n47_l1 : LevelN true n47_T 1 n47_d1 := n47_l1_0
def n47_x1 := toC16 n47_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len1 : 2 = n47_d1.length := by decide +kernel
def n47_d2_0 : List (List Nat) := [[w67,w86,w97],[w40,w67,w97],[w67,w77,w97],[w37,w67,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l2_0 : LevelN true n47_T 2 n47_d2_0 :=
  levelStep_fast (nl := 2) (nx := n47_x1) (hintWords 2 64 [2]) n47_cfg n47_l1 n47_len1 rfl (by decide +kernel)
def n47_d2 : List (List Nat) := n47_d2_0
theorem n47_l2 : LevelN true n47_T 2 n47_d2 := n47_l2_0
def n47_x2 := toC16 n47_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len2 : 4 = n47_d2.length := by decide +kernel
def n47_d3_0 : List (List Nat) := [[w67,w82,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l3_0 : LevelN true n47_T 3 n47_d3_0 :=
  levelStep_fast (nl := 4) (nx := n47_x2) (hintWords 4 32 [0xe4]) n47_cfg n47_l2 n47_len2 rfl (by decide +kernel)
def n47_d3 : List (List Nat) := n47_d3_0
theorem n47_l3 : LevelN true n47_T 3 n47_d3 := n47_l3_0
def n47_x3 := toC16 n47_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len3 : 1 = n47_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 4 :=
  lowSearch n47_B n47_l3 (by decide +kernel)

def n48_T : Nat := 0x606060606060606
def n48_R : List Nat := [0,1,2]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
def n48_Z : List SliceD := []
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by simp [n48_Z]
def n48_C : List (Nat × List (Nat × Nat × Nat)) := []
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,4]
def n48_QM : List Nat := [1,8,16,32,64,0x80]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 0 0 63 2 6 64 65 0xfff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d1_0 : List (List Nat) := [[w113,w116],[w23,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l1_0 : LevelN true n48_T 1 n48_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n48_cfg (LevelN_nil true n48_T 0) rfl rfl (by decide +kernel)
def n48_d1 : List (List Nat) := n48_d1_0
theorem n48_l1 : LevelN true n48_T 1 n48_d1 := n48_l1_0
def n48_x1 := toC16 n48_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len1 : 2 = n48_d1.length := by decide +kernel
def n48_d2_0 : List (List Nat) := [[w67,w97,w116],[w23,w82,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l2_0 : LevelN true n48_T 2 n48_d2_0 :=
  levelStep_fast (nl := 2) (nx := n48_x1) (hintWords 2 64 [2]) n48_cfg n48_l1 n48_len1 rfl (by decide +kernel)
def n48_d2 : List (List Nat) := n48_d2_0
theorem n48_l2 : LevelN true n48_T 2 n48_d2 := n48_l2_0
def n48_x2 := toC16 n48_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len2 : 2 = n48_d2.length := by decide +kernel
def n48_d3_0 : List (List Nat) := [[w67,w82,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l3_0 : LevelN true n48_T 3 n48_d3_0 :=
  levelStep_fast (nl := 2) (nx := n48_x2) (hintWords 4 32 [0xc6]) n48_cfg n48_l2 n48_len2 rfl (by decide +kernel)
def n48_d3 : List (List Nat) := n48_d3_0
theorem n48_l3 : LevelN true n48_T 3 n48_d3 := n48_l3_0
def n48_x3 := toC16 n48_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len3 : 1 = n48_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 4 :=
  lowSearch n48_B n48_l3 (by decide +kernel)

def n49_T : Nat := 0x25a025a025a025a
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n49_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s1 : SliceProp true n49_R n49_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n49_B n48_B n48_L (by decide +kernel)
def n49_Z : List SliceD := [(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n49_s0
  · exact n49_s1
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,2)]),(0,[(1,0,1)]),(1,[(2,0,2)]),(0,[(3,0,1),(2,2,3)]),(0,[(3,0,1)]),(0,[(0,1,2),(1,0,3)]),(0,[(0,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(0,[(3,1,2)])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [2,8,16,64,0x200]
def n49_QM : List Nat := [1,4,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 12 12 2047 5 11 2048 0x100200400801 0x7fffffffffffff n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_d3_0 : List (List Nat) := [[w67,w82,w97,w127],[w51,w67,w82,w97],[w67,w82,w97,w107],[w18,w67,w82,w97],[w23,w42,w82,w118],[w67,w82,w104,w118],[w58,w67,w82,w118],[w82,w97,w109,w118],[w24,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l3_0 : LevelN true n49_T 3 n49_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [61]) n49_cfg (LevelN_nil true n49_T 2) rfl rfl (by decide +kernel)
def n49_d3 : List (List Nat) := n49_d3_0
theorem n49_l3 : LevelN true n49_T 3 n49_d3 := n49_l3_0
def n49_x3 := toC16 n49_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len3 : 9 = n49_d3.length := by decide +kernel
def n49_d4_0 : List (List Nat) := [[w54,w67,w82,w97,w118],[w67,w82,w97,w113,w118],[w23,w67,w82,w97,w118],[w42,w67,w82,w97,w118],[w60,w67,w82,w97,w118],[w67,w82,w97,w118,w130],[w9,w67,w82,w97,w118],[w45,w67,w82,w97,w118],[w67,w82,w87,w97,w118],[w67,w82,w97,w118,w135],[w14,w67,w82,w97,w118],[w27,w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l4_0 : LevelN true n49_T 4 n49_d4_0 :=
  levelStep_fast (nl := 9) (nx := n49_x3) (hintWords 32 12 [0x40017b8016b020,0x10200046200601,0x5280829334a21,0x15a820]) n49_cfg n49_l3 n49_len3 rfl (by decide +kernel)
def n49_d4 : List (List Nat) := n49_d4_0
theorem n49_l4 : LevelN true n49_T 4 n49_d4 := n49_l4_0
def n49_x4 := toC16 n49_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len4 : 12 = n49_d4.length := by decide +kernel
def n49_d5_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l5_0 : LevelN true n49_T 5 n49_d5_0 :=
  levelStep_fast (nl := 12) (nx := n49_x4) (hintWords 32 12 [0x8c1ee6b00000020,0x200040000272,0x2f6ad000]) n49_cfg n49_l4 n49_len4 rfl (by decide +kernel)
def n49_d5 : List (List Nat) := n49_d5_0
theorem n49_l5 : LevelN true n49_T 5 n49_d5 := n49_l5_0
def n49_x5 := toC16 n49_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len5 : 1 = n49_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 6 :=
  lowSearch n49_B n49_l5 (by decide +kernel)

def n50_T : Nat := 0xabeeabeeabeeabee
def n50_R : List Nat := [0,1,2,3]
def n50_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n50_B n47_B n47_L (by decide +kernel)
def n50_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n50_s0
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[1,2,3,5,6,7,8,9,11,13,15],[0,4,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [2,4,8,32,64,0x80,0x100,0x200,0x800,0x2000,0x8000]
def n50_QM : List Nat := [1,16,0x400,0x1000,0x4000]
def n50_C16 := toC16 n50_t.cuts
def n50_K16 := toC16 (n50_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 5 5 31 11 5 32 0x4210842108421 0x7fffffffffffff n50_PM n50_QM n50_C16 n50_K16 := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_d4_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4_0 : LevelN true n50_T 4 n50_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n50_cfg (LevelN_nil true n50_T 3) rfl rfl (by decide +kernel)
def n50_d4 : List (List Nat) := n50_d4_0
theorem n50_l4 : LevelN true n50_T 4 n50_d4 := n50_l4_0
def n50_x4 := toC16 n50_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len4 : 1 = n50_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 5 :=
  lowSearch n50_B n50_l4 (by decide +kernel)

def n51_T : Nat := 0xaabeaabeaabeaabe
def n51_R : List Nat := [0,1,2,3]
def n51_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n51_B n48_B n48_L (by decide +kernel)
def n51_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n51_s0
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[],[1,2,3,4,5,7,9,11,13,15],[0,6,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [2,4,8,16,32,0x80,0x200,0x800,0x2000,0x8000]
def n51_QM : List Nat := [1,64,0x100,0x400,0x1000,0x4000]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 5 5 63 10 6 64 0x41041041041041 0xfffffffffffffff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d4_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_0 : LevelN true n51_T 4 n51_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n51_cfg (LevelN_nil true n51_T 3) rfl rfl (by decide +kernel)
def n51_d4 : List (List Nat) := n51_d4_0
theorem n51_l4 : LevelN true n51_T 4 n51_d4 := n51_l4_0
def n51_x4 := toC16 n51_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len4 : 1 = n51_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 5 :=
  lowSearch n51_B n51_l4 (by decide +kernel)

def n52_T : Nat := 0x888fb8f8888fb8f8
def n52_R : List Nat := [0,1,2,3,4]
def n52_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,6,14),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0x55555555,6,[2,1,4,3],false) :=
  mkSlice (w := 0) n52_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s1 : SliceProp true n52_R n52_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n52_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s2 : SliceProp true n52_R n52_T (0x11111111,4,[2,3,4],false) :=
  mkSlice (w := 0) n52_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s3 : SliceProp true n52_R n52_T (0xcccccccc,5,[0,2,4,3],false) :=
  mkSlice (w := 2) n52_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s4 : SliceProp true n52_R n52_T (0xf0f0f0f0,4,[4,3,1,0],true) :=
  mkSlice (w := 4) n52_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s5 : SliceProp true n52_R n52_T (0xff00ff,5,[0,1,2,4],false) :=
  mkSlice (w := 0) n52_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s6 : SliceProp true n52_R n52_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n52_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s7 : SliceProp true n52_R n52_T (0xffff,4,[0,2,1,3],false) :=
  mkSlice (w := 0) n52_B n20_B n20_L (by decide +kernel)
def n52_Z : List SliceD := [(0x55555555,6,[2,1,4,3],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x11111111,4,[2,3,4],false),(0xcccccccc,5,[0,2,4,3],false),(0xf0f0f0f0,4,[4,3,1,0],true),(0xff00ff,5,[0,1,2,4],false),(0xff00ff00,4,[0,1,2,4],false),(0xffff,4,[0,2,1,3],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n52_s0
  · exact n52_s1
  · exact n52_s2
  · exact n52_s3
  · exact n52_s4
  · exact n52_s5
  · exact n52_s6
  · exact n52_s7
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(6,[]),(7,[]),(5,[]),(4,[]),(0,[(2,0,2)]),(2,[]),(0,[]),(5,[(3,0,1)]),(0,[(1,0,3)]),(1,[(1,1,2)]),(3,[(1,1,3)]),(2,[(1,0,1)]),(6,[(2,2,3)]),(0,[(2,0,3)]),(3,[(2,1,3)]),(0,[(0,0,2)]),(0,[(0,0,2),(1,3,4)]),(0,[(1,0,2)]),(0,[(1,0,2),(3,3,4)]),(0,[(2,0,2),(3,0,2)]),(0,[(3,0,2)]),(0,[(1,2,3)]),(3,[(1,2,3)]),(0,[(2,2,3)]),(1,[(3,2,3)]),(2,[(3,1,2)]),(3,[(2,2,3)])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[[]],[3,4,5,6,7,11,12,13,15,16,17,18,19,23,27,31],[0,1,2,8,9,10,14,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [8,16,32,64,0x80,0x800,0x1000,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x800000,0x8000000,0x80000000]
def n52_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x4000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 29 29 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d4_0 : List (List Nat) := [[w40,w82,w97,w132,w137],[w21,w40,w82,w97,w137],[w1,w28,w40,w82,w118],[w1,w31,w67,w82,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l4_0 : LevelN true n52_T 4 n52_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [14]) n52_cfg (LevelN_nil true n52_T 3) rfl rfl (by decide +kernel)
def n52_d4 : List (List Nat) := n52_d4_0
theorem n52_l4 : LevelN true n52_T 4 n52_d4 := n52_l4_0
def n52_x4 := toC16 n52_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len4 : 4 = n52_d4.length := by decide +kernel
def n52_d5_0 : List (List Nat) := [[w40,w82,w97,w118,w135,w137],[w14,w40,w82,w97,w118,w137],[w40,w82,w92,w97,w118,w137],[w40,w82,w97,w118,w137,w148],[w1,w40,w82,w97,w118,w137],[w28,w40,w82,w97,w118,w137],[w40,w82,w97,w118,w137,w149],[w20,w40,w82,w97,w118,w137],[w1,w67,w82,w118,w135,w137],[w5,w67,w82,w97,w118,w137],[w67,w82,w97,w118,w137,w138],[w14,w67,w82,w118,w137,w148]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l5_0 : LevelN true n52_T 5 n52_d5_0 :=
  levelStep_fast (nl := 4) (nx := n52_x4) (hintWords 32 12 [0x209ceffce1f253d]) n52_cfg n52_l4 n52_len4 rfl (by decide +kernel)
def n52_d5_1 : List (List Nat) := [[w1,w14,w67,w82,w118,w137],[w67,w82,w97,w132,w137],[w67,w82,w92,w97,w118,w149],[w21,w67,w82,w97,w137],[w1,w28,w67,w82,w118],[w1,w67,w82,w97,w118,w149],[w1,w20,w67,w82,w97,w118],[w67,w82,w95,w97,w118,w137],[w67,w82,w89,w97,w118,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l5_1 : LevelN true n52_T 5 n52_d5_1 :=
  levelStep_fast (nl := 4) (nx := n52_x4) (hintWords 64 10 [0x7941030dd48e0c3,0x3857d538e0e0145,0x8e385]) n52_cfg n52_l4 n52_len4 rfl (by decide +kernel)
def n52_d5 : List (List Nat) := (n52_d5_0 ++ n52_d5_1)
theorem n52_l5 : LevelN true n52_T 5 n52_d5 := (LevelN_append n52_l5_0 n52_l5_1)
def n52_x5 := toC16 n52_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len5 : 21 = n52_d5.length := by decide +kernel
def n52_d6_0 : List (List Nat) := [[w40,w82,w97,w118,w137],[w67,w82,w97,w118,w135,w137],[w14,w67,w82,w97,w118,w137],[w67,w82,w92,w97,w118,w137],[w67,w82,w97,w118,w137,w148],[w1,w67,w82,w97,w118,w137],[w28,w67,w82,w97,w118,w137],[w67,w82,w97,w118,w137,w149],[w20,w67,w82,w97,w118,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l6_0 : LevelN true n52_T 6 n52_d6_0 :=
  levelStep_fast (nl := 21) (nx := n52_x5) (hintWords 64 10 [0x1000,0x41041040000000,0x79d241041041041,0x2a42632628607c9,0x34c3000821cb09d,0x1420821410821c2,0x9820c40820a5142,0x87081087080082,0x41e3c30a7082084,0x442129a02142090,0xc31c10c31c00df,0xc41030aa0830c6,0x1e04c3ac30c3143,0x1681411411c0140,0x1421051030c3143,0x1c70001c51ac142,0x1440821030c7041,0xb431450e9961185,0x1c30431c3003bee,0x8960c3102083143,0x821e35ed0c50c3,0xac40810821d8600,0x82083085082c2e,0x81087080082102,0x6430820b1085087,0xc21037026da0a4,0x30820af]) n52_cfg n52_l5 n52_len5 rfl (by decide +kernel)
def n52_d6 : List (List Nat) := n52_d6_0
theorem n52_l6 : LevelN true n52_T 6 n52_d6 := n52_l6_0
def n52_x6 := toC16 n52_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len6 : 9 = n52_d6.length := by decide +kernel
def n52_d7_0 : List (List Nat) := [[w67,w82,w97,w118,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l7_0 : LevelN true n52_T 7 n52_d7_0 :=
  levelStep_fast (nl := 9) (nx := n52_x6) (hintWords 64 10 [0x7007740040207,0x47007007007007,0x47047047047047,0x9048e286011f784,0x944]) n52_cfg n52_l6 n52_len6 rfl (by decide +kernel)
def n52_d7 : List (List Nat) := n52_d7_0
theorem n52_l7 : LevelN true n52_T 7 n52_d7 := n52_l7_0
def n52_x7 := toC16 n52_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len7 : 1 = n52_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 8 :=
  lowSearch n52_B n52_l7 (by decide +kernel)

def n53_T : Nat := 0xabccabccabccabcc
def n53_R : List Nat := [0,1,2,3]
def n53_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n53_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s1 : SliceProp true n53_R n53_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n53_B n15_B n15_L (by decide +kernel)
def n53_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n53_s0
  · exact n53_s1
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(3,0,1)]),(0,[(0,1,2)])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[],[2,3,6,7,8,9,11,13,15],[0,1,4,5,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [4,8,64,0x80,0x100,0x200,0x800,0x2000,0x8000]
def n53_QM : List Nat := [1,2,16,32,0x400,0x1000,0x4000]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_d4_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4_0 : LevelN true n53_T 4 n53_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x3854]) n53_cfg (LevelN_nil true n53_T 3) rfl rfl (by decide +kernel)
def n53_d4 : List (List Nat) := n53_d4_0
theorem n53_l4 : LevelN true n53_T 4 n53_d4 := n53_l4_0
def n53_x4 := toC16 n53_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len4 : 1 = n53_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 5 :=
  lowSearch n53_B n53_l4 (by decide +kernel)

def n54_T : Nat := 0xa8bca8bca8bca8bc
def n54_R : List Nat := [0,1,2,3]
def n54_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n54_B n48_B n48_L (by decide +kernel)
def n54_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n54_s0
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[2,3,4,5,7,11,13,15],[0,1,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [4,8,16,32,0x80,0x800,0x2000,0x8000]
def n54_QM : List Nat := [1,2,64,0x100,0x200,0x400,0x1000,0x4000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d4_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_0 : LevelN true n54_T 4 n54_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n54_cfg (LevelN_nil true n54_T 3) rfl rfl (by decide +kernel)
def n54_d4 : List (List Nat) := n54_d4_0
theorem n54_l4 : LevelN true n54_T 4 n54_d4 := n54_l4_0
def n54_x4 := toC16 n54_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len4 : 1 = n54_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 5 :=
  lowSearch n54_B n54_l4 (by decide +kernel)

def n55_T : Nat := 0xa8acbcbca8acbcbc
def n55_R : List Nat := [0,1,2,3,4]
def n55_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,18,26),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s0 : SliceProp true n55_R n55_T (0x55555555,6,[1,3,2,4],false) :=
  mkSlice (w := 0) n55_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s1 : SliceProp true n55_R n55_T (0xff00ff,5,[0,1,4,2],false) :=
  mkSlice (w := 0) n55_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s2 : SliceProp true n55_R n55_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n55_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s3 : SliceProp true n55_R n55_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n55_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s4 : SliceProp true n55_R n55_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n55_B n37_B n37_L (by decide +kernel)
def n55_Z : List SliceD := [(0x55555555,6,[1,3,2,4],false),(0xff00ff,5,[0,1,4,2],false),(0xff00ff00,5,[0,1,2,4],false),(0xff,4,[0,1,2],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n55_Z_ok : ∀ s ∈ n55_Z, SliceProp true n55_R n55_T s := by
  simp only [n55_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n55_s0
  · exact n55_s1
  · exact n55_s2
  · exact n55_s3
  · exact n55_s4
def n55_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[]),(4,[]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)])]
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[],[],[2,3,4,5,7,10,11,12,13,15,18,19,21,23,27,29,31],[0,1,6,8,9,14,16,17,20,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t :=
  mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [4,8,16,32,0x80,0x400,0x800,0x1000,0x2000,0x8000,0x40000,0x80000,0x200000,0x800000,0x8000000,0x20000000,0x80000000]
def n55_QM : List Nat := [1,2,64,0x100,0x200,0x4000,0x10000,0x20000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def n55_C16 := toC16 n55_t.cuts
def n55_K16 := toC16 (n55_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 9 9 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n55_PM n55_QM n55_C16 n55_K16 := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_d6_0 : List (List Nat) := [[w67,w82,w97,w118,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l6_0 : LevelN true n55_T 6 n55_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x4320000011111111,0x4300002087653341,0x20344320000034,0]) n55_cfg (LevelN_nil true n55_T 5) rfl rfl (by decide +kernel)
def n55_d6 : List (List Nat) := n55_d6_0
theorem n55_l6 : LevelN true n55_T 6 n55_d6 := n55_l6_0
def n55_x6 := toC16 n55_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len6 : 1 = n55_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_L : LowN true n55_R n55_T 7 :=
  lowSearch n55_B n55_l6 (by decide +kernel)

def n57_T : Nat := 0xeeff0600eeff06
def n57_R : List Nat := [0,1,2,3,4]
def n57_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_B : baseOK n57_T n57_R n57_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s0 : SliceProp true n57_R n57_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n57_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s1 : SliceProp true n57_R n57_T (0xaaaaaaaa,5,[3,4,1,2],true) :=
  mkSlice (w := 1) n57_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s2 : SliceProp true n57_R n57_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n57_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s3 : SliceProp true n57_R n57_T (0xcccccccc,5,[3,4,0,2],true) :=
  mkSlice (w := 2) n57_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s4 : SliceProp true n57_R n57_T (0xf0f0f0f,7,[0,1,3,4],false) :=
  mkSlice (w := 0) n57_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s5 : SliceProp true n57_R n57_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n57_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s6 : SliceProp true n57_R n57_T (0xff00ff,5,[4,0,1,2],false) :=
  mkSlice (w := 0) n57_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s7 : SliceProp true n57_R n57_T (0xffff,5,[3,0,1,2],false) :=
  mkSlice (w := 0) n57_B n51_B n51_L (by decide +kernel)
def n57_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[3,4,1,2],true),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[3,4,0,2],true),(0xf0f0f0f,7,[0,1,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,5,[4,0,1,2],false),(0xffff,5,[3,0,1,2],false)]
theorem n57_Z_ok : ∀ s ∈ n57_Z, SliceProp true n57_R n57_T s := by
  simp only [n57_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n57_s0
  · exact n57_s1
  · exact n57_s2
  · exact n57_s3
  · exact n57_s4
  · exact n57_s5
  · exact n57_s6
  · exact n57_s7
def n57_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(0,[]),(7,[]),(2,[]),(1,[]),(4,[(1,0,2)]),(4,[(2,0,2)]),(3,[]),(4,[(1,1,2)]),(4,[(2,1,2)]),(5,[]),(4,[]),(4,[(1,2,3)])]
def n57_t : Tabs := (n57_C.map (mkCut true n57_Z),[],[],[1,2,8,9,10,11,12,13,14,15,17,18,19,21,22,23],[0,3,4,5,6,7,16,20,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_tp : TabsP true n57_R n57_T n57_t :=
  mkTabsP (cutsGood n57_Z_ok (by decide +kernel)) (by decide +kernel)
def n57_PM : List Nat := [2,4,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000]
def n57_QM : List Nat := [1,8,16,32,64,0x80,0x10000,0x100000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n57_C16 := toC16 n57_t.cuts
def n57_K16 := toC16 (n57_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_cfg : DagCfg true n57_R n57_T n57_E n57_t 13 13 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n57_PM n57_QM n57_C16 n57_K16 := mkDagCfg n57_B n57_tp (by decide +kernel)
def n57_d7_0 : List (List Nat) := [[w67,w82,w97,w118,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l7_0 : LevelN true n57_T 7 n57_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x4206154041414141,0x2372093870737321,0x20c02bbba20bbba0]) n57_cfg (LevelN_nil true n57_T 6) rfl rfl (by decide +kernel)
def n57_d7 : List (List Nat) := n57_d7_0
theorem n57_l7 : LevelN true n57_T 7 n57_d7 := n57_l7_0
def n57_x7 := toC16 n57_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len7 : 1 = n57_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_L : LowN true n57_R n57_T 8 :=
  lowSearch n57_B n57_l7 (by decide +kernel)

def n59_T : Nat := 0x3e3e3e3e3e3e3e3e
def n59_R : List Nat := [0,1,2]
def n59_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_B : baseOK n59_T n59_R n59_E = true := by decide +kernel
def n59_Z : List SliceD := []
theorem n59_Z_ok : ∀ s ∈ n59_Z, SliceProp true n59_R n59_T s := by simp [n59_Z]
def n59_C : List (Nat × List (Nat × Nat × Nat)) := []
def n59_t : Tabs := (n59_C.map (mkCut true n59_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_tp : TabsP true n59_R n59_T n59_t :=
  mkTabsP (cutsGood n59_Z_ok (by decide +kernel)) (by decide +kernel)
def n59_PM : List Nat := [2,4,8,16,32]
def n59_QM : List Nat := [1,64,0x80]
def n59_C16 := toC16 n59_t.cuts
def n59_K16 := toC16 (n59_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_cfg : DagCfg true n59_R n59_T n59_E n59_t 0 0 7 5 3 8 0x1249 0x7fff n59_PM n59_QM n59_C16 n59_K16 := mkDagCfg n59_B n59_tp (by decide +kernel)
def n59_d1_0 : List (List Nat) := [[w82,w103]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l1_0 : LevelN true n59_T 1 n59_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n59_cfg (LevelN_nil true n59_T 0) rfl rfl (by decide +kernel)
def n59_d1 : List (List Nat) := n59_d1_0
theorem n59_l1 : LevelN true n59_T 1 n59_d1 := n59_l1_0
def n59_x1 := toC16 n59_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len1 : 1 = n59_d1.length := by decide +kernel
def n59_d2_0 : List (List Nat) := [[w82,w86,w97],[w23,w82,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l2_0 : LevelN true n59_T 2 n59_d2_0 :=
  levelStep_fast (nl := 1) (nx := n59_x1) (hintWords 2 64 [1]) n59_cfg n59_l1 n59_len1 rfl (by decide +kernel)
def n59_d2 : List (List Nat) := n59_d2_0
theorem n59_l2 : LevelN true n59_T 2 n59_d2 := n59_l2_0
def n59_x2 := toC16 n59_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len2 : 2 = n59_d2.length := by decide +kernel
def n59_d3_0 : List (List Nat) := [[w67,w82,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l3_0 : LevelN true n59_T 3 n59_d3_0 :=
  levelStep_fast (nl := 2) (nx := n59_x2) (hintWords 4 32 [0x6c]) n59_cfg n59_l2 n59_len2 rfl (by decide +kernel)
def n59_d3 : List (List Nat) := n59_d3_0
theorem n59_l3 : LevelN true n59_T 3 n59_d3 := n59_l3_0
def n59_x3 := toC16 n59_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len3 : 1 = n59_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_L : LowN true n59_R n59_T 4 :=
  lowSearch n59_B n59_l3 (by decide +kernel)

def n60_T : Nat := 0x3eee3eee3eee3eee
def n60_R : List Nat := [0,1,2,3]
def n60_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_B : baseOK n60_T n60_R n60_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s0 : SliceProp true n60_R n60_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n60_B n59_B n59_L (by decide +kernel)
def n60_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n60_Z_ok : ∀ s ∈ n60_Z, SliceProp true n60_R n60_T s := by
  simp only [n60_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n60_s0
def n60_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n60_t : Tabs := (n60_C.map (mkCut true n60_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_tp : TabsP true n60_R n60_T n60_t :=
  mkTabsP (cutsGood n60_Z_ok (by decide +kernel)) (by decide +kernel)
def n60_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n60_QM : List Nat := [1,16,0x100,0x4000,0x8000]
def n60_C16 := toC16 n60_t.cuts
def n60_K16 := toC16 (n60_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_cfg : DagCfg true n60_R n60_T n60_E n60_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n60_PM n60_QM n60_C16 n60_K16 := mkDagCfg n60_B n60_tp (by decide +kernel)
def n60_d4_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l4_0 : LevelN true n60_T 4 n60_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n60_cfg (LevelN_nil true n60_T 3) rfl rfl (by decide +kernel)
def n60_d4 : List (List Nat) := n60_d4_0
theorem n60_l4 : LevelN true n60_T 4 n60_d4 := n60_l4_0
def n60_x4 := toC16 n60_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len4 : 1 = n60_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_L : LowN true n60_R n60_T 5 :=
  lowSearch n60_B n60_l4 (by decide +kernel)

def n65_T : Nat := 0x2828282828282828
def n65_R : List Nat := [0,1,2]
def n65_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_B : baseOK n65_T n65_R n65_E = true := by decide +kernel
def n65_Z : List SliceD := []
theorem n65_Z_ok : ∀ s ∈ n65_Z, SliceProp true n65_R n65_T s := by simp [n65_Z]
def n65_C : List (Nat × List (Nat × Nat × Nat)) := []
def n65_t : Tabs := (n65_C.map (mkCut true n65_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_tp : TabsP true n65_R n65_T n65_t :=
  mkTabsP (cutsGood n65_Z_ok (by decide +kernel)) (by decide +kernel)
def n65_PM : List Nat := [8,32]
def n65_QM : List Nat := [1,2,4,16,64,0x80]
def n65_C16 := toC16 n65_t.cuts
def n65_K16 := toC16 (n65_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_cfg : DagCfg true n65_R n65_T n65_E n65_t 0 0 63 2 6 64 65 0xfff n65_PM n65_QM n65_C16 n65_K16 := mkDagCfg n65_B n65_tp (by decide +kernel)
def n65_d1_0 : List (List Nat) := [[w53,w54],[w23,w34]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l1_0 : LevelN true n65_T 1 n65_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n65_cfg (LevelN_nil true n65_T 0) rfl rfl (by decide +kernel)
def n65_d1 : List (List Nat) := n65_d1_0
theorem n65_l1 : LevelN true n65_T 1 n65_d1 := n65_l1_0
def n65_x1 := toC16 n65_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len1 : 2 = n65_d1.length := by decide +kernel
def n65_d2_0 : List (List Nat) := [[w53,w67,w97],[w23,w67,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l2_0 : LevelN true n65_T 2 n65_d2_0 :=
  levelStep_fast (nl := 2) (nx := n65_x1) (hintWords 2 64 [2]) n65_cfg n65_l1 n65_len1 rfl (by decide +kernel)
def n65_d2 : List (List Nat) := n65_d2_0
theorem n65_l2 : LevelN true n65_T 2 n65_d2 := n65_l2_0
def n65_x2 := toC16 n65_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len2 : 2 = n65_d2.length := by decide +kernel
def n65_d3_0 : List (List Nat) := [[w67,w82,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l3_0 : LevelN true n65_T 3 n65_d3_0 :=
  levelStep_fast (nl := 2) (nx := n65_x2) (hintWords 4 32 [0x6c]) n65_cfg n65_l2 n65_len2 rfl (by decide +kernel)
def n65_d3 : List (List Nat) := n65_d3_0
theorem n65_l3 : LevelN true n65_T 3 n65_d3 := n65_l3_0
def n65_x3 := toC16 n65_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len3 : 1 = n65_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_L : LowN true n65_R n65_T 4 :=
  lowSearch n65_B n65_l3 (by decide +kernel)

def n66_T : Nat := 0xaa20aa20aa20aa2
def n66_R : List Nat := [0,1,2,3]
def n66_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_B : baseOK n66_T n66_R n66_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s0 : SliceProp true n66_R n66_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n66_B n4_B n4_L (by decide +kernel)
def n66_Z : List SliceD := [(0xaaaa,4,[2,3,1],true)]
theorem n66_Z_ok : ∀ s ∈ n66_Z, SliceProp true n66_R n66_T s := by
  simp only [n66_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n66_s0
def n66_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n66_t : Tabs := (n66_C.map (mkCut true n66_Z),[],[],[1,5,7,9,11],[0,2,3,4,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_tp : TabsP true n66_R n66_T n66_t :=
  mkTabsP (cutsGood n66_Z_ok (by decide +kernel)) (by decide +kernel)
def n66_PM : List Nat := [2,32,0x80,0x200,0x800]
def n66_QM : List Nat := [1,4,8,16,64,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n66_C16 := toC16 n66_t.cuts
def n66_K16 := toC16 (n66_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_cfg : DagCfg true n66_R n66_T n66_E n66_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n66_PM n66_QM n66_C16 n66_K16 := mkDagCfg n66_B n66_tp (by decide +kernel)
def n66_d4_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l4_0 : LevelN true n66_T 4 n66_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n66_cfg (LevelN_nil true n66_T 3) rfl rfl (by decide +kernel)
def n66_d4 : List (List Nat) := n66_d4_0
theorem n66_l4 : LevelN true n66_T 4 n66_d4 := n66_l4_0
def n66_x4 := toC16 n66_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len4 : 1 = n66_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_L : LowN true n66_R n66_T 5 :=
  lowSearch n66_B n66_l4 (by decide +kernel)

def n69_T : Nat := 0x2ee62ee62ee62ee6
def n69_R : List Nat := [0,1,2,3]
def n69_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_B : baseOK n69_T n69_R n69_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s0 : SliceProp true n69_R n69_T (0xaaaa,4,[1,2,3],true) :=
  mkSlice (w := 1) n69_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s1 : SliceProp true n69_R n69_T (0xcccc,4,[2,3,0],true) :=
  mkSlice (w := 2) n69_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s2 : SliceProp true n69_R n69_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n69_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s3 : SliceProp true n69_R n69_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n69_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s4 : SliceProp true n69_R n69_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n69_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s5 : SliceProp true n69_R n69_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n69_B n9_B n9_L (by decide +kernel)
def n69_Z : List SliceD := [(0xaaaa,4,[1,2,3],true),(0xcccc,4,[2,3,0],true),(0xf0f,4,[3,0,1],false),(0xf0f0,3,[0,1,3],false),(0xff,4,[2,0,1],false),(0xff00,3,[0,1,2],false)]
theorem n69_Z_ok : ∀ s ∈ n69_Z, SliceProp true n69_R n69_T s := by
  simp only [n69_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n69_s0
  · exact n69_s1
  · exact n69_s2
  · exact n69_s3
  · exact n69_s4
  · exact n69_s5
def n69_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(5,[]),(2,[]),(4,[]),(0,[]),(1,[(3,0,2)]),(1,[(3,1,2)]),(2,[(3,0,1)]),(4,[(0,0,2)]),(0,[(0,0,1)]),(2,[(3,0,2)]),(0,[(2,0,2)]),(2,[(0,0,1)]),(2,[(0,0,2),(2,1,3)]),(2,[(0,0,2)])]
def n69_t : Tabs := (n69_C.map (mkCut true n69_Z),[],[[],[2]],[1,2,5,6,7,9,10,11,13],[0,3,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_tp : TabsP true n69_R n69_T n69_t :=
  mkTabsP (cutsGood n69_Z_ok (by decide +kernel)) (by decide +kernel)
def n69_PM : List Nat := [2,4,32,64,0x80,0x200,0x400,0x800,0x2000]
def n69_QM : List Nat := [1,8,16,0x100,0x1000,0x4000,0x8000]
def n69_C16 := toC16 n69_t.cuts
def n69_K16 := toC16 (n69_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_cfg : DagCfg true n69_R n69_T n69_E n69_t 16 16 127 9 7 128 0x102040810204081 0x7fffffffffffffff n69_PM n69_QM n69_C16 n69_K16 := mkDagCfg n69_B n69_tp (by decide +kernel)
def n69_d3_0 : List (List Nat) := [[w11,w67,w78,w97],[w35,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l3_0 : LevelN true n69_T 3 n69_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [14]) n69_cfg (LevelN_nil true n69_T 2) rfl rfl (by decide +kernel)
def n69_d3 : List (List Nat) := n69_d3_0
theorem n69_l3 : LevelN true n69_T 3 n69_d3 := n69_l3_0
def n69_x3 := toC16 n69_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len3 : 2 = n69_d3.length := by decide +kernel
def n69_d4_0 : List (List Nat) := [[w67,w78,w82,w97,w118],[w9,w67,w77,w82,w118],[w9,w25,w67,w82,w118],[w59,w67,w82,w97,w118],[w11,w61,w67,w82,w97],[w11,w67,w82,w97,w102],[w62,w67,w82,w97,w118],[w67,w81,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l4_0 : LevelN true n69_T 4 n69_d4_0 :=
  levelStep_fast (nl := 2) (nx := n69_x3) (hintWords 32 12 [0x2256864080406,0x3c41]) n69_cfg n69_l3 n69_len3 rfl (by decide +kernel)
def n69_d4 : List (List Nat) := n69_d4_0
theorem n69_l4 : LevelN true n69_T 4 n69_d4 := n69_l4_0
def n69_x4 := toC16 n69_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len4 : 8 = n69_d4.length := by decide +kernel
def n69_d5_0 : List (List Nat) := [[w53,w67,w82,w97,w118],[w9,w67,w82,w97,w118],[w67,w77,w82,w118],[w11,w67,w82,w97,w118],[w11,w67,w82,w97],[w67,w82,w97,w118,w135]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l5_0 : LevelN true n69_T 5 n69_d5_0 :=
  levelStep_fast (nl := 8) (nx := n69_x4) (hintWords 32 12 [0x208441842301400,0x8820000028000,0x108e71086108b02,0x18c631204494444,0x181315240000063,0x100000000318c60,0x208430844016c45,0x588022080001042,0xa88040504c11042,0x17a62c0000162,0x110232843600000,0x1042108c4100437,1]) n69_cfg n69_l4 n69_len4 rfl (by decide +kernel)
def n69_d5 : List (List Nat) := n69_d5_0
theorem n69_l5 : LevelN true n69_T 5 n69_d5 := n69_l5_0
def n69_x5 := toC16 n69_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len5 : 6 = n69_d5.length := by decide +kernel
def n69_d6_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l6_0 : LevelN true n69_T 6 n69_d6_0 :=
  levelStep_fast (nl := 6) (nx := n69_x5) (hintWords 32 12 [0x244a41dca328010,0x5260c101ac8243,0x20ea3]) n69_cfg n69_l5 n69_len5 rfl (by decide +kernel)
def n69_d6 : List (List Nat) := n69_d6_0
theorem n69_l6 : LevelN true n69_T 6 n69_d6 := n69_l6_0
def n69_x6 := toC16 n69_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len6 : 1 = n69_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_L : LowN true n69_R n69_T 7 :=
  lowSearch n69_B n69_l6 (by decide +kernel)

def n73_T : Nat := 0x2ee22ee22ee22ee2
def n73_R : List Nat := [0,1,2,3]
def n73_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_B : baseOK n73_T n73_R n73_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s0 : SliceProp true n73_R n73_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n73_B n65_B n65_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s1 : SliceProp true n73_R n73_T (0xaaaa,4,[1,2,3],true) :=
  mkSlice (w := 1) n73_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s2 : SliceProp true n73_R n73_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n73_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s3 : SliceProp true n73_R n73_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n73_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s4 : SliceProp true n73_R n73_T (0xff,3,[2,0,1],false) :=
  mkSlice (w := 0) n73_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s5 : SliceProp true n73_R n73_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n73_B n9_B n9_L (by decide +kernel)
def n73_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],true),(0xf0f,3,[3,0,1],false),(0xf0f0,3,[0,1,3],false),(0xff,3,[2,0,1],false),(0xff00,3,[0,1,2],false)]
theorem n73_Z_ok : ∀ s ∈ n73_Z, SliceProp true n73_R n73_T s := by
  simp only [n73_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n73_s0
  · exact n73_s1
  · exact n73_s2
  · exact n73_s3
  · exact n73_s4
  · exact n73_s5
def n73_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[]),(1,[(0,0,1)]),(0,[(0,0,1)]),(0,[(0,0,1),(0,0,2)]),(1,[(2,0,2),(0,0,1)]),(1,[(2,0,2)]),(0,[(2,0,2)]),(0,[(2,0,2),(2,0,1)])]
def n73_t : Tabs := (n73_C.map (mkCut true n73_Z),[],[[],[2]],[1,5,6,7,9,10,11,13],[0,2,3,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_tp : TabsP true n73_R n73_T n73_t :=
  mkTabsP (cutsGood n73_Z_ok (by decide +kernel)) (by decide +kernel)
def n73_PM : List Nat := [2,32,64,0x80,0x200,0x400,0x800,0x2000]
def n73_QM : List Nat := [1,4,8,16,0x100,0x1000,0x4000,0x8000]
def n73_C16 := toC16 n73_t.cuts
def n73_K16 := toC16 (n73_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_cfg : DagCfg true n73_R n73_T n73_E n73_t 13 13 255 8 8 256 0x101010101010101 0xffffffffffffffff n73_PM n73_QM n73_C16 n73_K16 := mkDagCfg n73_B n73_tp (by decide +kernel)
def n73_d3_0 : List (List Nat) := [[w67,w77,w80,w82],[w11,w67,w77,w82],[w11,w25,w67,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l3_0 : LevelN true n73_T 3 n73_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0xc98]) n73_cfg (LevelN_nil true n73_T 2) rfl rfl (by decide +kernel)
def n73_d3 : List (List Nat) := n73_d3_0
theorem n73_l3 : LevelN true n73_T 3 n73_d3 := n73_l3_0
def n73_x3 := toC16 n73_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len3 : 3 = n73_d3.length := by decide +kernel
def n73_d4_0 : List (List Nat) := [[w67,w77,w82,w118],[w11,w67,w82,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_0 : LevelN true n73_T 4 n73_d4_0 :=
  levelStep_fast (nl := 3) (nx := n73_x3) (hintWords 16 16 [0xfeba3344ed217611]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4 : List (List Nat) := n73_d4_0
theorem n73_l4 : LevelN true n73_T 4 n73_d4 := n73_l4_0
def n73_x4 := toC16 n73_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len4 : 2 = n73_d4.length := by decide +kernel
def n73_d5_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_0 : LevelN true n73_T 5 n73_d5_0 :=
  levelStep_fast (nl := 2) (nx := n73_x4) (hintWords 32 12 [0x20c221040500000,0x211e30c04268464,0x411046e]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5 : List (List Nat) := n73_d5_0
theorem n73_l5 : LevelN true n73_T 5 n73_d5 := n73_l5_0
def n73_x5 := toC16 n73_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len5 : 1 = n73_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_L : LowN true n73_R n73_T 6 :=
  lowSearch n73_B n73_l5 (by decide +kernel)

def n74_T : Nat := 0xafafa1a0afafa1a
def n74_R : List Nat := [0,1,2,3,4]
def n74_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_B : baseOK n74_T n74_R n74_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s0 : SliceProp true n74_R n74_T (0x55555555,5,[2,1,3,4],false) :=
  mkSlice (w := 0) n74_B n66_B n66_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s1 : SliceProp true n74_R n74_T (0x22222222,4,[2,3,4],true) :=
  mkSlice (w := 1) n74_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s2 : SliceProp true n74_R n74_T (0x33333333,7,[0,2,3,4],false) :=
  mkSlice (w := 0) n74_B n69_B n69_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s3 : SliceProp true n74_R n74_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n74_B n73_B n73_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s4 : SliceProp true n74_R n74_T (0xf0f0f0f0,5,[3,4,0,1],true) :=
  mkSlice (w := 4) n74_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s5 : SliceProp true n74_R n74_T (0xff00ff,5,[4,0,1,2],false) :=
  mkSlice (w := 0) n74_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s6 : SliceProp true n74_R n74_T (0xffff,5,[3,0,1,2],false) :=
  mkSlice (w := 0) n74_B n53_B n53_L (by decide +kernel)
def n74_Z : List SliceD := [(0x55555555,5,[2,1,3,4],false),(0x22222222,4,[2,3,4],true),(0x33333333,7,[0,2,3,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f0,5,[3,4,0,1],true),(0xff00ff,5,[4,0,1,2],false),(0xffff,5,[3,0,1,2],false)]
theorem n74_Z_ok : ∀ s ∈ n74_Z, SliceProp true n74_R n74_T s := by
  simp only [n74_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n74_s0
  · exact n74_s1
  · exact n74_s2
  · exact n74_s3
  · exact n74_s4
  · exact n74_s5
  · exact n74_s6
def n74_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(5,[]),(6,[]),(1,[]),(3,[]),(2,[]),(2,[(0,1,2)]),(2,[(2,1,2)]),(2,[(0,1,3)]),(2,[(2,1,3)]),(2,[(1,2,3)])]
def n74_t : Tabs := (n74_C.map (mkCut true n74_Z),[],[],[1,3,4,9,11,12,13,14,15,17,19,20,21,22,23,25,27],[0,2,5,6,7,8,10,16,18,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_tp : TabsP true n74_R n74_T n74_t :=
  mkTabsP (cutsGood n74_Z_ok (by decide +kernel)) (by decide +kernel)
def n74_PM : List Nat := [2,8,16,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def n74_QM : List Nat := [1,4,32,64,0x80,0x100,0x400,0x10000,0x40000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n74_C16 := toC16 n74_t.cuts
def n74_K16 := toC16 (n74_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_cfg : DagCfg true n74_R n74_T n74_E n74_t 12 12 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n74_PM n74_QM n74_C16 n74_K16 := mkDagCfg n74_B n74_tp (by decide +kernel)
def n74_d7_0 : List (List Nat) := [[w67,w82,w97,w118,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l7_0 : LevelN true n74_T 7 n74_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x4020404010640540,0x5326455255116430,0x3aa1932881723645,0x32b2]) n74_cfg (LevelN_nil true n74_T 6) rfl rfl (by decide +kernel)
def n74_d7 : List (List Nat) := n74_d7_0
theorem n74_l7 : LevelN true n74_T 7 n74_d7 := n74_l7_0
def n74_x7 := toC16 n74_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len7 : 1 = n74_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_L : LowN true n74_R n74_T 8 :=
  lowSearch n74_B n74_l7 (by decide +kernel)

def n79_T : Nat := 0xff2f2f20ff2f2f2
def n79_R : List Nat := [0,1,2,3,4]
def n79_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,16,24),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_B : baseOK n79_T n79_R n79_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_s0 : SliceProp true n79_R n79_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n79_B n60_B n60_L (by decide +kernel)
def n79_Z : List SliceD := [(0x33333333,5,[0,2,3,4],false)]
theorem n79_Z_ok : ∀ s ∈ n79_Z, SliceProp true n79_R n79_T s := by
  simp only [n79_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n79_s0
def n79_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,2,3)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(2,2,3)]),(0,[(3,2,3)])]
def n79_t : Tabs := (n79_C.map (mkCut true n79_Z),[],[],[1,4,5,6,7,9,12,13,14,15,17,20,21,22,23,24,25,26,27],[0,2,3,8,10,11,16,18,19,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_tp : TabsP true n79_R n79_T n79_t :=
  mkTabsP (cutsGood n79_Z_ok (by decide +kernel)) (by decide +kernel)
def n79_PM : List Nat := [2,16,32,64,0x80,0x200,0x1000,0x2000,0x4000,0x8000,0x20000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000]
def n79_QM : List Nat := [1,4,8,0x100,0x400,0x800,0x10000,0x40000,0x80000,0x10000000,0x20000000,0x40000000,0x80000000]
def n79_C16 := toC16 n79_t.cuts
def n79_K16 := toC16 (n79_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_cfg : DagCfg true n79_R n79_T n79_E n79_t 6 6 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n79_PM n79_QM n79_C16 n79_K16 := mkDagCfg n79_B n79_tp (by decide +kernel)
def n79_d5_0 : List (List Nat) := [[w67,w82,w97,w118,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l5_0 : LevelN true n79_T 5 n79_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x2c2480d0000]) n79_cfg (LevelN_nil true n79_T 4) rfl rfl (by decide +kernel)
def n79_d5 : List (List Nat) := n79_d5_0
theorem n79_l5 : LevelN true n79_T 5 n79_d5 := n79_l5_0
def n79_x5 := toC16 n79_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_len5 : 1 = n79_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_L : LowN true n79_R n79_T 6 :=
  lowSearch n79_B n79_l5 (by decide +kernel)

def n86_T : Nat := 0x28a028a028a028a
def n86_R : List Nat := [0,1,2,3]
def n86_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_B : baseOK n86_T n86_R n86_E = true := by decide +kernel
def n86_Z : List SliceD := []
theorem n86_Z_ok : ∀ s ∈ n86_Z, SliceProp true n86_R n86_T s := by simp [n86_Z]
def n86_C : List (Nat × List (Nat × Nat × Nat)) := []
def n86_t : Tabs := (n86_C.map (mkCut true n86_Z),[],[],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_tp : TabsP true n86_R n86_T n86_t :=
  mkTabsP (cutsGood n86_Z_ok (by decide +kernel)) (by decide +kernel)
def n86_PM : List Nat := [2,8,0x80,0x200]
def n86_QM : List Nat := [1,4,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n86_C16 := toC16 n86_t.cuts
def n86_K16 := toC16 (n86_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_cfg : DagCfg true n86_R n86_T n86_E n86_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n86_PM n86_QM n86_C16 n86_K16 := mkDagCfg n86_B n86_tp (by decide +kernel)
def n86_d3_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_l3_0 : LevelN true n86_T 3 n86_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n86_cfg (LevelN_nil true n86_T 2) rfl rfl (by decide +kernel)
def n86_d3 : List (List Nat) := n86_d3_0
theorem n86_l3 : LevelN true n86_T 3 n86_d3 := n86_l3_0
def n86_x3 := toC16 n86_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_len3 : 1 = n86_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_L : LowN true n86_R n86_T 4 :=
  lowSearch n86_B n86_l3 (by decide +kernel)

def n88_T : Nat := 0xaaecaaecaaecaaec
def n88_R : List Nat := [0,1,2,3]
def n88_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_B : baseOK n88_T n88_R n88_E = true := by decide +kernel
def n88_Z : List SliceD := []
theorem n88_Z_ok : ∀ s ∈ n88_Z, SliceProp true n88_R n88_T s := by simp [n88_Z]
def n88_C : List (Nat × List (Nat × Nat × Nat)) := []
def n88_t : Tabs := (n88_C.map (mkCut true n88_Z),[],[],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_tp : TabsP true n88_R n88_T n88_t :=
  mkTabsP (cutsGood n88_Z_ok (by decide +kernel)) (by decide +kernel)
def n88_PM : List Nat := [4,8,32,64,0x80,0x200,0x800,0x2000,0x8000]
def n88_QM : List Nat := [1,2,16,0x100,0x400,0x1000,0x4000]
def n88_C16 := toC16 n88_t.cuts
def n88_K16 := toC16 (n88_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_cfg : DagCfg true n88_R n88_T n88_E n88_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n88_PM n88_QM n88_C16 n88_K16 := mkDagCfg n88_B n88_tp (by decide +kernel)
def n88_d3_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_l3_0 : LevelN true n88_T 3 n88_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n88_cfg (LevelN_nil true n88_T 2) rfl rfl (by decide +kernel)
def n88_d3 : List (List Nat) := n88_d3_0
theorem n88_l3 : LevelN true n88_T 3 n88_d3 := n88_l3_0
def n88_x3 := toC16 n88_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_len3 : 1 = n88_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_L : LowN true n88_R n88_T 4 :=
  lowSearch n88_B n88_l3 (by decide +kernel)

def n90_T : Nat := 0xaafcaafcaafcaafc
def n90_R : List Nat := [0,1,2,3]
def n90_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_B : baseOK n90_T n90_R n90_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_s0 : SliceProp true n90_R n90_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n90_B n15_B n15_L (by decide +kernel)
def n90_Z : List SliceD := [(0x3333,3,[0,2,3],false)]
theorem n90_Z_ok : ∀ s ∈ n90_Z, SliceProp true n90_R n90_T s := by
  simp only [n90_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n90_s0
def n90_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n90_t : Tabs := (n90_C.map (mkCut true n90_Z),[],[],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_tp : TabsP true n90_R n90_T n90_t :=
  mkTabsP (cutsGood n90_Z_ok (by decide +kernel)) (by decide +kernel)
def n90_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x800,0x2000,0x8000]
def n90_QM : List Nat := [1,2,0x100,0x400,0x1000,0x4000]
def n90_C16 := toC16 n90_t.cuts
def n90_K16 := toC16 (n90_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_cfg : DagCfg true n90_R n90_T n90_E n90_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n90_PM n90_QM n90_C16 n90_K16 := mkDagCfg n90_B n90_tp (by decide +kernel)
def n90_d3_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_l3_0 : LevelN true n90_T 3 n90_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n90_cfg (LevelN_nil true n90_T 2) rfl rfl (by decide +kernel)
def n90_d3 : List (List Nat) := n90_d3_0
theorem n90_l3 : LevelN true n90_T 3 n90_d3 := n90_l3_0
def n90_x3 := toC16 n90_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_len3 : 1 = n90_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_L : LowN true n90_R n90_T 4 :=
  lowSearch n90_B n90_l3 (by decide +kernel)

def n91_T : Nat := 0x6e606e606e606e6
def n91_R : List Nat := [0,1,2,3]
def n91_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_B : baseOK n91_T n91_R n91_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_s0 : SliceProp true n91_R n91_T (0xaaaa,3,[3,1,2],true) :=
  mkSlice (w := 1) n91_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_s1 : SliceProp true n91_R n91_T (0xcccc,3,[3,0,2],true) :=
  mkSlice (w := 2) n91_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_s2 : SliceProp true n91_R n91_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n91_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_s3 : SliceProp true n91_R n91_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n91_B n48_B n48_L (by decide +kernel)
def n91_Z : List SliceD := [(0xaaaa,3,[3,1,2],true),(0xcccc,3,[3,0,2],true),(0xff,4,[2,0,1],false),(0xff00,4,[0,1,2],false)]
theorem n91_Z_ok : ∀ s ∈ n91_Z, SliceProp true n91_R n91_T s := by
  simp only [n91_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n91_s0
  · exact n91_s1
  · exact n91_s2
  · exact n91_s3
def n91_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(1,[]),(2,[(0,0,2),(2,1,3)]),(2,[(0,0,1)]),(2,[]),(2,[(3,0,1)])]
def n91_t : Tabs := (n91_C.map (mkCut true n91_Z),[],[[],[0]],[1,2,5,6,7,9,10],[0,3,4,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_tp : TabsP true n91_R n91_T n91_t :=
  mkTabsP (cutsGood n91_Z_ok (by decide +kernel)) (by decide +kernel)
def n91_PM : List Nat := [2,4,32,64,0x80,0x200,0x400]
def n91_QM : List Nat := [1,8,16,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n91_C16 := toC16 n91_t.cuts
def n91_K16 := toC16 (n91_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_cfg : DagCfg true n91_R n91_T n91_E n91_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n91_PM n91_QM n91_C16 n91_K16 := mkDagCfg n91_B n91_tp (by decide +kernel)
def n91_d3_0 : List (List Nat) := [[w36,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_l3_0 : LevelN true n91_T 3 n91_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [3]) n91_cfg (LevelN_nil true n91_T 2) rfl rfl (by decide +kernel)
def n91_d3 : List (List Nat) := n91_d3_0
theorem n91_l3 : LevelN true n91_T 3 n91_d3 := n91_l3_0
def n91_x3 := toC16 n91_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_len3 : 1 = n91_d3.length := by decide +kernel
def n91_d4_0 : List (List Nat) := [[w53,w67,w82,w97,w118],[w54,w67,w82,w97,w118],[w23,w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_l4_0 : LevelN true n91_T 4 n91_d4_0 :=
  levelStep_fast (nl := 1) (nx := n91_x3) (hintWords 16 16 [0x6504821]) n91_cfg n91_l3 n91_len3 rfl (by decide +kernel)
def n91_d4 : List (List Nat) := n91_d4_0
theorem n91_l4 : LevelN true n91_T 4 n91_d4 := n91_l4_0
def n91_x4 := toC16 n91_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_len4 : 3 = n91_d4.length := by decide +kernel
def n91_d5_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_l5_0 : LevelN true n91_T 5 n91_d5_0 :=
  levelStep_fast (nl := 3) (nx := n91_x4) (hintWords 16 16 [0x2c2b101019181217,0x502020]) n91_cfg n91_l4 n91_len4 rfl (by decide +kernel)
def n91_d5 : List (List Nat) := n91_d5_0
theorem n91_l5 : LevelN true n91_T 5 n91_d5 := n91_l5_0
def n91_x5 := toC16 n91_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_len5 : 1 = n91_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_L : LowN true n91_R n91_T 6 :=
  lowSearch n91_B n91_l5 (by decide +kernel)

def n92_T : Nat := 0xac00ac00ac00ac
def n92_R : List Nat := [0,1,2,3]
def n92_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_B : baseOK n92_T n92_R n92_E = true := by decide +kernel
def n92_Z : List SliceD := []
theorem n92_Z_ok : ∀ s ∈ n92_Z, SliceProp true n92_R n92_T s := by simp [n92_Z]
def n92_C : List (Nat × List (Nat × Nat × Nat)) := []
def n92_t : Tabs := (n92_C.map (mkCut true n92_Z),[],[],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_tp : TabsP true n92_R n92_T n92_t :=
  mkTabsP (cutsGood n92_Z_ok (by decide +kernel)) (by decide +kernel)
def n92_PM : List Nat := [4,8,32,0x80]
def n92_QM : List Nat := [1,2,16,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n92_C16 := toC16 n92_t.cuts
def n92_K16 := toC16 (n92_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_cfg : DagCfg true n92_R n92_T n92_E n92_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n92_PM n92_QM n92_C16 n92_K16 := mkDagCfg n92_B n92_tp (by decide +kernel)
def n92_d3_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_l3_0 : LevelN true n92_T 3 n92_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n92_cfg (LevelN_nil true n92_T 2) rfl rfl (by decide +kernel)
def n92_d3 : List (List Nat) := n92_d3_0
theorem n92_l3 : LevelN true n92_T 3 n92_d3 := n92_l3_0
def n92_x3 := toC16 n92_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_len3 : 1 = n92_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n92_L : LowN true n92_R n92_T 4 :=
  lowSearch n92_B n92_l3 (by decide +kernel)

def n93_T : Nat := 0x6000600060006
def n93_R : List Nat := [0,1,2,3]
def n93_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_B : baseOK n93_T n93_R n93_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s0 : SliceProp true n93_R n93_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n93_B n48_B n48_L (by decide +kernel)
def n93_Z : List SliceD := [(0xf0f,4,[0,1,3],false)]
theorem n93_Z_ok : ∀ s ∈ n93_Z, SliceProp true n93_R n93_T s := by
  simp only [n93_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n93_s0
def n93_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n93_t : Tabs := (n93_C.map (mkCut true n93_Z),[],[],[1,2],[0,3,4,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_tp : TabsP true n93_R n93_T n93_t :=
  mkTabsP (cutsGood n93_Z_ok (by decide +kernel)) (by decide +kernel)
def n93_PM : List Nat := [2,4]
def n93_QM : List Nat := [1,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n93_C16 := toC16 n93_t.cuts
def n93_K16 := toC16 (n93_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_cfg : DagCfg true n93_R n93_T n93_E n93_t 5 5 16383 2 14 16384 0x4001 0xfffffff n93_PM n93_QM n93_C16 n93_K16 := mkDagCfg n93_B n93_tp (by decide +kernel)
def n93_d4_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l4_0 : LevelN true n93_T 4 n93_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8c0440]) n93_cfg (LevelN_nil true n93_T 3) rfl rfl (by decide +kernel)
def n93_d4 : List (List Nat) := n93_d4_0
theorem n93_l4 : LevelN true n93_T 4 n93_d4 := n93_l4_0
def n93_x4 := toC16 n93_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_len4 : 1 = n93_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_L : LowN true n93_R n93_T 5 :=
  lowSearch n93_B n93_l4 (by decide +kernel)

def n94_T : Nat := 0x6e2e60006e2e6
def n94_R : List Nat := [0,1,2,3,4]
def n94_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,2,10),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_B : baseOK n94_T n94_R n94_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s0 : SliceProp true n94_R n94_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n94_B n86_B n86_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s1 : SliceProp true n94_R n94_T (0xaaaaaaaa,4,[4,1,3,2],true) :=
  mkSlice (w := 1) n94_B n88_B n88_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s2 : SliceProp true n94_R n94_T (0xcccccccc,4,[4,0,3,2],true) :=
  mkSlice (w := 2) n94_B n90_B n90_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s3 : SliceProp true n94_R n94_T (0xf0f0f0f,6,[0,4,1,3],false) :=
  mkSlice (w := 0) n94_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s4 : SliceProp true n94_R n94_T (0xff00ff,6,[0,1,2,4],false) :=
  mkSlice (w := 0) n94_B n91_B n91_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s5 : SliceProp true n94_R n94_T (0xff00ff00,4,[2,0,1,4],false) :=
  mkSlice (w := 8) n94_B n92_B n92_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s6 : SliceProp true n94_R n94_T (0xffff,5,[2,0,3,1],false) :=
  mkSlice (w := 0) n94_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s7 : SliceProp true n94_R n94_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n94_B n93_B n93_L (by decide +kernel)
def n94_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false),(0xaaaaaaaa,4,[4,1,3,2],true),(0xcccccccc,4,[4,0,3,2],true),(0xf0f0f0f,6,[0,4,1,3],false),(0xff00ff,6,[0,1,2,4],false),(0xff00ff00,4,[2,0,1,4],false),(0xffff,5,[2,0,3,1],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n94_Z_ok : ∀ s ∈ n94_Z, SliceProp true n94_R n94_T s := by
  simp only [n94_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n94_s0
  · exact n94_s1
  · exact n94_s2
  · exact n94_s3
  · exact n94_s4
  · exact n94_s5
  · exact n94_s6
  · exact n94_s7
def n94_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(0,[]),(2,[]),(1,[]),(7,[]),(4,[]),(3,[(0,0,2)]),(3,[]),(2,[(1,1,2)]),(3,[(0,0,2),(1,3,4)]),(6,[]),(4,[(0,0,1)]),(3,[(1,0,2)]),(4,[(1,0,1)]),(4,[(1,0,1),(3,2,4)]),(3,[(1,0,2),(3,3,4)]),(3,[(2,0,2)]),(4,[(2,0,1)]),(3,[(3,0,2)]),(4,[(3,0,1)])]
def n94_t : Tabs := (n94_C.map (mkCut true n94_Z),[],[[]],[1,2,5,6,7,9,13,14,15,17,18],[0,3,4,8,10,11,12,16,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_tp : TabsP true n94_R n94_T n94_t :=
  mkTabsP (cutsGood n94_Z_ok (by decide +kernel)) (by decide +kernel)
def n94_PM : List Nat := [2,4,32,64,0x80,0x200,0x2000,0x4000,0x8000,0x20000,0x40000]
def n94_QM : List Nat := [1,8,16,0x100,0x400,0x800,0x1000,0x10000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n94_C16 := toC16 n94_t.cuts
def n94_K16 := toC16 (n94_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_cfg : DagCfg true n94_R n94_T n94_E n94_t 20 20 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n94_PM n94_QM n94_C16 n94_K16 := mkDagCfg n94_B n94_tp (by decide +kernel)
def n94_d4_0 : List (List Nat) := [[w7,w26,w67,w82,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l4_0 : LevelN true n94_T 4 n94_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n94_cfg (LevelN_nil true n94_T 3) rfl rfl (by decide +kernel)
def n94_d4 : List (List Nat) := n94_d4_0
theorem n94_l4 : LevelN true n94_T 4 n94_d4 := n94_l4_0
def n94_x4 := toC16 n94_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_len4 : 1 = n94_d4.length := by decide +kernel
def n94_d5_0 : List (List Nat) := [[w67,w82,w97,w126,w137],[w26,w67,w82,w118,w137],[w12,w67,w82,w97,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l5_0 : LevelN true n94_T 5 n94_d5_0 :=
  levelStep_fast (nl := 1) (nx := n94_x4) (hintWords 32 12 [0x3e8e48028]) n94_cfg n94_l4 n94_len4 rfl (by decide +kernel)
def n94_d5 : List (List Nat) := n94_d5_0
theorem n94_l5 : LevelN true n94_T 5 n94_d5 := n94_l5_0
def n94_x5 := toC16 n94_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_len5 : 3 = n94_d5.length := by decide +kernel
def n94_d6_0 : List (List Nat) := [[w53,w67,w82,w97,w118,w137],[w67,w82,w86,w97,w118,w137],[w34,w67,w82,w97,w118,w137],[w40,w67,w82,w97,w118,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l6_0 : LevelN true n94_T 6 n94_d6_0 :=
  levelStep_fast (nl := 3) (nx := n94_x5) (hintWords 32 12 [0xa0021384c118421,0x84415048129421,0x68d8310c4110566,0x1558211ce260821,0x1294215802114a2,0x80441085ac11082,0x8541204a1004e1,0x84428c0310c041,0x5108a2800338e43,0x9ca5210441]) n94_cfg n94_l5 n94_len5 rfl (by decide +kernel)
def n94_d6 : List (List Nat) := n94_d6_0
theorem n94_l6 : LevelN true n94_T 6 n94_d6 := n94_l6_0
def n94_x6 := toC16 n94_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_len6 : 4 = n94_d6.length := by decide +kernel
def n94_d7_0 : List (List Nat) := [[w67,w82,w97,w118,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l7_0 : LevelN true n94_T 7 n94_d7_0 :=
  levelStep_fast (nl := 4) (nx := n94_x6) (hintWords 32 12 [0x294a539ce7bdab4,0x294a539ce75108a,0x228a529ca55108a,0x14422944]) n94_cfg n94_l6 n94_len6 rfl (by decide +kernel)
def n94_d7 : List (List Nat) := n94_d7_0
theorem n94_l7 : LevelN true n94_T 7 n94_d7 := n94_l7_0
def n94_x7 := toC16 n94_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_len7 : 1 = n94_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_L : LowN true n94_R n94_T 8 :=
  lowSearch n94_B n94_l7 (by decide +kernel)

def n96_T : Nat := 0x1a001a001a001a
def n96_R : List Nat := [0,1,2,3]
def n96_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_B : baseOK n96_T n96_R n96_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s0 : SliceProp true n96_R n96_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n96_B n48_B n48_L (by decide +kernel)
def n96_Z : List SliceD := [(0x3333,4,[0,2,3],false)]
theorem n96_Z_ok : ∀ s ∈ n96_Z, SliceProp true n96_R n96_T s := by
  simp only [n96_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n96_s0
def n96_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n96_t : Tabs := (n96_C.map (mkCut true n96_Z),[],[],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_tp : TabsP true n96_R n96_T n96_t :=
  mkTabsP (cutsGood n96_Z_ok (by decide +kernel)) (by decide +kernel)
def n96_PM : List Nat := [2,8,16]
def n96_QM : List Nat := [1,4,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n96_C16 := toC16 n96_t.cuts
def n96_K16 := toC16 (n96_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_cfg : DagCfg true n96_R n96_T n96_E n96_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n96_PM n96_QM n96_C16 n96_K16 := mkDagCfg n96_B n96_tp (by decide +kernel)
def n96_d4_0 : List (List Nat) := [[w67,w82,w97,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l4_0 : LevelN true n96_T 4 n96_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23000440]) n96_cfg (LevelN_nil true n96_T 3) rfl rfl (by decide +kernel)
def n96_d4 : List (List Nat) := n96_d4_0
theorem n96_l4 : LevelN true n96_T 4 n96_d4 := n96_l4_0
def n96_x4 := toC16 n96_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_len4 : 1 = n96_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_L : LowN true n96_R n96_T 5 :=
  lowSearch n96_B n96_l4 (by decide +kernel)

def n97_T : Nat := 0x1afa1a001afa1a
def n97_R : List Nat := [0,1,2,3,4]
def n97_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13),(4,9,25)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_B : baseOK n97_T n97_R n97_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_s0 : SliceProp true n97_R n97_T (0x55555555,4,[2,3,1,4],false) :=
  mkSlice (w := 0) n97_B n86_B n86_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_s1 : SliceProp true n97_R n97_T (0x22222222,3,[4,2,3],true) :=
  mkSlice (w := 1) n97_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_s2 : SliceProp true n97_R n97_T (0x33333333,6,[0,2,3,4],false) :=
  mkSlice (w := 0) n97_B n91_B n91_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_s3 : SliceProp true n97_R n97_T (0xf0f0f0f0,4,[4,0,1,3],true) :=
  mkSlice (w := 4) n97_B n90_B n90_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_s4 : SliceProp true n97_R n97_T (0xffff,5,[3,0,1,2],false) :=
  mkSlice (w := 0) n97_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_s5 : SliceProp true n97_R n97_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n97_B n96_B n96_L (by decide +kernel)
def n97_Z : List SliceD := [(0x55555555,4,[2,3,1,4],false),(0x22222222,3,[4,2,3],true),(0x33333333,6,[0,2,3,4],false),(0xf0f0f0f0,4,[4,0,1,3],true),(0xffff,5,[3,0,1,2],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n97_Z_ok : ∀ s ∈ n97_Z, SliceProp true n97_R n97_T s := by
  simp only [n97_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n97_s0
  · exact n97_s1
  · exact n97_s2
  · exact n97_s3
  · exact n97_s4
  · exact n97_s5
def n97_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(5,[]),(2,[]),(2,[(0,1,2)]),(2,[(2,1,2)]),(4,[])]
def n97_t : Tabs := (n97_C.map (mkCut true n97_Z),[],[],[1,3,4,9,11,12,13,14,15,17,19,20],[0,2,5,6,7,8,10,16,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_tp : TabsP true n97_R n97_T n97_t :=
  mkTabsP (cutsGood n97_Z_ok (by decide +kernel)) (by decide +kernel)
def n97_PM : List Nat := [2,8,16,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000]
def n97_QM : List Nat := [1,4,32,64,0x80,0x100,0x400,0x10000,0x40000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n97_C16 := toC16 n97_t.cuts
def n97_K16 := toC16 (n97_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_cfg : DagCfg true n97_R n97_T n97_E n97_t 8 8 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n97_PM n97_QM n97_C16 n97_K16 := mkDagCfg n97_B n97_tp (by decide +kernel)
def n97_d6_0 : List (List Nat) := [[w67,w82,w97,w118,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_l6_0 : LevelN true n97_T 6 n97_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1890410410222110,0x1659c6b4d48a4521,0x1b6fb]) n97_cfg (LevelN_nil true n97_T 5) rfl rfl (by decide +kernel)
def n97_d6 : List (List Nat) := n97_d6_0
theorem n97_l6 : LevelN true n97_T 6 n97_d6 := n97_l6_0
def n97_x6 := toC16 n97_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_len6 : 1 = n97_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_L : LowN true n97_R n97_T 7 :=
  lowSearch n97_B n97_l6 (by decide +kernel)

def n98_T : Nat := 0xfffa12fa52fa52
def n98_R : List Nat := [0,1,2,3,4,5]
def n98_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,3,11),(4,32,48),(5,6,38)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_B : baseOK n98_T n98_R n98_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s0 : SliceProp true n98_R n98_T (0xaaaaaaaaaaaaaaaa,6,[4,5,3,1,2],true) :=
  mkSlice (w := 1) n98_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s1 : SliceProp true n98_R n98_T (0x3333333333333333,8,[0,2,4,5,3],false) :=
  mkSlice (w := 0) n98_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s2 : SliceProp true n98_R n98_T (0xcccccccccccccccc,8,[2,0,4,5,3],false) :=
  mkSlice (w := 2) n98_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s3 : SliceProp true n98_R n98_T (0xf0f0f0f0f0f0f0f,6,[0,1,4,5,3],false) :=
  mkSlice (w := 0) n98_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s4 : SliceProp true n98_R n98_T (0xf0f0f0f0f0f0f0f0,7,[5,4,3,0,1],true) :=
  mkSlice (w := 4) n98_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s5 : SliceProp true n98_R n98_T (0xff00ff00ff00ff,8,[4,5,2,1,0],false) :=
  mkSlice (w := 0) n98_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s6 : SliceProp true n98_R n98_T (0xffff0000ffff,7,[3,2,0,5,1],false) :=
  mkSlice (w := 0) n98_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s7 : SliceProp true n98_R n98_T (0xffff,5,[3,2,1,0],false) :=
  mkSlice (w := 0) n98_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s8 : SliceProp true n98_R n98_T (0xffffffff00000000,8,[0,2,1,4,3],false) :=
  mkSlice (w := 32) n98_B n57_B n57_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s9 : SliceProp true n98_R n98_T (0x1111111111111111,4,[2,4,5,3],false) :=
  mkSlice (w := 0) n98_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s10 : SliceProp true n98_R n98_T (0x2222222222222222,5,[4,5,3,2],true) :=
  mkSlice (w := 1) n98_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s11 : SliceProp true n98_R n98_T (0x4444444444444444,6,[2,4,5,3],false) :=
  mkSlice (w := 2) n98_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s12 : SliceProp true n98_R n98_T (0x808080808080808,4,[3,4,5],false) :=
  mkSlice (w := 3) n98_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s13 : SliceProp true n98_R n98_T (0xa0a0a0a0a0a0a0a,5,[4,5,3,1],true) :=
  mkSlice (w := 1) n98_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s14 : SliceProp true n98_R n98_T (0x5050505050505050,5,[5,3,4,1],true) :=
  mkSlice (w := 4) n98_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s15 : SliceProp true n98_R n98_T (0x2020202020202020,4,[3,4,5],false) :=
  mkSlice (w := 5) n98_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s16 : SliceProp true n98_R n98_T (0x55005500550055,4,[4,2,5,1],false) :=
  mkSlice (w := 0) n98_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s17 : SliceProp true n98_R n98_T (0x1111000011110000,3,[2,5,3],false) :=
  mkSlice (w := 16) n98_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s18 : SliceProp true n98_R n98_T (0xaaaa0000aaaa0000,5,[3,5,1,2],true) :=
  mkSlice (w := 17) n98_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s19 : SliceProp true n98_R n98_T (0xaaaaaaaa55555555,8,[2,1,0,3,4],false) :=
  mkEqSlice (src := 0) (dst := 5) n98_B n74_B n74_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s20 : SliceProp true n98_R n98_T (0x5555555500000000,5,[2,1,4,3],false) :=
  mkSlice (w := 32) n98_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s21 : SliceProp true n98_R n98_T (0xaaaaaaaa00000000,5,[3,4,1,2],true) :=
  mkSlice (w := 33) n98_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s22 : SliceProp true n98_R n98_T (0x303030303030303,4,[0,4,5,3],false) :=
  mkSlice (w := 0) n98_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s23 : SliceProp true n98_R n98_T (0xc0c0c0c0c0c0c0c,5,[0,4,5,3],false) :=
  mkSlice (w := 2) n98_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s24 : SliceProp true n98_R n98_T (0x3030303030303030,5,[4,5,3,0],true) :=
  mkSlice (w := 4) n98_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s25 : SliceProp true n98_R n98_T (0xc0c0c0c0c0c0c0c0,6,[5,4,3,0],true) :=
  mkSlice (w := 6) n98_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s26 : SliceProp true n98_R n98_T (0x33003300330033,5,[4,5,0,2],false) :=
  mkSlice (w := 0) n98_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s27 : SliceProp true n98_R n98_T (0xcc00cc00cc00cc,4,[4,5,2,0],false) :=
  mkSlice (w := 2) n98_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s28 : SliceProp true n98_R n98_T (0x3333,4,[3,0,2],false) :=
  mkSlice (w := 0) n98_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s29 : SliceProp true n98_R n98_T (0x3333000033330000,7,[0,2,5,3],false) :=
  mkSlice (w := 16) n98_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s30 : SliceProp true n98_R n98_T (0xcccc0000cccc0000,6,[2,0,5,3],false) :=
  mkSlice (w := 18) n98_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s31 : SliceProp true n98_R n98_T (0xcccc,3,[3,2,0],false) :=
  mkSlice (w := 2) n98_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s32 : SliceProp true n98_R n98_T (0x3333333300000000,7,[0,2,4,3],false) :=
  mkSlice (w := 32) n98_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s33 : SliceProp true n98_R n98_T (0xcccccccc00000000,5,[0,2,4,3],false) :=
  mkSlice (w := 34) n98_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s34 : SliceProp true n98_R n98_T (0xf00ff00ff00ff00f,6,[0,1,2,4,5],false) :=
  mkEqSlice (src := 2) (dst := 3) n98_B n79_B n79_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s35 : SliceProp true n98_R n98_T (0xf000f000f000f0,4,[0,1,5,4],true) :=
  mkSlice (w := 4) n98_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s36 : SliceProp true n98_R n98_T (0xf0f00000f0f0000,5,[0,1,5,3],false) :=
  mkSlice (w := 16) n98_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s37 : SliceProp true n98_R n98_T (0x3030000030300000,4,[3,5,0],true) :=
  mkSlice (w := 20) n98_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s38 : SliceProp true n98_R n98_T (0xf0f0f0f00000000,5,[0,1,4,3],false) :=
  mkSlice (w := 32) n98_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s39 : SliceProp true n98_R n98_T (0xf0f0f0f000000000,5,[3,4,0,1],true) :=
  mkSlice (w := 36) n98_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s40 : SliceProp true n98_R n98_T (0xff0000ffff0000ff,8,[2,0,3,1,5],false) :=
  mkEqSlice (src := 3) (dst := 4) n98_B n94_B n94_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s41 : SliceProp true n98_R n98_T (0xff000000ff,6,[2,5,0,1],false) :=
  mkSlice (w := 0) n98_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s42 : SliceProp true n98_R n98_T (0xff000000ff0000,5,[5,2,1,0],false) :=
  mkSlice (w := 16) n98_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s43 : SliceProp true n98_R n98_T (0xff00ff0000ff00ff,7,[2,1,0,3,4],false) :=
  mkEqSlice (src := 3) (dst := 5) n98_B n97_B n97_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s44 : SliceProp true n98_R n98_T (0xff,4,[2,1,0],false) :=
  mkSlice (w := 0) n98_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s45 : SliceProp true n98_R n98_T (0xff00ff00000000,5,[4,0,2,1],false) :=
  mkSlice (w := 32) n98_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s46 : SliceProp true n98_R n98_T (0xffff0000,5,[3,2,1,0],false) :=
  mkSlice (w := 16) n98_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s47 : SliceProp true n98_R n98_T (0xffff00000000,5,[3,0,2,1],false) :=
  mkSlice (w := 32) n98_B n54_B n54_L (by decide +kernel)
def n98_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,6,[4,5,3,1,2],true),(0x3333333333333333,8,[0,2,4,5,3],false),(0xcccccccccccccccc,8,[2,0,4,5,3],false),(0xf0f0f0f0f0f0f0f,6,[0,1,4,5,3],false),(0xf0f0f0f0f0f0f0f0,7,[5,4,3,0,1],true),(0xff00ff00ff00ff,8,[4,5,2,1,0],false),(0xffff0000ffff,7,[3,2,0,5,1],false),(0xffff,5,[3,2,1,0],false),(0xffffffff00000000,8,[0,2,1,4,3],false),(0x1111111111111111,4,[2,4,5,3],false),(0x2222222222222222,5,[4,5,3,2],true),(0x4444444444444444,6,[2,4,5,3],false),(0x808080808080808,4,[3,4,5],false),(0xa0a0a0a0a0a0a0a,5,[4,5,3,1],true),(0x5050505050505050,5,[5,3,4,1],true),(0x2020202020202020,4,[3,4,5],false),(0x55005500550055,4,[4,2,5,1],false),(0x1111000011110000,3,[2,5,3],false),(0xaaaa0000aaaa0000,5,[3,5,1,2],true),(0xaaaaaaaa55555555,8,[2,1,0,3,4],false),(0x5555555500000000,5,[2,1,4,3],false),(0xaaaaaaaa00000000,5,[3,4,1,2],true),(0x303030303030303,4,[0,4,5,3],false),(0xc0c0c0c0c0c0c0c,5,[0,4,5,3],false),(0x3030303030303030,5,[4,5,3,0],true),(0xc0c0c0c0c0c0c0c0,6,[5,4,3,0],true),(0x33003300330033,5,[4,5,0,2],false),(0xcc00cc00cc00cc,4,[4,5,2,0],false),(0x3333,4,[3,0,2],false),(0x3333000033330000,7,[0,2,5,3],false),(0xcccc0000cccc0000,6,[2,0,5,3],false),(0xcccc,3,[3,2,0],false),(0x3333333300000000,7,[0,2,4,3],false),(0xcccccccc00000000,5,[0,2,4,3],false),(0xf00ff00ff00ff00f,6,[0,1,2,4,5],false),(0xf000f000f000f0,4,[0,1,5,4],true),(0xf0f00000f0f0000,5,[0,1,5,3],false),(0x3030000030300000,4,[3,5,0],true),(0xf0f0f0f00000000,5,[0,1,4,3],false),(0xf0f0f0f000000000,5,[3,4,0,1],true),(0xff0000ffff0000ff,8,[2,0,3,1,5],false),(0xff000000ff,6,[2,5,0,1],false),(0xff000000ff0000,5,[5,2,1,0],false),(0xff00ff0000ff00ff,7,[2,1,0,3,4],false),(0xff,4,[2,1,0],false),(0xff00ff00000000,5,[4,0,2,1],false),(0xffff0000,5,[3,2,1,0],false),(0xffff00000000,5,[3,0,2,1],false)]
theorem n98_Z_ok : ∀ s ∈ n98_Z, SliceProp true n98_R n98_T s := by
  simp only [n98_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n98_s0
  · exact n98_s1
  · exact n98_s2
  · exact n98_s3
  · exact n98_s4
  · exact n98_s5
  · exact n98_s6
  · exact n98_s7
  · exact n98_s8
  · exact n98_s9
  · exact n98_s10
  · exact n98_s11
  · exact n98_s12
  · exact n98_s13
  · exact n98_s14
  · exact n98_s15
  · exact n98_s16
  · exact n98_s17
  · exact n98_s18
  · exact n98_s19
  · exact n98_s20
  · exact n98_s21
  · exact n98_s22
  · exact n98_s23
  · exact n98_s24
  · exact n98_s25
  · exact n98_s26
  · exact n98_s27
  · exact n98_s28
  · exact n98_s29
  · exact n98_s30
  · exact n98_s31
  · exact n98_s32
  · exact n98_s33
  · exact n98_s34
  · exact n98_s35
  · exact n98_s36
  · exact n98_s37
  · exact n98_s38
  · exact n98_s39
  · exact n98_s40
  · exact n98_s41
  · exact n98_s42
  · exact n98_s43
  · exact n98_s44
  · exact n98_s45
  · exact n98_s46
  · exact n98_s47
def n98_C : List (Nat × List (Nat × Nat × Nat)) := [(16,[]),(9,[]),(31,[]),(17,[]),(0,[]),(22,[]),(27,[]),(23,[]),(42,[]),(3,[]),(45,[]),(10,[]),(13,[]),(14,[]),(47,[]),(7,[]),(8,[(1,2,4)]),(8,[(2,2,4)]),(8,[]),(1,[]),(11,[]),(4,[]),(18,[]),(21,[]),(20,[]),(5,[]),(6,[]),(30,[]),(19,[]),(2,[]),(40,[]),(15,[]),(5,[(0,2,4)]),(36,[]),(43,[]),(41,[(0,0,2)]),(38,[]),(14,[(0,0,2)]),(0,[(0,0,1)]),(15,[(0,1,2)]),(13,[(0,0,1)]),(5,[(0,2,4),(0,0,1)]),(10,[(0,0,1)]),(33,[]),(28,[]),(11,[(0,1,2)]),(3,[(0,2,3)]),(43,[(0,3,4)]),(18,[(1,0,3)]),(0,[(3,0,1)]),(5,[(3,0,1),(0,2,4)]),(15,[(3,1,2)]),(37,[]),(3,[(3,2,3)]),(44,[]),(23,[(0,1,2)]),(14,[(3,1,3)]),(5,[(0,2,4),(1,3,5)]),(20,[(2,1,3)]),(29,[(0,0,1)]),(32,[(0,0,1)]),(24,[]),(6,[(0,1,2)]),(2,[(2,3,4)]),(14,[(2,0,1)]),(43,[(0,0,2)]),(9,[(0,1,2)]),(22,[(0,1,2)]),(2,[(2,3,4),(0,2,3)]),(5,[(0,0,1),(0,2,4)]),(14,[(2,0,1),(0,0,2)]),(11,[(2,2,3),(0,1,2)]),(46,[]),(2,[(0,2,3)]),(1,[(0,2,3)]),(21,[(1,1,3)]),(2,[(0,2,3),(1,1,5)]),(45,[(1,0,1)]),(12,[(0,1,2)]),(3,[(0,2,3),(1,0,5)]),(13,[(3,0,1)]),(25,[(0,0,1)]),(24,[(0,0,1)]),(45,[(1,0,2)]),(20,[(1,0,2)]),(14,[(2,0,2)]),(1,[(3,2,3)]),(23,[(3,1,2)]),(11,[(3,1,2)]),(35,[]),(12,[]),(25,[(3,2,3)]),(5,[(1,2,4)]),(37,[(3,0,2)]),(25,[(3,2,3),(2,0,2)]),(41,[(1,0,2)]),(32,[(2,0,3),(1,0,1)]),(25,[(3,2,3),(0,0,1)]),(5,[(1,2,4),(0,0,1)]),(25,[(2,0,1),(3,2,3)]),(5,[(3,0,1),(1,2,4)]),(25,[]),(0,[(3,2,3)]),(5,[(1,2,4),(3,3,5)]),(13,[(3,2,3)]),(18,[(3,0,2)]),(21,[(3,0,2)]),(32,[(1,0,1)]),(0,[(3,2,4)]),(10,[(3,2,3)]),(34,[]),(18,[(3,0,3)]),(21,[(3,0,3)]),(33,[(1,0,1)]),(0,[(3,2,4),(0,0,1)]),(32,[(2,1,3),(1,0,1)]),(10,[(3,2,3),(0,0,1)]),(34,[(0,3,4)]),(12,[(3,1,2)]),(34,[(3,3,4)]),(32,[(1,0,1),(3,3,4)]),(25,[(2,1,2)]),(6,[(1,1,2),(3,0,5)]),(25,[(2,0,2)]),(25,[(2,0,2),(0,0,1)]),(39,[]),(25,[(2,0,1)]),(6,[(1,1,2)]),(43,[(1,0,2)]),(5,[(0,0,1),(1,2,4)]),(20,[(2,0,2)]),(36,[(2,0,2)]),(25,[(0,0,1),(2,3,4)]),(2,[(0,2,3),(2,1,5)]),(32,[(2,0,2),(1,0,1)]),(45,[(3,0,1)]),(0,[(0,0,1),(2,4,5)]),(2,[(0,2,3),(2,0,5)]),(32,[(2,1,2),(1,0,1)]),(10,[(0,0,1),(2,3,4)]),(45,[(3,0,2)]),(21,[(3,1,3)]),(18,[(3,1,3)]),(32,[(1,0,1),(3,2,4)]),(38,[(2,0,2)]),(10,[(3,0,1)]),(5,[(3,2,4)]),(41,[(3,0,2)]),(5,[(3,2,4),(0,0,1)]),(32,[(2,0,1),(1,3,4)]),(37,[(1,0,2)]),(39,[(1,0,2)]),(32,[(2,0,1)]),(6,[(3,1,2)]),(43,[(3,0,2)]),(5,[(0,0,1),(3,2,4)]),(32,[(2,0,1),(1,2,4)]),(39,[(1,1,2)]),(32,[(2,1,2),(2,0,1)]),(5,[(2,2,4)]),(14,[(0,0,1)]),(41,[(2,0,2)]),(32,[(3,0,1),(1,3,4)]),(5,[(2,2,4),(0,0,1)]),(5,[(3,0,1),(2,2,4)]),(2,[(2,0,1)]),(0,[(1,2,3)]),(3,[(1,1,4)]),(14,[(1,1,3)]),(18,[(1,0,2)]),(21,[(1,0,2)]),(5,[(0,0,1),(2,2,4)]),(0,[(1,2,3),(0,0,1)]),(20,[(1,1,3)]),(3,[(1,1,4),(0,2,3)]),(47,[(1,0,3)]),(29,[(3,0,1)]),(32,[(3,0,1)]),(0,[(1,2,4)]),(10,[(1,2,3)]),(21,[(1,0,3)]),(0,[(1,2,4),(0,0,1)]),(10,[(1,2,3),(0,0,1)]),(6,[(2,1,2)]),(30,[(2,0,1)]),(2,[(2,3,4),(2,0,1)]),(43,[(2,0,2)]),(32,[(3,0,1),(1,2,4)]),(19,[(0,2,4)]),(32,[(2,0,2),(3,0,1)]),(3,[(0,2,3),(2,0,5)]),(2,[(2,0,1),(0,2,3)]),(21,[(1,1,2)]),(45,[(1,0,3)]),(0,[(0,0,1),(1,3,5)]),(20,[(1,1,2)]),(3,[(0,2,3),(1,1,5)]),(18,[(1,1,2)]),(0,[(0,0,1),(1,4,5)]),(10,[(0,0,1),(1,3,4)]),(18,[(1,1,3)]),(41,[]),(5,[(0,0,1)]),(32,[(1,0,3)]),(5,[(3,0,1)]),(2,[(2,1,4)]),(1,[(2,0,4)]),(29,[(2,0,3)]),(7,[(3,0,3)]),(43,[(2,2,3)]),(46,[(3,0,3)]),(28,[(3,0,1)]),(2,[(2,1,4),(2,3,4)]),(43,[(0,3,4),(2,2,3)]),(43,[(2,2,3),(0,3,4)]),(32,[(2,0,3)]),(1,[(2,0,4),(0,2,3)]),(2,[(2,1,4),(0,2,3)]),(30,[(2,1,3)]),(29,[]),(2,[(0,1,3),(1,4,5)]),(2,[(0,1,3)]),(32,[]),(13,[(1,2,3)]),(19,[(1,1,3)]),(26,[]),(46,[(1,0,2)]),(13,[(1,2,3),(0,0,1)]),(19,[(1,1,3),(0,2,4)]),(19,[(0,2,4),(1,1,3)]),(26,[(0,0,1)]),(0,[(0,0,1),(1,2,3)]),(13,[(0,0,1),(1,2,3)]),(13,[(0,0,1),(1,3,4)]),(3,[(0,2,3),(1,1,4)]),(32,[(1,1,3)]),(24,[(3,0,1)]),(1,[(2,1,4)]),(1,[(2,1,4),(0,2,3)]),(32,[(2,1,3)]),(29,[(2,0,2)]),(23,[(0,1,2),(1,0,4)]),(39,[(3,1,2)]),(23,[(0,1,2),(2,0,4)]),(29,[(2,1,2)]),(41,[(1,1,2)]),(41,[(2,0,1)]),(32,[(0,1,3)]),(29,[(1,0,2)]),(8,[(1,0,3)]),(30,[(2,1,2)]),(8,[(2,0,3)]),(30,[(1,0,2)]),(29,[(1,1,2)]),(8,[(1,1,3)]),(8,[(2,1,3)]),(32,[(2,0,2),(1,0,2)]),(32,[(1,0,2)]),(1,[(0,2,3),(1,0,5)]),(19,[(2,2,4)]),(32,[(2,0,2)]),(1,[(0,2,3),(2,0,5)]),(32,[(2,0,2),(1,1,4)]),(24,[(0,0,1),(2,3,4)]),(37,[(3,1,2)]),(32,[(2,0,2),(2,1,4)]),(8,[(1,2,3)]),(8,[(2,2,3)]),(32,[(1,1,2)]),(32,[(2,1,2),(1,1,2)]),(1,[(0,2,3),(1,1,5)]),(32,[(2,1,2)]),(1,[(0,2,3),(2,1,5)]),(32,[(2,1,2),(1,0,4)]),(32,[(2,1,2),(2,0,4)])]
def n98_t : Tabs := (n98_C.map (mkCut true n98_Z),[],[[]],[1,4,6,9,11,12,13,14,15,17,20,22,25,27,28,29,30,31,33,36,41,43,44,45,46,47,48,49,50,51,52,53,54,55],[0,2,3,5,7,8,10,16,18,19,21,23,24,26,32,34,35,37,38,39,40,42,56,57,58,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_tp : TabsP true n98_R n98_T n98_t :=
  mkTabsP (cutsGood n98_Z_ok (by decide +kernel)) (by decide +kernel)
def n98_PM : List Nat := [2,16,64,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x100000,0x400000,0x2000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x200000000,0x1000000000,0x20000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000]
def n98_QM : List Nat := [1,4,8,32,0x80,0x100,0x400,0x10000,0x40000,0x80000,0x200000,0x800000,0x1000000,0x4000000,0x100000000,0x400000000,0x800000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x40000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n98_C16 := toC16 n98_t.cuts
def n98_K16 := toC16 (n98_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_cfg : DagCfg true n98_R n98_T n98_E n98_t 275 275 1073741823 34 30 1073741824 0x40000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n98_PM n98_QM n98_C16 n98_K16 := mkDagCfg n98_B n98_tp (by decide +kernel)
def n98_d6_0 : List (List Nat) := [[w9,w22,w82,w97,w113,w136],[w16,w18,w67,w82,w97,w118,w136],[w18,w67,w82,w97,w119,w137,w150],[w18,w22,w67,w82,w97,w136],[w22,w67,w82,w97,w123,w136],[w9,w82,w97,w112,w118,w136],[w17,w67,w82,w97,w118,w136],[w0,w82,w97,w112,w118,w136],[w0,w82,w97,w98,w118,w136]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_l6_0 : LevelN true n98_T 6 n98_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 256 8 [0x465f464646462626,0x6047464647460a0a,0x170a5f465f464646,0x78080a0a0a7a022c,0x7c5f1726265f5f7c,0x43434326265f7d78,0xa08464626260a0a,0xa1462446a2a14617,0x2626262543430202,0x2a362a3626262536,0x422a432603262825,0x3626264343424e2a,0x362a363626262603,0x2d6d0287d28282a,0x2625360202434302,0x2a3626422c264226,0x36260f0f26be0f0f,0x202bebe02020326,0x422cf2420f282536,0xf26be0f0f3636f2,0x32636f20f]) n98_cfg (LevelN_nil true n98_T 5) rfl rfl (by decide +kernel)
def n98_d6 : List (List Nat) := n98_d6_0
theorem n98_l6 : LevelN true n98_T 6 n98_d6 := n98_l6_0
def n98_x6 := toC16 n98_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_len6 : 9 = n98_d6.length := by decide +kernel
def n98_d7_0 : List (List Nat) := [[w67,w82,w97,w118,w127,w136,w150],[w6,w67,w82,w97,w118,w127,w150],[w52,w67,w82,w97,w118,w136],[w57,w67,w97,w118,w137,w150],[w54,w67,w82,w97,w118,w119,w137,w150],[w22,w54,w67,w82,w97,w118,w136],[w67,w82,w97,w118,w136,w142,w150],[w54,w82,w97,w118,w136,w143,w150],[w54,w67,w82,w118,w136,w147,w150],[w9,w22,w82,w97,w113,w137,w150],[w9,w82,w97,w113,w118,w136,w150],[w6,w9,w82,w97,w113,w118,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_l7_0 : LevelN true n98_T 7 n98_d7_0 :=
  levelStep_fast (nl := 9) (nx := n98_x6) (hintWords 512 7 [0x944a250c0604818,0xa05018138984a26,0xa85627010a84e29,0x604e27168085827,0x9c1026050b85c2e,0xa4302e170b85c24,0x2830020108c4e02,0x60422f0109c140a,0xc030210700c1c03,0xc40603018c03021,0xcc0403198c86203,0xd46a021a0cc062b,0x80603040c41035,0x84c0f01008140a,0x80402078081e26,0xb85c0207898042a,0x81e2f010601e02,0x84a02040081e02,0x945c28140b85002,0x3c1e0f010a04a28,0xd80437010b8040f,0x804021b0d86c02,0xb84a2e0103c040f,0x81e2e0783c0425,0x402010103c1e02,0x180205008140201,0x40c010006c0207,0x2c0206008180206,0x4000105814020b,0x2c02030080c0200,0x1400051c0001601,0xe00a38028e00a03,0x74001c8000600,0xec063a018f07639,0xc0401070045802,0x60040a0c028043e,0x10c844213098142f,0x603003108603043,0xb03002220083018,0x2030450405c302c,0x604818010604602,0xa45218119188c18,0x6052231208c7847,0x604a3e128603024,0x604a0e1f0984a18,0xf87c27168a05002,0xb04e2a1589c042a,0x905c3e170604e02,0x12c4c0e1f0385c24,0x8c1027040b85c02,0x83021170b84618,0x200421170281418,0xa8500226008502a,0x1345027268984c2c,0x85028010a07c02,0x3c0428268389a28,0xf8542a1f0f84e4e,0x13c9e28130985028,0x98a016140944618,0x1440425128944a26,0x944e53161484a02,0x944a02128f80453,0x84a530714c4a02,0x984a25130947c0f,0x1487c3e139445028,0x154422e1708ca852,0x1008040020105c25,0x164b20a051008040,0x100804020100bc40,0x94301889860be40,0x984c25128b84a2e,0x94c225128944a5f,0xa8546030988c225,0xa0be25310944a25,0x944a5f128201028,0x1542d130c1883018,0x1546a031a80c4a16,0x154aa5d2a8c46255,0x20c8550180cba63,0x603008]) n98_cfg n98_l6 n98_len6 rfl (by decide +kernel)
def n98_d7_1 : List (List Nat) := [[w67,w97,w108,w118,w137,w150],[w14,w67,w82,w113,w118,w136,w150],[w6,w14,w67,w82,w113,w118,w150],[w10,w18,w67,w97,w118,w137,w150],[w16,w18,w67,w82,w97,w118,w137,w150],[w18,w20,w67,w82,w97,w137,w150],[w18,w22,w67,w82,w97,w137,w150],[w18,w67,w82,w97,w118,w136,w150],[w6,w18,w67,w82,w97,w118,w150],[w67,w82,w97,w111,w118,w136],[w67,w82,w97,w113,w118,w119,w137,w150],[w22,w67,w82,w97,w113,w118,w136]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_l7_1 : LevelN true n98_T 7 n98_d7_1 :=
  levelStep_fast (nl := 9) (nx := n98_x6) (hintWords 512 7 [0x1816662c9987a0b,0x2c1666030181666,0x2ccc0b3302c0c67,0x181659031981666,0x1a00c672c8f4b206,0x164d05934164d059,0x180c070302c0c06,0x2c0c0b0302c0c0b,0x18d4061a018d206,0xd0d26a349ac6867,0xa05071140b8502e,0xb85c282f8945028,0x1c8be28310a05c2e,0x1cc9c62270a05072,0xa0be283a820e874,0xa0de5037988e028,0x140a034018d40635,0x190a0351a954a050,0x2cee081a1d8a050,0x168b20b059640e59,0x4b20500814cc01,0x16406031a198cc05,0x164cc662c9a8b22c,0xd0f0782c8d0b259,0x4500459010b02e0a,0x1e46804018101004,0x16408042c80c0659,0x58f5153d164b259,0x201404050101404,0x10b20a05164f678,0x164b27a3d164b204,0x9814170bc582e5f,0x144042c151e01026,0xb84a25170a85602,0x450045f2f8084c26,0x8140a0b8285e02,0x1444c262f85c4c26,0x944a2a151e0a262,0x5cf47a140a0be7d,0xc2c168b05cc417,0x5c2c160b038060e,0xd00634018c46203,0x1546a0315808fc02,0x281402188c46a03,0x154aa343f0c46202,0xa04c02010a82e17,0x3c4c26010985026,0x84c25130944c02,0x854020783c1e26,0xa8040207808042a,0x86c2a1b0085402,0x8040f0103c0402,0x9450021703c1e2e,0x3c1e0f078084a28,0x3c5e020b83c0402,0x804080103c0402,0x4541002160081e0f,0xc41002010380802,0xb85c2a150984c7f,0x5c1402050bc2e02,0x9030160b060300a,0x1182e460b85c2e18,0xb0f87d2f85e2662,0x1102e020b8085817,0x1f43018359f0c47c,0x5c14080b97cfa62,0x17c2e02044590217,0x188be02]) n98_cfg n98_l6 n98_len6 rfl (by decide +kernel)
def n98_d7_2 : List (List Nat) := [[w3,w67,w82,w97,w118,w137,w150],[w0,w82,w97,w113,w118,w136,w150],[w2,w67,w82,w113,w118,w136,w150],[w3,w67,w82,w97,w118,w136,w150],[w67,w82,w97,w118,w120,w136,w150],[w6,w67,w82,w97,w118,w120,w150],[w67,w82,w97,w105,w118,w136],[w23,w82,w97,w118,w130,w136,w150],[w6,w23,w82,w97,w118,w130,w150],[w23,w67,w82,w97,w118,w119,w137,w150],[w22,w23,w67,w82,w97,w118,w136],[w67,w82,w97,w118,w136,w139,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_l7_2 : LevelN true n98_T 7 n98_d7_2 :=
  levelStep_fast (nl := 9) (nx := n98_x6) (hintWords 256 8 [0x34010516040e017f,0x7f01070651060b01,0x5f00050182590905,0x21703032602005f,0x168316020404030a,0x7d262626265f1616,0x1625255f7d345134,0x252e2516175f177f,0x262626255f25252e,0x25022c252c842525,0x2a7f7f8684852502,0x287f255f2525252a,0x7f2502875f258728,0xe8725870f022502,0x2e282e55165f1802,0x28285f2828287128,0x285f282e2e2e2e25,0x28022c282c88887f,0x8b7f7f8a4e892802,0x7f28028c5f288c8b,0xe8c288c0f022802,0xe0e7f508e5f8d02,0x22c2a8f02261726,0x250e2e7f2a2b0251,0x26085f5f08022582,0xa0a172608021626,0x265f171782908202,0x517d2626267f1717,0x5f7d2a2a7f7f8f51,0x5f2828257f7d7d25,0x28282816165f177f,0x281828262e262828,0x4e022a022a944e28,0x2e262e2828525295,0x1828252828287d28,0xa28020293280294,0x350342f02280a0a,0x3505028340e030e,0x334763103310303,0x3531355050020302,0x28020a0a02030350,0x228282828280202,0x28282826020f260f,0x28020f0f0f0f0228,0x2a02020f02022802,0x202365236025202,0xf2e02020f020f02,0x228282828022e0f,0x180f02020f0f0f0f,0x8020f02020f2f02,0x82626020f0f0202,0x4e28281828282808,0x972e2e2a2a274e27,0x2894182825282828,0x3128165016262693,0x3596765050080831,0x302010e01030335,0x2f28020a280a0299,0x182e2e424226260a,0x202181818033418,0x208189b0817182c,0x4624181818021893,0x947c189318184694,0x28289493937d987c,0x1828282818282828,0x2282e0e28262818,0x22a99999c4e2828,0x287d7d285252022a,0x280e282e28260228,0x9318930828082828,0xa0a280250342825,0x802280a]) n98_cfg n98_l6 n98_len6 rfl (by decide +kernel)
def n98_d7_3 : List (List Nat) := [[w23,w82,w97,w118,w136,w143,w150],[w2,w23,w67,w82,w118,w136,w150],[w22,w67,w82,w97,w123,w137,w150],[w67,w82,w97,w118,w123,w136,w150],[w6,w67,w82,w97,w118,w123,w150],[w42,w67,w97,w118,w131,w136,w150],[w6,w42,w67,w97,w118,w131,w150],[w42,w67,w82,w118,w135,w136,w150],[w6,w42,w67,w82,w118,w135,w150],[w42,w67,w82,w97,w118,w119,w137,w150],[w22,w42,w67,w82,w97,w118,w136],[w67,w82,w97,w118,w136,w140,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_l7_3 : LevelN true n98_T 7 n98_d7_3 :=
  levelStep_fast (nl := 9) (nx := n98_x6) (hintWords 512 7 [0x1344c2615008042a,0x83028011343028,0x1341c4d140085028,0x26532272703c0428,0xb84c2e14274542a,0x24c3093140a05026,0xa04c26280585025,0x945026170985c28,0x80482170b85c2e,0xa0048c410a11828,0x2301c8c140080482,0x20850821403c0428,0x14932994f1385028,0x10085010a4d0452,0x10080a050140a05,0x100140820101409f,0x5e2e1750828800a,0x981026130944a17,0x28c4c261285c4c0a,0x28942021500854a3,0xb8142e170b8542a,0x984c2e170904a08,0x9405170ba8c2e17,0x94140f0109404a1,0x3806550b008140a,0xc4aa55128581c03,0x2914831018c40631,0xd46a350100c0403,0x5c2e31188200608,0xdd5437010281402,0x86e081baac6e37,0x2b00437508086e02,0x86e37560286e02,0x2b05aaa1bab46e37,0xdca2371b8dca2ac,0xdd46aa1b8a95cae,0x2bc0457548dc6ea1,0x15d52571baa4ae02,0x8ae082ba90ae57,0x15c045705008ae02,0x15cae573f15d5257,0x94100812894ae91,0x944ab55aad04a25,0xdc4e515aad44ab4,0xb85cb65b09ca237,0xc04a255089546b4,0x2010552a8946055,0x15c687e0180caa55,0x80a0e028d46a57,0x9886025b8c4040a,0x984c2621828040a,0x5830182190c8643,0xb004020b85c2e16,0x5e2eab230203018,0x82ea1010281046,0x5c8c46120602e18,0x2c542a3518908ea1,0x9546a11228448a3,0x942e17130944a25,0x384a0e128980426,0x2ed4224128984c26,0xa8042a010a96eb7,0x905c25170904a2a,0x945c0e128385c24,0x2841025040b85c02,0x94aa16130994217,0x84c26130281e02]) n98_cfg n98_l6 n98_len6 rfl (by decide +kernel)
def n98_d7_4 : List (List Nat) := [[w0,w42,w82,w97,w118,w136,w150],[w42,w67,w97,w118,w136,w144,w150],[w42,w67,w82,w118,w136,w147,w150],[w67,w82,w97,w118,w124,w136],[w9,w82,w97,w112,w118,w137,w150],[w9,w67,w82,w96,w97,w118,w136],[w9,w22,w67,w82,w97,w136],[w55,w67,w82,w97,w118,w136],[w67,w82,w97,w118,w125,w136],[w49,w67,w97,w118,w131,w136],[w0,w49,w82,w97,w118,w136],[w49,w67,w97,w118,w136,w144]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_l7_4 : LevelN true n98_T 7 n98_d7_4 :=
  levelStep_fast (nl := 9) (nx := n98_x6) (hintWords 512 7 [0x984a25128944a25,0x9404020b8944c26,0x90e1712a1c4a25,0x21c1e02130082e25,0xb52025010390e26,0x2404a2a152dd6ebd,0x5942185f2f92025,0x2846e371bb006e55,0xdc04375b8098237,0x3046e02610dc0402,0x30c6e37010dc6ec2,0xdca2c2612dd8037,0xdd88c41b8dc6eb7,0x15d8a371528580a1,0x80452128946e37,0x94045325894a625,0x3c04c612894044b,0x9496020714d8c53,0x1458cc6128944a25,0x31d8e371badd6e27,0x3205c2e5092d4225,0x600402128b84a55,0x94300a128944a25,0x98040f13028040a,0xb0040f0783c1e02,0xd86c02050084a02,0xa80402078080436,0x81e02078080402,0x3c5c02050d84a0a,0x3c1e0f010085c0f,0x814bc07808040f,0x804020503c0426,0x14040201020040f,0x349004020101a05,0x101636020100402,0x602cd0680000001,0x8860a050582d18,0xa0fa281290c8602,0x10c5028218b88628,0x9804251b0085028,0x285028130a23028,0x1088425140285028,0xd8140a1b0d86c36,0x29aa281280c4a28,0x99aa0a050481418,0x608c1823028140a,0x32430d6231188c46,0x98140a6b3403046,0x35814d6050284cd6,0x29ac0a6b029ac0a,0x11830460c11814d6,0x61a0460c11a2646,0x1188cd3680608cc9,0x341aed323b4da047,0x10da0c964b248cd0,0xb8862e1310c4c26,0x1286e2e2190c5c43,0x10c4e2e218984c43,0xb886341710c5c2e,0x9886431b898862e,0xa04c281310c5c26,0x983028140981e26,0xdc6e432190c8643,0x10c6e37218dc4e43,0x10c5c431710c6e27,0xd81e2e1710c4e2e,0xa04c2a130a81e36,0x604c26050985026,0x983026130284c26,0x9830185e0981e26,0xd86c0a140a89c2a,0xa8302a150286c2a,0xd854361b03c302a,0xb8500a140d8140f,0xd86c0f0c0b85018,0x284c261303c6c28,0x603018078bc1436,0xdc040a052b05e08,0xd9c8021bb8c04e3,0x804e501029c802,0x20043601009cc02,0x2b014ac71ab1c602,0x9ce02012b558ad,0xd814021b2b5c8ac,0x89c02013a014e3,0xa854021b38c6c36,0x80402050d8042a,0x381c0e010d80436,0x944a2815008042a,0x984c18128604a28,0x6004020103c0426,0x8300f0103c1e02,0x8040f07808300f,0xa8042a0103c040f,0x86c2a1b0085402,0xa0040f0103c0402,0x3c1e0f010945025,0x308040f07808040f,0x3c040f1b8081c0e,0x3c1e021b03c0437,0x8040f0103c0402,0x309d22c01008040f,0x984c36130d84e9,0x986020783c1ec2,0x86ce91b3a58402,0x9d2020783c1e0f,0xd8040f078085802,0x3c04361b0086c02,42]) n98_cfg n98_l6 n98_len6 rfl (by decide +kernel)
def n98_d7_5 : List (List Nat) := [[w49,w67,w82,w118,w136,w147],[w2,w49,w67,w82,w118,w136],[w67,w96,w97,w118,w131,w136],[w67,w82,w97,w118,w133,w136],[w13,w67,w82,w97,w118,w136],[w17,w67,w82,w97,w118,w137,w150],[w67,w82,w97,w112,w118,w136],[w67,w82,w97,w118,w134,w136],[w82,w96,w97,w118,w136,w143],[w0,w67,w82,w96,w97,w118,w136],[w0,w82,w96,w97,w118,w136],[w67,w96,w97,w118,w136,w144]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_l7_5 : LevelN true n98_T 7 n98_d7_5 :=
  levelStep_fast (nl := 9) (nx := n98_x6) (hintWords 512 7 [0x8040f010381cc6,0x3c043607808a402,0x81e0207808040f,0x31c4e0f0103c1e02,0x3184ac612b180402,0x94040f0783d8c02,0x31c6c0263b184ac6,0x3c040f010080436,0x3c0402638098e02,0x3c6c25128d8040f,0xb81e0f17008500f,0x91628442205002,0x3c5028140a11602,0x3c040e072201e28,0xd81e02160080402,0x81e020103c1e02,0xa110020122c040f,0x3c1e88012205088,0xd916360122c040f,0x81e02078080402,0x1386e020103c1e02,0x2b86e37570dc0437,0x80437050d9c60a,0x86c361b38c0437,0x86c37010dc6eae,0x804021b8086e37,0x86e021b0080437,0x804ea1bab86eae,0x86eae1b0dc0437,0x81436010dc2237,0x940436010dc0402,0x944a25129480402,0x981e02050946c0a,0x3c1e0f01098040f,0x28042501148040f,0x3c04021b1486c02,0x3c0402010a80402,0x284825050081e02,0x8042e0503c5c02,0x3c04020783c1e0f,0x281e0217008147d,0x81002078080402,0x10c5c26218985c43,0xb886372190c862e,0x3c04433e8b85c2e,0x10c0402218085c43,0xa0500a218b85c43,0x81e0f0783c040a,0xdc04432190c8643,0x10c6e02218086c43,0x10c5c431710c040f,0xbc04021710c1e2e,0x2c020502004040a,0x40e062d0181601,0x8080402804b205,0x8020a010080603,0x340180c058d80804,0x5a32170b345a0d0,0x986e26130984c16,0x984c26130985c26,0x4604c26130984c26,0x9a3426130984c26,0x985426170dc6e2e,0xa84c26130984c4a,0xdc1e37150a89c37,0x985c261b8a8544e,0xa05c28170984c26,0x981e28171f4502e,0x984c268c8984c26,0xd86c0f133c04c26,0xa05c281b8dc580f,0x1f41436140285c28,0xa01e26141f44c28,0xdc6e2e078d86c36,0xdc6c361b0dc142e,0x3c6e2a3e8dc547d,0xb85c371b0d86c37,0x1f45c2e050b85c7d,0xb8fa7d170285c2e,0xd8142e170b81e36,0x20fa7d3e83c5e0a,0x854020103c042f,0xd80436013c4044f,0x81e02010086c36,0x13c0428010a0040f,0x3c0436078081c0e,0x81e0207808040f,0x13c1e26010981e02,0x13c1e0f010a09e28,0x8504f1413c040f,0xa05028140081e0f,0x88602010a01e0f,0x3cfa0f1290c8602,0x10c5028218b8860f,0x941e28050946c0a,0x4681e26010a00402,0xa050be078084c0f,0xa00428128a04abe,0xd884420103c500f,0x3c6c0e0703c1e36,0x804250783c060f,0x3c040f8d83c042c,0x946c255f0944abe,0x81e02078a01e36,0x9e6025f0085802,0x804361b0d80436,0x397c02078081e02,0x3c1e021b03c040e,0x2f8040f0103c0402,0x2f81e0f010957c25,0x8040f07808040f,0xdd8837010dc9c37,0x9d236748d98837,0x86e020783c1e0f,0xdc04371bb106e02,0x3c04021b8dc0436,0x80437010086e02,0x86ec41bb106e02,0x988021bb101e37,0xdc040f078086e02,0x3c04361b8086e02,55]) n98_cfg n98_l6 n98_len6 rfl (by decide +kernel)
def n98_d7_6 : List (List Nat) := [[w67,w82,w96,w118,w136,w147],[w2,w67,w82,w96,w118,w136],[w67,w72,w82,w97,w118,w136],[w67,w82,w88,w97,w118,w136],[w0,w82,w97,w118,w143,w150],[w82,w94,w97,w118,w136,w143,w150],[w29,w82,w97,w118,w136,w143,w150],[w0,w82,w97,w99,w118,w136,w150],[w0,w82,w93,w97,w118,w136,w150],[w0,w82,w97,w118,w136,w141],[w2,w67,w82,w118,w147,w150],[w65,w67,w82,w118,w136,w147,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_l7_6 : LevelN true n98_T 7 n98_d7_6 :=
  levelStep_fast (nl := 9) (nx := n98_x6) (hintWords 512 7 [0x1f41e02140080425,0xa04a281283c040f,0x94040f0783c1e02,0x8040f010a04a28,0xd8a436011480452,0x81e02078080402,0x1f41e02010940452,0x81e020103c1e02,0x3c040e07038040f,0xb8fa25129f4040f,0x10c5c431710c5c2e,0xb8862e2190c8643,0x10c5c43218b85c43,0x80443078b85c2e,0xb8862e140b88643,0x3c1e02140a05028,0x10c862e218081e0f,0xd886370110c8637,0x81e431b8088602,0x10c5c2e218d85c43,0x85c437a03c5c02,0x984c020783c042e,0x985426130984c26,0x984c26130984c26,0x984c26050984c26,0xa84c26133d44c26,0x984c26130984c4a,0x984c26130984c2e,0x98240a130984c26,0xa84cf0130984c26,0x28140a050a8542a,0xa8544e1503c140a,0xa01e0a05028140f,0x28140a078a05027,0xb886431b8dc860a,0xb85c431310c5c26,0xa01e0a050281443,0x10c5c4307bd85028,0x10c864a170dc862e,0xdc862e2190c6e43,0xdc6e431b8288637,0x10c5c2e218ddee43,0xb8862e1710c142e,0x285c43170b88634,0x10dec2e218b85c43,0xa8140a050285c2e,0xa04a25140a84a18,0x381c0e0c0943025,0x601e0e130981e0f,0xa8502a128a9780f,0x985436800a85a4e,0xa81c0e1503c5426,0x98502514094500f,0xa01c0e1403c5026,0x381e17130982e0f,0x981e0f6483c1c18,0x8540f130981c26,0x138042c140a89828,0x984c2a150f87c27,0xa07c02268a04e4d,0x389a28010a05002,0xa0503e07808504d,0x8c2e4f278a04c26,0xa84c26280585090,0xa09a26130a80402,0xa00418140089a9d,0xa09a0e268a00428,0xa93299139381e02,0x985026140a13a2a,0x952617498a05028,0x944a26131402c28,0x944a5f128944a25,0x945884128944a9d,0x2110a2501094042c,0x944b07839fcff06,0x21c4a253f894be25,0x8fe250121cbe25,0x390e254383c0425,0x944a558417c3002,0xa05028128944a25,0x2404a02128092025,0x94302d5bade122d,0x940487480950e25,0x2f90e0f012f80417,0x2404a90128081c87,0x94aa83508617cbe,0x944a25128600402,0x3c300f0c0943025,0x94042c070381cbc,0x86c361b0086c02,0x8040f0103c0402,0x946c020c008040f,0x3c1e0f078084a36,0x8300f0783c0402,0x601e020103c1e02,0xb81e0f0103c040f,0xdc5c37170a05c28,0x381c0e120b8482e,0x3c5c2e0703c5c2e,0xa04a281b8dc4a0f,0x3c5025140945025,0xdca42807838500e,0x946e521bc34a451,0xdca40e1b9481e37,0x901c0f3e8944a7d,0x3d01e7d07b241e0e,0x944a0f078b85c0e,0x1484a02288084a25,0xf804531289ca62c,0x14c4a02128940425,0x947c0f01094a60e,0x1444a25128944a25,0x8ca852290f87c27,0x4a252a8d04a82]) n98_cfg n98_l6 n98_len6 rfl (by decide +kernel)
def n98_d7_7 : List (List Nat) := [[w48,w67,w82,w118,w136,w147,w150],[w67,w82,w118,w136,w146,w147],[w2,w67,w68,w82,w118,w136,w150],[w2,w64,w67,w82,w118,w136,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_l7_7 : LevelN true n98_T 7 n98_d7_7 :=
  levelStep_fast (nl := 9) (nx := n98_x6) (hintWords 512 7 [0x14c4a02011484a25,0x896250114c9625,0x318a60f013184a25,0x944a25258081c53,0x2dc4e51633184a25,0x2844ac7639384ab7,0x94aac8140a1424b,0xd84a52010084a28,0x3c1e0f078086c25,0x3c040f3e83c0402,0xd80452128944a25,0x81e02010086c52,0x148040207808040f,0x3c040212808a402,0x81e7d07808040f,0x3c047d12894fa0f,0x381cf43e83c1e0f,0xa05028170a05c0e,0xb896281417c504e,0x1fc505f140b85c2e,0xa0042c160a11088,0x230be28460a11202,0x3c0428011fc5002,0x4449c0207230508c,0x238be8d45a2cfe7f,0xa05c28170a05050,0x2085c2e170b84a28,0x2310428460a00402,0x2305002012085002,0x208500f010a1180e,0x266244e140a10428,0x1404293412089c99]) n98_cfg n98_l6 n98_len6 rfl (by decide +kernel)
def n98_d7 : List (List Nat) := (((n98_d7_0 ++ n98_d7_1) ++ (n98_d7_2 ++ n98_d7_3)) ++ ((n98_d7_4 ++ n98_d7_5) ++ (n98_d7_6 ++ n98_d7_7)))
theorem n98_l7 : LevelN true n98_T 7 n98_d7 := (LevelN_append (LevelN_append (LevelN_append n98_l7_0 n98_l7_1) (LevelN_append n98_l7_2 n98_l7_3)) (LevelN_append (LevelN_append n98_l7_4 n98_l7_5) (LevelN_append n98_l7_6 n98_l7_7)))
def n98_x7 := toC16 n98_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_len7 : 88 = n98_d7.length := by decide +kernel
def n98_d8_0 : List (List Nat) := [[w42,w67,w82,w97,w118,w137,w150],[w67,w82,w97,w118,w127,w137,w150],[w52,w67,w82,w97,w118,w137,w150],[w11,w54,w67,w97,w118,w137,w150],[w20,w54,w67,w82,w97,w118,w137,w150],[w22,w54,w67,w82,w97,w118,w137,w150],[w54,w67,w82,w97,w118,w136,w137,w150],[w54,w67,w82,w97,w118,w136,w150],[w6,w54,w67,w82,w97,w118,w150],[w82,w97,w113,w118,w130,w137,w150],[w9,w82,w97,w113,w118,w137,w150],[w11,w67,w97,w113,w118,w137,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_l8_0 : LevelN true n98_T 8 n98_d8_0 :=
  levelStep_fast (nl := 88) (nx := n98_x7) (hintWords 512 7 [0x1c0a04028100804,0x240805038140805,0x100805068100805,0x100a08020100a08,0x141404020141c04,0x1408040283c0804,0x240804020100805,0x100804020100804,0x140a04020100804,0x1c0e05048140a07,0x1c0a070281c1605,0x341205038140e05,0x240a09028241205,0x582c16048141205,0x5c2c170c0602e16,0xe000b0582c16,0x7c001f0f830000c,0x340000068003e09,0x340004000340000,0x1800060000800,0x240e0704830000c,0x1f0f8800e00,0x2c3e1b0f81c0e0b,0x840e1f03800261f,0x2400070c01c3e07,0x34120000024120d,0x34120800010120d,0x1a09068241a09,0x4000108001209,0x20420e000800018,0x601e000707c1000,0x44c46220f828000a,0x3c1e028a0843018,0x3c040d078100404,0x81602038080e02,0x24120f010281e04,0x3c44020c03c1002,0x200408010380408,0x81a09048081c02,0x34120c060241802,0x81e0f010301a0c,0x24040d0783c1e02,0xd86c021b0080e02,0x80402010080436,0x34120d048080402,0x3c1202010241e02,0x81e0f010081209,0x3c1e020103c1e02,0x41e02078080515,0x2c03160f87c020b,0x7c02010f804261f,0x1402050087c0201,0xc02030081c0e07,0xf47a010f8047401,0x7c00080082c1605,0xc6c01040004001,0xd80236018200208,0x2c6c3a05004143a,0x416051e8047a0b,0xc0203008000200,0x147000058041601,0xe00a380280c0a00,0x4000018007005,0xe8063c1d880003a,0x841009008087603,0x240208070840408,0x1c0e01008100801,0xc0605068340a01,0x862e180c0f80000,0x84041b010844234,0x8440080b0585834,0x280402040200408,0x802c2110858040a,0x847c030000c0020,0x81418050240202,0x100209008284418,0x140207038040204,0xc7c180c0141a0d,0x603018000007c03,0xb05818010fc0418,0x81018100202e18,0x8140a010081008,0x8080400c0604818,0x604641000600020,0x6030180c0603118,0x5858340c0083602,0x802080c08c1016,0x2430010f8f83009,0x601c02170380418,0x83048040b89008,0x60140e05060040e,0x42c18108581e02,0x101a18008307c04,0xb45028140945025,0xf802071f01c023b,0xc6e211b8f80e1f,0x840a0d1f0340a03,0xb84a2e128b81a09,0x847c3e0008c002e,0xc3018118607c21,0x8430030c0600603,0x606e18170603028,0xb030370c0b8922b,0x60142e0b8605c4a,0x385c0a0c0605d13,0xb81c180c0ba3218,0x285c1205060300f,0xdc6e258a83c3018,0xb83028120605028,0xa04a28128a04a18,0xa05025140604b1a,0xb86e37170a05025,0xf86e3c138b46e27,0x9c30371e09c5a37,0xb84a2e1b8603037,0x94482e8d8945c25,0xf84a2e170945c2e,0x6030180c0f85223,0x200618108623018,0xc1c030400c1c03,0xc06030180c0603,0xc42031a80caa03,0x6030030c0843021,0xc362b0c00c3003,0x586a561a0600618,0x6007140c0200616,0xc14180780c1018,0xc06030183c300a,0x586a18018842c50,0xca0032800ca003,0x15c06350195c0650,0xcae032b8ec0658,0x1546a551a9546a57,0x2c30180c060aa35,0x10080b059641659,0x1681659020100804,0x10080402164160b,0x2c160b0582c160b,0x7cb25902030080b,0x100809021641859,0x30b20c020100804,0x100859061641859,0x100804020100808,0x100804020640804,0x100804020100804,0x58b204068100804,0x102e590b9642c59,0x100804020100804,0x2c2c160b0582e16,0x164120d0602c1a0d,0x341a0d048301a59,0x341a0d068100804,0x34b20b068341a0d,0x10080d0596c1859,0x170165b2d1641a0b,0x60165d058581659,0x164b20d06964b40b,0x30b20c2c970b20d,0x20b259061641859,0x34080d04010b204,0x58b204068101a04,0x170b2182e164b859,0x4782c180b474bf1c,0x2cb20b05998cc0b,0x4c160b0582c1659,0x2c160b059981666,0x2c160b2d02c171f,0x2c160b0582c160b,0x2ccc0b3302cb23d,0x198b80b05998b20b,0x2ccc0b3302ccc0b,0xf4b259058f4b266,0x164d05934164b859,0x19810592c9a0b268,0xd0160833170b20b,0x2c16660402c1066,0x2ccc0a05828cc36,0x164d4591a164d259,0xd0d26a349ac685c]) n98_cfg n98_l7 n98_len7 rfl (by decide +kernel)
def n98_d8_1 : List (List Nat) := [[w14,w67,w82,w113,w118,w137,w150],[w18,w67,w82,w97,w118,w137,w150],[w67,w82,w97,w111,w118,w137,w150],[w20,w67,w82,w97,w113,w118,w137,w150],[w22,w67,w82,w97,w113,w118,w137,w150],[w67,w82,w97,w113,w118,w136,w137,w150],[w67,w82,w97,w113,w118,w136,w150],[w6,w67,w82,w97,w113,w118,w150],[w67,w82,w97,w118,w120,w137,w150],[w67,w82,w97,w105,w118,w137,w150],[w23,w82,w97,w118,w130,w137,w150],[w11,w23,w67,w97,w118,w137,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_l8_1 : LevelN true n98_T 8 n98_d8_1 :=
  levelStep_fast (nl := 88) (nx := n98_x7) (hintWords 512 7 [0x164126c360301209,0x1c18092d01c120c,0x241a0c2c8301859,0x1641259049641259,0x24126c3601cd86d,0x30d85c06030d859,0x1b0186c061b0186c,0x1641807361b0186d,0x1cda072e1b4b407,0x1640e6d039b40e6d,0x1b0186e36164d808,0x164d80c36030d80c,0x170b2702c970b26f,0x36426f381be405f,0x20b20402010080d,0x1680e590982e440b,0x24b20b2c86c0e65,0x101259069641a59,0x5810590717c0804,0x28b22291838b208,0x2c080b079641417,0x10b2042c8101804,0x34080d020101a04,0x1641604068101a04,0x17016652d1641859,0x5c1634058581659,0x164b20d2c964b40b,0x164185906164180d,0x170b2162e164b20c,0x494b8590b970b324,0x2e4e160b85a4c5f,0x101804060100402,0x8140f020101e02,0x100404068101a04,0x81e0402008040f,0x3c0402058081604,0x2c0e02058080e02,0x804021b02c6c02,0x80402010080402,0x3c0409078341e09,0x3c1e02068301a0c,0x3c040f0683c0402,0x3c44020b83c1002,0x200408010380408,0x3c0404020081c02,0x81e1707808040f,0x805280783c040f,0x3408040683c040f,0x164b2090581c0e0b,0x100808070580409,0x581016040100802,0x4a430183f964b216,0x582c160b0584216,0x858161a0d0685c,0xd068790d8580416,0x5810080b1706816,0x38041604490b816,0x280402040202c08,0x1fc2c590b164040a,0x1c160d020101a16,0x812592c8241607,0x100404020284417,0x1fc30180505c1404,0x9030592c9fc2c16,0x1002e400b85c2e18,0xb02e2c3d9f6385c,0x170f63f0b8082e02,0x2810172e1f43018,0x200408929702e17,0x5c140f0105c0408,0x200b2182c808140a,0x842c170bca82e5f,0x34be160b0582c16,0x101a7f068102c04,0x1f44c26130944c25,0x82c02160586834,0x1fc0e0b1a1443616,0x585407058d0165a,0x1f42c18150a8682a,0x1fc120d3e964125f,0xa04a28128a0b20c,0x82c082f8581028,0x4acfe1602058080e,0x981c020b0100404,0x84c48040589008,0x282c0a078082c0e,0x1fcfe592f964040e,0x58305f0b9fc2c16,0x582c180b0582c16,0x605026150985416,0x5c4c17130605024,0x9a3a250b8984a17,0x944d2c1285c4c25,0x945426130944c26,0x5c582a288a0547d,0xac54171305c4c4a,0x1ac5451270a89217,0x1fcd62a28938544e,0xa02e2a15060542a,0x480507d128a03018,0x965a283e8945025,0x5c4a28140945028,0x284d260b85c4c0a,0x9a5c170b8981c17,0x284d280785c2e0e,0x1fc1e26090282e18,0x602e180b9fcc45f,0xc4aa160b05a5417,0x14122160b244aa31,0x3862080b140aa55,0x582c16070581031,0x24462910b8582c16,0xc42c5010858a031,0x5862550b0586216,0xc4aa312a8c63c55,0x2446850489f4aa91,0x586216189582c34,0x1f868910d8586891,0x5d2218488d06891,0x140fa55280583050,0x58aa502a940ab21,0x2063270b0586208,0xc41416050c41e16,0x3000170c0602e0f,0x30000c2c8001800,0x180000030000c,0x1200020001800,0x30000c000300004,0x18592c8301800,0x2c0000490f4b45a,0xf40e00058300e0c,0x1687a181e8d07a34,0x18002c830b200,0x3000092c810b209,0x30b20c2c830b20c,0x6800060340059,0x380092000600092,0x1c0c04000100c,0x88180a00028180f,0x3260340c0625e93,0x30180c060300402,0x8180f0203c1202,0x3c040c060301804,0x301e0f07808040f,0x3c0402060081802,0xf40e02058080e02,0x804021b0f46c02,0x80402010080402,0x100409078301e09,0x3c1e0206030180c,0x3c040f0603c0402,0x3c44020c03c1002,0x200408010380408,0x3c040f078081c02,0x8040f07808040f,0x81e02014c41e0f,0x10080b00030000f,0x200000000200004,0x30000c000301800,0x164b20b060001800,0x3e0b2d168000c,0x2c2c0b000100800,0x164005a058601696,0x240804048000059,0x1641859061641800,0x58000c06800b20c,0x124000c0012400,0x100004000100004,0x666160c05a6493,0xf4020b008f4020b,0x4b201008040201,0x406012d0f47a68,0xf4023d008f40203,0x10010582cb21f,0xf40208000f40292,0x46803040041003,0xd8d00a00828d03d,0xf4160b059647a01,0x400920087c0001,0x2c020b0080c0203,0xc066800164b200,0xc005934164d059,0xd124001d0006800,0x34018e80698]) n98_cfg n98_l7 n98_len7 rfl (by decide +kernel)
def n98_d8_2 : List (List Nat) := [[w20,w23,w67,w82,w97,w118,w137,w150],[w22,w23,w67,w82,w97,w118,w137,w150],[w23,w67,w82,w97,w118,w136,w137,w150],[w23,w67,w82,w97,w118,w136,w150],[w6,w23,w67,w82,w97,w118,w150],[w67,w82,w97,w118,w123,w137,w150],[w8,w67,w82,w97,w118,w137,w150],[w67,w74,w82,w97,w118,w137,w150],[w42,w67,w97,w118,w131,w137,w150],[w11,w42,w67,w97,w118,w137,w150],[w42,w67,w82,w118,w135,w137,w150],[w14,w42,w67,w82,w118,w137,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_l8_2 : LevelN true n98_T 8 n98_d8_2 :=
  levelStep_fast (nl := 88) (nx := n98_x7) (hintWords 512 7 [0x8100c040380202,0x100208008201c0c,0x240207038040204,0x301824b259,0xd042219a0603099,0x24810160b0d00402,0x80408040081034,0x842c1610808140a,0x6001a1e52492,0x284401010d13203,0x4142206008140c,0x1c020102010020a,0x6012592c8240207,0x990180d3218,0x605802010603018,0x2004080c2481017,0x60040a050080408,0x608092200903018,0x268001800248f618,0x6030180c4d43093,0x202c161a0080418,0x301c02008203093,0x8180d0c0041899,0x1201028070084a0e,0x81c02141201025,0x3c0428050381428,0x43093108582c18,0x101a18008313204,0x1445028140945025,0xd0025a4c81c0234,0xc68521a1480e3d,0x264120d3e9641203,0xa04a28128a0b20c,0xd132990024c0028,0xc3018498613234,0xd030030c0600603,0xac5018128603028,0x5c3028160a03025,0xa03025978a01425,0x604b36140384a0a,0x285028078941c28,0x4c41e28140284a12,0xa03028140945025,0x4c85025120605018,0x966e28128a03025,0xa04a28140945018,0x138a428128945028,0x1449c5227260a451,0x1483052292653052,0xa04a28128a03052,0xa050259c0a0fa25,0x2512699128a05025,0x4d430180c0603099,0x380608018606818,0xc06030700c1003,0x15406030180c0603,0x6068031a00ca003,0x6006180c00c3034,0x14068030c00c6803,0xe60500400c2c16,0x28a00f01820a018,0xc0603079401403,0x58a016280600603,0x1403003999400621,0xcaa032800ca003,0xd068033f0d00650,0x140aa500c00c3003,0x60305528154a055,0x2408070202c3018,0x101a04068301a04,0x10100d020101a04,0x101a04020341a04,0x24080d02034080d,0x2d3e07058240e07,0x2c0e070582c0e9f,0x1c16070581c0e0b,0x3412090382c0e0b,0x341a09048341209,0x241a09040341209,0x10080d04834120d,0x27d3e9f0b0593e04,0x341c0d9ca7c2e17,0x3c1a0e068201a08,0x284440d05034140d,0x10093b0b05c2d3a,0x100a07028100a04,0x100809020140e05,0x100a08020100a0d,0x141404020141c04,0x1408040283c0804,0x100a09020100805,0x100804020100804,0x140a05020100804,0x1c16050381c0a05,0x140e05038140e05,0x240a09028240a07,0x581205048141205,0x5c2e170b8582c16,0x82c160b0582e16,0x10040a07810080f,0x30080902008040b,0x100404068101a04,0x81e0402008040f,0x1c04070103c0404,0x8140f048081602,0x5c1e0801024120f,0x81c020403c4402,0x10040e010200408,0x81602038081204,0x80402010d81636,0x341202010080402,0x80409078081a09,0x3c0402048241e09,0x8040f07808040f,0x1d4c0f01008040f,0x1c0ea60381d4e5a,0x1d4c080381d4c9f,0x2980e0703a980e07,0xd80e07530200e07,0x1c0ea60501c0ea6,0x1680e075301d4e36,0x2980ea6542995007,0x2a14ca8532a14c07,0x29cca0753a9950a6,0x1d4e0703a9c0e07,0x1d4e075381d4e07,0x2a53e070581c0ea7,0x1d3eaa5527d3ea9,0x1c0e070381c0e07,0x167aa9552a678a1,0x2c0a0b0282c0a0b,0x14160b0282ccc05,0x1c0e0b028141605,0x2c0a0b0282c0a07,0x2c0a0b059981605,0x2c0a9f058200a1f,0x14100b05814100b,0x28160b028d81608,0x19816051b02c1405,0x2ccc0b1e82c160b,0x1981666059981666,0x27c0a1f1c014cc0b,0xe00a38028e00a38,0x27d3e6934a7c7005,0x1a8d2b15827cd46a,0x1d640d06ac96069,0x35640d042c80eb2,0x2c81ab2068341a08,0x2c9660d59035640d,0x35640d590356407,0x2c81ab206835640d,0x2cd640d59035640d,0x1d66070faccca07,0x2cc0eb30381d6607,0x2412075981d6607,0x2d13e9f180c13e09,0x341a0d068353eb4,0x2d0613e508341a0d,0x641209028167e30,0x1b01205048141205,0x14280c048240a09,0x241205048140e05,0x240a09028240a0d,0x140a0c049b01205,0x141209048140a05,0x240a09028201209,0x1cd805048141205,0x1b0186c061b01805,0x14d80c36030d80c,0x1c0a074f8140e07,0x840e05038140e05,0x90e07012084de6f,0x426f381bc4821]) n98_cfg n98_l7 n98_len7 rfl (by decide +kernel)
def n98_d8_3 : List (List Nat) := [[w20,w42,w67,w82,w97,w118,w137,w150],[w22,w42,w67,w82,w97,w118,w137,w150],[w42,w67,w82,w97,w118,w136,w137,w150],[w42,w67,w82,w97,w118,w136,w150],[w6,w42,w67,w82,w97,w118,w150],[w67,w82,w91,w97,w118,w137,w150],[w67,w82,w97,w118,w128,w137,w150],[w67,w82,w97,w118,w130,w136,w150],[w6,w67,w82,w97,w118,w130,w150],[w67,w82,w90,w97,w118,w137,w150],[w67,w82,w97,w118,w124,w137,w150],[w9,w67,w82,w96,w97,w118,w137,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_l8_3 : LevelN true n98_T 8 n98_d8_3 :=
  levelStep_fast (nl := 88) (nx := n98_x7) (hintWords 512 7 [0x8100d040100a02,0x101a04028201c0d,0x140a07038141a04,0x596e160b0141a0d,0x582c16a006030b7,0x27c10210b0d00402,0x80408040081016,0x842c160b008140a,0x2dc429f4fa7c42b8,0x1404165b8582c16,0x881a02050341404,0x340804068100a0a,0x341a050281c0e05,0x2dc2c165b8603005,0x804170b85c2e9f,0x4e53e4004060302c,0x201002050208017,0x5c3002050280402,0x27c48b9201004818,0x2e974184f8913e9f,0x582c170bd042ea1,0x2030161a0080416,0x340802028202ca1,0x81a040b0141ab7,0x1201025070084c0e,0x981c02129201026,0x81c0a130281e02,0x58080d108582c16,0x984a0406adc1a04,0x28442b8130984c25,0x2dc0a075b81c0ab0,0xa86e2a1b8a80e0b,0x356e0d02885422a,0xb84a2e068244205,0x2dd3ea15b8b85c25,0x6142175b8582cb7,0x5830160b0582c16,0x5c4c170b8982c16,0xb858370b8985637,0x9a7425050983018,0x5084a0e130284a17,0x3c4c26070942e26,0x481426130284abc,0xb84c37130a81e25,0x9448181405c4c18,0x942e26128984a26,0x984a26130944d43,0x905c375f8dc5c26,0xa86eb1154f06e2a,0xa85437588aa8837,0x4f84a2e1b8a85437,0xba8a2517094482e,0xb85c25170b84a24,0x602eb751a856e25,0x582c16a085c3017,0xc41055071541031,0x15d2255188c4aa0e,0x586a552a8d52257,0xc42e160b0582c16,0xc456570b0c42c16,0xc430161a8d0ae16,0x20aa1618cecaa08,0x1541431051541e31,0x586a312b8c5220f,0xc4aa210b1402c31,0xd46255189546255,0x15d22211a95d7057,0x244ae912bac1233d,0x15442359f9546a57,0x6030172a8d4aa35,0x240005000100017,0x2418000c8240800,0x1204020000800,0x100a09,0x800020000800,0x6c1207028240004,0x141200098240e05,0x140e07000140a05,0x140e0503814001f,0x8040281c0a07,0x2000090007c0009,0x241200040241200,0x24000a04824000e,0x240a1f048001e09,0x240a09028240a00,0x42000b0001205,0x5c2c24108900017,0x800010004216,0x18000100004,0x800078000018,0x8000400010000a,0x2c0802000100800,0x2c6c02000081602,0x80e02078000036,0x804020101c000b,0x306c00010080402,0x241e0d078240000,0x8040f078081e00,0x5c000800008140a,0x1e00110001000,0x8804000b8280002,0x81000040081c00,0x81e0202010040e,0x9854261503c0402,0x284d321405c4c28,0x9814260c0601418,0x324301713060140a,0x984c0a130983026,0x3289c0a140a89c2a,0x5c4c2c15029942a,0x3249c2a158a82e26,0x28142a150d9962a,0xa01428138282e2a,0x1f450171305c4c24,0xa06cc9143244e28,0x603017140281428,0x281436050d81418,0x981c17650281417,0x3c2e0e133242e17,0x98140a090284c26,0x202c160b2f01e26,0x2441016040586231,0x201008280202c08,0x20620e188201008,0xc522170b0581c16,0x4cca016189406291,0xc42c16040581031,0x286216040206208,0x1d81050489d92231,0xc468910433122cc,0x29222b488586216,0x1401050198202e0a,0x1f4a016188586221,0x5830160b8281450,0xc41e16050201408,0x1c0a0f18828140a,0x240809048140a07,0x1408050c8241809,0x50120c048241209,0x30180c060301805,0x14180c06030180c,0x240a070281c0a09,0x1412050281c0a05,0x1c0a074f8140e07,0x140e05038140e05,0x141a09048141209,0x201209028201204,0x241205070241205,0x240a0f048240a0a,0x141205048240a0d,0x844209028240a09,0x8448180c0904221,0x81a21108603024,0x281a0d068343002,0x101408010281a18,0x3c1e02020081a0f,0x81a0a0503c0402,0xd8040a01034042c,0x1c040f010086c36,0x80402038081602,0x341402010080402,0x3c1a0f048081436,0x81e0f0103c0409,0x3c1002010281402,0x3c040401020141c,0x8141805008040a,0x200408010380422,0x3c0422110081c02,0x3c040f0100a8c0f,0x40a0201014140a,0x30027d060341205,0x30180504814180d,0x81a48010301805,0x300801010281402,0x301804068300347,0x4b40105030180a,0xd8000a050d86c0c,0x306c0301830000c,0x341a00c05028180d,0x180c5203036]) n98_cfg n98_l7 n98_len7 rfl (by decide +kernel)
def n98_d8_4 : List (List Nat) := [[w9,w22,w67,w82,w97,w137,w150],[w9,w67,w82,w97,w118,w136,w150],[w6,w9,w67,w82,w97,w118,w150],[w44,w67,w82,w97,w118,w137,w150],[w50,w67,w82,w97,w118,w137,w150],[w56,w67,w82,w97,w118,w137,w150],[w67,w69,w82,w97,w118,w137,w150],[w43,w67,w82,w97,w118,w137,w150],[w67,w82,w97,w118,w129,w137,w150],[w14,w66,w67,w82,w97,w118,w137,w150],[w55,w67,w82,w97,w118,w137,w150],[w67,w82,w97,w118,w125,w137,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_l8_4 : LevelN true n98_T 8 n98_d8_4 :=
  levelStep_fast (nl := 88) (nx := n98_x7) (hintWords 512 7 [0x2814120506014d1,0x60800a0502808d1,0x3408040201003040,0x28300a68b4080d2,0x2814d10c340140a,0x29a20a05011a204,0x34414d10534414d1,0x100301905029a20a,0x1023840200608018,0x341a040693408018,0x350804069b40140a,0x2814d068349a4d0,0x29a0d069101a0d0,0x2a921864b41a00a,0x28140a0c340300a,0x603025158603025,0x604a7d128604a2c,0x384a170c0604825,0x941c180c0959218,0x28141205060140f,0x943025a303c3018,0x9430258e8944a18,0x28300a0c060140a,0x94301812b243025,0x95b0180c028300a,0x329b0ca6c829b225,0xd9aed816b646c0a,0x28301805029b018,0x32592251b0299425,0x60140aa40604ac9,0x601436050d81425,0x52430ca05028300a,0x380608018619e18,0xc06030700c1003,0x15406030180c0603,0x6010030400d9e03,0x6006080400c30cf,0xc68030c00c5603,0x84aa18019f4aa18,0x28140f018582c16,0xc0603078601403,0x15430038f1540603,0x202c080b0581003,0xcaa030b00c1403,0x2198036636806da,0x330aa080c00c1403,0x601055050283008,0x2412050c028100a,0x240a0c048100a04,0x140e05048140e05,0x141a09048141209,0x201204028201209,0x241205070241205,0x1c0a0f048240a0a,0x301209048140a07,0x301c0c060301805,0x141e0e0703c1c0c,0x1c0a09028140e05,0x140e0503ac00a07,0x240a070281c0a07,0x241205048240a0d,0x141c09028381205,0x3c1c160b0381209,0x381c240703c1c0e,0x8080e040082c0e,0x1c040f010381c04,0x381202070080e02,0x2004090703c040e,0x8100e110081c0e,0x201c0204008080e,0x341c0e010380412,0x341a0d068580402,0x1201c020b0342c0d,0x381c0f01038040e,0xd8040d010b0040e,0x804021b0d86c02,0xd80402010080402,0x81c0e010346c0d,0x381c02010381c02,0x380402070380402,0x38040e01008340e,0xc08050200c1205,0x240a07028240a0c,0x240a04020140e05,0x141009048143e09,0x380609028200609,0x241205050241205,0x100a050180c0a0f,0xc0803020140604,0x1006030180c0604,0x140a05028140803,0xc0a070f8140e07,0x140e05038140605,0x140609028240a09,0x240a0e048141c09,0x381e0e0180c1c09,0xc1c03120381e0e,0x2806040183c0621,0xc06030180c0803,0x100604018100604,0xc06480180c1c03,0x3c06040100c0804,0xc1c030380c0e03,0x241c0f018381c09,0x384403070381003,0xc1003070380608,0x10040e01848100e,0x80602018080604,0xc0603010d80636,0xd81802018080603,0x80403018086c0c,0x80603010081c0e,0x381c02010381c02,0x141c0307008061a,0x301204028101209,0x141205038141205,0x241205048240a07,0x240a08048240a0d,0x141c09048141009,0x3c1209028281204,0x2412050281c0e05,0x30180c060141809,0x30180f07830180f,0x240a05038140a0f,0x140eb10281c0e05,0x1c0a070281c0a07,0x141209028341205,0x240a09048141a09,0x120900f078240a09,0x5c1e0f0c0601e0f,0x2e000b83c1e0f,0x34000d000340017,0x1a00000340000,0x1200004000280004,0xb01e00050001e00,0xd86c36003701a0d,0x5c0e17058000036,0x3c90480781c000b,0xd81a0007828140f,0x242e0d068240000,0x3c1e480683c1a00,0x44220003c140a,0x140f0003c0048,0x104807000440a,0x28140f000381e08,0x282e0f020881000,0x16412010285c1e0a,0x4b209060142e0d,0x8020102010020f,0x81a0c000000202,0x8140a010080603,0x140a0703814140a,0x240a0c2c854b20d,0x20100d040346c08,0x28180c060301836,0x3018001b0d8180a,0x100809028904800,0x141205060240805,0x240a090286c0e09,0x240a04020142607,0x141009048143e09,0x381209028201209,0x241205050241205,0x100a05038100a0f,0x30080c020141204,0x101e04060101e04,0x140a0502814080c,0x1c0a070f8140e07,0x140e05038140e05,0x149009028240a09,0x240a09048141209,0x601e0f241201e0f,0x3e94181083c1e18,0x2c080b0c03c300f,0x101404060101804,0x10100a020103004,0x101e04020343004,0x2c080a0203c0848,0x2c6c3605030165a,0x2c0e180582c1436,0x3c16480781c300b,0x306c0a07828140f,0x24180d0c024180a,0x3c1e0c2403c1a18,0x2808040203c140a,0x28140f0503c1448,0x12010480703c440a,0x28140f078381e08,0x606c0f11088100a,0x300f0c028154b]) n98_cfg n98_l7 n98_len7 rfl (by decide +kernel)
def n98_d8_5 : List (List Nat) := [[w49,w67,w97,w118,w131,w137,w150],[w49,w67,w82,w97,w118,w136,w137],[w49,w67,w82,w97,w118,w136],[w67,w96,w97,w118,w131,w137,w150],[w67,w97,w118,w131,w136,w150],[w6,w67,w97,w118,w131,w150],[w46,w67,w82,w97,w118,w137,w150],[w67,w82,w97,w118,w133,w137,w150],[w67,w82,w97,w118,w135,w136,w150],[w6,w67,w82,w97,w118,w135,w150],[w67,w70,w82,w97,w118,w137,w150],[w13,w67,w82,w97,w118,w137,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_l8_5 : LevelN true n98_T 8 n98_d8_5 :=
  levelStep_fast (nl := 88) (nx := n98_x7) (hintWords 512 7 [0x169be070102814a6,0x380100203b7dc002,0x3800408053800436,0x9c202038080e02,0xd804080102004e0,0x299bea66f841c002,0x804ad532b54c0a,0x38004027129804a6,0xd8140a7002814a6,0x8b4020137c14df,0x8140a01009bee2,0x814e20102c160b,0x80402010281402,0xd80402010080402,0x4004100100a9810,0x8040f010381c26,0x3c040f078086802,0x3c1e021b03c0421,0x20041b0783c0402,0x201e02130081e02,0xa81e025e0204c02,0x985026140980402,0x981e02130584c16,0x3c0402078341e0f,0xa84c022403c4c26,0xa86c02150085402,0x3c040f010080436,0xa804480103c0402,0x86c281b0a01e02,0x3c04020783c1e0f,0x81e021403c900f,0x1201e0f010081e0f,0x3c1e0207808900f,0x9854bc130497826,0xa04c285e098942a,0x2f17826a5af04d4a,0xa81ebc1336c1e26,0x985026140985426,0x2f04c0f130604c18,0xa0544e1509a9a18,0x3c6cde155309c2a,0x9c500f6f0aa9c2c,0x540514f1383c6c28,0x1c040f1b0d81e0f,0x29c0e022d01cb407,0x286cdf0529c0e07,0x389be02038080407,0x1d4e02050280402,0x1c04360381c0407,0x80e02038081007,0x2004070101c0407,0x400e021b0080e02,0x804a703a9c0ea7,0x1c0e025381c0407,0x440e070101d4e0a,0x280402053880407,0x8040201008040a,0x5442036010080402,0x1445a10010400402,0x12414ca6502a7851,0xb592c91b124562b,0x401410050406cc9,0xaca20a65144154c,0x32592c9288d8a22b,0x40200a055442036,0xd8143605128224a,0xd9940a05040140a,0x124203664924922b,0x40361008040140a,0x2036080d8203608,0xac100804020101b,0x1f8b0100d8403608,0x6c10cc660227a7e,0x40140a0806c562b,0xac561b04330fc08,0x44ac1005028201b,0x28200a040281056,0x10080402010200a,0x101604020100e04,0x240804020300804,0x100804068100804,0x100808020100808,0x101404020101c04,0x1008040203c0804,0x30080402010080b,0x101a04020100804,0x100804020100804,0x2c160b0582c1604,0x2c160b0582c165a,0x30180b0582c160b,0x30180c06030180c,0x582c160b030180c,0x582e160b85c2e17,0xf40402068582c16,0x346c0a068341a0d,0x341e040783c040a,0x8040f078080802,0x81a021e808140a,0x804361e8d8040a,0x1c040b0101c040f,0x80402010080402,0x24040a120341402,0x81002048281a0f,0x281a0a010081e0f,0x28fa0f040081e02,0x8140f010240408,0x84402051f41402,0x38040801020040e,0x5481e0f010884402,0x9c4a0f0103c0402,0x944a7d12894a425,0x604a0a1289c153e,0x942e250c0942e25,0x284a36648959227,0x944a52139f4147d,0x299452289441452,0x148fa253e8945852,0xd9d65228944a42b,0x28fa5205028a452,0x28140a120901424,0x324487d12890140a,0x94fa0a051f44825,0xd81436050904824,0x1f5940a051f4140a,0x384ac93e9f44a0e,0x28140aa903cfa7d,0xd0fa0f12848147d,0xd01055040d0107d,0x2042082a821d808,0x38aa08040201008,0x1f4687d071f41008,0x1f4aa55761546855,0x20aa33044fcaa55,0x15430550b1543055,0x155d87d05028aa16,0xd1d87e1a021d855,0x1f4aa7d2a8d1d808,0x20fa0a053b068ec,0x201008108841021,0x84aa0a050841008,0x1f41408050204221,0x3caa0a05028140f,0x100804020100804,0x100804020101204,0x1008042e0100804,0x100804020100804,0x1008040204c1604,0x101204020103607,0x200804020300804,0x1008040a8100804,0x10080802010080e,0x101404020101e04,0x1cb2090381c1204,0x2c0e0b0382c165a,0x16412070581c1607,0x24b2092c824b209,0x58b2162c9641259,0x582e160b9642e59,0x101209028582c16,0x141205060240805,0x240a07028240a07,0x812053e8241209,0x24040e010240a08,0x240a05010080a0f,0x8140c060280a09,0x8140a010081e0f,0x1c0405028140a05,0x80a02028086c05,0x141205010140405,0x240a02028240a09,0x8040a078080405,0x54c1e0f01008140a,0xf0103c0402]) n98_cfg n98_l7 n98_len7 rfl (by decide +kernel)
def n98_d8_6 : List (List Nat) := [[w67,w82,w97,w118,w121,w137,w150],[w14,w67,w82,w97,w118,w136,w150],[w6,w14,w67,w82,w97,w118,w150],[w67,w82,w97,w110,w118,w137,w150],[w32,w67,w82,w97,w118,w137,w150],[w67,w73,w82,w97,w118,w137,w150],[w67,w82,w97,w100,w118,w137,w150],[w67,w82,w97,w112,w118,w137,w150],[w67,w82,w97,w118,w134,w137,w150],[w67,w82,w96,w97,w118,w136,w137],[w67,w82,w96,w97,w118,w136],[w67,w75,w82,w97,w118,w137,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_l8_6 : LevelN true n98_T 8 n98_d8_6 :=
  levelStep_fast (nl := 88) (nx := n98_x7) (hintWords 512 7 [0x164b20906008042c,0x3c040a1b0301409,0x808020683c080f,0x8140a010081e0f,0xd8040a0101c0409,0x1c040f010086c36,0x80402038081602,0x1641202010080402,0x24140a048081409,0x812590103c0409,0x80409048281202,0x88040805090b208,0x901402010281e02,0x20040e01088040a,0x241202070081002,0xb81e02010081e02,0x6050171705c5018,0xdc482e158dc482e,0x1f44824050285c2c,0x90482e648901c2e,0x281553078b85c0e,0x1381e24090285c2e,0xa24028170a06e37,0xd814ca14028482e,0x28482864b259228,0xdc6e2e140a01428,0xdd94ee650dc142e,0x906eef773246e36,0x285c37120286eee,0x905c0a120284824,0x285c2e120905cc9,0xd81436050905c2e,0x85940a05090140a,0x201c21040d44221,0x841050040386a08,0x2042351095cae08,0x844208040201035,0x586a16280606a24,0xd45657108d43050,0x8410081a8d0ae21,0xd4140a078d4fa21,0x140ae571a03c420a,0x20423528484a035,0x140140a120219850,0x330ae081a95cae35,0x15c14571215d9834,0x204208108841035,0x201408108d41435,0x24080402010080a,0x100804020100804,0x1008c9020100804,0x10080402010080e,0x1c0e09020380804,0x1008040202c0809,0x2c165a0382c0e04,0x1c1e070581c1c07,0x100804048100e0e,0x30120c048300804,0x241c09070241809,0x324080402020080f,0x100804070100804,0x10080f020100808,0x582c0e020101404,0x5c1c0f070381e0e,0x381e020b0381c0e,0x3c040e070100404,0x81c02038080e02,0x24120f010281c09,0x384402070381002,0x81002070380408,0x24040e01048100e,0x30120c010086809,0x81836060d8120c,0x81c0e010081c0e,0xd804340101c0409,0x80402010086834,0x244809010080402,0x380409240380424,0x80409048381202,0x81c0e010081c0e,0x3804020d0381c02,0x100804020101c02,0x300804020100804,0x380804020100804,0x100804020100804,0x10080b020101c04,0x101204020100e04,0x200804020300804,0x100804068100804,0x10080802010080e,0x101404020101e04,0x2c160b0582c1604,0x2c160e0582c165a,0x30180f070381e0e,0x3c1c0c06038180c,0x382c160703c1c0e,0x382e0e078381c0f,0xf40402068581c0e,0x381e02068341a0d,0xd81a04010381c04,0x8040e070086c0d,0x81a021e8081c0e,0x81c02038081e02,0x86c3d1b0087a07,0x80402010080402,0x241c0e070240402,0x81a21068841002,0x380402240381c0e,0x381002078081c0e,0x38040807088040e,0x48100e010200409,0x38040e070081c02,0x8040e07008040e,0x81c02010681c0e,0x100e0402010080e,0x100804020101204,0x51c0804020100804,0x109004020100804,0x240804020101e04,0x4c080b020240e07,0x100e04020100804,0x1c160b2d01c161b,0x2c0e0f0382c0e0f,0x100804020240807,0x241809060241804,0x3c120c0483c120c,0x12a804020101004,0x200804020380804,0x100804078100804,0x3c904807810080a,0x5c2c0f07860300f,0xb02c0f0b03c1f55,0x24180c048300e07,0x301a7d050d8180a,0x301e0406034fa04,0x241e0a0503c1e48,0xd86c07050240e07,0x1f40e07059f40e36,0x1c90070781c0e0b,0x1f41209038280e0f,0x34fa09048281209,0x249009040281209,0x24120f04828120f,0x3c140f051201409,0x1201c0f11028140a,0x3c1e0e078209008,0x3c442204028140a,0x3cfa0a05558fa36,0x3c042801008687d,0xa0502e078081e16,0x3c04281b0a06c2e,0x3c1e020103c1e0f,0x3c040f011201e28,0xdc042e010d00402,0x86c341b0086802,0x8040f0103c0402,0xdc0448010dc040f,0x86c0f010381c2e,0x541e0f010081e0f,0x85c02078081002,0x8360817008100f,0x3c0421170845c0f,0x81e02078b81e0d,0x3c042e171201e2e,0x3c1e020103c1e02,0x3c040f011201e48,0xa05c281b8dc580f,0xa0502e5e0b85155,0xa01e28a40a06c2e,0xdc942e07d66b157,0xb86e37170b89437,0x3c6ede165446e36,0x485c376f0b2b437,0x1f6a62eab1f45c12,0xb81e1b1736c1e2e,0xbab67d171f45c7d,0x101e361b03c1f5c,0x100804020100804,0x100804060100804,0x340804020100804,0x1008040203c0804,0x100e04020101604,0x300804020240804,0x100804040100804,0x10080e02010080d,0x101e04020101004,0x2c1604020280804,0x2c165a0582c160b,0x2c1e0f0582c1e0b,0x3c180c060301e0b,0x3c180c0783c180c,0x60300f07920900f,0x581e0f0785c1e0f]) n98_cfg n98_l7 n98_len7 rfl (by decide +kernel)
def n98_d8_7 : List (List Nat) := [[w67,w82,w97,w118,w122,w137,w150],[w67,w71,w82,w97,w118,w137,w150],[w67,w82,w89,w97,w118,w137,w150],[w67,w82,w97,w118,w119,w137,w150],[w67,w72,w82,w97,w118,w137,w150],[w67,w82,w88,w97,w118,w137,w150],[w22,w67,w82,w97,w118,w136],[w67,w82,w97,w118,w137,w143,w150],[w82,w97,w118,w137,w143,w150],[w0,w82,w97,w118,w137,w150],[w67,w82,w118,w137,w147,w150],[w2,w67,w82,w97,w118,w137,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_l8_7 : LevelN true n98_T 8 n98_d8_7 :=
  levelStep_fast (nl := 88) (nx := n98_x7) (hintWords 512 7 [0x164b20d1e8343e0d,0x34b20a068d8140d,0x3c0859068340824,0x3c140a0783c1a48,0xd86c0a1e964b23d,0x1c480b2c8286c3d,0xf4900f03964163d,0x164140f050281e0f,0x28120a06828b20d,0x1641e0d2c824b20a,0x164b20a0503cb248,0x281e0a240284422,0x38b22205028140f,0x1641c0f041641048,0x24440805028140f,0x10480f05028480f,0x100804020100804,0x100804020100804,0x100804040100808,0x101c04020100804,0x100e04020101604,0x300804020240804,0x100804040100804,0x100808020100808,0x101e04020101004,0x2c1604020280804,0x20100804020160b,0x381e08040201008,0x201008040201e0e,0x3c1c0e078201008,0x201008040201008,0x2010080405c1008,0x2412050281c0e05,0x240a04028301204,0x201008040200a09,0x3c1c0e078201008,0x140e05038141205,0x1c0a05028140a09,0x140e05038200a07,0x240a070281c0a07,0x240a08048240a09,0x141009048141009,0x281209028201209,0x201205078241205,0x141209028241205,0x240a0e048141009,0x201008040201009,0x201008120201008,0x4a62e2c010085808,0x81008040228134,0x10040e040101008,0x281402010201002,0x81002160085802,0x81002010201008,0x80407010380407,0x200402010080402,0x381009010201008,0x201002040081208,0x200402050280402,0x81002040201008,0x200402040201008,0x201002040081008,0x82408040081002,0x381002070200408,0x10100204008041a,0x2c0804020100804,0x100804020100804,0x10080a020100804,0x280804240100804,0x2c0804020100804,0x6c0e04020100813,0x100804048100804,0x10100402010080c,0x100812050100804,0x101004020101c04,0x280804020280804,0x28160b0582c0804,0x2c1e0a05028140a,0x28140a050281e0b,0x3c180c07828140a,0x28140a05028140a,0x58140a05028140a,0x28140a0502aba0a,0x2412050281c0e05,0x240a04028301204,0x3c140a050280a09,0x28140a0503c180c,0x143609038141205,0x140a090284c1207,0x1c0e05048140a07,0x1c0a070281c1405,0x241205038140e05,0x241205050241205,0x240a08048240a08,0x141409048141c09,0x141409028281209,0x240a48048141209,0x281205048240a09,0x28140a05028140a,0x28155e05084140a,0xbeba0a17828140a,0x285e0a250bc14bc,0x578142f0554c5e4a,0xbd940a17848240a,0x4605844220b0141b,0x32994ca055066b2a,0x32592c96483c1549,0x110144416110580f,0x324580f0532858ca,0x2994ca0503dbc2c,0x281ec964b25920f,0x2c082f650299236,0x100804058100804,0x10080c02010080c,0x119204020106c04,0x100804070100804,0x100804023e09004,0x3808040203c0804,0x2c160b0582c0804,0x2c1c0b0582cb40b,0x100804058101c0b,0x3c1c0e0781c0804,0x30180e06030180c,0x10080402024080e,0x381e0e0703c1804,0x100808020389048,0x381c0f648100804,0x10081202038080f,0x5c1c04040100804,0x101e040b0381c0e,0x1681604020280804,0x3e016c92d02c180b,0x10160e059201c36,0x301e0e0703c1604,0x381848070d8181f,0x381c0f06010080c,0x106c0e241201c0f,0x381e0e0703d9204,0x3e41cf82401008f9,0x38080f7c8381c0e,0x341a2c06be81a04,0x386c0d0a0341a0d,0x381efb070342848,0x341a2c0a03c1cfb,0xd9e02c0a3e86cfa,0x381c0f07120900e,0x341c0d648346c0f,0x381e0e0703c1c48,0x3c1c0e078389048,0x35f60e07039f60e,0xd81a1f068f41a1f,0x341a0d07034900e,0x3f07a0f070381e0d,0xf4900e1b3f47a65,0x381e3d068347a0e,0xd81c48240381e0e,0x3c1c0e078541a0d,0x382a4807035fc0e,0x541efe070381cfe,0x24120507bf81c0e,0x240a0c048100a04,0x140e05048140e05,0x159209048141209,0x241209028201209,0x481c09048240a08,0x241205050241205,0x240a050381c0a0f,0x301205060241809,0x38180c07030180c,0x141205078381c0f,0x1c0a090281c0a07,0x140e0503bd00a07,0x240a070281c0a07,0x146c09048159209,0x240af4240241209,0x381209028381209,0x120900e078241205,0x901c0f070381e0e,0x108381c0e]) n98_cfg n98_l7 n98_len7 rfl (by decide +kernel)
def n98_d8_8 : List (List Nat) := [[w2,w67,w82,w118,w137,w150],[w67,w82,w97,w118,w136,w143,w150],[w82,w97,w118,w136,w143,w150],[w0,w67,w82,w97,w118,w136,w150],[w0,w82,w97,w118,w136,w150],[w67,w97,w118,w136,w144,w150],[w67,w82,w97,w118,w136,w147,w150],[w67,w82,w118,w136,w147,w150],[w2,w67,w82,w97,w118,w136,w150],[w2,w67,w82,w118,w136,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_l8_8 : LevelN true n98_T 8 n98_d8_8 :=
  levelStep_fast (nl := 88) (nx := n98_x7) (hintWords 512 7 [0x240e09060241809,0x120123604b241207,0x241c097f83812f4,0x306c0c0381c580f,0x3c1c480603818c9,0xb192071b03c1c0e,0x3c0e48038380ef4,0x3890480701c1c07,0x39fe0e078381c0f,0x5c4c2c153fc1c0e,0x9a34280b898982a,0xd83017134dc5017,0x382e26648602e26,0x9abe1a0c0601c18,0x981e0f070384c0e,0x984c0e073e41c26,0xa8502a270a9780f,0xb01c36808a9924e,0x98582a07068541a,0xa81e2b1505c4c17,0xa04e28078a81c0e,0x3834280d0681c36,0xa02e260b8984828,0x3c500e070a01e7d,0x981417070d86c0e,0x381ec90b8284c17,0x6030186483c1c17,0x984c0f078582c0e,0x3c4c2605038240a,0x1306c4c1613058bc,0x68580e1b40458c9,0x1302e1716038342c,0xd81ef90703a040f,0x68341a070d992c9,0x3ec2170bd801c1a,0xd81c0f7c8381d57,0x3d92170b8d81c36,0x3ec34c907839f20e,0x3e41c0f7c8681d5f,0x941c0e072f01e0e,0xb03018128ac3018,0x9430253e8943025,0x604ac90c0284a24,0x3c1e170c0601418,0x3c140e09028300e,0x214301812b6c1e18,0x943025160603025,0x604b43128604b2c,0x386c180c0959218,0x40c1d5f0d060300e,0x3ec1c180703c1e0e,0xb29a0f0c03c1c0e,0xb05a851b2144a25,0x68581a160386d04,0x3c300e074141e0e,0x684a0e12b244a36,0x381d5807838341a,0x3c1c361b0381e18,0x681cc907838300e,0x588302c0c2143018,0x686c1864862c618,0x3c1cfb0703df35f,0x2146c85162145964,0x68580e1b41058c9,0x381d0507838342c,0x386cc9648d81efb,0x5641e0e0d068341a,0xd86c0e07bec1c0e,0x3241e0e7d8381e0e,0x510a25116bec340e,0x68340e1b0b59236,0xb0562b16038341a,0xda9c0f074281c0f,0x68341a070d99251,0x3c582b158b01c1a,0xd81c0f850381d5a,0xb06c49158d81c36,0x3241e0e850381ec9,0x3e141a0712a162c,0x9c4a0f850381c49,0x94fa258d894a425,0xd84a2712d144a7d,0x941c1a12868340e,0x5c4a181285c4a18,0x1484e0f071f41c0f,0x144a47d129f44a2c,0x386d0c29144a252,0xb0a40e0d148342c,0x3c56523e894fa25,0xd8480f290381c52,0x38fa2564890fa25,0x3aca1a120901c24,0x3cfa0f070381c0e,0x3f81c7d070381d5b,0x1f41c361b0381e0f,0x324fa0a129f44a0a,0x91920f071f41c0f,0x1f41e7d1a0384824,0x28fa0e05039b60f,0xb0a2511603c1e12,0x68340e1b3259236,0x59cfa7db3038341a,0xda9e0f073f81c0f,0xb01c36860b19251,0x1f4fa2c07068581a,0x3dfc0e074381e51,0x1f4fa36070d86c0e,0x3241e0e7f0381ec9,0x3dfc1a07595fe1a,0x605c0f7f0381d68,0xb830280b8b82e28,0xb06e24170ac6e24,0x324480a170381c2e,0x1f4482405090482e,0xb8140e0d83c5c2e,0xdc580f07848142e,0xa25a28120b85037,0xa192281b0905d38,0x3c1c1a0d068500e,0x905c2807838500e,0xd8482e160dd1237,0xdc1c37878b19237,0xde200f1b868581a,0x3244824170dc480e,0x901c2e1b090482e,0xb81c24075943424,0xb85c0e075701e2e,0xd86c0e0783dfe0e,0x3241e0e120381e0e,0x5a8496912084420e,0x919224160911224,0x39e80f7f5943436,0xb112891603dfe0e,0x68340e1b3259236,0x39fe0e07838341a,0x43c58c9448daa00f,0x38342c0d0b01c36,0x381eff0703a200f,0x39fe0e078386c36,0xff0d039920f]) n98_cfg n98_l7 n98_len7 rfl (by decide +kernel)
def n98_d8 : List (List Nat) := (((n98_d8_0 ++ n98_d8_1) ++ (n98_d8_2 ++ n98_d8_3)) ++ ((n98_d8_4 ++ n98_d8_5) ++ (n98_d8_6 ++ (n98_d8_7 ++ n98_d8_8))))
theorem n98_l8 : LevelN true n98_T 8 n98_d8 := (LevelN_append (LevelN_append (LevelN_append n98_l8_0 n98_l8_1) (LevelN_append n98_l8_2 n98_l8_3)) (LevelN_append (LevelN_append n98_l8_4 n98_l8_5) (LevelN_append n98_l8_6 (LevelN_append n98_l8_7 n98_l8_8))))
def n98_x8 := toC16 n98_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_len8 : 106 = n98_d8.length := by decide +kernel
def n98_d9_0 : List (List Nat) := [[w54,w67,w82,w97,w118,w137,w150],[w67,w82,w97,w113,w118,w137,w150],[w23,w67,w82,w97,w118,w137,w150],[w42,w67,w82,w97,w118,w137,w150],[w67,w82,w97,w118,w130,w137,w150],[w9,w67,w82,w97,w118,w137,w150],[w63,w67,w82,w97,w118,w137,w150],[w47,w67,w82,w97,w118,w137,w150],[w66,w67,w82,w97,w118,w137,w150],[w49,w67,w82,w97,w118,w137,w150],[w67,w97,w118,w131,w137,w150],[w11,w67,w97,w118,w137,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_l9_0 : LevelN true n98_T 9 n98_d9_0 :=
  levelStep_fast (nl := 106) (nx := n98_x8) (hintWords 512 7 [0x500e13048542a0c,0x4c28070d8243a1b,0x7c3209898501213,0x6812190f8501314,0x2434210d8243621,0x454301c048483014,0x54280c0601c0e0d,0x34180d0a0242a0c,0x301a0c068301a0c,0x7c120703824180d,0x1c3e078b07c2807,0x240e180387c0e21,0x34120d04834120d,0x844220068241a09,0x46a33180c0604117,0x2c080b8d8843018,0x102a0c0a8501804,0x470080d0ac4c0815,0x101a04068123a0d,0x541a0b02034080d,0x4c2a1305994180b,0x54360b0a8102a04,0x16a3c0b32968161d,0x2c2e0b1a02c2c0b,0x541a0c0a854185a,0x34180d060363e0c,0x103215068301a0c,0x682c15024802a15,0x5c34040d8582a04,0x7008120b8480921,0x5c2e5c910582c5c,0x4982c170b4964923,0x6c1815068502a0c,0x542a0c098302a0d,0x302a0d938302a0d,0x541a1b060681a19,0x34240c0a834340c,0x301a0c06ca0181c,0x54280c0a8302a0c,0x34181406ca4180d,0x301a0c068301a0c,0x194b43d060341a0c,0xd07a341e96a543d,0x301a0c2d0f4303d,0x34180d06034180d,0x24a56341a2481a0c,0x60312e96cb03018,0x4c08150a8125e34,0x2426070d8103607,0x12600d0c8102814,0x6c1a1a020641b31,0x3438040d0343604,0x101732068480812,0x302a040a0240807,0x34080d020342a14,0x101a04068101a04,0x2d4a0903a940e09,0x1c16079a02e6607,0x240e0b0382c0e0b,0x34120d9b0266a0d,0x27c1a09068241a09,0x4e02e174fcdc2c16,0x2e76160b85a7539,0x323804060101604,0x5032190c8640929,0x102c190c8103204,0x2c08170205c0816,0x2c325a05830165a,0x1036040982cb419,0x16816160586c1613,0x303e0c2d02c2e0b,0x4c40815024f0181f,0x303e0c0b0302a0c,0x6428190c87c1817,0x642e170c8642c16,0x1036160d8103416,0x482e12024f42e1a,0x582e169f3243804,0x334260d0c8641b3f,0x501a136706c1a1b,0x66800d0a8342a0d,0x3436140d0343214,0x48301406868281b,0x359a0da0860380d,0x34280d8e8341ace,0x6432190a064320d,0x34300d0a034280d,0x3359ccd068359c18,0x3399ace668659c19,0x3432cd0c0619ccd,0x5081acf06b241a19,0x6432190c834300d,0x32686190c0603219,0x681b45678603144,0x681c1b0b0681c1b,0x382a0d0d0382616,0x3242c1a075181a1a,0x68340e0c858340e,0x38380e09038340e,0x341a16068581b47,0x582c0d0b0341a0d,0x3c340e0d0343414,0x6c1a0d1603c1c0e,0x386cdb160503636,0x3c1c0e078382c16,0x581a0e06b241a36,0x581c0f070381e0e,0x381e0e0703c1c16,0x6808db070381c1a,0x74361a05868081b,0x1026130d02c3404,0x520181a02054181a,0xd83404648d83404,0x3838040d0681c19,0x101749070480812,0xd8080c02030080b,0x68081a070102804,0x101c04078682816,0x324b40b0602cb40b,0x381616070d9b60b,0x303e0c078381c0f,0x381e0e060581c36,0x3c1c160b0381e0e,0x381c1a0703c1c0e,0x4c1e1c0e035b60e,0x3c26170d83c3617,0x5281a15078541a14,0x5c280fa585c320f,0x6c1e1b078681e19,0x5c1a1c0e03c340f,0x341a0d068342e0d,0x3c1a480785c1a17,0x701e1c068482418,0x51ba366e8341a2c,0x3c9048078d9bc2c,0x5301a3607860300f,0x341e0f240341e0d,0x3c1e482403c1e18,0x3c1e120783c3018,0x7008120e010240f,0x10260b0e010360b,0x534181c02054181c,0x703804a70703804,0x70081b078700819,0x1016120e03c340f,0x60080c02030080b,0x109004078103004,0x70381c0e010380f,0x53cb40b0602cb40b,0x3c1648078d9bc0b,0x303e0c0782c300f,0x601e0f061201e36,0x3c1e482403c1e0c,0x54425500783c3018,0x1942812078481e0f,0x7432190c8666665,0x324361b0a074361b,0x64ca19a78402014,0x6d92650d86cca65,0x4cca1008548ca1b,0x64321b0d8642613,0x6c361b0d8642010,0x42a6c90d840201d,0x4c261309d503610,0x7426130984c2613,0x4422130984c2613,0x6433349547a2c13,0x379b6db6db6c3219,0x6432190cb782211,0x4422de6db6db6db,0x4432190c86432de,0x36c22116f36c3211,0xdb]) n98_cfg n98_l8 n98_len8 rfl (by decide +kernel)
def n98_d9_1 : List (List Nat) := [[w67,w82,w97,w118,w135,w137,w150],[w14,w67,w82,w97,w118,w137,w150],[w67,w82,w92,w97,w118,w137,w150],[w28,w67,w82,w97,w118,w137,w150],[w67,w82,w96,w97,w118,w137,w150],[w30,w67,w82,w97,w118,w137,w150],[w20,w67,w82,w97,w118,w137,w150],[w22,w67,w82,w97,w118,w137,w150],[w67,w82,w97,w118,w136,w137,w150],[w67,w82,w97,w118,w136,w150],[w6,w67,w82,w97,w118,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_l9_1 : LevelN true n98_T 9 n98_d9_1 :=
  levelStep_fast (nl := 106) (nx := n98_x8) (hintWords 512 7 [0x541a0d1e8343e0d,0x7c1a1f06cd41a0d,0x342a0d0a834280d,0x1f41a1f068d01b55,0xf47a0d068f43e0d,0x4c7a650c8f4ca65,0xf4363d0a8342a0d,0x1947a7d1e8d07a34,0x541a150a8642a15,0x34680d1a0542a0d,0x543215069f41a7d,0x1f4fa190c8d06819,0x6c6815068686819,0x1f4240dab1f4340d,0x1f4fb57648541a12,0x26b20c0a026b034,0x6c0e13048501931,0x6432090981c3609,0x6c421a048542a15,0x92b4090d0843609,0x1cb55b120481212,0x24191f060241807,0x31920c0c8303336,0x241824065301821,0x3b43207768240e07,0x3b40e2103bb40e19,0x542a190481c4807,0x841221048642a15,0x844219120244809,0x5719219120903219,0x1c0e34ae8844821,0x50195e06068120c,0xd8120c060243409,0x38420c07031920c,0x1c3409078381c0f,0x4c341303874341b,0xd01207038243409,0x1c1c076d8d19207,0x240e0e0383c0e21,0x2592340d024361a,0x24341a07064681a,0x57c1c12048481c1a,0x682a211a0246809,0x241c090d0383409,0x381e0e108841c0f,0x381c0e0d0381e0e,0x681d60068681cdb,0x38363d0d038280d,0x382a1a0684c7a1a,0x64421a07324421a,0x481c1a07068340e,0x343e0db0838240e,0x7c1a0d068341a3d,0x3c1c0d108386c0d,0xf41a0d1e83c1c0e,0x386cdb1e994363d,0x3c1c0e078387a21,0x34340e068841a21,0x381c0f0d054421a,0x381e0e108841c0f,0x381c0e0d0381e0e,0x50120c0381c58db,0x2438090a032c40c,0x32840c1b024180c,0x90180f07920180f,0x4c0e1b0384c120f,0xd81207038243609,0x1c1e076f0b2a407,0x240e240383c0e48,0x26c67d0c8242412,0x6c1e1a04864fb5a,0x482a0f0d03c3609,0x2490093e824fa09,0x3c240909048480f,0x901e0f241201e15,0x3eca12b203c1e24,0x342a0f0903c240f,0x541e14068701f66,0x34263d0a83c363d,0x3ece240a83c2412,0x6c1e1a078644815,0x482a0f0d03c2a0f,0x341a0d1e8343e0d,0x1201e360687c1a0d,0xf41e0d1203c1e0d,0xf4ca651e8f41a0d,0x3c1e3d2403c6cde,0x34480d1203c7a24,0x342a0f079201a0f,0x120900f090484812,0x481e0f120901e0f,0x20340e0903c1e0f,0x681c14040681d68,0x3826080d0383608,0x5a4101a07054101a,0x38341a0406c3408,0x5a8101207048101a,0x4ae45171606c362c,0x201c080c8641137,0xb01e0e0703c1c08,0xb0321b0406c581b,0x3c1c08040381019,0x2032190403c1c0e,0x381c0f07020100e,0x78101a04068100f,0x681c0f04038101a,0x2828226d8201c08,0x4c441405070456b,0x88260a0d888360a,0x5b0141511054155a,0x6c141a11048240a,0x48320a0d0283622,0x4b24718160fc7e2c,0x2a86190c8641538,0x28140f07920900f,0xfc143f160fc580f,0x120900f050645819,0x64140f050281e0f,0x3c1e482403c1419,0x3c14480503c140a,0x88440a09028320a,0x48140ab6849920f,0x464581b0d8b0240f,0xd992c91b4e65b24,0x6ade1ab7068340e,0x681c1c075c03414,0x3c340e6d921b648,0x6c595007838240e,0x36c58c90d8d8362c,0x74341b160681c36,0x38340e09868262c,0x681c4a24124901a,0xd81e1207038940f,0x54341a070d992c9,0x3ae61ab906ae21a,0x36c90db240681c1a,0x481c0eb203c340e,0x646cc91b0681c0f,0x121b6480d038340e,0x38240e078681cca,0x681c1209039920f,0x38240e090481c12,0x12892492536c241a,0x5127cca9d4ba4b1a,0x6aef76badd034ca,0x12aa212090482412,0x12aa649251249449,0x37895782486892de,0x48241209128241a,0x5eaf21a65572aeca,0x4825650906af97b,0x4834ca648682412,0x36c256d090482412,0x6cacdb0db6c3612,0x6db61b6d86cac1b,0x15824db0933036db,0x4ee5f268d958361b,0x482412665167ecc,0x6cac1b2b06cac12,0x4824120db6cad54,0x4824ccaed619812,0x2412090482412]) n98_cfg n98_l8 n98_len8 rfl (by decide +kernel)
def n98_d9 : List (List Nat) := (n98_d9_0 ++ n98_d9_1)
theorem n98_l9 : LevelN true n98_T 9 n98_d9 := (LevelN_append n98_l9_0 n98_l9_1)
def n98_x9 := toC16 n98_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_len9 : 23 = n98_d9.length := by decide +kernel
def n98_d10_0 : List (List Nat) := [[w67,w82,w97,w118,w137,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_l10_0 : LevelN true n98_T 10 n98_d10_0 :=
  levelStep_fast (nl := 23) (nx := n98_x9) (hintWords 512 7 [0x4562913098743a13,0x36e32198c45c3316,0x4e38120946e34db,0x4e3a1d09874261d,0x4c3a130e84c3b1e,0x66411f0c8742412,0x4825239136db721,0x4833250cb6c3324,0x36c24129449e4c12,0x129]) n98_cfg n98_l9 n98_len9 rfl (by decide +kernel)
def n98_d10 : List (List Nat) := n98_d10_0
theorem n98_l10 : LevelN true n98_T 10 n98_d10 := n98_l10_0
def n98_x10 := toC16 n98_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_len10 : 1 = n98_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_L : LowN true n98_R n98_T 11 :=
  lowSearch n98_B n98_l10 (by decide +kernel)


def raw : Nat := 72051078477314642
def wit : Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [3]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [12, 9]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 13]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n98_T) (V := 13) (p0 := 1) (p1 := 3) (p2 := 11) (p3 := 59)
    (by decide +kernel) (by decide +kernel) n98_B n98_L h hlt

end PEqualNP.Outside.V_meta_127726__k13

theorem PEqualNP.Outside.V_meta_127726__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72051078477314642 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72051078477314642 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127726__k13.upper, PEqualNP.Outside.V_meta_127726__k13.lower⟩
