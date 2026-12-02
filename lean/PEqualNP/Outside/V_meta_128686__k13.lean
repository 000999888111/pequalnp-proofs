import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128686__k13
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


def wBank : List (List Nat) := [[0xffffaaaaffffaaaa,0xfcfcfcfcfcfcfcfc,0xeeeeeeeeeeeeeeee,0xfff0fff0fff0fff0,0xfafafafafafafafa,0xf0f00000f0f0,0x5454545454545454,0xfffff0f0fffff0f0,0xf0f00000f0f00000,0xf0f00000f0f0000,0xe0e0e0e0e0e0e0e,0x4444444444444444,0xfefefefefefefefe,0xfff0fff000000000,0xff00f000ff00f0,0xfff0ff00fff0ff00],[0xc0c0c0c0c0c0c0c,0x5500550055005500,0xa8a8a8a8a8a8a8a8,0x3232323232323232,0xfcfcf8f8fcfcf8f8,0xffffff00ffffff00,0xffccffccffccffcc,0xf000f000f000f00,0xff000000ff0000,0xcc00cc00cc00cc00,0x5050505050505050,0x3030303030303030,0xfcf0fcf0fcf0fcf0,0xffffccccffffcccc,0xf000f000f000f0,0xf3f3f3f300000000],[0xf0ff0f00f0ff0f0,0xffccffcc00000000,0xfcfcececfcfcecec,0x3300330033003300,0xf0f0a0a0f0f0a0a,0xffff2222ffff2222,0x3333222233332222,0xa0a0a0a0a0a0a0a,0xf0000000f0000,0xcccc8888cccc8888,0x2222222222222222,0xffffcc00ffffcc00,0xcc00cc00cc00cc,0xffaaffaaffaaffaa,0xaeaeaeaeaeaeaeae,0xfffffff0fffffff0],[0xffff0a0affff0a0a,0xc0ccccc0c0ccccc,0xccccc0c0ccccc0c0,0xfffcfffcfffcfffc,0xffffeeeeffffeeee,0xfcfc0000fcfc,0xcfcfcfcf00000000,0xeeaaeeaaeeaaeeaa,0xcececececececece,0x3330333033303330,0xcc0ccc0ccc0ccc0c,0xcccccc00cccccc00,0x5555505055555050,0xfafaaaaafafaaaaa,0xcccc0000cccc,0xf0f0f000f0f0f00],[0xa0aaaaa0a0aaaaa,0xaaaaa0a0aaaaa0a0,0xfc00fc00fc00fc00,0xc0c0c0c0c0c0c0c0,0xf0f0a0a0f0f0a0a0,0xf4f4f4f4f4f4f4f4,0xf0c0f0c0f0c0f0c,0xfcfca8a8fcfca8a8,0xf5f0f5f0f5f0f5f0,0xf2f2f2f2f2f2f2f2,0xccc0ccc0ccc0ccc0,0xfff00000fff00000,0xcc88cc88cc88cc88,0xf0f0e0e0f0f0e0e,0xf0fff0f0f0fff0f0,0x5555000055550000],[0xee00ee00ee00ee00,0xc8c8c8c8c8c8c8c8,0x404040404040404,0x444400004444,0xfffffafafffffafa,0x3300770033007700,0x300030003000300,0x3333303033333030,0xffccff88ffccff88,0xfc00fc00fc00fc,0x202020202020202,0x33ff33ff00000000,0xdcdcdcdcdcdcdcdc,0xecececececececec,0xfff00000fff0,0xff00aa00ff00aa],[0xfbfbfbfb00000000,0xffffeeaaffffeeaa,0x303020203030202,0xf0000000f0,0x5550555055505550,0xff0fff00ff0fff00,0xf0000000f00000,0xfefafefafefafefa,0xf8f8f8f8f8f8f8f8,0x3333777700000000,0x3c3c3c3c3c3c3c3c,0xbabababababababa,0xe0e0e0e0e0e0e0e0,0xf0fcf0fcf0fcf0fc,0xff00ee00ff00ee,0xf00f0000f00f0],[0xfcfcccccfcfccccc,0xfffffafa00000000,0xfff0fff00000000,0xcf00cf00cf00cf00,0xf000f000f000f000,0x8888888888888888,0x5555444455554444,0x33ff22aa33ff22aa,0xfffcfffc00000000,0xffff8888ffff8888,0xfffffcfcfffffcfc,0x3333333033333330,0xccccccc0ccccccc0,0xfcfcf0f0fcfcf0f0,0xf0f0f000f0f0f000,0xff0f0000ff0f0000],[0xffff00f0ffff00f0,0xaaeeaaeeaaeeaaee,0xfcf8fcf8fcf8fcf8,0xa8fca8fca8fca8fc,0x3333000033330000,0xcccc0000cccc0000,0xff00fff0ff00fff0,0xf00ff000f00ff00,0xff00f000ff00f000,0xee00ee00ee00ee,0x5454444454544444,0xf0f5f5f00000000,0xffffeeee00000000,0xfcccfcccfcccfccc,0xffffffaaffffffaa,0x3ff03ff00000000],[0xffff0202ffff0202,0xf0e0f0e0f0e0f0e,0xeeeaeeeaeeeaeeea,0xacacacacacacacac,0xff00ff5500000000,0xddccddccddccddcc,0xbbbbaaaabbbbaaaa,0xffffffccffffffcc,0xc3c3c3c300000000,0xffffee00ffffee00,0xff00ee00ff00ee00,0x550000005500,0xeaeaeaeaeaeaeaea,0x3030707030307070,0xf0f0f0c0f0f0f0c,0xf0f0c0c0f0f0c0c],[0xfcfc0000fcfc0000,0xffaa0000ffaa,0xf0a0f0a0f0a0f0a0,0xf0a0f0a0f0a0f0a,0x505000005050,0x5454505054545050,0xf0f0f5f0f0f0f5f0,0x1100110011001100,0x6666666666666666,0xaafaaafaaafaaafa,0x5544554455445544,0xff00cc00ff00cc,0xf0f0fcfcf0f0fcfc,0x3333330033333300,0xcccccc0ccccccc0c,0xf000f0f0f000f0f0],[0xffeeffee00000000,0xf0f0e0e0f0f0e0e0,0xe0a0e0a0e0a0e0a,0xe2e2e2e2e2e2e2e2,0xccc8ccc8ccc8ccc8,0xfdfcfdfcfdfcfdfc,0xff00aa00ff00aa00,0xfffcfff0fffcfff0,0x8888cccc8888cccc,0xfaf0faf0faf0faf0,0xeecceecceecceecc,0xaa00aa00aa00aa00,0xffffa8a8ffffa8a8,0xce0ace0ace0ace0a,0xfffafffaaaaaaaaa,0xb8b8b8b8b8b8b8b8],[0x3332333233323332,0x500050005000500,0x1010101010101010,0xffeeffeeffeeffee,0x505505005055050,0xa0aa0a00a0aa0a0,0xc0cc0c00c0cc0c0,0xff0f0000ff0f0,0x300570003005700,0x303575700000000,0xfcfcacacfcfcacac,0xf005f000f005f00,0x5450545054505450,0xeee0eee0eee0eee0,0xfeaafeaafeaafeaa,0xabaaabaaabaaabaa],[0x302030203020302,0xa0e0a0e0a0e0a0e,0xfaaafaaafaaafaaa,0xfffafffafffafffa,0xfffffefefffffefe,0xffffaa00ffffaa00,0xa0a0a0a0a0a0a0a0,0xaaffaaaaaaffaaaa,0xf3f3f0f0f3f3f0f0,0xfffcffa8fffcffa8,0xf0fff0faf0fff0fa,0xeeee0000eeee,0xeeeeaaaaeeeeaaaa,0xffff0c0cffff0c0c,0xcc0ccc00cc0ccc00,0x303303003033030],[0xfff0ffa0fff0ffa0,0xccccc8c8ccccc8c8,0xf3f0f3f0f3f0f3f0,0x3f303f300000000,0xf0e0f0e0a0a0a0a,0xfffafffa00000000,0xa2a2a2a2a2a2a2a2,0xfc0cfc0cfc0cfc0c,0xffffffffcccc8888,0xffeeffeeaaaaaaaa,0x5554555455545554,0xfca8fca8fca8fca8,0xafaaafaaafaaafaa,0xfeeefeeefeeefeee,0x30f030f030f030f0,0x3322332233223322],[0xbbaabbaabbaabbaa,0xff30ff30ff30ff30,0xfffc0000fffc,0xfff0aaa0fff0aaa0,0xffccff00ffccff00,0xccffccccccffcccc,0xc000c000c000c,0xafafaaaaafafaaaa,0xf0a00000f0a0,0xf00f0000f00f000,0xffaa0000ffaa0000,0xcc0ccccccc0ccccc,0x7700770077007700,0x545400005454,0xcfcccfcc00000000,0xef00ef00ef00ef00],[0xefefefef00000000,0x1e1e1e1e1e1e1e1e,0x3636363636363636,0xfcfcfcf8fcfcfcf8,0xffffaaff00000000,0xf0f0f0f00000000,0xf0f0f0f000000000,0xfafefafefafefafe,0xc0c4c4c0c0c4c4c,0xcfcccfcccfcccfcc,0xf8fcf8fcf8fcf8fc,0xdddcdddcdddcdddc,0x5f5f5f5f00000000,0x88cc88cc88cc88cc,0xb0b0b0b0b0b0b0b0,0xaa00aa00aa00aa],[0xaaafaaaaaaafaaaa,0xababaaaaababaaaa,0x303000003030000,0xafafafaaafafafaa,0xfffcccccfffccccc,0xfffaaaaafffaaaaa,0xc0c00000c0c,0xccccc000ccccc,0xff00ffccff00ffcc,0xff0cff0cff0cff0c,0xccffcceeccffccee,0xffff4444ffff4444,0xff005000ff0050,0xff00c000ff00c0,0xfff0ff30fff0ff30,0xfafa0000fafa],[0xf3f30000f3f30000,0xfafa0000fafa0000,0x3030f0f03030f0f0,0xa0a0f0f0a0a0f0f0,0xf5f5f0f0f5f5f0f0,0xf0f03030f0f03030,0xffff5050ffff5050,0xffffc0c0ffffc0c0,0x5757020257570202,0xa000aaaaaaaaa,0xf0a0f0a0a0a0a0a,0x2222666622226666,0x3333323233333232,0x5353535300000000,0xfffffefe00000000,0xf1f0f1f0f1f0f1f0],[0xaafeaafeaafeaafe,0x33cc33cc33cc33cc,0xb0a0b0a0b0a0b0a,0xccc0ccc0ccc0ccc,0xfef0fef0fef0fef0,0x2322232223222322,0x5656565656565656,0xee0eee0eee0eee0e,0xeefeeefeeefeeefe,0xf5f4f5f4f5f4f5f4,0xfc30fc30fc30fc30,0xfffcfffccccccccc,0xffffa0a0ffffa0a0,0xccfcccfcccfcccfc,0xfa00fa00fa00fa,0xfefcfefcfefcfefc],[0xfa00fa00fa00fa00,0xeeea0000eeea,0xf000c000f000c,0x303030003030300,0xffff3330ffff3330,0xffcc0000ffcc,0xcfcfcccccfcfcccc,0xff33ff00ff33ff00,0xffff00ccffff00cc,0xffccaa88ffccaa88,0xaaaa0000aaaa,0xaaaaeeeeaaaaeeee,0xf0ffff00f0ffff0,0xff0ff0f0ff0ff0f0,0x5555555055555550,0xc0ccc0c0c0ccc0c0],[0xff0ff000ff0ff000,0xf0fff000f0fff00,0xaafaaaaaaafaaaaa,0x3f3f00003f3f0000,0xafaf0000afaf0000,0x44cc44cc44cc44cc,0xff88ff88ff88ff88,0x303535300000000,0x3332333222222222,0xfc00ec00fc00ec00,0x220022aaaaaaaa,0xff00fe00ff00fe,0x3fc03fc03fc03fc,0x11ee11ee11ee11ee,0x3333666633336666,0xff00fe00ff00fe00],[0xfcfcb8b8fcfcb8b8,0x54005400540054,0xab00ab00ab00ab00,0x30f020a030f020a,0xcacacacacacacaca,0x504050405040504,0xc0c08080c0c0808,0xd0c0d0c0d0c0d0c,0xff0eff0eff0eff0e,0xffff0e0affff0e0a,0xeee0eee0eee0eee,0xcccccc88cccccc88,0xffffcc88ffffcc88,0xf3f3a2a2f3f3a2a2,0x1110111011101110,0x2e2e2e2e2e2e2e2e],[0x3130313031303130,0xcfcf8a8acfcf8a8a,0x5400540054005400,0xff54ff54ff54ff54,0x5d0c5d0c5d0c5d0c,0x7530753075307530,0xc8ccc8ccc8ccc8cc,0xdc50dc50dc50dc50,0xee22ee22ee22ee22,0xffffee22ffffee22,0xcdcccdcccdcccdcc,0x8c8c8c8c8c8c8c8c,0xffff00aaffff00aa,0xf0fc0000f0fc,0x300070003000700,0xf030f000f030f00],[0xcfcfcfcccfcfcfcc,0xf0fff0fcf0fff0fc,0xfc00fcfcfc00fcfc,0xfcfffcfcfcfffcfc,0xffff0f0cffff0f0c,0xfffff0fcfffff0fc,0xffff000cffff000c,0xcccfcccccccfcccc,0xfffc3330fffc3330,0xffffccc0ffffccc0,0xfffcfff8fffcfff8,0xfefeaaaafefeaaaa,0xcc000000cc,0xf000a000f000a,0xff00fa00ff00fa,0xccccfffcccccfffc],[0xfff0fffcfff0fffc,0xfff3fff0fff3fff0,0xfffffffcfffffffc,0xeeee0000eeee0000,0xf0ff00f0f0ff00f0,0xfff0f000fff0f000,0xfff0f000fff0f0,0x8888c8c88888c8c8,0xc8c8ccccc8c8cccc,0xfff00f00fff00f00,0xaaaaa000aaaaa,0x50f0f00050f0f0,0xf0affaa0f0affaa,0xf0f00050f0f00050,0x5055505050555050,0xaaaaaeaeaaaaaeae],[0xffaa0f0affaa0f0a,0xffff0f0affff0f0a,0x8c8ccccc8c8ccccc,0xa0aaa0a0a0aaa0a0,0xaa0aaaaaaa0aaaaa,0xaaaaaaa0aaaaaaa0,0xffaaf0a0ffaaf0a0,0xfffff0a0fffff0a0,0xeaeaaaaaeaeaaaaa,0xc0c00000c0c0,0x505000005050000,0xc0c00000c0c0000,0xaaaafafaaaaafafa,0xc0c0ccccc0c0cccc,0xcccc0c0ccccc0c0c,0x5050000050500000],[0xc0c00000c0c00000,0xfcfce8e8fcfce8e8,0x5757464657574646,0xfcf0ece0fcf0ece0,0x303070700000000,0xefeeefee00000000,0x2828282828282828,0xabffabff00000000,0xff54ff5400000000,0xf4f0f4f0f4f0f4f0,0x5754575457545754,0x5757565657575656,0x8282828282828282,0xfcfcf8f800000000,0xfffffffffcfca8a8,0xccceccceeeeeeeee],[0xcecacecacecaceca,0xaba8aba8aba8aba8,0xffffeeee,0xfefe0000fefe,0xe000e000e000e,0xf100f100f100f100,0xce00ce00ce00ce,0x3100310031003100,0xfe00fe00fe00fe,0x100010001000100,0x20e020e020e020e,0x303030300000000,0xace0ace0ace0ace,0xe000e000e000e00,0x1050105010501050,0x3e3e3e3e3e3e3e3e],[0x5e5e5e5e5e5e5e5e,0xefeeefeeefeeefee,0xf0fef0fef0fef0fe,0xfe0efe0efe0efe0e,0xf3f3f7f700000000,0x5555555500000000,0xff00ff0000000000,0xf0f0f0a0f0f0f0a,0xfff0aaa0fff0aaa,0x1414141414141414,0xff32ff32ff32ff32,0xfbfafbfafbfafbfa,0xfe32fe32fe32fe32,0x32fa32fa32fa32fa,0xf0ffa0aaf0ffa0aa,0x3333332233333322],[0x3377337700000000,0x33f333f300000000,0x3434343434343434,0xbebebebebebebebe,0x4f004f004f004f00,0x4f4f4f4f00000000,0x4544454445444544,0x5150515051505150,0x5444544454445444,0x7676767676767676,0x7373737300000000,0xa4a4a4a4a4a4a4a4,0xa8aca8aca8aca8ac,0xaeeeaeeeaeeeaeee,0xcc00cc44cc00cc44,0xcccc88cccccc88cc],[0xcccc8c8ccccc8c8c,0xce00ce00ce00ce00,0xffceffceffceffce,0xffffce0affffce0a,0xcfcfcececfcfcece,0xd5c0d5c0d5c0d5c0,0xe0a0e0a0e0a0e0a0,0xeaeeeaeeeaeeeaee,0xffffec00ffffec00,0xeeaeeeaeeeaeeeae,0xf0e0f0e0f0e0f0e0,0xf0f0a0f0f0f0a0f0,0xff10ff10ff10ff10,0xf3f0f3f000000000,0xffffa2a2ffffa2a2,0xf444f444f444f444],[0xfcf0a8a0fcf0a8a0,0xffff020affff020a,0xfcfcfcfc00000000,0xfcfcfdfcfcfcfdfc,0xfe00fe00fe00fe00,0xfffefffefffefffe,0xfef2fef2fef2fef2,0xff00ffdd00000000,0xf0f0f4f4f0f0f4f4,0xccccdcdcccccdcdc,0xccccddccccccddcc,0xf3f3f2f2f3f3f2f2,0x20a020a020a020a,0x700070007000700,0x1300130013001300,0x22ee22ee22ee22ee],[0x54fc54fc54fc54fc,0x7474747474747474,0x7777777700000000,0xc0ccc0ccc0ccc0cc,0xc4c4c4c4c4c4c4c4,0xcc44cc44cc44cc44,0xec00ec00ec00ec00,0xfc54fc54fc54fc54,0xfcfefcfefcfefcfe,0xff55ff5500000000,0xf0faf0faf0faf0fa,0xcceecceecceeccee,0x4c4c4c4c4c4c4c4c,0x2a2a2a2a2a2a2a2a,0xcfcfc000cfcfc,0x300fff00300fff0],[0x303fcfc0303fcfc,0xf0c0f080f0c0f08,0x3330777033307770,0x333333cc333333cc,0x333f222a333f222a,0xfff3ccc0fff3ccc0,0xfffcfcfcfffcfcfc,0xcfcc8f88cfcc8f88,0xfc000000fc,0x33002200330022,0xaf00aa00af00aa,0xbb00aa00bb00aa,0xcf00cc00cf00cc,0xee00aa00ee00aa,0xf000fc00f000fc,0xff000c00ff000c],[0xff00fc00ff00fc,0x3000f0003000f00,0xc0f0c0c0c0f0c0c,0xcff0c0c0cff0c0c,0xf0c0f000f0c0f00,0xf0f000c0f0f000c,0xfcf00cc0fcf00cc,0x3303330033033300,0x3330fff03330fff0,0xccffccfcccffccfc,0xcfcc0f00cfcc0f00,0xf0f0f0c0f0f0f0c0,0xf0f0fffcf0f0fffc,0xf3f3f300f3f3f300,0xf3f3f3f0f3f3f3f0,0xfcfcfc00fcfcfc00],[0xfffcff00fffcff00,0xff00fffcff00fffc,0xff0fff0cff0fff0c,0xff33ff30ff33ff30,0xffcfffccffcfffcc,0xffff00fcffff00fc,0xffffff0cffffff0c,0xfcfcfcf0fcfcfcf0,0xff33cc00ff33cc00,0xaabbaaaaaabbaaaa,0xeeeeeeaaeeeeeeaa,0xff00ff44ff00ff44,0x33000000330000,0xddddccccddddcccc,0xf0050000f0050,0xf00c0000f00c0],[0xf0f00f00f0f00f0,0xf0f50500f0f5050,0xf0fc0c00f0fc0c0,0xff0ffff0ff0ffff0,0xffff0000ffff0,0xcc88cc8ccc88cc8c,0xffff0050ffff0050,0xeeaaeeaeeeaaeeae,0x505f0f00505f0f0,0xc0cf0f00c0cf0f0,0xf0f0ff00f0f0ff0,0x3377307033773070,0xccc8cc88ccc8cc88,0xf00ff0f0f00ff0f0,0xf0f0f0a0f0f0f0a0,0xf0fff0a0f0fff0a0],[0xff0f00f0ff0f00f0,0xfff00050fff00050,0xfcf8cc88fcf8cc88,0xeeeaeeaaeeeaeeaa,0xf0a00000f0a,0xc00cc000c00cc,0x55005000550050,0xcc00c000cc00c0,0xaaffaafaaaffaafa,0xcc00cc0ccc00cc0c,0xf0a00000f0a0000,0xf5f00000f5f0000,0x5550550055505500,0xccc0cc00ccc0cc00,0xf0a00000f0a00000,0xf0a0ffaaf0a0ffaa],[0xff50ff00ff50ff00,0xffc0ff00ffc0ff00,0xf0f0fffaf0f0fffa,0xf0f50000f0f50000,0xfffaf0f0fffaf0f0,0xff00ff0cff00ff0c,0xfffaffaafffaffaa,0x55ff000055ff0000,0x7777000077770000,0xaa22aa22aa22aa22,0xaaa0aaa0aaa0aaa0,0xccff0000ccff0000,0xf5f50000f5f50000,0xff330000ff330000,0xff000000ff00,0x1fe01fe01fe01fe],[0x3000700ff00ff00,0x302030202020202,0x303565603035656,0x30f575f00000000,0x3ff02aa03ff02aa,0x3ff07ff00000000,0xf000f00ff00ff00,0xf020f0202020202,0xffff0f0affff0a0a,0xf0e0f0e0e0e0e0e,0x1e5a1e5a1e5a1e5a,0x31ce31ce31ce31ce,0x323e323e323e323e,0xcf0fdf5f00000000,0x5454040454540404,0x5454545054545450],[0x5454555454545554,0x5757525257575252,0xab54ab54ab54ab54,0xcc0acc0aeeaaeeaa,0xcc22cc22eeaaeeaa,0xcfcecfcecececece,0xf10ef10ef10ef10e,0xfcf8fcf8a8a8a8a8,0xfff8fff8a8a8a8a8,0xcec2cec2cec2cec2,0xe3e3e3e300000000,0xabaaafaaabaaafaa,0xabaabbaaabaabbaa,0xababababaaaaaaaa,0xc000cfcfcfcfc,0xe000eeeeeeeee],[0xf000affffaaaa,0x330022ffffaaaa,0xff00ce00ff00ce,0xff55aa00ff55aa,0x101010100000000,0x2f202f202f202f2,0x2fa02fa02fa02fa,0x2fe02fe02fe02fe,0x300130003001300,0x303030203030302,0x333022203330222,0x3cc03cc03cc03cc,0x505040405050404,0x5fa05fa05fa05fa,0x606060606060606,0x7ff07ff00000000],[0xbff0bff00000000,0xaeaeeeeeaeaeeeee,0xe020e020e020e02,0xfff1fff100000000,0xffff0e00ffff0e00,0xfefefefe00000000,0xe0e4e4e0e0e4e4e,0xf005f5500000000,0xf007f000f007f00,0xf00df000f00df00,0xf300f700f300f700,0xf0f0a0e0f0f0a0e,0xf0f5a5a0f0f5a5a,0xf0f7f7f00000000,0xf0fdfdf00000000,0x1c1c1c1c1c1c1c1c],[0x1d0c1d0c1d0c1d0c,0x1f5f1f5f00000000,0x30f020a030f020a0,0xfdf0fdf0fdf0fdf0,0x32fe32fe32fe32fe,0x3300775500000000,0x3300f7003300f700,0x3322332222222222,0xcf00df00cf00df00,0xcfcfdfdf00000000,0x3333337700000000,0x3333737300000000,0x3333f7f700000000,0x33ff020a33ff020a,0x3530353035303530,0x4700470047004700],[0x4747474700000000,0x4646464646464646,0x4744474447444744,0x5252525252525252,0x5350535053505350,0x5750575057505750,0x575f575f00000000,0x6060606060606060,0x9090909090909090,0xf6f6f6f6f6f6f6f6,0x9898989898989898,0xa8f8a8f8a8f8a8f8,0xffffae00ffffae00,0xc2c2c2c2c2c2c2c2,0xcceecceeeeeeeeee,0xccffccaaccffccaa],[0xffceffce00000000,0xffffce00ffffce00,0xcfcfcacacfcfcaca,0xcfcfcece00000000,0xd8dcd8dcd8dcd8dc,0xdcdcd8d8dcdcd8d8,0xddccdd88ddccdd88,0xe8e8e8e8e8e8e8e8,0xee00ee44ee00ee44,0xffffe0a0ffffe0a0,0xf0f020f0f0f020f0,0xfff2fff200000000,0xf2fef2fef2fef2fe,0xf3f3f2f200000000,0xf4f4e4e4f4f4e4e4,0xf5f0f5a0f5f0f5a0],[0xfc00fc54fc00fc54,0xfccca888fccca888,0xfcccf888fcccf888,0xffff0222ffff0222,0xfcf0eca0fcf0eca0,0xfcf0fcf4fcf0fcf4,0xfcfca8fcfcfca8fc,0xfcfcf8fcfcfcf8fc,0xfcfcfca8fcfcfca8,0xfcffeceefcffecee,0xfcfff8fafcfff8fa,0xfcfffcfefcfffcfe,0xfe02fe02fe02fe02,0xfebafebafebafeba,0xfffefffe00000000,0xff00ce00ff00ce00],[0xffccffddcccccccc,0xff00fff500000000,0xffcceecc00000000,0xffff0022ffffaaaa,0xfff0faf000000000,0xfff2fff222222222,0xfffefffeeeeeeeee,0xffff000affffaaaa,0xffff0aff00000000,0xffffcece00000000,0xffff22ff00000000,0xfffff2f200000000,0xffffaaee00000000,0xffffaafa00000000,0xffffeaea00000000,0xfffffbfb00000000],[0xffffeca0ffffeca0,0xffccaaccffccaacc,0xffccff08ffccff08,0xfff0ff20fff0ff20,0xfafafffafafafffa,0xf0f0fdf0f0f0fdf0,0xfc00f800fc00f800,0xffffa8a0ffffa8a0,0xfefefafafefefafa,0xfeaefeaefeaefeae,0xfffcfffcfcfcfcfc,0xfefeeeeefefeeeee,0x40400000404,0x554400005544,0x555000005550,0x707000007070],[0x770000007700,0xc4c40000c4c4,0xd0d00000d0d0,0xdd000000dd00,0xf5000000f500,0xcc44cc00cc44cc,0xff000a00ff000a,0xff002200ff0022,0x222022202220222,0x40c040c040c040c,0x444044404440444,0x4cc04cc04cc04cc,0x80c080c080c080c,0xb000b000b000b00,0xd000d000d000d00,0xe0c0e0c0e0c0e0c],[0xf0f02020f0f0202,0xf0f08080f0f0808,0x1030103010301030,0x1500150015001500,0x2030203020302030,0x2232223222322232,0x22f222f222f222f2,0x2300230023002300,0x3030202030302020,0x3222322232223222,0x3230323032303230,0xcd00cd00cd00cd00,0x3333020233330202,0x3f3f2a2a3f3f2a2a,0x4500450045004500,0x5100510051005100],[0x5700570057005700,0x5757575700000000,0xa8a0a8a0a8a0a8a0,0xae00ae00ae00ae00,0xae0cae0cae0cae0c,0xba30ba30ba30ba30,0xc0c0c4c4c0c0c4c4,0xcc04cc04cc04cc04,0xcccc0808cccc0808,0xccfeccfeccfeccfe,0xccff88aaccff88aa,0xdc00dc00dc00dc00,0xddd0ddd0ddd0ddd0,0xe0eee0eee0eee0ee,0xeac0eac0eac0eac0,0xeca0eca0eca0eca0],[0xf0f02020f0f02020,0xf0f08080f0f08080,0xf222f222f222f222,0xfff2fff2fff2fff2,0xf400f400f400f400,0xf4fcf4fcf4fcf4fc,0xf5c4f5c4f5c4f5c4,0xf888f888f888f888,0xfa32fa32fa32fa32,0xfac8fac8fac8fac8,0xfeccfeccfeccfecc,0xfcf4fcf4fcf4fcf4,0xffa8ffa8ffa8ffa8,0xff000a00ff000a00,0xff002200ff002200,0xff008800ff008800],[0xff0faa0aff0faa0a,0xff33aa22ff33aa22,0xffcceeccffcceecc,0xfff0faf0fff0faf0,0xffffcceeffffccee,0xffffceceffffcece,0xffffff0affffff0a,0xfffff2f2fffff2f2,0xffffff22ffffff22,0xfffff8f8fffff8f8,0xffffaaeeffffaaee,0xffffaafaffffaafa,0xffffaeaeffffaeae,0xffffafaaffffafaa,0xffffbabaffffbaba,0xffffbbaaffffbbaa],[0xffffeaeaffffeaea,0xfffffaaafffffaaa,0xf800f800f800f800,0x5f005f005f005f00,0x7070707070707070,0xffa0ffa0ffa0ffa0]]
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
def n0_d2_0 := decStates n0_I wBank 10 1 [3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2_0 : LevelN true n0_T 2 n0_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n0_P 0 []) n0_cfg (LevelN_nil true n0_T 1) rfl rfl (by decide +kernel)
def n0_d2 : List (List Nat) := n0_d2_0
theorem n0_l2 : LevelN true n0_T 2 n0_d2 := n0_l2_0
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 3 := lowSearch n0_B n0_l2 (by decide +kernel)

def n1_T : Nat := 0x1818181818181818
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t := mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [8,0x10]
def n1_QM : List Nat := [1,2,4,0x20,0x40,0x80]
def n1_C16 := toC16 n1_t.cuts
def n1_K16 := toC16 (n1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 0 63 2 6 64 0x41 0xfff n1_PM n1_QM n1_C16 n1_K16 := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_P : List (List Nat) := [[3,0,6,13,8,7,9,2,12,5,1,4,11]]
def n1_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n1_d2_0 := decStates n1_I wBank 10 8 [0x98d87470341392,0x5a1c2c121c010ea5,0x5d1a248]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l2_0 : LevelN true n1_T 2 n1_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n1_P 0 []) n1_cfg (LevelN_nil true n1_T 1) rfl rfl (by decide +kernel)
def n1_d2 : List (List Nat) := n1_d2_0
theorem n1_l2 : LevelN true n1_T 2 n1_d2 := n1_l2_0
def n1_x2 := toC16 n1_d2
set_option maxHeartbeats 0 in
theorem n1_len2 : 8 = n1_d2.length := by decide +kernel
def n1_d3_0 := decStates n1_I wBank 10 7 [0x5478363c2a1e138f,0x1078043cd61e3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3_0 : LevelN true n1_T 3 n1_d3_0 := levelStep_fast (nl := 8) (nx := n1_x2) (decHints n1_P 10 [0x7806504321]) n1_cfg n1_l2 n1_len2 rfl (by decide +kernel)
def n1_d3 : List (List Nat) := n1_d3_0
theorem n1_l3 : LevelN true n1_T 3 n1_d3 := n1_l3_0
def n1_x3 := toC16 n1_d3
set_option maxHeartbeats 0 in
theorem n1_len3 : 7 = n1_d3.length := by decide +kernel
def n1_d4_0 := decStates n1_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l4_0 : LevelN true n1_T 4 n1_d4_0 := levelStep_fast (nl := 7) (nx := n1_x3) (decHints n1_P 12 [0x7531b6120b4a90]) n1_cfg n1_l3 n1_len3 rfl (by decide +kernel)
def n1_d4 : List (List Nat) := n1_d4_0
theorem n1_l4 : LevelN true n1_T 4 n1_d4 := n1_l4_0
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 5 := lowSearch n1_B n1_l4 (by decide +kernel)

def n2_T : Nat := 0x1a1a1a1a1a1a1a1a
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := [(0x3333333333333333,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by
  simp only [n2_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n2_B n0_B n0_L (by decide +kernel)
def n2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t := mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,8,0x10]
def n2_QM : List Nat := [1,4,0x20,0x40,0x80]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 1 1 31 3 5 32 0x421 0x7fff n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_P : List (List Nat) := [[0]]
def n2_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n2_d3_0 := decStates n2_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_0 : LevelN true n2_T 3 n2_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n2_P 2 [0x1e0]) n2_cfg (LevelN_nil true n2_T 2) rfl rfl (by decide +kernel)
def n2_d3 : List (List Nat) := n2_d3_0
theorem n2_l3 : LevelN true n2_T 3 n2_d3 := n2_l3_0
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 := lowSearch n2_B n2_l3 (by decide +kernel)

def n3_T : Nat := 0x2c2c2c2c2c2c2c2c
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n3_B n0_B n0_L (by decide +kernel)
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t := mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [4,8,0x20]
def n3_QM : List Nat := [1,2,0x10,0x40,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 1 1 31 3 5 32 0x421 0x7fff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_P : List (List Nat) := [[0]]
def n3_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n3_d3_0 := decStates n3_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n3_P 2 [0x1e0]) n3_cfg (LevelN_nil true n3_T 2) rfl rfl (by decide +kernel)
def n3_d3 : List (List Nat) := n3_d3_0
theorem n3_l3 : LevelN true n3_T 3 n3_d3 := n3_l3_0
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 4 := lowSearch n3_B n3_l3 (by decide +kernel)

def n4_T : Nat := 0x2e2e2e2e2e2e2e2e
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t := mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,4,8,0x20]
def n4_QM : List Nat := [1,0x10,0x40,0x80]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 15 4 4 16 0x1111 0xffff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_P : List (List Nat) := [[0]]
def n4_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n4_d2_0 := decStates n4_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2_0 : LevelN true n4_T 2 n4_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n4_P 0 []) n4_cfg (LevelN_nil true n4_T 1) rfl rfl (by decide +kernel)
def n4_d2 : List (List Nat) := n4_d2_0
theorem n4_l2 : LevelN true n4_T 2 n4_d2 := n4_l2_0
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 3 := lowSearch n4_B n4_l2 (by decide +kernel)

def n5_T : Nat := 0x3e3e3e3e3e3e3e3e
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := [(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by
  simp only [n5_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n5_B n0_B n0_L (by decide +kernel)
def n5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t := mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,4,8,0x10,0x20]
def n5_QM : List Nat := [1,0x40,0x80]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 1 1 7 5 3 8 0x1249 0x7fff n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_P : List (List Nat) := [[0]]
def n5_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n5_d3_0 := decStates n5_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3_0 : LevelN true n5_T 3 n5_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n5_P 2 [0x1e0]) n5_cfg (LevelN_nil true n5_T 2) rfl rfl (by decide +kernel)
def n5_d3 : List (List Nat) := n5_d3_0
theorem n5_l3 : LevelN true n5_T 3 n5_d3 := n5_l3_0
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 4 := lowSearch n5_B n5_l3 (by decide +kernel)

def n6_T : Nat := 0xacacacacacacacac
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t := mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [4,8,0x20,0x80]
def n6_QM : List Nat := [1,2,0x10,0x40]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 15 4 4 16 0x1111 0xffff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_P : List (List Nat) := [[0]]
def n6_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n6_d2_0 := decStates n6_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l2_0 : LevelN true n6_T 2 n6_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n6_P 0 []) n6_cfg (LevelN_nil true n6_T 1) rfl rfl (by decide +kernel)
def n6_d2 : List (List Nat) := n6_d2_0
theorem n6_l2 : LevelN true n6_T 2 n6_d2 := n6_l2_0
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 3 := lowSearch n6_B n6_l2 (by decide +kernel)

def n7_T : Nat := 0x1a801a801a801a8
def n7_R : List Nat := [0,1,2,3]
def n7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,5,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n7_B n1_B n1_L (by decide +kernel)
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[],[1]],[3,5,7,8],[0,1,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t := mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [8,0x20,0x80,0x100]
def n7_QM : List Nat := [1,2,4,0x10,0x40,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 1 1 4095 4 12 4096 0x1001001001 0xffffffffffff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_P : List (List Nat) := [[0]]
def n7_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n7_d5_0 := decStates n7_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l5_0 : LevelN true n7_T 5 n7_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n7_P 2 [0xbfe0]) n7_cfg (LevelN_nil true n7_T 4) rfl rfl (by decide +kernel)
def n7_d5 : List (List Nat) := n7_d5_0
theorem n7_l5 : LevelN true n7_T 5 n7_d5 := n7_l5_0
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 6 := lowSearch n7_B n7_l5 (by decide +kernel)

def n8_T : Nat := 0x1aa01aa01aa01aa
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n8_B n2_B n2_L (by decide +kernel)
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[],[1]],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t := mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [2,8,0x20,0x80,0x100]
def n8_QM : List Nat := [1,4,0x10,0x40,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 1 1 2047 5 11 2048 0x100200400801 0x7fffffffffffff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_P : List (List Nat) := [[0]]
def n8_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n8_d4_0 := decStates n8_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l4_0 : LevelN true n8_T 4 n8_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n8_P 2 [0xae0]) n8_cfg (LevelN_nil true n8_T 3) rfl rfl (by decide +kernel)
def n8_d4 : List (List Nat) := n8_d4_0
theorem n8_l4 : LevelN true n8_T 4 n8_d4 := n8_l4_0
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 5 := lowSearch n8_B n8_l4 (by decide +kernel)

def n9_T : Nat := 0x380038003800380
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n9_B n1_B n1_L (by decide +kernel)
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[],[1]],[7,8,9],[0,1,2,3,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t := mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [0x80,0x100,0x200]
def n9_QM : List Nat := [1,2,4,8,0x10,0x20,0x40,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 1 1 8191 3 13 8192 0x4002001 0x7fffffffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_P : List (List Nat) := [[0]]
def n9_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n9_d5_0 := decStates n9_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l5_0 : LevelN true n9_T 5 n9_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n9_P 2 [0xcfe0]) n9_cfg (LevelN_nil true n9_T 4) rfl rfl (by decide +kernel)
def n9_d5 : List (List Nat) := n9_d5_0
theorem n9_l5 : LevelN true n9_T 5 n9_d5 := n9_l5_0
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 6 := lowSearch n9_B n9_l5 (by decide +kernel)

def n10_T : Nat := 0x388038803880388
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,3,1],false)]
set_option maxHeartbeats 0 in
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n10_B n3_B n3_L (by decide +kernel)
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[]],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t := mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [8,0x80,0x100,0x200]
def n10_QM : List Nat := [1,2,4,0x10,0x20,0x40,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 1 1 4095 4 12 4096 0x1001001001 0xffffffffffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_P : List (List Nat) := [[0]]
def n10_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n10_d4_0 := decStates n10_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l4_0 : LevelN true n10_T 4 n10_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n10_P 2 [0x5e0]) n10_cfg (LevelN_nil true n10_T 3) rfl rfl (by decide +kernel)
def n10_d4 : List (List Nat) := n10_d4_0
theorem n10_l4 : LevelN true n10_T 4 n10_d4 := n10_l4_0
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 5 := lowSearch n10_B n10_l4 (by decide +kernel)

def n11_T : Nat := 0x38a038a038a038a
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true),(0xf0f0f0f0f0f0f0f,3,[0,3,1],false)]
set_option maxHeartbeats 0 in
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by
  simp only [n11_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 1) n11_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 0) n11_B n4_B n4_L (by decide +kernel)
def n11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t := mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [2,8,0x80,0x100,0x200]
def n11_QM : List Nat := [1,4,0x10,0x20,0x40,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_P : List (List Nat) := [[0,2,3,1]]
def n11_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n11_d3_0 := decStates n11_I wBank 10 2 [0x46d0f1e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3_0 : LevelN true n11_T 3 n11_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n11_P 0 []) n11_cfg (LevelN_nil true n11_T 2) rfl rfl (by decide +kernel)
def n11_d3 : List (List Nat) := n11_d3_0
theorem n11_l3 : LevelN true n11_T 3 n11_d3 := n11_l3_0
def n11_x3 := toC16 n11_d3
set_option maxHeartbeats 0 in
theorem n11_len3 : 2 = n11_d3.length := by decide +kernel
def n11_d4_0 := decStates n11_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l4_0 : LevelN true n11_T 4 n11_d4_0 := levelStep_fast (nl := 2) (nx := n11_x3) (decHints n11_P 4 [0x3210]) n11_cfg n11_l3 n11_len3 rfl (by decide +kernel)
def n11_d4 : List (List Nat) := n11_d4_0
theorem n11_l4 : LevelN true n11_T 4 n11_d4 := n11_l4_0
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 5 := lowSearch n11_B n11_l4 (by decide +kernel)

def n13_T : Nat := 0x3ca03ca03ca03ca
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := [(0x5555555555555555,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n13_B n1_B n1_L (by decide +kernel)
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[]],[1,3,6,7,8,9],[0,2,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t := mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,8,0x40,0x80,0x100,0x200]
def n13_QM : List Nat := [1,4,0x10,0x20,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_P : List (List Nat) := [[0]]
def n13_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n13_d5_0 := decStates n13_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l5_0 : LevelN true n13_T 5 n13_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n13_P 2 [0xafe0]) n13_cfg (LevelN_nil true n13_T 4) rfl rfl (by decide +kernel)
def n13_d5 : List (List Nat) := n13_d5_0
theorem n13_l5 : LevelN true n13_T 5 n13_d5 := n13_l5_0
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 6 := lowSearch n13_B n13_l5 (by decide +kernel)

def n14_T : Nat := 0x3ce03ce03ce03ce
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n14_B n5_B n5_L (by decide +kernel)
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t := mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,4,8,0x40,0x80,0x100,0x200]
def n14_QM : List Nat := [1,0x10,0x20,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_P : List (List Nat) := [[0]]
def n14_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n14_d4_0 := decStates n14_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l4_0 : LevelN true n14_T 4 n14_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n14_P 2 [0x5e0]) n14_cfg (LevelN_nil true n14_T 3) rfl rfl (by decide +kernel)
def n14_d4 : List (List Nat) := n14_d4_0
theorem n14_l4 : LevelN true n14_T 4 n14_d4 := n14_l4_0
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 5 := lowSearch n14_B n14_l4 (by decide +kernel)

def n15_T : Nat := 0x3ea03ea03ea03ea
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := [(0x5555555555555555,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n15_B n1_B n1_L (by decide +kernel)
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[],[1]],[1,3,5,6,7,8,9],[0,2,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t := mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,8,0x20,0x40,0x80,0x100,0x200]
def n15_QM : List Nat := [1,4,0x10,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_P : List (List Nat) := [[0]]
def n15_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n15_d5_0 := decStates n15_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l5_0 : LevelN true n15_T 5 n15_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n15_P 2 [0x8fe0]) n15_cfg (LevelN_nil true n15_T 4) rfl rfl (by decide +kernel)
def n15_d5 : List (List Nat) := n15_d5_0
theorem n15_l5 : LevelN true n15_T 5 n15_d5 := n15_l5_0
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 6 := lowSearch n15_B n15_l5 (by decide +kernel)

def n16_T : Nat := 0x3ee03ee03ee03ee
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n16_B n5_B n5_L (by decide +kernel)
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t := mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x100,0x200]
def n16_QM : List Nat := [1,0x10,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_P : List (List Nat) := [[0]]
def n16_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n16_d4_0 := decStates n16_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4_0 : LevelN true n16_T 4 n16_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n16_P 2 [0x5e0]) n16_cfg (LevelN_nil true n16_T 3) rfl rfl (by decide +kernel)
def n16_d4 : List (List Nat) := n16_d4_0
theorem n16_l4 : LevelN true n16_T 4 n16_d4 := n16_l4_0
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 5 := lowSearch n16_B n16_l4 (by decide +kernel)

def n17_T : Nat := 0x7a007a007a007a0
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,0,8)]
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := [(0xcccccccccccccccc,5,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 2) n17_B n1_B n1_L (by decide +kernel)
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[]],[5,7,8,9,10],[0,1,2,3,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t := mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [0x20,0x80,0x100,0x200,0x400]
def n17_QM : List Nat := [1,2,4,8,0x10,0x40,0x800,0x1000,0x2000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 1 1 2047 5 11 2048 0x100200400801 0x7fffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_P : List (List Nat) := [[0]]
def n17_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n17_d5_0 := decStates n17_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l5_0 : LevelN true n17_T 5 n17_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n17_P 2 [0xcfe0]) n17_cfg (LevelN_nil true n17_T 4) rfl rfl (by decide +kernel)
def n17_d5 : List (List Nat) := n17_d5_0
theorem n17_l5 : LevelN true n17_T 5 n17_d5 := n17_l5_0
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 6 := lowSearch n17_B n17_l5 (by decide +kernel)

def n20_T : Nat := 0xaac0aac0aac0aac0
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n20_B n6_B n6_L (by decide +kernel)
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[],[1]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t := mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [0x40,0x80,0x200,0x800,0x2000,0x8000]
def n20_QM : List Nat := [1,2,4,8,0x10,0x20,0x100,0x400,0x1000,0x4000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_P : List (List Nat) := [[0]]
def n20_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n20_d3_0 := decStates n20_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3_0 : LevelN true n20_T 3 n20_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n20_P 1 [0]) n20_cfg (LevelN_nil true n20_T 2) rfl rfl (by decide +kernel)
def n20_d3 : List (List Nat) := n20_d3_0
theorem n20_l3 : LevelN true n20_T 3 n20_d3 := n20_l3_0
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 4 := lowSearch n20_B n20_l3 (by decide +kernel)

def n21_T : Nat := 0xacecacecacecacec
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := []
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by simp [n21_Z]
def n21_C : List (Nat × List (Nat × Nat × Nat)) := []
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t := mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [4,8,0x20,0x40,0x80,0x400,0x800,0x2000,0x8000]
def n21_QM : List Nat := [1,2,0x10,0x100,0x200,0x1000,0x4000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_P : List (List Nat) := [[0]]
def n21_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n21_d3_0 := decStates n21_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3_0 : LevelN true n21_T 3 n21_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n21_P 0 []) n21_cfg (LevelN_nil true n21_T 2) rfl rfl (by decide +kernel)
def n21_d3 : List (List Nat) := n21_d3_0
theorem n21_l3 : LevelN true n21_T 3 n21_d3 := n21_l3_0
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 4 := lowSearch n21_B n21_l3 (by decide +kernel)

def n22_T : Nat := 0xeaeceaeceaeceaec
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n22_B n6_B n6_L (by decide +kernel)
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[]],[2,3,5,6,7,9,11,13,14,15],[0,1,4,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t := mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [4,8,0x20,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n22_QM : List Nat := [1,2,0x10,0x100,0x400,0x1000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_P : List (List Nat) := [[0]]
def n22_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n22_d4_0 := decStates n22_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4_0 : LevelN true n22_T 4 n22_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n22_P 2 [0]) n22_cfg (LevelN_nil true n22_T 3) rfl rfl (by decide +kernel)
def n22_d4 : List (List Nat) := n22_d4_0
theorem n22_l4 : LevelN true n22_T 4 n22_d4 := n22_l4_0
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 5 := lowSearch n22_B n22_l4 (by decide +kernel)

def n23_T : Nat := 0x3ecea0003ecea
def n23_R : List Nat := [0,1,2,3,4]
def n23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := [(0x5555555555555555,6,[1,2,3,4],false),(0x505050505050505,5,[1,3,4],false),(0x55005500550055,5,[1,2,4],false),(0xffff0000ffff,5,[1,0,2,3],false),(0x3333333333333333,5,[0,2,3,4],false),(0xf0f00000f0f,3,[1,0,3],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0xf000f000f000f,3,[0,4,1],false),(0xa0a0a0a0a0a0a0a,3,[4,3,1],true),(0x2222222222222222,3,[4,3,2],true),(0xff00ff00ff00ff,6,[0,1,2,4],false),(0x33003300330033,3,[0,4,2],false)]
set_option maxHeartbeats 0 in
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n23_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 0) n23_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n23_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n23_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 0) n23_B n11_B n11_L (by decide +kernel)
  · exact mkSlice (w := 0) n23_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 0) n23_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 0) n23_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 1) n23_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 1) n23_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 0) n23_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 0) n23_B n4_B n4_L (by decide +kernel)
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(4,[(1,1,2)]),(6,[(1,2,3)]),(7,[]),(8,[]),(9,[]),(10,[(1,2,3)]),(2,[(1,0,2)]),(10,[(1,1,3),(3,2,4)]),(1,[(1,1,2)]),(10,[(3,2,3)]),(2,[(1,1,2)]),(2,[(1,1,2),(3,0,3)]),(6,[(1,2,3),(3,1,4)]),(6,[(1,2,3),(0,1,4)]),(2,[(3,0,2)]),(2,[(2,0,2),(3,0,2)]),(2,[(2,0,2)]),(11,[]),(2,[(1,0,2),(3,1,3)]),(1,[(1,0,2)]),(2,[(3,1,2)]),(1,[(2,1,2)]),(1,[(2,0,2)]),(1,[(0,0,2)]),(1,[(0,0,2),(1,1,3)]),(1,[(3,1,2)]),(2,[(1,1,2),(0,0,3)]),(1,[(1,1,2),(3,0,3)]),(1,[(1,1,2),(0,0,3)]),(2,[(0,1,2)]),(2,[(0,1,2),(2,0,3)]),(2,[(0,1,2),(1,0,3)]),(10,[(1,1,2)]),(2,[(0,0,2),(2,1,3)]),(6,[(1,1,2)]),(1,[(3,0,1)]),(1,[(3,0,1),(1,2,3)]),(6,[(2,1,2)]),(2,[(2,0,1)]),(1,[(2,0,1)]),(1,[(2,0,1),(1,2,3)]),(2,[(1,0,1)]),(1,[(1,0,1)]),(1,[(0,0,1)]),(0,[(3,0,3)]),(1,[(3,0,2)]),(4,[(2,0,3)]),(0,[(1,0,3)]),(0,[(0,0,3)]),(2,[(0,0,2)])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[]],[1,3,5,6,7,10,11,13,14,15,16,17],[0,2,4,8,9,12,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t := mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [2,8,0x20,0x40,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x10000,0x20000]
def n23_QM : List Nat := [1,4,0x10,0x100,0x200,0x1000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 56 56 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_P : List (List Nat) := [[1,2,3,5,9,0,10,23,6,28,8,25,4,12,22,38],[20,7,53,11,18,40,13,43,15,60,61,30,63,64,50,56],[59,17,129,62,65,67,136,127,82,87,29,57,58,68,71,72],[74,75,76,125,85,113,162,52,152,69,70,73,66,153,154,89],[95,48,94,96,99,102,109,139,41,116,49,160,151,165,277,120],[88,130,31,143,132,90,91,128,97,101,14,124,100,98,81,104],[106,112,145,118,117,119,146,138,47,137,166,158,164,155,171,181],[179,189,54,133,135,78,79,134,126,93,103,108,107,105,122,115],[163,140,123,147,156,84,111,161,83,175,178,190,321,335,27,77],[142,131,144,110,86,149,19,80,141,26,114,157,150,92,159,173],[169,180,182,194,188,191,205,203,210,212,206,204,208,225,318,298],[327,286,343,326,295,385,390,336,391,392,42,148,16,121,279,301],[388,393,269,304,306,282,201,275,264,307,276,172,168,268,176,177],[183,193,187,207,209,211,217,270,51,218,224,271,297,319,322,324],[202,328,348,344,185,349,331,345,334,195,167,395,396,296,400,350],[401,192,404,405,406,407,408,409,410,186,32,300,278,302,372,380],[303,292,339,373,386,354,337,305,355,250,280]]
def n23_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n23_d3_0 := decStates n23_I wBank 10 6 [0x5413800e01a8262,0x1880344035310060,0x1a221a9880335c35,0x192c1a9880]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_0 : LevelN true n23_T 3 n23_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n23_P 0 []) n23_cfg (LevelN_nil true n23_T 2) rfl rfl (by decide +kernel)
def n23_d3 : List (List Nat) := n23_d3_0
theorem n23_l3 : LevelN true n23_T 3 n23_d3 := n23_l3_0
def n23_x3 := toC16 n23_d3
set_option maxHeartbeats 0 in
theorem n23_len3 : 6 = n23_d3.length := by decide +kernel
def n23_d4_0 := decStates n23_I wBank 10 111 [0x4ac000060087c90,0x6a6300d7d29806a,0x18060c06a6300c28,0x21035318068906a6,0x298c1d00c3531806,0xa8061a98c7a00c3,0x10d502178061a98c,0x4e35c352703a0180,0x54112c1a939110d4,0x30d4d4000060086,0x262000030d4e4000,0xe198bc63000030d,0xc603800018bc820,0x18003c89c0380679,0x70f14c0000cf23,0x489e2aca64f28453,0x30f94c000517e3,0x6d4338800018c472,0x4402f00d43298063,0x5017390004f82e72,0x4425600d7f298000,0xc463887e2314c00,0x1c80000c463903a0,0x19e6121c80309824,0xfcb2018f61f9c40,0x79c8031f03f388f8,0x61f9c80344c3,0x10009e2d0064f14c,0x7a0725500c570e4e,0x3360393896e1c954,0x3e872711f4392c80,0x13896e3e8727100c,0x3004394805e0087,0x42b9c400888ac000,0x62018023d9c40312,0x1ecb8038063d9,0x2d118f40000c7b3a,0x4033604a38807121,0x6c014c0700c7c38,0x403608a601b02530,0x26c20065300d8329,0x4076180331b0a019,0x27a9c4030058738,0x62500caac40f4030,0x3a018da71620032a,0x4e20e80600940810,0x1003004e28a00600,0x67162403004e2a,0x100600a207289914,0x51139006009ae7,0x5240030049639006,0x18f874000030044,0x3248e40044e56000,0x4515800364ac0380,0x5390000195872001,0xcda39000018d,0x25020800050a0350,0x188e720000300,0x143900001828720,0x480362c0139000c5,0x19c91500c013,0x60e801802491c07a,0x7400050f00e8002,0x1d0000300520]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_0 : LevelN true n23_T 4 n23_d4_0 := levelStep_fast (nl := 6) (nx := n23_x3) (decHints n23_P 44 [0x5c11fbeb5c1d4c0d,0x6c0106c6c000fbeb,0xeb5c1d4f7f800fbf,0xd490c0009194c4fb,0xa80]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4 : List (List Nat) := n23_d4_0
theorem n23_l4 : LevelN true n23_T 4 n23_d4 := n23_l4_0
def n23_x4 := toC16 n23_d4
set_option maxHeartbeats 0 in
theorem n23_len4 : 111 = n23_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n23_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 111) (nx := n23_x4) hs n23_cfg n23_l4 n23_len4 rfl
def n23_d5_0 := decStates n23_I wBank 10 192 [0x2c738a07e56b185d,0xec2c87c5d01c034,0x4cad0f8ba0002e1f,0x661f1740700c3e3,0x583e3a8060b07c75,0x1e43300c3e3a82a0,0x38021f1e4030043e,0xf8ec018021f1c40,0x4000010f8f800006,0x421b64f000160f8f,0x6000db2f03a6d93c,0xd49ebe8fc0036c9,0x206a4f4483527830,0x1e8352783a1a93c8,0x38021a9ac150d49e,0xd4b6018021a9cc0,0x86a6d00c3529806,0x2f0000086a6e0740,0x295c000d49c0006a,0x178ae0028a5e00d4,0x8bc5b0cc5e2b82c,0x178e6018022f1cc0,0x601c03178c603806,0x62f1d800178b,0x31cc033c8ae790fc,0xe8067b1d40700cf,0x345caa000067b1d8,0x4697803004283980,0x21f80001b1a76001,0x4525e00d422ba8,0x325a2b2f1ef15178,0x230585d01c030b0e,0x30b0ec0e806161d5,0x3f074000b0f80000,0x78b87e6e45a5e8b0,0x398662c95c16164a,0x501c592d806008b2,0x398002c9781d164b,0x797a2f1f80600830,0x17cec1a0be5e0985,0x70540017cec00006,0x2b8065595c162aca,0x59d4972acae0a956,0x1b800559781d058a,0xdc5e0746e2b8dc,0x40e2d800371580,0x44a7180fc00638bc,0x1780300512398fb1,0x7c102da863f00062,0x81f0f5040ba1,0x2e538cc7f190fc1d,0x4ec0e93e0b9cc9f0,0x587d05ca60004c0b,0x1482e76258172,0x740005cec6e02e56,0x4462dc68375fc7e0,0x6231cc15118ae04,0x4462e8062314c330,0x3d1a8fc00118bc0e,0xc243d04c121,0x6121c807000243d,0x49f2d8024f96c000,0x24f9e47a27cb603,0x44d1d8004f9781d0,0x2e0009a5a0744d2d,0x65b01c3f2d82c1f9,0x3f398061f94c2f0f,0x2f00c3f3982a018,0x7e0007e5e44c3f2f,0x64f0ec16278b64f0,0x5b0549e2d83a4f16,0x58dc7f1b0fc97278,0x19081c9d4840e4b,0x3214393a90a1c974,0x1787257054392b80,0x70e4b6018021c9cc,0x1c9c40700c393980,0x13b0001c97803004,0x421d6381b8000187,0x201802421cc03128,0xc263b03a1317,0x62b96c1d000263e0,0x32b4ae018ae5300,0x24b95a5d074ad2e8,0x2b4bc0a82c569d,0x32e8063d95c7b1f8,0x38f65d1ec7a018f,0x50bc7b2e82a3d974,0x178063d9d4031eca,0x1128e203806251cc,0x1d9d4970ecba0180,0x42e8063e17415058,0x3e174151f0ba038f,0x31f0ea018f8550bc,0x63c7e1780]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_0 : LevelN true n23_T 5 n23_d5_0 := n23_g5 (decHints n23_P 503 [0x900b510df0b0b41f,0x4296793f23b783f3,0x4c0dd94c0b8a8334,0xd03b6e41e54294c9,0x8cfdfbed51feb2d1,0xcac3d099c12c51c5,0xcaa1e0eb9c4d1fb2,0xf8c1c995d00f90b2,0xd95500f3d2ac5c10,0xa1aa8066d7995d4,0x33a6d002e335f7d1,0x45fb3f70a3f7d100,0x820fc3fbc37c361f,0x55f33a333420df33,0x71f30f5c8cc865f0,0x20fbc37c0bb8dbb,0xd3fcc891f081f550,0x1f030f3b171f1eb0,0x2b444dc55008d557,0x75f2e37377742b44,0xec1549d25fb0b0b0,0xb40fbbbb0b2ebb,0x5b5b42e373337fc7,0x37740a1f108f003,0x370c7b1f05440f00,0x1100a0e3f3bb2e,0x770faa60f50f7c1f,0x51180f0bb50f070f,0x4d1f80f41e0119d4,0xb440b44440f55500,0xe1f090f55e3f3640,0xf1100ec02f00f1f,0x2f12f018f1aaf1fa,0x3f0a0f010e1f45a2,0x810df42f32fbbbbf,0x3f04f9b9bdc0dcbb,0x14f85f93f52fb0f8,0x24f13088810862f8,0xdad0fac0f880044a,0x3ad100a62f8ad0fa,0xf333833720df31a1,0x8c00b0b072f34fc3,0xb3006c1580f9d05,0xec3324f44f3300a3,0x6c9be0fec09b559b,0xf9b692f9b9b6c82f,0x9b120dfa2f6c9b95,0xb0a5f22f89b92f6c,0xfb2f4854f8444f38,0x41fa8864fa8cb8f0,0xf9b90fb5f74f7b5f,0xdf84ffbfb5f8890,0xf9bb5f74f771e822,0x12]) (by decide +kernel)
def n23_d5_1 := decStates n23_I wBank 10 163 [0x5c0361cae01b1e57,0x63a1bc723f00cf52,0x3c1f92f1d96d801f,0x51fb023f0cc6d2bc,0x2809ec10fe3e1fc7,0x7c800095e3f1f8f4,0x47f210fe411fb063,0x111fb203f9107f21,0x76107f228fcb71fb,0xfe461fb0a3f5107,0x55182b8068c15d92,0x2c3295c15464ae0,0x5c0351cae0b28e57,0xae5b9e85700cf42,0x657640032b85e0b,0x4032ba280195d910,0x100195d8600cae5b,0x58900caea2006575,0x6ec90065725c032b,0x61995c150ccae5b8,0x72b0b6019585b0b,0x6038da5b00cac298,0x530044e2d8063694,0x2d8026c16c03138,0xe1cc03360a6019b,0x603802501ac03004,0x31f4b601802501c,0x6018fa532dc7d2d8,0x5b056472d96e3e94,0x60182c009cc2f004,0x3004e601896009c,0x27307403004e6198,0x2a01802731e80300,0x32d85e01802730,0x60b1cc070ccb63d,0x4e6038062598c070,0x1c1d00ce60386601,0x6731e81d00ce60,0x182a03806731e807,0x1e8032985e038067,0x682ca3174013d4ba,0x7401280da0e8da5,0x683b241741d464ba,0x7403058ea0e8665,0x2006550541d058ea,0x4f20e866019d51,0x101c1d004f20e806,0x1a205e07403004e,0x605a492f00688158,0x2f0066b9580135cb,0x18f8163dcbc00a22,0x4962f02a899791,0x30064b17816258bc,0x3128ec0192c5,0x527c000030a4ec,0x248ac002345e0740,0x19b85600cdc2f006,0xac2f02b251780,0x70006d178001b4bc,0x472f000009406,0x73160097800050bc,0x17800460bc004965,0x60bc002925e00119,0x665e000f32f0002,0xdd2f000a417800,0x688d9780046cbc0,0x7897000bc3d0005e,0xac002364e0bc002,0x580000c163b0002c,0x6799d815000163,0x4c033b22a0195800,0x1d81d000033b0001,0x7800019d81500003,0xc013d0000a1682,0x9c807000013d000,0x3800019e80000c0,0x4f803800019c8,0x7400058f80e80]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_1 : LevelN true n23_T 5 n23_d5_1 := n23_g5 (decHints n23_P 540 [0xc70cc91f0cc65f70,0x9b02f0bb33371e30,0x651fd3f9b08d07bb,0xf769bbb9bbb1cc82,0x9bbb7c9bf7f0bbc1,0x52f60b1f522507bb,0xfb1f9b73752f6307,0xdf77814f804b3c2,0xff7f07c07c61fe2,0x8b864f04db0a9bc,0x38330c3f3f9b0f3f,0x5113233733314f8,0xf00290b11009dd0,0xd7c008bca800d2f2,0x15a31e03cc330021,0x3304f34f30b33001,0x94f001f18a080011,0x11b0f6a4f89e2f90,0x385f80033007b0f6,0xf838330c30013313,0x4f011666337333b4,0x818a8c5f4b8c2f0c,0x862fec9c2c300b1c,0x2e37211ec810fe0f,0x300b37345f36d33a,0xa392f74f1019301c,0xf02c91133000bbd1,0x321170f2e2fbc191,0xf2e3d5fa333520df,0xe2f440bf2f20a370,0xf0043e5f89aa00ac,0x32d281f33e5f3355,0xd275f3311381f004,0xbfd272f44661144e,0x1335b3372f00435,0x5f11f003fb2f28f4,0x84454f48413f21ff,0x33874a5fa40d4448,0xf020f9dd13373004,0x16f06f60994f1030,0xf02111fa1f03f521,0x9bd5cd5a3f20601,0x613f553e482f642f,0x2050f60c26f11f66,0x3343a33c4fd1f10,0xf0bdf2fb3f350f0,0x6621fa0fa2f84f0a,0xfcfc23fd4f36f644,0x2fadb2f0024d1166,0xf3dbd94f11444cf,0x33bd11009d06f5d0,0x10f2f3e0117d]) (by decide +kernel)
def n23_d5 : List (List Nat) := (n23_d5_0 ++ n23_d5_1)
theorem n23_l5 : LevelN true n23_T 5 n23_d5 := (LevelN_append n23_l5_0 n23_l5_1)
def n23_x5 := toC16 n23_d5
set_option maxHeartbeats 0 in
theorem n23_len5 : 355 = n23_d5.length := by decide +kernel
def n23_d6_0 := decStates n23_I wBank 10 157 [0x7807458be0ab185f,0xbc1f2945e000532,0x7c5f05c3e2b83aa5,0x43e2f80e1f17c030,0x21f174030f8ae0a,0x4000f8bc0b07c5d0,0x352f9b63f008db2f,0x61fa8a3f0d47e008,0x19ec5f00c5e2b8b,0x700c282f8067b15c,0x2f82d2617c030a0a,0x615c070b0be04858,0xb0bc0e8585d00c2,0x78b23f004592f800,0x15c01060be080305,0x2c7e000be5e00c18,0xbe070fc1d2acbe5,0x205d054102f80289,0x172b800081781d0,0x3a0b95c8505cae42,0x25f1187e0002e560,0x1f1f800121781602,0x72f87e3f0749f2f9,0x1872570e47e0a87,0x7004842f8044217c,0x2b8064217c16210b,0x4c5e0987e01908,0x15a5f2b47e2b8fc0,0x7c761f8000597815,0x4961fa963f074762,0x2e0190a5f00c4a2b,0x23f0543b2f806429,0x4997e4d1fa8c3f3d,0x7074022f9b83f009,0xfc4e1f8da3f2b07,0x7c7d1f8025017cd8,0x4be198025f058012,0x25f1e8012f83a00,0x23f4647e8c0fc150,0xb17cf41fa8e3f19,0x7058be0e82c5f0cc,0x198065f25c162f80,0x70bc032f83a0197c,0xfcdd1fa903f0cc7,0x7c1d1f83a0017d1b,0x4be0383a5f0d01d2,0x3a5f0541d2f8f40e,0x47a01cbe1a0fc970,0x7e1780e5f054072f,0x60a97c97054be3d0,0x7a0dc2f1f92e3f0b,0x7054162b8060b15c,0x2b8660195c0312ca,0x195c1500cae0e806,0xc012d8fa3b0bc0,0x58060094c07004b6,0x1740700ca6038065,0x5c7c0e82c5d07401,0x292f12c3e3dc7c6,0x3c000045e3707c00,0x65e000162f000009,0x1d000bc000f80000,0x4038005e0d0002f0,0x5e054002f0a80017,0x19588e000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l6_0 : LevelN true n23_T 6 n23_d6_0 := levelStep_fast (nl := 355) (nx := n23_x5) (decHints n23_P 3654 [0xb0b48f4c62b2b38f,0x71df10440641d330,0x4463e468f58f414b,0x9902221e9595494,0x23b3b992cd13b3b1,0xe7b23b2999222cd,0x22b2b0b0b7b57b52,0xb00b00b0b222cd2,0x13b3b1cd22b12b1,0xb93b0b7099033044,0x773999eb3b3b90e3,0x678f6181cf100cf3,0x48f3b61c82caca,0x1138f8c332d9090b,0x30440fb69c3b162b,0x11df800992cf9803,0x9ed989fd990b8a8f,0x498c3b93883810f9,0x93d990b1b3306094,0x5c1c92d99edac969,0xb4d662b777161622,0xe23b9c6671c3b2c3,0x526164cf1063cf01,0xd66226264d63d544,0x9444cd2459292ebf,0x10990255254cd455,0x493b99cd94413b3b,0x1e900f5d99497d6d,0xd51f40f260093b3b,0x25445b3fdca4f9,0xdc10d901df109902,0x5f32f99b1fa1f90b,0xa3fd4f1e9ec95f9c,0x7ff0df021125445,0xf773be3f2b7163b1,0x7f0df654450e3b26,0x8ba13000a101106a,0x2ea70fa80f35f12f,0x8a8f0df804403aa3,0x5fa6ba33011a100a,0xea50fad1f35fe1f3,0xb4b3aa3aa90f22f1,0xfcb88804407a64ba,0xfcb38321df3ab888,0xa2e8d20df52fc20d,0x51dfcb42f7cb824f,0xf430a2db8b6b8b0f,0x839f0df30033061d,0x3371f3336b398f33,0x61df3a1e3db3304f,0x6b8f2722ba8f2b11,0x6c8f305cf692f162,0x8fcb80110110e0f3,0xcf30088ab8000888,0x82fa2e81a2f11386,0xb1b1b7cfcbe0f118,0xf2b41f651df5b222,0x68cf01166112b82,0x11616446269cf216,0xf16011611a2f641f,0xb0100154454b8dd3,0x20d011df24b8d064,0xb5cc1f4b02fd2f7c,0xf066206f2cbcc4bc,0xccf1bbcf0acf630,0x3f261f401df2d8f2,0x3ecf30011dcf130a,0x36b30003398f3308,0xe311361f131e1003,0x1df06adf61df63a1,0xf61e1551140b0f67,0xf71f71f1c3f91f83,0x122154451e141193,0x12bc0f0b4f101df0,0xbbc2bd5f2b2b162b,0xf122b2bc2f2be2f2,0xf0df353452bc0f64,0x3310018b3022063b,0x8f0b0461df2e3b2f,0xf61fcfb3f216f0be,0xb1b20f0201df6f8,0xb23f33221b551df,0xf1060069000b0b44,0x4626381df216d71d,0x600044623f006064,0xd43030e5b315b100,0x73e303300b30033b,0x3131cf0df371fc73,0x1e303013f3403737,0x337330033c4f3309,0xb12b10b0e2b0b2b3,0x370b0b40400b21f2,0x36f0b00b00b03337,0xe07e10101e17903f,0x1f4454f3eb21f31,0x74b7011054458e0,0x60f27111df206770,0xab709f1e760f46f7,0xf756f19fab7733f7,0x911df7251df1561d,0x11f4619f07229f21,0x61e05501b0f41044,0x49f00f4f39f0e4f4,0x3f022054451e0400,0xb01b4fa01df10b4,0xb53f0b59f0b0b09,0x20b0b66f03fbb1e,0x469f50b43f36f76f,0xf0df655f1f4661df,0x23200db8b63f6ddd,0xf1f86f6bf1f01100,0x5fdb6bdb79f20f6b,0x61df336b96fdbdb0,0x4536b63fa6f02117,0x18000a101104ba54,0xd0dfad0f2a211df2,0xc6fb6fa8a8aad0f5,0xba0440a89fad6faa,0x21df388011a100aa,0x6d0dfad0fd0fa3a5,0xa8a8aae6fa99fd0f,0xa17faa9faa07ff6f,0x861df00f2524554,0xf2b9f020b00e8f0b,0xb11a8f2b1961dfc5,0x431df0a61df72122,0xba2c9f213b11df10,0x33b61df4305bc6f1,0x33531df3300b300,0x335b333a3021df30,0x383307f8d0df3b9f,0x60445622265335b3,0x446255215b610d9f,0x9f6e9f3c63c63c66,0x1ad61011f60445bd,0x46466cd0df662552,0x91f6e4f601fbd0df,0xf102200b3534563c,0xc6c1e3200213b01d,0x33ed0dfdd0df3336,0xd301df02b27f5445,0xdf5b5b211212210d,0xf9f5b5b9b9b5b3e0,0xe0df6215bfd0dffb,0x421e11e0554c27f2,0x221e4224468f58f,0x522544550046440,0x464547b5142b1044,0x91e49447b451e47b,0x513b410440255294,0x34434646221e4594,0x44056451e243c43c,0xf84044255215b410,0xdff0ff0f4080071d,0x81118088f0fc61,0xdff0f838621df3a8,0xf8d0df888a888ee0,0x171dff0fde0dfaf0,0x213c11df10931df0,0x1df3407b6f6a20af,0x3309333fc3303027,0x221df330033b31df,0x838337d0dfa331af,0x1371df3371e38f6f,0xf0df5b126bd31df,0xbcf1e245456fe0df,0x94fd8f0222b2b30f,0x2becf122112b2b10,0x1df0b0b1e2454522,0x9f100b0b02292f25,0x4220b0b0220128f2,0x2262b60b1e245454,0xb5225162b1060b0,0x432246462494540b,0x4561e2473f473f34,0x5521730df4104405,0x459925455d245442,0xf96902026993cf45,0xf78f1948f992cf0c,0xcf454566090b0174,0xcf4b1b010166d2f8,0x4b4b88f4bcb661b7,0xe4b001df0cb5cf,0xf223545245fc8f20,0x8f8b32236d8f33cc,0x100338b3022339,0xb03e8f223545221,0x531df431df31e230,0xdf200213c9f12233,0x451df90771df0a71,0xdf9731df831df01b,0x3fc632501df4b701,0x20903361b3223545,0x33b31df931df331e,0x31af0af311e2c4f7,0x2f1702af2002113,0xb18d4b715fa104b0,0x32f253f03af1b1b0,0xdf53f341df3200b0,0x47f037f4af2dc501,0xd0d31f601dfd4f21,0x12663b4cf454566d,0xf667078f03b1cf12,0x45456613b2b13b38,0x1010667760fd71df,0x66704b07ab7551df,0x22454527f8f27fcf,0xb5af629f6db911df,0x1103e2db08b0db6,0xb12b15ba8f224545,0xf0c9f05bb11df225,0x4560c60c2112e2f2,0xf322161676762245,0x14e2700af073c11d,0x171b2b002f877a21,0x57f6af212b172bc,0xdfab5b3731f3167f,0x6cb74baa277bc4c0,0x2b1b77f82f8af7af,0x31fae2f197f1087f,0x8b6e0df1f0dfb4fa,0xf45454bd2f2aa3db,0xab1c77faa88d2fa7,0x47f8d4bab57f774b,0x52b9cf2a0f31f24b,0x6cf2121662b1b454,0x2b2bea0df0c8f02b,0x50b381df662b12b1,0xe0b2020660b1b454,0x965f1f8f10b00b01,0x547b68f58f47b1b6,0x60b0b457b5581df4,0x10b00b00b0b25256,0xf1b45457b442b12b,0xb0b4545224545e9,0xb00b0b2226222b2b,0xf47b622b12b10b00,0xf55d81f2b9af0be9,0x90b066f0baf33aa,0xf032f43f0bc41df3,0x162b1c2f1f9f1bca,0x7c0f2b6c0df0bf9f,0x4461e47b47b1e461,0x1418b0df44040404,0x41df334955f42b14,0x3196f0daf9966fd,0x5f8e0df2f0df108b,0x5450bb7f1a3396f2,0xf0e0bc7f87f0b334,0xdfdc908f131f143,0xbc2f7c0df6b27ffe,0x3f6b9e0df3f0df63,0x5b45452bd7f0a336,0xf0ef0df02b97f27f,0x5c0df8c0dfeaf031,0x4518fe7f73bc0f2b,0xdf68b67f6b37f45,0xdf4e0df631f1b4f,0x63fdb8b6b7e0dfae,0x60c30c631e6aa1e3,0x27676361b33e260c,0xfaf731afd11df33e,0xf10bf111010115e2,0x2c8afa6a611ab2a,0xb6af1133f7ab0ab7,0x26f97f3086ab007a,0xcaf2e11bf70f67f3,0x7f2e0df60f0df69c,0x27272779f67f56f4,0xdf340320df311262,0x33041df333030e81,0x14f38a51df3121df,0x1df33a3103013103,0x2fab333a33a33394,0xf81df404060f60fd,0xdfaaa8a8ab15f60f,0xa0dfab4b4b10fb51,0x1df88aba41df33fa,0xb0b3f3f2bf350fb2,0xf0b3af40400b3bf0,0x3824fb51df0b0b4b,0xb00bbaf2b0b3338,0xfa0b00b0c7fc41df,0x1015bf118962fa2b,0x7f889f47f6b4af10,0xb06bdaf11fd0df89,0x2a2a05fa6f6b06b6,0xf18f6b112306b020,0x541df4040f1f291d,0x6f0df817fb21df6b,0xdf5e0df82bf5f0df,0xb25f8b8bbe0dfce0,0xa333a3a05f6bf6b6,0x26fc6fc3fc631e6a,0xf33e27676361b33e,0xe2a5f73c31dfa31d,0xb82af80007bf7e05,0xf14bac7afa61ba64,0xf16114b114bd3f15,0x1f4b4af4b0095f87,0xf2e08bf0080f37f6,0x1dfcc57f36362daa,0x37f26221b2a4f273,0xf83e09bf02fe0b2f,0xf8e6f99f815fee0d,0x631dfb9fed84bf3a,0x1df831df14b815f1,0x41df16fec9dc7f34,0xf1e004fd1f541df0,0xf8be0f6af8b000ab,0x300dd0df87fd6f57,0x318b125f3138bdaf,0xbbf9e0211212a2a,0xf42fa41dfde0df6e,0xfd41df338cbaf3a9,0x941df3ed0df31dc7,0xb25f13390f22f25f,0x40bcbf0b0b000318,0xb0b4bf7af0b1b0b4,0x77f76f00b00baaf0,0x20251f2451dfc1f,0xaf2bdbf2b2b1b920,0xcaf1b2b09f77f2b8,0x121272764f12b12b,0x3e13443464673b21,0x1e21e136acf31515,0x461e11e2111dcf11,0x5004f5f4e5f1e046,0x2e5f6561df62e050,0x344346461e27e01e,0xdf3252522444f45b,0xe25b6961df636861,0xd5b3b61dfa61df31,0x1df971df60445e2b,0x1dff71df61006639,0x61df6625521166a8,0x3f54fd61df64466e,0x27676361b3644667,0x2522434f4734431e,0xf73271df171df325,0x1e0444600555e213,0x422427d6d44241e1,0x60055111e0244,0x9bf7bf060443dcbf,0xf17ca7f10608bf00,0xfa1f40fb7f22771d,0x10011f44871df2b1,0xf010bf4ddbf11161,0xf21611bf6146f0a7,0x1ad44e71df2e3fd7,0x7f61a2f0bf107bf1,0xbf10111e05d0df6a,0x41315bf10039f00a,0x81df212fe7f2c3f1,0x61e21e13e0b0f440,0xfcbf5555e1be0644,0x61df262241fdbf23,0xf021f3bf22cd0dfe,0xb2d5f1d7f159f0b7,0xe464446444545627,0x183f4ebf44040402,0x6d47b72f475f1414,0x36b7f308bf447d4,0x2049f022e0bbfabf,0x40605051e031e7f1,0x4f1414042e064466,0xdf6d7f611bf4e08,0x1186f0e7f015bf3e,0x615151e12193f121,0x1404044146446641,0x9bf004e141411,0xdf52ff81dfc61df,0x44d61df3fd3bf36d,0x5e0bbf00100bd0df,0x1df3e1f291df3f4f,0x85f44d8]) n23_cfg n23_l5 n23_len5 rfl (by decide +kernel)
def n23_d6 : List (List Nat) := n23_d6_0
theorem n23_l6 : LevelN true n23_T 6 n23_d6 := n23_l6_0
def n23_x6 := toC16 n23_d6
set_option maxHeartbeats 0 in
theorem n23_len6 : 157 = n23_d6.length := by decide +kernel
def n23_d7_0 := decStates n23_I wBank 10 21 [0x7e160fc3e1fa943e,0x11f82e370407e0c0,0x13c7e058fc841f81,0x7c011f8043f2147e,0x23f0007e018fc161,0x18dc151f80e3f07,0xf8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l7_0 : LevelN true n23_T 7 n23_d7_0 := levelStep_fast (nl := 157) (nx := n23_x6) (decHints n23_P 1082 [0xceb21e11e0b6fbe5,0x1b68d6591e17e025,0x91b6e2f1b0922259,0xb1b13b1b608f7160,0x626962e9696921f1,0x91b610f1b925c92d,0x21b1b223b1b6ac76,0x1c2fb3b99c8c921b,0x1152e15123b2c229,0xb10cb1b6c2f1b061,0x121b1b6c4f1b2611,0x111cb61b61119dbe,0x1b1b6a4f1b61111b,0x2fcbdccb111d4f11,0x1e14c0df12152e13,0x2021b22265f22255,0x1200fe1210222c0f,0x1e21e1351f40f311,0x121111e2111a1f11,0x1601b1e052e05011,0x6bd1b26171b6a5f7,0x1b3e022fde021b1b,0x1b6d1f1b67676000,0x10051f780f77e01b,0xf7e01e10101e1000,0x90ffbe1f12f4e0a0,0x51e05c0df02052e0,0x20201b22291f2225,0x4e02ee0122216f21,0x6e01e2db32f42fdb,0xdfd3f2252e20002,0xf20221f22551e26c,0x122211f212022264,0xd9f31b3c62f3c222,0xd33e25b3c5b3c33c,0x2e25b1bf5f5b31ba,0x90f5b3e0f44f321b,0x45e15e01e51b55e2,0xb55521b1b454f1b2,0x1e13e055534fae51,0xf5251e17e01b61b6,0x5e01b22283f222b6,0x11e0555200fe55e1,0x3f2521e17e01e21e,0x1e62252528c0df29,0xe2673f673f373f63,0x1e296f55f22021b5,0x111e266fdd221200,0x21b27676361b3222,0x5e212f737cc1f32e,0x12e50551b551b3e5,0x61e13e03e5b8f2e5,0x2c3f5e15e062f6bc,0x1e17e024fded33f4,0xe05af5e050005ae0,0xb4b1b81f4b2e01b4,0xad10f1b86f72f1,0x5f3e0a6f63f0001b,0x95f01f75f14b0000,0xde4fb2f2d5f14bec,0xf4b84f4b250f4d3,0x1c6f1e151115ce14,0xe11b1e1ab781f711,0x11f5fac7eaf30f72,0xab01f20f0711143f,0x142fab23fabf3f70,0x94f2711176f111b1,0x1fe02c5f00f7f4f,0x3f2e007f1e050005,0x11d4f143f1110006,0x5fa1b7d01f06f1ba,0x14e044f8c03fc1f8,0xf1113e06bf001001,0x53f36f2aa1f111eb,0x555b8f5552a3f5da,0x515550555055534f,0x1e11e025525e5155,0x1b433f41b62613f2,0xb5559e100fe092f6,0xb0b7b0b7b1b7bbc7,0x7bf6f13f22b7b2b7,0xf57b33ff2f57b2eb,0xf1b86f72f0b74f02,0x4f1beaf30f2b0bd1,0xb2e21b1b21b22ba,0xaf2e1f2b0b9af03f,0xbe4f19f00b20bf,0x12b22b56f252f14f,0x6fe3f12bf4faa0df,0x51e017fbe00e1b2,0x3f8b00005f1e0500,0xf1b321cfaf28bdc2,0xa2f31b0de4f09,0x6f220027e069f6bf,0x8b53fea0df1328b4,0xe1d6fbe100070f31,0x80f84f6b11511151,0x2c56f211176f116b,0x1b4cf4f39f1b61f2,0xf2111ebf1141f28f,0x6b53f49f06b26b46,0x1121123e104fb0f0,0xa6f2e0e6fde01,0xf7cb4f45f8b0dfcc,0x69f00100e0f9c9a,0xaf0b3f6d79f59f00,0xf6f219dc6f1022f5,0x82f1d89f7c0df22d,0x17f0a0f10e6f07f0,0x21d6f124f099f020,0x555b1f1a9f1]) n23_cfg n23_l6 n23_len6 rfl (by decide +kernel)
def n23_d7 : List (List Nat) := n23_d7_0
theorem n23_l7 : LevelN true n23_T 7 n23_d7 := n23_l7_0
def n23_x7 := toC16 n23_d7
set_option maxHeartbeats 0 in
theorem n23_len7 : 21 = n23_d7.length := by decide +kernel
def n23_d8_0 := decStates n23_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l8_0 : LevelN true n23_T 8 n23_d8_0 := levelStep_fast (nl := 21) (nx := n23_x7) (decHints n23_P 44 [0xd5151505052c5ac5,0xd10eb2d09c4c57d3,0xfd01c0d4d10f11de,0x5d18c000f0fb106d,0x5c1]) n23_cfg n23_l7 n23_len7 rfl (by decide +kernel)
def n23_d8 : List (List Nat) := n23_d8_0
theorem n23_l8 : LevelN true n23_T 8 n23_d8 := n23_l8_0
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 9 := lowSearch n23_B n23_l8 (by decide +kernel)

def n24_T : Nat := 0x3ecee0003ecee
def n24_R : List Nat := [0,1,2,3,4]
def n24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,1,9),(4,0,16)]
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := [(0x3333333333333333,5,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0xff00ff00ff00ff,5,[0,1,2,4],false),(0x5555555555555555,5,[1,2,3,4],false),(0x2222222222222222,3,[4,3,2],true),(0x505050505050505,4,[1,3,4],false)]
set_option maxHeartbeats 0 in
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n24_B n11_B n11_L (by decide +kernel)
  · exact mkSlice (w := 0) n24_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 0) n24_B n16_B n16_L (by decide +kernel)
  · exact mkSlice (w := 0) n24_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 1) n24_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 0) n24_B n2_B n2_L (by decide +kernel)
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[]],[1,2,3,5,6,7,10,11,13,14,15,16,17],[0,4,8,9,12,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t := mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x10000,0x20000]
def n24_QM : List Nat := [1,0x10,0x100,0x200,0x1000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 6 6 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_P : List (List Nat) := [[0,1,4,2,3,5,6]]
def n24_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n24_d5_0 := decStates n24_I wBank 10 1 [0x3e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l5_0 : LevelN true n24_T 5 n24_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n24_P 8 [0x441e2553e2]) n24_cfg (LevelN_nil true n24_T 4) rfl rfl (by decide +kernel)
def n24_d5 : List (List Nat) := n24_d5_0
theorem n24_l5 : LevelN true n24_T 5 n24_d5 := n24_l5_0
def n24_x5 := toC16 n24_d5
set_option maxHeartbeats 0 in
theorem n24_len5 : 1 = n24_d5.length := by decide +kernel
def n24_d6_0 := decStates n24_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l6_0 : LevelN true n24_T 6 n24_d6_0 := levelStep_fast (nl := 1) (nx := n24_x5) (decHints n24_P 18 [0x4446441e31e13e0,0x1e37e1de]) n24_cfg n24_l5 n24_len5 rfl (by decide +kernel)
def n24_d6 : List (List Nat) := n24_d6_0
theorem n24_l6 : LevelN true n24_T 6 n24_d6 := n24_l6_0
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 7 := lowSearch n24_B n24_l6 (by decide +kernel)

def n25_T : Nat := 0x7e0a00007e0a0
def n25_R : List Nat := [0,1,2,3,4]
def n25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,1,5),(3,6,14),(4,0,16)]
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := [(0x5555555555555555,6,[1,2,3,4],false),(0xcccccccccccccccc,6,[2,0,3,4],false),(0x4444444444444444,5,[2,3,4],false),(0xff00ff00ff00ff,6,[0,1,2,4],false),(0xcc00cc00cc00cc,5,[0,2,4],false),(0xaa00aa00aa00aa,4,[2,1,4],false),(0xaaaaaaaaaaaaaaaa,5,[2,1,3,4],false),(0x22002200220022,3,[2,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0x2222222222222222,4,[2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n25_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 2) n25_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 2) n25_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n25_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 2) n25_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 1) n25_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 1) n25_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 1) n25_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n25_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 1) n25_B n2_B n2_L (by decide +kernel)
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(2,[(3,1,2)]),(5,[]),(6,[]),(4,[(1,1,2)]),(7,[]),(4,[(0,1,2)]),(3,[(3,2,3)]),(3,[(3,2,3),(2,2,3)]),(3,[(2,2,3)]),(4,[(2,1,2)]),(4,[(2,1,2),(3,1,2)]),(3,[(0,2,3),(2,0,4)]),(2,[(1,0,2),(3,1,3)]),(8,[]),(1,[(1,0,3)]),(4,[(3,1,2)]),(9,[]),(4,[(1,1,2),(3,0,3)]),(3,[(1,2,3),(0,0,4)]),(0,[(2,1,2),(2,3,4)]),(2,[(0,0,2),(1,1,3)]),(4,[(0,1,2),(1,0,3)]),(0,[(1,2,3)]),(2,[(3,0,2)]),(0,[(0,1,3)]),(0,[(1,2,3),(3,1,4)]),(0,[(1,2,3),(0,1,4)]),(2,[(1,1,2)]),(1,[(2,0,3),(3,0,3)]),(1,[(2,0,3)]),(1,[(0,0,3)]),(0,[(2,1,3),(3,1,3)]),(2,[(2,0,2),(3,0,2)]),(0,[(1,1,3)]),(2,[(0,0,2)]),(2,[(1,0,2)]),(0,[(2,1,3)]),(2,[(2,0,2)]),(0,[(1,1,3),(0,2,4)]),(4,[(1,1,2),(0,0,3)]),(0,[(2,1,2)]),(2,[(2,0,1)]),(2,[(1,0,1)]),(0,[(2,1,2),(1,3,4)]),(0,[(0,1,3),(2,2,4)]),(4,[(0,1,2),(2,0,3)]),(0,[(2,2,3)]),(0,[(0,2,3)]),(0,[(3,1,2)]),(0,[(0,1,2)])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[]],[5,7,13,14,15,16,17,18],[0,1,2,3,4,6,8,9,10,11,12,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t := mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [0x20,0x80,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000]
def n25_QM : List Nat := [1,2,4,8,0x10,0x40,0x100,0x200,0x400,0x800,0x1000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 55 55 16777215 8 24 16777216 0x1000001000001000001000001000001000001000001 0xffffffffffffffffffffffffffffffffffffffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_P : List (List Nat) := [[3,0,7,4,18,1,2,6,8,10,21,13,12,28,9,11],[19,29,35,17,25,33,39,40,38,67,34,58,59,57,64,36],[5,47,41,90,134,14,55,69,73,81,89,85,258,121,56,113],[119,122,60,62,214,124,207,91,99,131,346,144,16,153,173,23],[210,66,61,72,74,114,136,152,154,191,220,236,63,71,79,202],[80,132,87,86,88,102,110,135,141,155,311,172,232,234,222,158],[45,27,65,70,139,217,165,77,84,96,100,93,105,130,109,82],[83,129,143,148,248,198,175,176,190,189,195,162,185,204,192,231],[233,257,157,68,163,75,108,123,76,106,97,111,95,101,127,142],[147,145,355,174,170,310,171,187,193,194,160,216,161,246,221,159],[269,375,78,128,208,338,117,166,167,103,107,116,125,126,140,146],[149,150,212,156,339,169,24,327,336,177,179,180,186,218,201,182],[184,188,196,197,203,206,235,237,250,259,260,264,30,316,314,323],[324,357,358,359,373,386,488,500,540,115,112,307,321,325,118,164],[151,15,104,285,120,98,92,137,138,343,133,178,168,200,211,241],[309,26,181,199,238,240,242,239,249,247,255,256,282,281,272,226],[271,273,267,286,287,22,299,297,298,301,349]]
def n25_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n25_d3_0 := decStates n25_I wBank 10 20 [0x7828014c2141f043,0xa610e828014c26,0x8761400a6113028,0x138052195c1400a6,0x78de029864f01487,0x14c4620de02988d,0x33186f014c2628de,0x621be029a06f0148,0x6314d01888007190,0x46024f9314c40498,0x407864209c194100,0x32a2094]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n25_P 0 []) n25_cfg (LevelN_nil true n25_T 2) rfl rfl (by decide +kernel)
def n25_d3 : List (List Nat) := n25_d3_0
theorem n25_l3 : LevelN true n25_T 3 n25_d3 := n25_l3_0
def n25_x3 := toC16 n25_d3
set_option maxHeartbeats 0 in
theorem n25_len3 : 20 = n25_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n25_g4 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 20) (nx := n25_x3) hs n25_cfg n25_l3 n25_len3 rfl
def n25_d4_0 := decStates n25_I wBank 10 192 [0x60f823850028c663,0x67c14c093e0960,0x20053183c1400a63,0x18c650a0053181c1,0x78500298c2d0a005,0x14c60a8500298c0,0x30806f014c6048de,0x258de0291c6f0148,0x292c6f014a63780a,0x1d0300f00a8131c0,0x6014c60703c0298c,0x650e818014cacb03,0x60c00a6513018014,0x53195c0c00a650e,0x46506005318fc0c0,0x380291c0f0600531,0x40e014c68e80a474,0xa6615c0e014ca04,0x820700a660f00e0,0x3805318640700a65,0xa6303805238100,0x50406f80a6900c0e,0x31005350126200a6,0x29c8203140535040,0x498c029a40f1000,0x1014d21018c029a4,0x6303c31014e20486,0x480a6a080f9014,0x534b2e0480a690f,0x4510240534970048,0x12029a5980240534,0x4d21d012029a4de0,0x4809014d22601202,0xa690ec09014d21,0x501e0480a632b809,0x140052587a0480a6,0x80a4b0ec3f014d3,0x800525ca40292e5,0x60ae029b14c01496,0x14d2329bc029a43,0x100c3a014e23f874,0x1d80a7100c4c014e,0x20a8061d80a8100c,0x4d014960195c029c,0x24300a6394c0525a,0x5318063280a6319,0x26303c052982acc8,0x2a0780a6301c0f01,0x4e0014a68f00a530,0x60029c48000c0531,0x4f00787a029c80f1,0x1c0e47c8e3807a02,0x48e07142470a0a12,0x1c0700ca13189c50,0x4aa8bb345c0385e2,0x505531c282581e8b,0x282a87414154de0,0x441414c3b0a0aa26,0x6f23840048de632,0x103791c201bca610,0x64b01c6f298de370,0x47178126392c1831,0x41798e3b00cc7259,0x2083c780259b25ca,0x23862200306c0c8,0x650203a060cace03,0x26030651fc3a060,0x18318101d8306502,0x476741823810510,0xe330108e91c0847,0x4080c40e32810200,0x261001c470c40e2a,0x43c15c0e3a040071,0x3c071580815c0e32,0xe330641e01c746,0x1c560f00e2b0101e,0x40e3a170071554e0,0x54081040e3306420,0xaa2881c5553c0e2,0x1c551300e2a87407,0xaa0406407196550,0x1c553840e2a86407,0xe2a95c071543b0,0x7c0714c080388e3e,0x5210388e9001c471,0xe2581c473e80e23,0x4533740e23cac071,0x2c38010071955003,0x46695c0e2b33e071,0x521e81c560f40803,0x42037c9a100126f9,0x40049886a080df2c,0x420310b4101884e0,0x400498a6a0265825,0x20314b41018a4e0,0x62201b0870c4403a,0xd803862201b0090,0x3c31100e80a86220,0x806602487100cc0,0xb4100804e01c87,0x805c54440270402,0x18d20381e201c8fb,0x164203189a100126,0x100624d080c6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_0 : LevelN true n25_T 4 n25_d4_0 := n25_g4 (decHints n25_P 73 [0xcbc3d2c0ebc7deb,0x3eb11f60f3c72f1c,0x4feb7d1c0c2c1b2c,0xb60f72f3c84f11f8,0xf1ceb7d1c0c2c3de,0xc2c2c3debeb8d70,0xceb1bebeb7d1c31c,0x3eebbc1c0c2c3d7b,0xf82fcccc80f771e3,0x82f80fcc21]) (by decide +kernel)
def n25_d4_1 := decStates n25_I wBank 10 113 [0x440f0c4aa1006259,0x7a189d00703c313,0x24f9318132c92c0f,0x1f253080f9238400,0x87298404391c20,0x400492c0f28ca61,0x409390642081278,0x124b68009259102,0x6c3f38a981f92da1,0xae101365a1d8061,0x683c0809c2b84059,0xb4208404e0f0202,0x40590c8202688210,0x420179101011c320,0x76440405303c2023,0x101340f080a6100,0x3d0809c38040591c,0x607aa2470f4202d0,0x2b9b00f488a6a60b,0x20381e2b9c4080f0,0x1e1c80f0f0ad2d8f,0x22a81e5c1540703c,0x519700f48ca607b4,0x2104f07db485c53d,0x7822032104e80406,0x43e0825c00c32104,0x50104b444010209c,0xd29700703c41392,0x4e0e8aa078a2551f,0x225874552183a2a8,0x700c3a3881e1d15,0x2270985503cfb2a8,0x5512c4c2a90c2615,0x203806261c40f130,0x7103c322a81f2e15,0x2270765501c0f0c8,0x5512c3b2a90c1d95,0x2038061d9c40f0ec,0x5303cae2a90c5715,0x3288a72e8ec0f2bc,0x4a0104703ca22989,0x703e5e2989c3f14d,0x2004b23cc02f97c6,0x38a64001e479846e,0xfa5303d242981e2,0x4d4d1da9a3f92c0f,0x4a603b2a5300da62,0x405301d1e2980e07,0x6621eb4e0194c073,0x1ea91580703c7038,0xf98cac07b50560,0x648a81e5603c3d2b,0x4700f4e80381e1e9,0x1c700f4f007]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_1 : LevelN true n25_T 4 n25_d4_1 := n25_g4 (decHints n25_P 23 [0x3390fdc90fdc321f,0xf7333dc339b38b3,0x7790f8]) (by decide +kernel)
def n25_d4 : List (List Nat) := (n25_d4_0 ++ n25_d4_1)
theorem n25_l4 : LevelN true n25_T 4 n25_d4 := (LevelN_append n25_l4_0 n25_l4_1)
def n25_x4 := toC16 n25_d4
set_option maxHeartbeats 0 in
theorem n25_len4 : 305 = n25_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n25_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 305) (nx := n25_x4) hs n25_cfg n25_l4 n25_len4 rfl
def n25_d5_0 := decStates n25_I wBank 10 192 [0x146335830028c667,0x15c0301463398120,0xcb6070c65706063,0xc65d0e8632e87e3,0x78632d95c319743b,0x1003193c7f18c9e3,0x5c0f18cae430c657,0x7e0722c5700c632,0x526b02405290d732,0x120287c6b024056,0x7c0f0f8ae0707c57,0x4d60c050029acf81,0x2c280149e0485002,0x61400a6b0a0052,0x6066014d61400a5b,0x3c0298c66014b60,0x14e60c03c0299c18,0x241e014d60c03c0,0x700a6b0e81e014f2,0x359000f00a6b1fc1,0x6078053980e0f00a,0x29ac03078053990,0x604030029ac09060,0x18014ce168300299,0x40293c0e0148e0a8,0xe014ce0700a5703,0x4029ad960149e038,0x5604080029e8096a,0x410014d604b56029,0xa5d02031014f204,0x4d60410e029cc310,0x6809014d61001202,0xa6b13c09014d60,0x59ee0480a6b6b009,0x2405358860480a6,0x29ac850240535b5a,0x4012029adae0240,0x402405358120293c,0x480a6b024052580,0x5358ca0480a6b218,0x3024053585a0480,0x480a6b024052d8,0x53580e0480a6b00,0x24f090052d82a048,0x52d87e0292c3f01,0x24f0543f014d61f8,0x52d8400292c2001,0x24f01c57014da100,0x537078029795301,0x25d65c052e80e1e0,0x1e03882029b8b801,0x25d144052eaa8029,0x52e898029743a01,0x25d01c32014da190,0x3a0a876029b43b01,0x26b020052d95c029,0x2a0400a6b01c0801,0x4052d81e0400a730,0x7c0296c44014b692,0x52782a3f00a6b1,0xa4f01c88014ce27,0x5278ca0293c7f0,0x4e0293d260149e40,0x42f0149e0380a4f4,0x1e0295c152180533,0x52d82a0180a670,0x7e0296c7f0149656,0x465014b63280a4b1,0x36cc80a5b12c052d,0x40700c053581e029,0x5a029cc2f00c0535,0x4053981e0294c030,0x641500c053182a01,0x10029e870020053,0x251f2787a029783d,0x305091c0747c9e0,0x3c092849e0c14257,0x9e019425701ca12,0x3c4f0245e278502f,0x45e3385e2f13c071,0x780700c5e3582a01,0x4ba07cca5712d9a2,0x5057078282b8968b,0xb60381c141cc0e0,0x5067020282795e14,0xae258504f03c080,0x50570b4282b8ca14,0x282d82a1415c0f0,0x2ecd8fc070a0b627,0x45e03a672b81d331,0x662f062331744019,0x6331743a198bad20,0x7f1989e578cc5b3e,0x6078cc5720066278,0x5e01c662d89c3316,0x63a87a3317952198,0x2f0601e398740c03,0xf19c080601e339,0x66400300f19c7f06,0x418078e6270300f1,0xe078ae03]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5_0 : LevelN true n25_T 5 n25_d5_0 := n25_g5 (decHints n25_P 534 [0xfabe9fbc31f76f8c,0xb8bc92f9c86fbcf9,0x9901df96fdc0df83,0x41df12af51af80af,0xba6f641df912af1f,0x5109d41f8ba2f393,0x3d2c0c13afb6f014,0x1b70f4af3c51f94f,0xc1b5af21f1c1bb2f,0xf6af1b1b8d1b70fb,0xb01b3cd6f1c61fc6,0xdc890f001b9c0ec1,0xb81ca4f8c80fac1c,0xf80fc4fad31cb4fa,0x1bdc1b92f1cc4f6a,0x51f1b1c92fad0bdc,0xc2f3cd4f8d3dec1b,0xccd1b7ddcbdfc31f,0x91f81f71f8d2ffcd,0xe0df90f8c1bd2f0d,0xf0df4ce2f1e4fab3,0x4c1b9c0ddddf2f4b,0xfab72f1babf4f03f,0xddab4ca0fabe6f7a,0x5dab13f311df1b4d,0x70f1b23fed1b1b1d,0x3f8d501df2cabf6f,0xf4c611df1b61fab3,0x5f3cd2f1babb1fa1,0x701df9af8af1bab0,0x4f1b6af07f3c0e1b,0xaafe50df15f1d1b8,0xebcc60f23f25fbaf,0x1f1b0dab2d51b82f,0x2a20df81fa1f2d2a,0x1b71f4c17af26e6f,0x4fb4fad30af13f26,0xf33f17f3931df26a,0x31af91fb1f4b1fd4,0x7f35f3c2f05f27f,0x6ff9f86f3b2afc2f,0xb0ffc5dc1f1b9c17,0xdf2f37fe2fd1f91b,0x9c11bdaf11bcaf14,0x1b031f1bb0f31f1b,0xf11b61f1b8c1b08c,0xf1b143f1b18c1b92,0x1f0b8c1b08c1b153,0x1b651df63f1b94dc,0x6d1b23f1bedeaf1b,0x9c01b51f70f1b6af,0x1becb0f1bfaf9c1b,0x8d17f0c1bcd01bcd,0x3c27f11fb0ffdc1f,0xb0fac35f009faf9c,0xf45f2ab37f45f53c,0x7773f11ba0fa0fd1,0xf2c700f47f0bf3d,0xf151df0c65f55f20,0x11b8af1b1bf00f55,0x57f620b83f1b183f,0xf867f957fa59b10f,0x41df7d87d77f1c20,0xf11b111f91b01b8,0xf8d87fd0f170fc,0x1b13ce1f911f97f,0xf5d0df2bf8a7f21b,0xbba3b7f9b4bf673b,0xab7f9b821df6293f,0x821dfa5bface20df,0x11bb7f1bc7f1f1f5,0x1dff41dfa6f030df,0x41df1c7ff1f99b06,0xdfa6bf1eaffd97f8,0xfa3f75f10fabb061,0x30fbd0b80f85f20,0xca3f80e0b0085f0b,0xd]) (by decide +kernel)
def n25_d5_1 := decStates n25_I wBank 10 192 [0x701e3d00e0703c73,0x1d4071041e3d00e1,0x38740f1e4030e81e,0x78ae038640f1e40,0x583c572181e2b89c,0xc1e3981e0f15c4,0x306e038182b80e,0x2a810188306d0204,0x41544c060aa1d030,0x3582a1d830750ec1,0x7288182b81057830,0x4030670b408060c,0x3582a040306703c,0x571f8182b89c0403,0x2b81e0c15c65060,0x370f408060dc4003,0x74746e9323857470,0x2b8200715d27474a,0x501c09038e60481c,0x38ae071d457038a,0x713c0e2b8340715c,0x2b078071783c038a,0x601c3c038ec1e01c,0x3b0820715841038b,0x79a00e2b80e2081c,0x2bcd20715c43038a,0x717432038ae4281c,0x38ea1901c550c80,0x713c080388e03864,0x38ce0401c570200,0x701c08038e603810,0x2b8080715c4e038a,0x70dc03038ae1681c,0xe2b9000715c0,0x38a80715c07038ae,0x1cc2f038ae0a81c5,0x600ec715c0700c0e,0xc4402e010188807,0x38805602087100ec,0x100dc04012201b88,0x605408100dc03810,0x40807a03c08100e,0x7100ac078805e01c,0x438627503c102b81,0x12e810048626d020,0x189740f0c4ae0486,0x13680e040626d020,0xf020313a82a0406,0x61897407020313c8,0xf0c4aa038625d03,0x24399c3d020313e0,0x66038104399c0802,0x40821cec03810439,0x36049465b9a87e1e,0x493d9c1f810519,0x20024b6100124b08,0x62b81279488092d8,0x3c024f41e0125e01,0x60496cb8024ba038,0x92e80e208127a48,0x40497598024ba288,0x4c024ba1d0125d37,0x619012790c8092e8,0x2f024b61d8125d01,0x6040124f288092d9,0x8024d6078100499,0x20493d200249e038,0x4b0249e7d0124f48,0x6078125737409278,0x5b490092d89c0496,0x603910049cc7d024,0x70020093680e0496,0x2049783d02009370,0x3b0fcba038485b0f,0x60387e5b0203f278,0x1500c3f3985e1f96,0x6040405b02020278,0x38404f0807e100b,0x93c07080b6100ec,0x21222dcd63f0215,0x38782b9f03c15cb8,0x15cf2038102b9b40,0x795c0854c9e03810,0x678bc078345703da,0x789e5703e6c2b89c,0xf0bc038641e1f00,0x61e8070203c37010,0x39101e1d8070203,0x20bc3c2f00e1e178,0x3a9c5e01c030f0f,0x5020b82e85ea7178,0x2d810d1174072e0b,0x9704e68cbc04246,0x3700e190827c0c84,0x7020413d00e04082,0x4408276220412b00,0x3104f4178825e01c,0x380]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5_1 : LevelN true n25_T 5 n25_d5_1 := n25_g5 (decHints n25_P 589 [0x5fe21df7dc07d0df,0x1df895f3a5f340f9,0xf0431df10af04b23,0xf0a5fa6f15bf90d7,0x31dfb5f910fb5f10,0xb5c7a4f30f3320f2,0x5c1e3d0f831df3b3,0xf041dfd4fb3f5c77,0xe41df3c2fc3f33e1,0xf02fb3f0e7f3d87f,0x1df094fc3f0ec9e7,0x7f97f51f3b131fc4,0x43ff7f7770bec1c,0x9d3b053f08f8b3b7,0x5fd2f8d2fbd1d0df,0xf80d18f8b41f30dc,0x8fe3f8b781fd3fd5,0xe0f40f71ff3f81f1,0x38f8b28f71f8be5f,0xdf91f8e3fe5f891f,0x6f7bfbd0dff5fb41,0xbf0f16f88cfc48f0,0xfd3ff3ffc7b0df88,0xfc14f04f58fc5f38,0x888f8c8878f68f8b,0x5f3bf88bf173f50f,0xb08cbd83f77fcd16,0xfb20df8c841fe0f8,0x6f824f173f898fe0,0xd883f8a8f34f8b19,0x4fb8f6a8ba28b08c,0xb5f22f12f54f12f4,0xf01f44f230df9b7,0x4c12f101fc8f10f1,0xf7bf9bfc8f54f01f,0xb8f9b75fabf10f22,0xfbbfcbfbbf10fe2f,0xd12f444f3b93f3e2,0x6f54f993fbba5ddd,0xfb8fd8f9922f48f2,0x9abb7b4ebfdbf9f2,0xfbbbbf2fdbf7b0df,0xfb41df1b01f03bd8,0x6bf75f0cffdfbfc8,0x64f2601df2010f3b,0xdf5d1b1b02f0541,0xf36f3f0df0e0df4e,0x1fab51b1b74fcf0d,0xe8f11b7af62a1f2a,0xe4f2b213f624cf8f,0x2b4f20f3f6fc0f3b,0xfe8f4b1f33fd0f36,0x7f1beaf05fe1f3b1,0xb11b11d4d91b12c8,0xb14dfd1b1b1a7f21,0x1b11bf8f01b11b11,0x1f37a1a0fa0f2ab5,0xb19f11b007f09f3e,0xcff5f09f01b19f11,0xdf5d26f811df9bf1,0xcfcbfb11dffbf411,0xdf1d0cf711dfebf2,0x32f4f0df1e0df5e0,0x542142fdf0df1d5d,0x1dfe01df1d5d16f0,0x11df1da01df3cfc0,0xf0df4cf6e0df58f2,0x1d46fef0dffd0df5,0xcf6cf56f5cf04f5d,0x1babf5d14f511df7,0xa2d9cf8cfa1c11df,0x1df9cf2d18facf6,0x75f17cf021dfc5fa,0x130df621df521df9,0xf421df9768facfa1,0xf3bcbcb621df451d,0xcf7221dfacb2dbe3,0x6f321dfd3fc01df9,0xcba1e0facf3b40f5,0x127e0fcba40fe0f7,0x34facfa134f7acfa,0x726647421df6262b,0xf17521dfbb245d5f,0x40f8b6721df2621d,0x8f6ae8fccf95fbcf,0xff3fe01dfe5fdcfe,0x40fecf5cff21dfcc,0xdfdcf7f8fecf40f,0x9f6c21df78bf8fc2,0x40f40fbcf8b1]) (by decide +kernel)
def n25_d5_2 := decStates n25_I wBank 10 136 [0x5c085509e17b4a5e,0x4ba078865703db02,0x225d020512e89ca7,0x3a2e8ca6f174071,0x1d1747f0e8ba04,0x4030e8aa038745d2,0x3a040985d020fb2e,0x25700c4c2a80e261,0x322e81e4295c0f9b,0x47901c080c8da040,0xe440647501c080c,0x42f0c8ba038645d0,0xe709740700c323c,0x4080ecda040765d0,0xe1d9747e0ecba0a,0x4030ecaa178765d0,0xe3e1741500c3b3a,0x4082bcb6178f85d0,0x222b8105116e6e1f,0x7378fc03288a6019,0x7220083389c0413,0x6328104f1fc08278,0x4f49808279000413,0x2780e0413d27020,0x415e70020ae1781,0x7020ce07810579c4,0x670540f020ce0381,0x6270105b05403020,0x731f4082da480416,0x6038105b01c88020,0x576747e0381e041c,0x42b80e9296d1e494,0x3f15c07110b67008,0x71f8b6018fc5703c,0x18fc730bc7e2d80,0x715e731fce43f054,0x4809e0a89c570b44,0x787a5701d212780e,0x1cfa2781e0215c0,0x1c4b27b4c3f6807e,0x47f3a0fc2f12c9e0,0x2e039ba4f69c7ed0,0x4570b4862b80f3a9,0x2d2b8063295c1521,0x62595c0f0b4ae258,0x4b2b82a018966703,0x40795c0303cae0a8,0x570000f2b81e379d,0x61b82a0795c0703c,0x2d9000195ce01ba3,0x16c071fcb603958,0x12cd6038ca5b01d5,0x796c0712cb603806,0x2980e0185a7301c0,0x50540700ce60381e,0x380107501c70020d,0x2a80e380107903c,0x291780767cbc078e,0x5020bc043505e021,0x41b8070f4083707,0x40787a041d8150f4,0xf0f4bc0387a041e,0x40787a5601c3d2f0,0x700f4083e22a2597,0x1c03d2e0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5_2 : LevelN true n25_T 5 n25_d5_2 := n25_g5 (decHints n25_P 481 [0xf7a18b19f6031df2,0x1df38cf93f9b161d,0x31df4662878f5a72,0xf6d588f72b62671,0xf35bf3ace20dfac,0xa3f385f20f3c4f33,0x3a3f3a5f34ae20df,0xfa20f431dfada5f3,0x4e51df629f1f454b,0x21df426b3f3b31df,0x76c76c338bf329f1,0xf17f29f333b3b6c7,0x51df9b261dfd0f39,0x8e31df45bcba8cf5,0xcff31dfccf38f3cf,0xf85acb41f33bdcf6,0x2cb8bcf41f3acb41,0x9f43020dfa98f754,0xdf349fc3f3c3f34,0xdf24f359fac3a02,0x27f59f3324faca02,0x9f09f35fe1f241df,0xa8f854ac21dfe1f4,0x10c7f1a8f5a031df,0x777e7fa41df20145,0x2f187f941df0cfcf,0x11bb7fbd211dfbdb,0xf7a2bda6f030df1b,0x8afbd311df08f4f7,0x9499ba09a9b9b2bd,0xc1f09c93f99b75f0,0x11df0b0ff5f411df,0x51df297fd6f0b0bc,0x951dfecf551df4a4,0xf69f611dffd511df,0x1711dfdbff51dfbb,0xb51df403b0bf2045,0xb7c51dfa203b9b7,0xff10df96ffdf10df,0xdf610451096f901d,0x41df041df47f0831,0xdf50f21d0df4a00c,0x41501df03bf29131,0x77fb2f77f0851df5,0x5412601df05411bf,0x8084a8b19da02fcf,0x161f3b11af1931df,0xb31df0941df639f1,0xb461df164fa41df9,0x241df0b9c967f99,0x64fd41df9d31df4b,0xe31df221df9b9cfd,0xfb0f949f16f9c1f9,0xafc51df77cafb51d,0x21df1b010d7f92fd,0xffdc6f1b1b7d0dfe,0xdf0851df55f29fd6,0x1dff31df321dff21,0xfc1f9c04f951df02,0xf06f811df0bfd059,0xdf89f393f37f9b79,0x2137ff51df2cff51,0x1dfa6bf12a2f7cb4,0xbb7161df124bb706,0xf7bd0df1cf775f1a,0x9f89f79bd1fd8f79,0xf0f726bbbab11df6,0x461df7a6bfd1f69f,0xf89f6bf79fa645f1,0x45]) (by decide +kernel)
def n25_d5 : List (List Nat) := (n25_d5_0 ++ (n25_d5_1 ++ n25_d5_2))
theorem n25_l5 : LevelN true n25_T 5 n25_d5 := (LevelN_append n25_l5_0 (LevelN_append n25_l5_1 n25_l5_2))
def n25_x5 := toC16 n25_d5
set_option maxHeartbeats 0 in
theorem n25_len5 : 520 = n25_d5.length := by decide +kernel
def n25_d6_0 := decStates n25_I wBank 10 186 [0x7c1e18cbe028c65f,0x5162f82a3197c631,0xad497c05290be03,0x4090f8be0287c5f0,0x3e0387c5f0203e2f,0x24f078052d83c029,0x52f8300297c1801,0x20297c090149e080,0x9014b60480a4b02,0x62780a5f068052f8,0x5f10c052fb580297,0x52fb5c0297c85014,0x297c08014b60400,0x5014be4300a5f010,0x2f80a3f00c052f85,0x297c07014be0000a,0x149e0380a4f0540,0x7a3e3f00c052d82a,0xbc3f00c5e2f9423,0x7c090a0be0c0505f,0x662f8503f00c282,0x103317c18198be0f,0x45f0601e2b8cc3f0,0x1e2f8740f1740907,0xf17c7f078be040,0x3078ae0383c5f20,0x6048305f01c1e2d8,0x5f020182795e0c17,0x2f89c0c17c08060,0xc15c2d060ae0383,0x701c0e2f81c3f054,0x6a8be0381c570386,0x4b565f020402f012,0x20102f8120817c0,0x68101897c07040be,0x10e570c47a040625,0x7c1a024be518fc08,0x4be7b8125f13c092,0x125f6b4092f88604,0x92f8100493c850,0x4a0497c04024be04,0x403024be168125f1,0x92f8000497c091f,0x60496c15024be038,0x1f97c3f1f8483f01,0x701c572ea443f054,0x68be0435e5f54c7,0x409e5f01c1a2f810,0x1c3c2f80e2797c0,0x607a038785e0f07c,0x7e038825e48c7e5,0x102197c086c0beaa,0x43d1447a038865f0,0x5f020852f8983d0e,0x21e80e1917c07214,0x2e8763d01c322e86,0x79443f2bc7e0a876,0x17c04020be1e8105,0x20be078105f0b408,0x417c081f8060,0x3c15020be038105f,0xae0a8104f01c082,0x4a3f01c082d81e04,0x23f17c7e1f8883f4,0x100fc4e1f9583f05,0x38085f4847e920fd,0xfc07220ae3e8fc0,0x743f1947e3f8fc86,0x40312cbe0385a5f3,0x700cbe078fc4b1f,0x51f9003f0bc032f8,0x1f80e0017d261f9b,0x78a80397c071fa4e,0x17c2f01cbe0a80e5,0xc2d2b85e3f0bc15,0x4b60a8065703c6e0,0x105e1c0082e80e01,0x1e8f83d0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_0 : LevelN true n25_T 6 n25_d6_0 := levelStep_fast (nl := 520) (nx := n25_x5) (decHints n25_P 3411 [0xbeba7f94f87ffb0,0xef0df93b39bc3d2c,0x22172f60fcc70fac,0xb93c4411f555ac41,0x30c0b0bcc860f0be,0xd3cac8d88312df3b,0xfec1dfdb132df0c7,0x5012df8112df322d,0x5f04f182f85b4acb,0xfbb5f16f580f7c29,0xf4516fe7f5454dc4,0xf456a2b90f547b90,0x4548f1df322df3d4,0xdf9000ba4f354a65,0xfd6fa7f67ffb0ef0,0xd0000b71ffc03f15,0xac803f00be50df00,0x7fcdbaf0d0b15f8c,0xaf81f91f0e0b0bff,0xfd2f0bc00b9f4f87,0xaf0bddec51f76fb2,0xb71f0b0bac0b0ba,0xf91f53f0d0c0881f,0xb4f547b0bdde2ff4,0xf2de81df161dfdaf,0xf4c51f1bf02fed99,0xabb4fabb6f4d4cc4,0x2df81df1bfc86f1b,0xf4c261df92ff9fed,0x9afababdc4c80fe9,0x3f07f4c1b3d17f1b,0xf1b3afababf6f4c1,0xab4c1bec31f08f27,0x1b4c35f1b520dfab,0xf75f37f1b6afab1b,0xd53f7bfa9fed191d,0x5da0f4c23f4c74f2,0x2f1b61f1bab90fab,0xb4d83f95f122112e,0xf127ca0f47ffb21d,0xb5f454554e9ffb65,0xfb455d545bb6f45f,0xb1ffb7cd5fb9f9af,0x6b0b2d42f6d0bb3f,0xe0fe4f34fc9f42f1,0x5f0d68f58ff5f33f,0x21f4f46fad63f2d0,0xf0eb0bc4ffb57f6b,0xf85f17f0d0be50d,0x22c2f0212df210b3,0x35fc5ffb5af902df,0xf14f15f0b9cc0aaf,0x4122151f30fc3f86,0x2f00b0b06b74f455,0xf6d02f74f0b0b5b0,0x3f1221120b0bad63,0xf73f7cc9ffaf04f2,0x1f0b63fed42ffbc0,0xbd0f00b800312dfa,0xb0f94f61f46fe3ff,0x55f15b0bb9f42fdd,0xd03f14fd1f20f00f,0x6f25f30fc6faded6,0xb85f0946ff2fe,0xbc3face1f000b30f,0x9c30f4af0b0bd3f0,0x2c00bdd0bc1fcaf,0xb0bc5f814f97b0df,0xd3fe3f0b15f0bac0,0x53f43f18f48f0b0b,0x6b110b45541221ec,0x177e5ff3f1e20770,0xf002dfc2f4554100,0x111330df06f1df21,0x7a3f8bf72bf1e207,0xf9cc000b78f88f77,0x22138f24fdc0dfa8,0xb0b06b000b45541,0x90b0b41f98f824f0,0xff0f5d0df36f93cf,0x32fb71dfe71df076,0x412df831f9d4ba2f,0x22138f06f50f43f8,0x6f4ba2f836f45541,0x4b410df4b4b28f90,0xec53f51f32f9d50f,0xb3b352f70b4bf0f,0xb12f54f5e0df90cf,0xfb8f4b6cf3b35c74,0xdf7b6b232dfd2f44,0xdfce1dfbd1df04c1,0xd3e0df94cf9bf3e1,0xe0df222c8f1922f0,0xf446e0df55594114,0x4b12fd9f922f0b44,0xf0cf1f1d26f0d01f,0x501df3cbf337750,0xbbf0c211df3f0df0,0xabf50fdf0df4f0df,0x91f71f5f0df4bf00,0x50f08e61df2b881f,0xd8f335333baa3bfc,0x1c1df5e0df3c1df3,0xdf33d8f30c1df70f,0xfb1df7bcbf38cbf0,0x73e1df5e1df00b09,0xf4bf00cf0b3b352f,0x72f12f80c1df410d,0xc1df8bbf50f0cd08,0xaf4b60f54f222df1,0xdf5b26f03f0df08b,0xf64f33b752f4b2c1,0xdf3d8f337726f003,0xcc222df11e03c1,0xdf850ffbf15f64f,0x4b422df01f864fbf,0xcf0df93fdbf522df,0xbebf00805f0df88,0x1dfe71df0904b03f,0xdf44f8e2f903cf37,0x1dfabf0b00c05d0,0xe1dfe01df09d0909,0x11df956f901df9d1,0x4f99f8f997cfe8f3,0x94bf909c01df00bf,0xc7bd1df0f1df04b0,0xf956ff4f06cf3b35,0xb75c302df0b36fb8,0x1d0e01df4f0df33,0x33b75c0b32f01f0b,0x615c710b1d05f0df,0x115c7128f202df6,0x1df735c70075c330,0xaaf7cf7a01df3360,0xf302df78f88f777,0x701df09f37711e0f,0x21000c5cfdd56f33,0xd31df04b80455412,0xf3e88b5bf800b808,0xf825ff21df826fa5,0xf321df032f81d829,0xebfe31df8bcf021d,0x21df8b25f8d31df8,0xf881e0df8b0e0df6,0x1d83bf0af26f821d,0x8b8b888b81c831df,0x31df8b8af8b431df,0x11df8721df8cf8b9,0xf031df8a4f8ccf88,0x2cff2fa1f39fe21d,0x521df8b08877febf,0xf9cf8bb31df421df,0xfecfdcf121df221d,0xdfc11df882f8c21d,0xe6f231df131dfb11,0xfe6fa1f1cf2cf1cf,0xff71dfc61df2b1f2,0x32df6b13f2b2971d,0xf041dfbb6bb6bb24,0xdfc7f10f7ce4f61a,0x241df4cfa41df941,0xdf2af2b59f49f10f,0x8f641df59fe4f841,0xf42b871df081df5e,0x871dfc71df5454f6,0xb41df456afbb4f45,0x65454402df012df3,0x7b4bba5811df354a,0xabb57b7b9f41df7b,0x1af041dfbba851df,0x551df97f9b1f33fa,0x3b9c41df3e0dfeaf,0xf151dfe41dfd41df,0xfa6fd41df33f451d,0x7f93b3b99eade4f8,0xb9e41dfb1f651dfd,0xf99d9fce1df93b93,0x130df7c51df7130d,0xdf93939749f241df,0x951df0b05f33bc41,0x51df05fb51dffd4b,0x45541530df000219,0x1fe02dffcf011022,0xdf1e2530df102df2,0xbe51dff51df77530,0x1df2b1221124d21d,0xba0f961dff71df86,0xb45b6f545b07f122,0xf081df4545543af2,0x9f66f16b2b5d461d,0x59f481df9d4e1dfb,0xad6d2dd41df381df,0x1dfc9f951df671df,0xdf63fe41df2b2b58,0x1221122d66f4bd71,0xf971dfc4f2bb61df,0x1df0a2f4b622dfe5,0xf01227f2bd61df4e,0x61df0e1df22fcf28,0x35fe51df471df2bf,0x412df8a3fa71df,0x141fb71df86f04b8,0xb4b05ba9f4554122,0xf6da9f99f6b99f04,0x2bb9f23f6b21ad63,0xbed66f2b071df79f,0x71df99f0f06d2cf4,0x6f32f622df61f2b2,0x9fa61df15b2bc9f6,0xcf181df69f171df8,0x45541221aded63f1,0x2b226b112b077022,0x1221faf681df772b,0x4b4b08a81df4554,0x9f6b881df0004b2b,0x1df881df4b4b19f1,0x90f0f0c1fb0f9c98,0xb81df410df781df9,0x5412217da81dfcaf,0x50b5b503b3b04445,0x1df591df3b3b44aa,0xcb6cb64ec1df5b46,0xf88691df791dfcb6,0xb69fd1f991df891d,0xfc11df83838369f2,0x5541221d1ffbb11d,0x1e403b3b052b5b54,0xf7b432df45fa91df,0x9ae1dfda1df1ca1d,0xb91dfabb6b28b1df,0x28b1df6e1df12127,0x76a212b7c91dfa61,0xdf1212aa1df7b8af,0x91dfa612da1df1f1,0x76a217cba1df5b7f,0x9cf7cbadb2db18cf,0xf1e71ea1e71eade2,0x779f73f5a1df1a1d,0xcba0a1dfa1dbdb1e,0x1df691df791dfcba,0xf3a1df2a1df93f7a,0xa1df789f79f89f00,0x1df021df76a1df74,0x1e600f73f121df22,0x6623e626e61e71e4,0x7fba1dfaa1df1e76,0x55412211e7861df4,0x72210b5b10770224,0x1dfdb961dfda1df7,0x6fa1df0b1dfcb25a,0xdfdbf6b1df6cb6cb,0xa61df55f2b1df1b1,0xf4b1df40fa61df2b,0x21df40f5b1df3b1d,0x55f7c421df521df3,0x12b5b14554222121,0xf8b1df2b2b220770,0x7fbba6b332df7783,0x1df9be1df591df5d,0x4546a99b1df47ba9,0x1df45a91df7e1df5,0x6721df3542ba63ab,0x1e41e74e623e626e,0x57fdb1dfcb1df1e7,0xe31ea1e41e7b61df,0xc1df331e45e31ea1,0x7f2c1dffb1df3333,0x66501df2e3e61df6,0x61e466623e625e63,0xf3337c1df331e43e,0x61df5af6c1df5c1d,0xf54546a601df2e3f,0x9c1df45591df2f1d,0xb5acbccf354fba63,0xe49ea1e4dcf85b45,0xc1dfac1df83b3b89,0xb3b83b8071dfc0fe,0xfacbafa1df0b1dfc,0xf0d1df55b5ba0a1d,0xfcc1dfbc1dfcf0d,0x171df071df171df2,0xcf8fc1df3bdc1df8,0x420fc0fc21dfecfb,0xe31e41ea1e31ea1e,0xdf2d1df3337d1df7,0xdf2e3271dfd0f5d1,0xd1df533a3ba3b701,0xf4d1dfe1f3d1df38,0x9f333781df8d6d1d,0x212133701df09f30,0xb000b0b0944f5454,0x1dfbd1df0b0b00b5,0xf022545422010137,0xdfcd1df07111630d,0xed1df491dfc2ff02,0x1dfdd1df77fd1df7,0xabb26b6ba01df747,0xcb1dfa6127602df1,0xdfa6127702df7c7b,0xcd1df0612df7b5c1,0x51dfdd1df061df22,0xf9941df932df7cff,0x1df0922f958f551d,0x3b36c79d9c01dfee,0xffe1df0b0a12df0b,0xb12432df219d9e1d,0x4f54d7f457b54216,0x99d9f9ce1df00b7,0xf74fc9fb9f2b99f0,0x2b7d12dfa6129999,0x5b1a1df6bdba32df,0x12df7bac1df651df,0xdf966f42ff81df8e,0xb2d1df3b362f7031,0xf56f46f4b0f12df7,0xa1df1b1df2af532d,0xbc1df151dfd22df2,0xde1df02f42f891df,0x81df091dfc81dffd,0xe1df2e1df66f99fe,0xe21df131dff21df9,0xdfa6f9641df632df,0x9ee1df00b46f93d1,0xf9fe1df4b391df00,0xf9b56f9881df9e1d,0x9bb32df732df602d,0x1dfb91dfa41dfc7f,0x1df032dfe22df99b,0xfb3ff5f9eaf97ff4,0xfd71df671df09968,0x71dff5f5f1dfde1d,0x832df7d0dfee1df6,0xf3a1df2b1df841df,0xdfcc1df451dff22d,0x2df922df5f1df991,0xa9f66fb51df01fb2,0xf191df291dfd81df,0x442f74f231df3f1d,0x7b454447b542121a,0x7f1df0447b447b44,0x2b556b0099022df9,0x1222126b16f8f1df,0xb5426b7226b2226b,0x9f1df022aa54a45b,0x2b116b0077122df7,0xdf212104faf1df77,0xb3c5454f10dff10,0x6b099d9f9bf1df0,0xdf1df999cf1df2b0,0x2df94d1df5cf994f,0xf4afff1df4b090f1,0x44421215cf3cef1d,0x3b0e7f322df44545,0x1ea1df12b556b03b,0x48202df2d91df212,0xf4b88585454bb1df,0xf1e1df8df0df8836,0xf808e71dfb2f0f1d,0xbb2f5b0080f1f80a,0xb12a214a8302df00,0x54447b547b4aa21b,0xdf50b56b447b47b4,0x99440990871df402,0x4db1e212db1222db,0x71df1f1df7722545,0x2126b10b5b10770f,0xb545426b2226b122,0x971df502df10b16,0x5bdb1df217722077,0xf72121f3f502df6a,0xa2121cb1aa4a431d,0xb45b5454445b4442,0x1df2f1df884445b5,0x20df50b5b5088008,0x20df73b1df4b1dfb,0x3bdc1df874a1df7b,0xf1df2e1df8838383,0x181df4b181dfc6f3,0x12dfc6f0bf1f39f8,0xb5454ac0b21210b2,0xfeb0b0900bef0df0,0xf212100b800b312d,0x22df5b05454b7fb7,0x22df3e1df2b04b04,0x4b04b00bff7fd6f4,0xeb1df42121912f0e,0xb412df5410df5454,0x622df4e1df4b0804,0x4ba2f4b08f7bf1bf,0x12430df9004b3cf,0x430df220430df102,0xfd02dfcd1df54542,0x71df802dffcffd0d,0x6c1df2122771010a,0x2df5bf0a22df6a5b,0x7221f2a02df8bf80,0x2df722df0b03b36c,0x2df0b812dffbf0a1,0x2df219512df06fc0,0xf459549921bd12c3,0xb0906bfbf9541d0d,0xf822dfb02df048f0,0x9f712df90b71df48,0xb06f99912df9990d,0xe9212199b612df94,0x990cfa12df954541,0x22f958f922df00b0,0xc4b0096cf9f12df9,0xa5f014f64f833b76,0x76c4b08098fb02df,0xc02dfa5f4b18f33b,0x1030df030df4b24f,0x1df8222df5454212,0xdf8882b05b0a7f5e,0xf1f831df80880211,0x454442121aa60f0b,0xb56bc71df012df5,0x22a443b03b03b3b5,0x2212db1222db72db,0xe1df5cb5454a4aa2,0x7070772b15b195f6,0x2122411df511df70,0x1df7681dfaf1df6a,0xb45b2121a4212193,0xdf5b5454445b1e45,0x80802b55b5b5f7e1,0xb144611df711df80,0xc1df425a1df2121d,0xc9fb9f8855b5454e,0x8080a9f2ba9f02f,0xf2db02f0bf1f39f8,0xdf5b1d1dfcba5a1d,0xff31df8b31df7681,0xb5d1df33b762f1f3,0x981dfdf1dfc22df5,0x5b1df00b800b29f0,0xc1df8a1dfdb6a1df,0xf8981df5b9d1df8f,0x2f098f30f39fd31d,0xef1df33b86d1df76,0x1df10b0b29fa81df,0x1df429a1df21217b,0x30f9e1df585454ad,0xf1fd31df8a81df4b,0x16c10076c3324f0b,0xf66337c1df736c77,0xdf0077fd1df7ed1d,0x2bf77116c1c5fa22,0x9b9b999b28f512df,0xdf9bc91df9b702df,0x12df9be91df9bb12,0xdf9ab1dff91df9bd,0xdf996f98c1df9b41,0x2dfbf1df9d4f99c1,0xe12dfce1df984fa1,0xd71df68fb3fb22df,0xbd0df9f12df712df,0x337d1df8d1df377,0x3fc3fc22dffe1df0,0xccff1dfcf1dfd3fe,0xf912df812dfb81df,0x12dfa12dff0fdc0d,0xa22df00f0fccd9ff,0x1df887a1df6b1df8,0x808c22df64f880d,0xf822df722dfe31df,0x4f0b32f008032fa8,0xb6e32dfd32dfbb61,0x347bd7ffbe0fbb6b,0xf3399032df9e22df,0xf22dfd22df2b381d,0x2dfbba99381dfe0f,0xbba851dfae32dfd3,0x32df716b6bd5f34f,0xdf9bfb32df932df7,0xf581df481df77c51,0x81df34f832df532d,0xe21ea311df632df4,0x2df1e71e21ea1e71,0x2581dfd5fa32df43,0x1e75e]) n25_cfg n25_l5 n25_len5 rfl (by decide +kernel)
def n25_d6 : List (List Nat) := n25_d6_0
theorem n25_l6 : LevelN true n25_T 6 n25_d6 := n25_l6_0
def n25_x6 := toC16 n25_d6
set_option maxHeartbeats 0 in
theorem n25_len6 : 186 = n25_d6.length := by decide +kernel
def n25_d7_0 := decStates n25_I wBank 10 17 [0x7e0f0fc051f87c3f,0x21f8123f0407e0c0,0x2147e218fc4f1f83,0x7c2d1f8083f0207e,0x23f01c7e000fc031,5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l7_0 : LevelN true n25_T 7 n25_d7_0 := levelStep_fast (nl := 186) (nx := n25_x6) (decHints n25_P 1037 [0xc0df44454512e616,0x1e502e30338f444d,0x532e541e59e61e56,0xf8d72f3c1e32e545,0xc27d2c2f17c1e311,0x451f5fb5fb470f17,0xdfd2f00bd5f43fec,0xdfcdfc00b2cbc5d0,0x7ca20df7cfb7c4e0,0xb7c0d0ba4f7c53f,0xffb76fd4f7c91f7c,0xb31f0bacfb0bfb82,0x60f03f81f0bfb8df,0x80fcdfc43fec0beb,0xbbaf8c0bdc90f21f,0x2f2727152f84fcc0,0x7f3b4f353551e315,0x5f13fa1f04d1e0e,0xe39db1f2c3dfd0df,0x752f1e0752f752f1,0x1e31e01e3752f,0xfa0ff9f33f0004d,0x715ce4f2e0f6feb6,0x6f3353533315c272,0xf25faafa8f5d13fe,0x5c1e31e06d018f07,0x5c75c0002d0075c7,0xf1e01e3031e01e37,0x4fcc9afb6f3af0e4,0xe6160006d000e9f8,0x44402e3031e54512,0xae62e5bd4440e0df,0xed1e3545e533e545,0xf12b1e323f82f61f,0x2b463f12b235f237,0xdfd0fc0f445f52b5,0xdd7d0df55f04b4e0,0xbd5f00f65f04b25f,0x83f2bdaf2b47f2e2,0x1f92f2b5af2b4b2b,0x10df2b4b2b23f2bd,0xf4b2b11f2b73f2b4,0xc0f00f65f4bf6f57,0x4bdc90f21f80fd0f,0x65666121e9f4b20f,0x2202227202111665,0x62e102f2221e0df2,0x79e625e122e12111,0xe7dafa4f94f04f1e,0x7f62656551e61211,0x20295f22296f222a,0x11124e129e102227,0xfd4fb2f4af1e79e6,0x565661666161e792,0x2e3031e5459e61e,0xe5f5f4443e0df444,0xf1e31e545533e541,0x161e3d1f76fb3f85,0x4545ae62e5661666,0x2e30342f4443bf44,0x35545e532e541e50,0xe373f31f08ff7f1e,0x268f16bbb6b7b6b1,0x16f186f16babfcbf,0xd3f6b04f6be3f6b2,0x30f4af6be5f6b96b,0x1f9c4faf59bf57b4,0x7b97bed7b85f57bc,0x3fec7b3c7bf7f7b9,0xff0f8bfe0f0971f4,0x5f00b0f913f7afb8,0xf933f34f967f00f6,0x65f43fec2bf88ff3,0x6f3af9a3f78f900f,0x611123e121127e1b,0xe656566656c3f23e,0x53f50fe3f1e71115,0xd0df20272220247f,0x111e722e50df2221,0x121101103e125e16,0x65666560bf29e611,0xc5f200022f001e65,0x3f0da2fd3fcaf2e2,0x22206f22d2e01118,0x76c76c1e32215f,0x2716c2716c00022f,0x33031e01e376c76c,0xe04d1e01e3533353,0x3f81fc8f36f34f2,0xf00001f004d0057f,0xe2f54f32fbd0df28,0x21162e125ff2ff4f,0x65ce621126e122e1,0xf91f4cfe5f1e7566,0x21e7e1f2e241f25a,0x5b5bdb1117202220,0xa2f894fdb50fdbcb,0x1dbb2fdb4cfdb8db,0xc6f1db25e0df1b5f,0xb61f5bb3fd6f1bf2,0xb72f5b08f5b85b85,0x55b48f7b0df47bf5,0x8f36f8546f55b41c,0xbf88ff3f8a0ff9fc,0x7fc0fd0fc0fcdfc2,0x89af86e0df8d0f6,0x4fad0854f44f077f,0xe3cd71ffc17f27fc,0x762f1e0762f762f1,0x27162f27162f762f,0x358f14f3e31e01e3,0xf00001f005353335,0xfbaf8c6e0dfa3f78,0xc54f12f98f24f20,0xd006d3e087f74f2c,6]) n25_cfg n25_l6 n25_len6 rfl (by decide +kernel)
def n25_d7 : List (List Nat) := n25_d7_0
theorem n25_l7 : LevelN true n25_T 7 n25_d7 := n25_l7_0
def n25_x7 := toC16 n25_d7
set_option maxHeartbeats 0 in
theorem n25_len7 : 17 = n25_d7.length := by decide +kernel
def n25_d8_0 := decStates n25_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l8_0 : LevelN true n25_T 8 n25_d8_0 := levelStep_fast (nl := 17) (nx := n25_x7) (decHints n25_P 40 [0x1eb170f160f16151,0x5051c511f8d1cc10,0xf02c84f05bc53c53,0xc021f07d3d82f72]) n25_cfg n25_l7 n25_len7 rfl (by decide +kernel)
def n25_d8 : List (List Nat) := n25_d8_0
theorem n25_l8 : LevelN true n25_T 8 n25_d8 := n25_l8_0
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 9 := lowSearch n25_B n25_l8 (by decide +kernel)

def n26_T : Nat := 0xfeaaa000feaaa
def n26_R : List Nat := [0,1,2,3,4]
def n26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,10,14),(3,6,14),(4,0,16)]
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := [(0xcccccccccccccccc,6,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 2) n26_B n15_B n15_L (by decide +kernel)
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[],[2]],[1,3,5,7,9,11,13,14,15,16,17,18,19],[0,2,4,6,8,10,12,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t := mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [2,8,0x20,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000]
def n26_QM : List Nat := [1,4,0x10,0x40,0x100,0x400,0x1000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 1 1 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_P : List (List Nat) := [[0]]
def n26_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n26_d6_0 := decStates n26_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_0 : LevelN true n26_T 6 n26_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n26_P 2 [0x20fe0]) n26_cfg (LevelN_nil true n26_T 5) rfl rfl (by decide +kernel)
def n26_d6 : List (List Nat) := n26_d6_0
theorem n26_l6 : LevelN true n26_T 6 n26_d6 := n26_l6_0
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 7 := lowSearch n26_B n26_l6 (by decide +kernel)

def n28_T : Nat := 0x3faa2a003faa2a
def n28_R : List Nat := [0,1,2,3,4]
def n28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,7,15),(4,0,16)]
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,5,[0,3,1,4],false)]
set_option maxHeartbeats 0 in
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n28_B n11_B n11_L (by decide +kernel)
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[],[1]],[1,3,5,9,11,13,15,16,17,18,19,20,21],[0,2,4,6,7,8,10,12,14,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t := mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [2,8,0x20,0x200,0x800,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n28_QM : List Nat := [1,4,0x10,0x40,0x80,0x100,0x400,0x1000,0x4000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 1 1 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_P : List (List Nat) := [[0]]
def n28_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n28_d5_0 := decStates n28_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l5_0 : LevelN true n28_T 5 n28_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n28_P 2 [0x8e0]) n28_cfg (LevelN_nil true n28_T 4) rfl rfl (by decide +kernel)
def n28_d5 : List (List Nat) := n28_d5_0
theorem n28_l5 : LevelN true n28_T 5 n28_d5 := n28_l5_0
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 6 := lowSearch n28_B n28_l5 (by decide +kernel)

def n31_T : Nat := 0xeaeceecceaeceecc
def n31_R : List Nat := [0,1,2,3,4]
def n31_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,17,21),(3,1,9),(4,5,21)]
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 0) n31_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 16) n31_B n22_B n22_L (by decide +kernel)
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[]],[2,3,6,7,9,10,11,13,14,15,18,19,21,22,23,25,27,29,30,31],[0,1,4,5,8,12,16,17,20,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t := mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [4,8,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n31_QM : List Nat := [1,2,0x10,0x20,0x100,0x1000,0x10000,0x20000,0x100000,0x1000000,0x4000000,0x10000000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 2 2 4095 20 12 4096 0x1001001001001001001001001001001001001001001001001001001001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_P : List (List Nat) := [[1,0,10,17,15,12,8,9,5,7,3,13,2,14,16,4],[18,11,6,19,26,21,22,23,20,25,24]]
def n31_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n31_d4_0 := decStates n31_I wBank 10 25 [0x7a518ec0a1d91237,0x41bcee2f1907caa8,0x1e87d3c8fa78179f,0x3d93178a0379ec5f,0x42f9f45e500be7c1,0x368ed561b8962f3e,0x69723b1a076710ec,0x811f1743]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4_0 : LevelN true n31_T 4 n31_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n31_P 0 []) n31_cfg (LevelN_nil true n31_T 3) rfl rfl (by decide +kernel)
def n31_d4 : List (List Nat) := n31_d4_0
theorem n31_l4 : LevelN true n31_T 4 n31_d4 := n31_l4_0
def n31_x4 := toC16 n31_d4
set_option maxHeartbeats 0 in
theorem n31_len4 : 25 = n31_d4.length := by decide +kernel
def n31_d5_0 := decStates n31_I wBank 10 18 [0x7e138fc2c1fa1e3f,0x31f8543f05c7e080,0x1d47e088fc0b1f84,0x7c021f8323f2ec7e,0x43f0b47e008fc041,0x63f05]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5_0 : LevelN true n31_T 5 n31_d5_0 := levelStep_fast (nl := 25) (nx := n31_x4) (decHints n31_P 40 [0xb501bb40301ab29b,0x1901fb8eb706db1c,0x5b4b103b02b1b0ba,0x8b7b6b0]) n31_cfg n31_l4 n31_len4 rfl (by decide +kernel)
def n31_d5 : List (List Nat) := n31_d5_0
theorem n31_l5 : LevelN true n31_T 5 n31_d5 := n31_l5_0
def n31_x5 := toC16 n31_d5
set_option maxHeartbeats 0 in
theorem n31_len5 : 18 = n31_d5.length := by decide +kernel
def n31_d6_0 := decStates n31_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l6_0 : LevelN true n31_T 6 n31_d6_0 := levelStep_fast (nl := 18) (nx := n31_x5) (decHints n31_P 34 [0x21b3514b41792b6b,0xe06a5b0b183b11e0,0x3e010017b18b11]) n31_cfg n31_l5 n31_len5 rfl (by decide +kernel)
def n31_d6 : List (List Nat) := n31_d6_0
theorem n31_l6 : LevelN true n31_T 6 n31_d6 := n31_l6_0
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 7 := lowSearch n31_B n31_l6 (by decide +kernel)

def n32_T : Nat := 0x5457444257574602
def n32_R : List Nat := [0,1,2,3,4,5]
def n32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,2,10),(4,0,16),(5,6,38)]
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := [(0xffff0000ffff,9,[3,5,1,2,0],false),(0xffffffff00000000,9,[4,1,2,3,0],false),(0xff000000ff,6,[5,2,1,0],false),(0x5555555555555555,7,[1,4,2,3,5],false),(0xff00ff00ff00ff00,7,[4,1,2,5,0],false),(0xf0f00000f0f,6,[3,5,1,0],false),(0xff00000000,5,[1,2,0],false),(0xf0000000f00,4,[1,5,0],false),(0x3300330033003300,5,[4,2,5,0],false),(0xf0f00000f0f0000,4,[0,3,5,1],true),(0xf0000000f000000,3,[0,5,1],true),(0x3333000033330000,4,[0,3,5,2],true),(0xf0f00000000,5,[1,3,0],false),(0xf00,3,[0,1],false),(0x330033,3,[4,0,2],false),(0x3300000033000000,3,[0,5,2],true),(0x505050505050505,4,[1,4,3,5],false),(0xffff,5,[3,1,2,0],false),(0xff00,4,[1,2,0],false),(0xff00ff00ff00ff,7,[4,5,1,2,0],false),(0xf0f,4,[3,0,1],false),(0x3333333333333333,6,[4,3,5,2,0],false),(0x3333333300000000,5,[4,2,3,0],false),(0xff00ff00000000,6,[4,2,1,0],false),(0x505050500000000,3,[1,4,3],false),(0x3333000000000000,3,[0,3,2],true),(0xf0f000000000000,3,[0,3,1],true),(0xff000000ff00,5,[1,5,2,0],false),(0xf0f0f0f00000000,6,[4,1,3,0],false),(0xf000f,3,[4,0,1],false),(0xf000f00000000,3,[4,0,1],false),(0x33003300,3,[4,0,2],false),(0x33003300000000,3,[4,0,2],false),(0x5555555500000000,5,[1,4,2,3],false)]
set_option maxHeartbeats 0 in
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n32_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 32) n32_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n31_B n31_L (by decide +kernel)
  · exact mkSlice (w := 8) n32_B n24_B n24_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 32) n32_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 8) n32_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 8) n32_B n11_B n11_L (by decide +kernel)
  · exact mkSlice (w := 16) n32_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 24) n32_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 16) n32_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 32) n32_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 8) n32_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 24) n32_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 8) n32_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n26_B n26_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n28_B n28_L (by decide +kernel)
  · exact mkSlice (w := 32) n32_B n11_B n11_L (by decide +kernel)
  · exact mkSlice (w := 32) n32_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 32) n32_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 48) n32_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 48) n32_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 8) n32_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 32) n32_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 32) n32_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 8) n32_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 32) n32_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 32) n32_B n22_B n22_L (by decide +kernel)
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(4,[(1,0,4)]),(8,[]),(9,[]),(2,[(1,2,3)]),(10,[]),(2,[(3,2,3)]),(11,[]),(3,[(3,2,3)]),(12,[]),(13,[]),(3,[(2,0,2)]),(14,[]),(15,[]),(1,[(1,1,4),(1,0,4),(2,1,2)]),(2,[(1,2,3),(3,1,4)]),(3,[(1,0,2)]),(2,[(1,1,2)]),(1,[(1,1,4),(1,1,2),(1,0,4)]),(1,[(1,0,4)]),(16,[]),(17,[]),(0,[(2,2,4)]),(18,[]),(19,[(3,3,4)]),(2,[(3,1,3)]),(2,[(1,1,3)]),(1,[(1,2,4),(1,0,4)]),(19,[(1,3,4),(3,2,5)]),(2,[(2,2,3)]),(5,[(2,2,3)]),(1,[(1,0,4),(2,1,4)]),(20,[]),(12,[(2,0,2)]),(21,[]),(3,[(1,2,3)]),(0,[(3,2,4),(1,2,4)]),(22,[]),(23,[(3,2,3)]),(24,[]),(25,[]),(26,[]),(5,[(1,2,3)]),(0,[(1,2,4)]),(1,[(1,1,4),(1,0,4)]),(6,[(1,0,2)]),(12,[(1,0,2)]),(23,[(1,2,3),(3,1,4)]),(2,[(1,2,3),(0,1,4)]),(0,[(0,2,4),(1,2,4)]),(12,[(0,0,2)]),(0,[(0,2,4),(1,3,5),(1,2,4)]),(5,[(3,2,3)]),(0,[(1,0,3)]),(27,[]),(1,[(1,2,3)]),(0,[(1,0,3),(0,1,5)]),(3,[(1,2,3),(0,4,5)]),(23,[(1,1,3)]),(23,[(3,1,3)]),(28,[(1,2,3)]),(28,[(1,2,3),(3,1,4)]),(0,[(1,0,3),(0,1,5),(1,2,3)]),(8,[(1,1,2)]),(6,[(1,0,1)]),(0,[(1,0,3),(0,1,5),(3,2,4)]),(0,[(1,0,3),(0,1,5),(1,2,4)]),(0,[(1,0,3),(3,2,5)]),(6,[(3,0,1)]),(29,[]),(3,[(1,2,3),(3,0,5)]),(2,[(2,1,2)]),(0,[(1,0,3),(3,2,5),(3,2,4)]),(0,[(1,0,3),(1,2,4),(2,5,6)]),(0,[(1,0,3),(0,2,5)]),(0,[(1,0,3),(0,2,5),(1,2,3)]),(21,[(2,0,4)]),(3,[(1,2,3),(0,0,5)]),(3,[(0,0,3),(1,2,5)]),(0,[(1,2,3),(1,0,3)]),(1,[(1,1,2),(1,2,3)]),(1,[(1,1,2),(1,0,4),(1,2,3)]),(0,[(1,0,3),(3,4,5),(1,2,3)]),(0,[(1,2,4),(1,2,3),(1,0,3)]),(1,[(1,1,4),(1,1,2),(1,2,3)]),(1,[(1,1,2),(3,4,5),(1,0,4)]),(2,[(2,1,3)]),(1,[(1,1,2),(1,0,4),(1,2,4)]),(1,[(1,0,4),(1,2,3)]),(1,[(1,0,4),(1,2,3),(3,2,5)]),(0,[(1,0,3),(3,4,5)]),(30,[]),(0,[(1,0,3),(3,4,5),(1,2,4)]),(0,[(3,2,4),(1,0,3)]),(1,[(3,1,4),(1,2,3)]),(1,[(3,1,4)]),(1,[(3,1,4),(1,0,5),(1,2,3)]),(1,[(3,1,4),(1,0,5)]),(0,[(1,2,4),(1,0,3)]),(1,[(1,1,4),(1,2,3)]),(0,[(1,0,3),(1,2,4),(0,5,6)]),(1,[(1,1,4),(3,2,5),(1,0,4)]),(1,[(1,1,4),(1,0,4),(0,1,6)]),(1,[(0,1,4)]),(3,[(3,0,3)]),(31,[]),(3,[(1,0,3)]),(3,[(0,0,3)]),(2,[(1,1,3),(3,2,4)]),(0,[(3,0,2)]),(1,[(2,1,3)]),(3,[(2,0,3)]),(1,[(1,0,4),(2,1,3)]),(1,[(2,1,3),(1,4,5),(1,0,4)]),(0,[(3,2,4),(3,0,2)]),(0,[(1,2,4),(3,0,2)]),(0,[(3,0,2),(1,4,5)]),(1,[(2,1,3),(1,4,5)]),(0,[(1,0,2)]),(1,[(1,1,3)]),(0,[(1,0,2),(0,1,5)]),(3,[(1,0,3),(0,4,5)]),(1,[(1,0,4),(1,1,3)]),(1,[(1,1,3),(1,4,5)]),(0,[(1,0,2),(0,1,5),(3,2,4)]),(0,[(1,0,2),(0,1,5),(1,2,4)]),(1,[(1,1,4),(1,1,3)]),(1,[(1,1,3),(2,4,5)]),(2,[(3,1,2)]),(3,[(1,0,3),(3,2,5)]),(0,[(1,0,2),(3,4,5)]),(32,[]),(0,[(1,0,2),(3,4,5),(1,2,4)]),(0,[(3,2,4),(1,0,2)]),(1,[(3,1,4),(1,1,3)]),(1,[(3,1,4),(1,0,5),(1,1,3)]),(0,[(1,2,4),(1,0,2)]),(3,[(0,0,3),(1,1,5)]),(2,[(2,1,2),(1,3,4)]),(3,[(0,0,3),(2,4,5)]),(3,[(0,0,3),(2,1,5)]),(23,[(1,1,3),(3,2,4)]),(0,[(1,2,3)]),(1,[(1,1,2),(1,0,4)]),(0,[(1,2,3),(2,4,5)]),(0,[(1,2,3),(1,3,4)]),(0,[(1,2,3),(2,2,4)]),(1,[(1,2,4),(3,1,5)]),(0,[(1,2,3),(1,2,4)]),(1,[(1,1,4),(1,2,5)]),(0,[(1,2,3),(1,4,5)]),(1,[(1,1,2),(1,1,4),(3,2,6)]),(0,[(2,2,3)]),(1,[(2,1,2)]),(0,[(1,2,3),(2,2,3)]),(0,[(1,2,4),(1,2,3),(2,2,3)]),(0,[(2,2,3),(2,1,5),(1,2,3)]),(0,[(2,2,3),(1,4,5),(1,2,3)]),(3,[(2,0,2),(2,4,5)]),(1,[(1,0,4),(2,1,2)]),(0,[(1,2,4),(3,3,5)]),(0,[(2,2,3),(1,2,4)]),(0,[(2,2,3),(2,2,4)]),(3,[(0,0,1),(1,2,5)]),(0,[(2,2,3),(1,4,5)]),(0,[(1,3,4),(2,2,5)]),(0,[(0,2,4),(1,3,5)]),(1,[(2,1,2),(1,4,5),(1,0,4)]),(2,[(3,1,2),(1,3,4)]),(1,[(1,2,4),(1,1,5)]),(0,[(3,2,4),(2,2,3)]),(0,[(2,2,3),(2,1,5),(3,2,4)]),(1,[(1,1,4),(2,1,2)]),(0,[(2,2,3),(1,2,4),(2,1,5)]),(0,[(2,2,3),(2,1,5)]),(0,[(2,2,3),(2,4,5)]),(33,[]),(0,[(2,2,4),(1,3,5)]),(1,[(2,1,2),(1,4,5)]),(1,[(1,1,2)]),(1,[(1,1,2),(1,0,4),(0,4,5)]),(1,[(2,1,4),(1,1,2),(1,0,4)]),(3,[(2,1,3)]),(3,[(2,1,3),(2,4,5)]),(3,[(2,1,3),(1,2,5)]),(3,[(2,1,3),(2,0,5)]),(3,[(2,1,3),(1,0,5)]),(3,[(3,1,3)]),(3,[(3,1,3),(2,4,5)]),(3,[(3,1,3),(1,2,5)]),(3,[(1,1,3)]),(3,[(0,1,3)]),(0,[(1,2,3),(0,4,5)]),(5,[(3,2,3),(2,2,3)]),(5,[(0,2,3)]),(0,[(1,2,3),(3,4,5)]),(3,[(1,0,1),(3,2,5)]),(0,[(0,2,4),(1,3,5),(2,2,4)]),(0,[(1,2,3),(0,4,5),(2,2,4)]),(3,[(2,1,2)]),(0,[(1,3,4),(2,2,5),(1,2,3)]),(0,[(0,2,4),(1,3,5),(1,2,3)]),(0,[(1,2,4),(1,2,3),(1,3,4)]),(3,[(1,1,2)]),(3,[(1,1,2),(0,4,5)]),(3,[(3,0,1)]),(0,[(2,2,4),(1,2,3),(2,4,6)]),(3,[(2,0,1)]),(0,[(1,3,4),(1,2,3),(2,2,4)]),(3,[(1,0,1)]),(3,[(1,0,1),(0,4,5)]),(3,[(1,0,1),(3,3,5)]),(3,[(1,0,1),(0,3,5)]),(3,[(0,0,1)]),(3,[(0,0,1),(2,4,5)]),(3,[(0,0,1),(2,3,5)]),(3,[(0,0,1),(1,3,5)]),(1,[(1,3,4),(1,1,2),(0,5,6)]),(1,[(1,1,2),(3,4,5)]),(1,[(1,2,4),(1,1,2),(3,4,6)]),(1,[(1,1,2),(3,4,5),(1,1,4)]),(0,[(1,2,3),(3,4,5),(3,2,4)]),(0,[(1,2,3),(1,2,4),(3,4,5)]),(0,[(1,3,4),(1,2,3),(3,4,6)]),(1,[(1,1,2),(2,4,5)]),(0,[(3,2,4),(1,3,5),(1,2,3)]),(0,[(1,2,3),(1,4,5),(2,2,4)]),(1,[(1,1,2),(1,4,5)]),(0,[(1,2,4),(1,2,3),(3,3,5)]),(1,[(1,1,2),(0,4,5)]),(0,[(1,3,4),(1,2,3),(0,4,6)]),(0,[(1,2,3),(1,2,4),(0,4,5)]),(1,[(1,1,4),(1,1,2),(0,4,6)]),(0,[(3,3,4),(0,2,5)]),(0,[(3,3,4),(3,2,5)]),(1,[(1,2,4),(1,1,2)]),(0,[(1,3,4),(1,2,3),(3,2,5)]),(0,[(1,3,4),(1,2,3),(0,2,5)]),(1,[(1,1,4),(1,1,2),(1,2,4)]),(1,[(2,1,4),(1,1,2)]),(0,[(2,2,4),(1,2,4),(1,2,3)]),(0,[(1,2,3),(3,2,4)]),(1,[(3,1,4),(1,1,2)]),(1,[(3,1,4),(1,0,5),(1,1,2)]),(0,[(3,2,4),(3,3,5)]),(1,[(1,1,4),(1,1,2)]),(0,[(1,2,3),(0,2,4)]),(1,[(1,0,4),(3,3,5)]),(8,[(2,0,3)]),(0,[(1,0,4)]),(0,[(1,2,4),(1,0,4)]),(1,[(1,0,4),(1,3,5)]),(0,[(1,3,4)]),(1,[(1,0,4),(3,2,5)]),(0,[(3,3,4),(1,3,4)]),(1,[(1,0,4),(1,2,4),(3,2,5)]),(0,[(1,2,4),(1,3,4)]),(1,[(1,0,4),(1,2,5)]),(0,[(3,3,4)]),(0,[(1,3,4),(0,1,5)]),(0,[(3,2,4),(2,2,4)]),(0,[(0,2,4)]),(1,[(1,0,4),(3,1,5)]),(0,[(1,2,4),(0,2,4),(2,5,6)]),(1,[(1,0,4),(2,1,5)]),(1,[(1,0,4),(1,1,5)]),(0,[(3,2,4)]),(0,[(1,2,4),(0,1,5)]),(0,[(1,2,4),(3,0,5)]),(0,[(1,2,4),(0,0,5)]),(0,[(1,2,4),(3,3,5),(2,2,4)]),(0,[(1,2,4),(0,3,5)]),(0,[(0,2,4),(2,2,4)]),(0,[(1,2,4),(2,2,4)]),(1,[(1,0,1),(3,4,5),(1,0,4)]),(0,[(1,3,4),(2,2,4)]),(1,[(1,0,4),(0,1,5)]),(0,[(0,2,4),(2,1,5)]),(0,[(0,2,4),(1,0,5)]),(1,[(1,3,4),(1,0,4)]),(1,[(2,1,4),(1,2,5),(1,0,4)]),(0,[(1,2,4),(3,0,4)]),(0,[(3,0,4)]),(1,[(3,3,4)]),(0,[(3,0,4),(2,1,5)]),(0,[(3,0,4),(2,2,5)]),(0,[(3,0,4),(1,2,5)]),(1,[(1,3,4)]),(0,[(1,0,4),(3,2,5)]),(0,[(1,0,4),(0,2,5)]),(2,[(0,2,3)]),(1,[(1,1,4),(1,3,4)]),(1,[(3,2,4)]),(1,[(3,2,4),(1,0,5)]),(0,[(3,3,4),(2,2,4)]),(0,[(3,3,4),(2,2,5)]),(0,[(3,3,4),(1,2,5)]),(1,[(3,2,4),(1,1,5)]),(1,[(1,2,4)]),(0,[(1,3,4),(3,2,5)]),(0,[(1,3,4),(3,2,5),(2,2,4)]),(1,[(1,2,4),(2,1,5)]),(1,[(2,1,4),(1,2,5),(1,2,4)]),(0,[(1,3,4),(1,2,5)]),(1,[(1,1,4),(3,2,5),(1,2,4)]),(0,[(1,3,4),(0,2,5)]),(0,[(2,2,4),(1,3,4),(1,3,5)]),(1,[(1,1,4),(1,2,4)]),(1,[(2,1,4)]),(1,[(2,1,4),(1,2,5)]),(0,[(3,2,4),(1,3,5)]),(1,[(3,1,4),(1,2,5)]),(1,[(1,1,4)]),(1,[(1,1,4),(3,3,5)]),(0,[(1,2,4),(1,0,5)]),(1,[(1,1,4),(1,3,5)]),(1,[(1,1,4),(3,2,5)]),(0,[(1,2,4),(1,3,5)]),(1,[(0,1,4),(1,0,5)]),(0,[(0,2,4),(1,3,4)]),(1,[(0,1,4),(1,2,5)])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[]],[1,9,10,14,16,17,18,20,22,24,25,26,28,30,33,38,42,46,48,49,50,52,54,58,60,62],[0,2,3,4,5,6,7,8,11,12,13,15,19,21,23,27,29,31,32,34,35,36,37,39,40,41,43,44,45,47,51,53,55,56,57,59,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t := mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [2,0x200,0x400,0x4000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000,0x200000000,0x4000000000,0x40000000000,0x400000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x10000000000000,0x40000000000000,0x400000000000000,0x1000000000000000,0x4000000000000000]
def n32_QM : List Nat := [1,4,8,0x10,0x20,0x40,0x80,0x100,0x800,0x1000,0x2000,0x8000,0x80000,0x200000,0x800000,0x8000000,0x20000000,0x80000000,0x100000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x8000000000,0x10000000000,0x20000000000,0x80000000000,0x100000000000,0x200000000000,0x800000000000,0x8000000000000,0x20000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 328 328 274877906943 26 38 274877906944 0x4000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_P : List (List Nat) := [[5,14,2,3,7,20,8,27,6,9,16,28,10,23,49,41],[37,0,39,30,1,47,26,19,24,61,18,11,17,76,44,4],[50,114,111,33,15,113,85,29,12,51,118,13,25,35,53,34],[42,92,22,43,157,165,46,56,128,64,144,202,36,59,21,38],[52,93,58,170,31,167,48,153,172,83,168,155,77,151,173,171],[104,201,136,146,66,57,84,259,94,152,108,156,40,592,102,187],[220,267,199,212,184,110,159,149,158,988,338,422,542,188,150,323],[252,541,123,206,32,227,109,287,268,335,421,494,273,328,330,334],[368,371,373,433,466,483,485,547,535,280,186,329,332,336,337,342],[343,344,435,548,515,401,348,71,420,370,497,379,557,431,506,174],[904,890,906,907,1500,176,306,225,242,319,333,341,331,340,339,531],[369,529,595,549,372,384,55,385,560,443,430,428,426,522,465,468],[476,477,499,493,484,500,491,503,544,545,504,536,593,528,502,512],[214,1523,256,154,345,479,408,360,589,203,363,498,418,487,409,382],[381,378,380,374,347,396,397,399,406,407,415,559,446,523,449,451],[459,496,475,478,490,495,538,524,526,540,525,543,532,564,425,599],[601,366,596,583,511,275,1276,305,346,492,486]]
def n32_d4_0 := decStates xRoots6 wBank 10 19 [0x255cca0512814ce8,0x600024719940002,0x35583142b084e43,0x440f91484056,0x28e8000221808a42,0x684445210003624,0x4710002222908000,0x11d00001a1102280,0x2601232800051b,0x1d0000440f824840,0x508812420006cc12,0x6200044092100001,0x4049903401009011,0x1a112b2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l4_0 : LevelN true n32_T 4 n32_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n32_P 2 [0x5a]) n32_cfg (LevelN_nil true n32_T 3) rfl rfl (by decide +kernel)
def n32_d4 : List (List Nat) := n32_d4_0
theorem n32_l4 : LevelN true n32_T 4 n32_d4 := n32_l4_0
def n32_x4 := toC16 n32_d4
set_option maxHeartbeats 0 in
theorem n32_len4 : 19 = n32_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n32_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 19) (nx := n32_x4) hs n32_cfg n32_l4 n32_len4 rfl
def n32_d5_0 := decStates xRoots6 wBank 10 48 [0x34a000050a514d28,0x507e95c00028090a,0x31c0d004029f9114,0x610ab46385606a52,0x38e613c4d1b8e30a,0xcad9cc0000c3,0x67f1dc000495b398,0x19302d136718b44d,0x49320c700014a00e,0x1cc0000c641cc001,0x50c838c00048c8,0x24d800111907280,0x1a02c624a00da,0x4ab99600024da1d4,0x3c000055732c0032,0x6700003192675043,0x14324cb00012324,0x1936000394199600,0x590000138ccb048e,0xae14e00804719,0x188f33822a10ad,0x1e478000911e6700,0x214cb2f08f23c902,0x111142925000029,0x1cc70ac4609ce300,0x1581a1398e158421,0x12800022228104a0,0x5814718001102408,0x4b0008b028cb000c,0xe4051]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5_0 : LevelN true n32_T 5 n32_d5_0 := n32_g5 (decHints n32_P 23 [0xa05feb858524f61f,0x44f7a34f34fa805f,0x7ff6f8585]) (by decide +kernel)
def n32_d5_1 := decStates xRoots6 wBank 10 48 [0x23a80113c0b02928,0x3a030147c09e0301,0x289b00073028e31,0x4718001b014659fc,0x2db50289b000ff02,0x1101474800800146,0x4e300014a18e3000,0x581b439360002865,0xd4a8cba200d4a8c,0x1c86997a23166000,0x308419390d308411,0x1b44936000427219,0x910300050244e30,0x40309a5d00006822,0x3c4d32c000184d3a,0x4598e2389a559182,0x4cb1dc8b23c00154,0x38459960009045,0x7232c000508b32c0,0x156002ba538000a0,0x54ace5a287b00101,0x52000d29599a000a,0x261b626c000512b3,0x63b800068220da06,0x4cd90341904cd5a2,0x3008a099b20083e0,0x133a40118013364,0x19b2410265c8000e,0xd0041]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5_1 : LevelN true n32_T 5 n32_d5_1 := n32_g5 (decHints n32_P 4 [0xa117f4]) (by decide +kernel)
def n32_d5_2 := decStates xRoots6 wBank 10 48 [0x1a30b93940104cd9,0x4c00028528aa9100,0x485548800018553,0x20006c2a98e00028,0x54e5000140085548,0x6832ac1aa000442,0x12c3b05800826394,0x4a14012bc5680003,0x61a4ce000142946,0xa02434a14000,0x72b800050021a509,0x6e47d1a3b91e030e,0x16cce088772b4361,0x4750c08113a0000c,0x121a8ea000061a,0x5a5000130351960,0x1a02d2800047068,0x2852816940000a,0x4b0000124c0b4a00,0x4969b200002969,0x63a800208cc3a801,0x4a11114760006551,0x4a00008804229280,0x4452500000611114,0x6014295221500008,0x280114a940002,0x4ea0d000050a54a0,0x36e0319c0020747,0x63e00024c063a80,0x22500c94004498,0x633800384063b000,0x3000c670000f80,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5_2 : LevelN true n32_T 5 n32_d5_2 := n32_g5 (decHints n32_P 9 [0x5f75b27f15f440df,0x35fe3f02]) (by decide +kernel)
def n32_d5_3 := decStates xRoots6 wBank 10 48 [0x7018e60009a018e6,0x1c001280319c002b,0x8406338006e0063,0x4670000680c67000,0x1000018ce0007801,0x319c460000319c8,0x12e0000633871000,0xb0031cc3080c57,0x63a800364063980,0x20f80c85000530,0x6428006e4063a800,0x38031d4000023000,0x3a85411c063a8000,0xa00c750006500c,0x2800034010190a00,0x31f0388000080c8,0x41f0080646001248,0x4002300040323000,0x63b00d004020191,0xb000c76068238,0x404503000a6a40ea,0x1a00822818000688,0x340100811444000,0x940000184408a42,0x8643a4010084f19,0x748026689e748001,0x40213d090049213c,0x68020109e848020f,0x762e41f398763700,0x25075000dd15c410,0x4000144a0ea05029,0x3489d400002d91d,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5_3 : LevelN true n32_T 5 n32_d5_3 := n32_g5 (decHints n32_P 5 [0x24f24f1f2ff2f]) (by decide +kernel)
def n32_d5_4 := decStates xRoots6 wBank 10 48 [0x426c006ecae6ec7e,0x2494130091364c37,0x57c12398000044a0,0x4670003c02467000,0xd9048e64b80004,0x750000083e092140,0xca048ea000e7048,0x12140037a091d400,0x14049223a0000501,0x81824750002c0,0x242800034010490a,0x24091f0388000082,0x41f00812460012,0x49401a0080409230,0x8124a00000c2204,0x28092502a0001,0x48325c2120c970d0,0x906698f04192e06,0x220b8e9a48770340,0x1b2000024c196000,0x70369325c0100898,0x2e1097a4b8434a12,0x141cce3034bd2,0x2406c6581b4a936,0x58cb0001c0d8cb00,0x1602818e000281,0x3731c002503731c,0x38001086e638c24a,0xd0dcc7184210dcc,0x3081a1b98e000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5_4 : LevelN true n32_T 5 n32_d5_4 := n32_g5 (decHints n32_P 16 [0x5f45f05f34f227fa,0xe5a27f37f65f20f5,0x3e81]) (by decide +kernel)
def n32_d5_5 := decStates xRoots6 wBank 10 48 [0x5008c726421008c7,0x420218f4b0ee4c81,0x31c2b0340431c2b0,0x63c19c4b8003c084,0x2ce9084c71849421,0x5f01a638c21090e1,0xd931c61034870ac,0x1a0088481b7c00,0x4e004d30369726c0,0x37e6cd3000936069,0x2e401a64b903401,0x320083e1c1b200b8,0xa9a3640d004383,0x206802010a088802,0x4923a400004cd3a,0x740002c004828000,0x1110000107c02424,0x50047481a0088401,0x680001400909000c,0x1d2000b00a004909,0x5004024240040c02,0x6200002012120001,0x3249900c01009211,0x11090748001103e,0x240000c225652100,0x1103874800113667,0xe9000226c4e9000,0x1a111920002811,0x412b871000223240,0x536751206795c003,0x14]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5_5 : LevelN true n32_T 5 n32_d5_5 := n32_g5 (decHints n32_P 52 [0x817f4d20df88899f,0xaa1e58891f815f58,0x1af6f07f99f3d99f,0xdfe3f045fdcfa1b,0xf54f2f525f55f0cc,0x35f65f7b555a55dc,0x1a]) (by decide +kernel)
def n32_d5_6 := decStates xRoots6 wBank 10 2 [0xa74ae00022a70ec,0x12]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5_6 : LevelN true n32_T 5 n32_d5_6 := n32_g5 (decHints n32_P 0 []) (by decide +kernel)
def n32_d5 : List (List Nat) := ((n32_d5_0 ++ (n32_d5_1 ++ n32_d5_2)) ++ ((n32_d5_3 ++ n32_d5_4) ++ (n32_d5_5 ++ n32_d5_6)))
theorem n32_l5 : LevelN true n32_T 5 n32_d5 := (LevelN_append (LevelN_append n32_l5_0 (LevelN_append n32_l5_1 n32_l5_2)) (LevelN_append (LevelN_append n32_l5_3 n32_l5_4) (LevelN_append n32_l5_5 n32_l5_6)))
def n32_x5 := toC16 n32_d5
set_option maxHeartbeats 0 in
theorem n32_len5 : 290 = n32_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n32_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 290) (nx := n32_x5) hs n32_cfg n32_l5 n32_len5 rfl
def n32_d6_0 := decStates xRoots6 wBank 10 48 [0x5708cb0006e708c7,0x5c0104c299da0009,0x18534b000018533,0x82429a5800002,0x24000040414d2900,0x3148950000a0a67,0x1048a44a800004,0x7800008045225200,0x48fd3b8623f4a,0x1366380003136770,0x70002126cc700094,0xce197c0001a4d98,0x652935c1270cbe0,0x46d81a00a526d81a,0x7dc5710b703401a7,0x1b5019e06d3e4,0x6a133c210655a35c,0x3800032c27700010,0x170282c3cd62584b,0x38c5b80003058770,0x139c17028893cdc7,0x6a979125b8005391,0x181e4a802254893,0x20100c0f27000002,0x6000004120792a00,0xf252008040903c9,0x56164e700001008,0x49dc0000c2c9dc00,0x67725c82dc000485,0x4c2f9da0884c2f9,0x185f3b802]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_0 : LevelN true n32_T 6 n32_d6_0 := n32_g6 (decHints n32_P 114 [0xf1df0075f13d150f,0xf15b1d0df5d0df05,0xe0f24f05f1170f70,0x7f0d0dfecffc0df1,0x61df552df1d0df4,0xd5bfcfebeb34f05b,0x661e858ebeb8a9f6,0x88661e858ebeb888,0x6688aa88858ebeb8,0xfbd858822df1e588,0xdf5a45a55942df15,0x8922df57b8668a32,0x60a1df85f86f6f85,0x6df2fc9f212dfb9f,0xad1df]) (by decide +kernel)
def n32_d6_1 := decStates xRoots6 wBank 10 48 [0x717ce70d01117ce7,0x4e3086e2f9ce0006,0x38c30a88a71845f2,0x3b0dc73800268dc,0x38e3000761b8e600,0x8371ce001623,0x46e29c000046e39c,0x59ce460003718e12,0x3b002a329c000055,0x176478b44f815521,0x23e4ea168be1a85a,0x363c0b44f802250b,0x39c5a2ec0107c5a3,0x62d17c068022d1b6,0x6c1c728bb7287f33,0x3f8035317600d4a5,0xee00006158eea9c,0x5a602b16e000242b,0x372fc562f493158b,0x15e480ac579d62b1,0x5000145f8eb2f056,0xe641ce00045541d,0x3e400004c839c001,0x601a07c804489a0,0x10d02ec00340af01,0x268c4758046817a0,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_1 : LevelN true n32_T 6 n32_d6_1 := n32_g6 (decHints n32_P 98 [0xb112332df2232df2,0x22f32df8588221b1,0x1111b61eb144feb6,0xeb6e3fad0df11b14,0xf9b225825f35f18b,0xa42df527f012c61d,0xfa1c42df0b5cb641,0xf662df45cb5d9f37,0xdf3662df3562df95,0xf6057862df80f762,0x65f45f899fdcf265,0xfe9fa0f33325455f,0xa5]) (by decide +kernel)
def n32_d6_2 := decStates xRoots6 wBank 10 48 [0x3188ed00105188eb,0x5c00034311d60001,0x48623b800018623,0x457800830c475800,0x2c00010623ac4718,0x10c4768000a0c47,0x4af00022188ed000,0x595e483965780154,0x4f000146d0eb2f1c,0x26499e0008e649,0x758caf000c923c00,0x38b19d6002c6578e,0x2acb7002aa2bc000,0x2ae16e009c64d803,0x40b23cdd5707700,0x911e4f80c4793e0,0x8f27c000048f33c,0x79ba00808479b606,0x6004c52374010088,0xa47c88a098a47c8,0x50b813148fc00413,0x30a4772042917,0x4e000004061492a0,0x6097600804030a4,0x36ac3ac00594af59,0x5455c5f55a3b8002,0x44609cf31a2af26c,0xc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_2 : LevelN true n32_T 6 n32_d6_2 := n32_g6 (decHints n32_P 85 [0xf38c0dfb5f342fbb,0x6b61f576b902dfb5,0x170320f1b80f70f3,0xa1f3962df325d0df,0xb261dfbbd51df80f,0x1df45f8b361df7b0,0x761df1e0b161df26,0xa661df37f561dfcb,0xa61df4c9fc5f1c2e,0x2d61df28bcb7b0b8,0xbcb7da61dff9ff9f,0x3a1df3a1dfdb1df7,0x1df6d7db1dfbdd5f,0x750af2b9e1df2b7d,0x54f781df3e]) (by decide +kernel)
def n32_d6_3 := decStates xRoots6 wBank 10 48 [0x10642735d3109cb7,0x4e7c81a0c84e6b84,0xac1609ce70044a0,0x6139b615806139ce,0x780d0042736c0107,0xb9a27983e1704e6,0xd12ec00344af204,0x9a25da0e6897602,0x1a4c8bb08dcc2dc0,0x89917600264578,0x9663b445ac09f,0x3a00004120209480,0x4c103e41f04c103,0x950000302077002,0x18103f0000040604,0x804030209c0040,0x13800001048104a8,0x40206e8020102408,0x2900438040f907c3,0x208680022004082,0x1008103b40007c02,0x5200002010209493,0x45083b400088103,0x7680158a1076800,0x24cced0000242,0x12ce5e800b395e0,0xbbac87f5a1cd2dc,0x115e0d1645db9c59,0x2c8af5a4b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_3 : LevelN true n32_T 6 n32_d6_3 := n32_g6 (decHints n32_P 79 [0x2df57f858a22df21,0x11b42dfe5fa858b2,0xfe5f21b57f54f214,0xcb555d9fa111c42d,0xaf80f6b2216b6b45,0x2af5b6d1df6d1af1,0x42dfb12df67f3f5f,0x7f77f552dfc42dfc,0x52dfa3e1500187f7,0xb1a32df0064f97fc,0x26bbca91df6]) (by decide +kernel)
def n32_d6_4 := decStates xRoots6 wBank 10 48 [0x3010b22ec612c8af,0xb814758ce5917,0x28f35a017028f30,0x45d946051761682e,0x28eb2440a2ec4602,0x10e4051b6000480,0xc2028eb1c80a26c,0x581475a020517600,0xa3e413028bb0001,0x2098147c804098,0x30289f03013028f9,0x16051f2e78145d8b,0x40202c0a4e0010,0x4030147d00c05176,0x180a3e806028be00,0x7d002030147d0080,0x60293803006028,0x5818278147580201,0x7a2a00a2f9d0028b,0x24051f400824051,0x3004020480a4e00c,0x72358145d9d80517,0x1cc0a3cc0c1440a3,0x2051763981459804,0x289b00836028db42,0x51e62e0145d86c0,0x5000080a36cff008,0x7f81459]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_4 : LevelN true n32_T 6 n32_d6_4 := n32_g6 (decHints n32_P 36 [0xb771df016666b6b0,0x5af06fa7f4af3af3,0x6b6af971df871df1,0xb3b06f5403b971df,0xb4af003b5af07af3,3]) (by decide +kernel)
def n32_d6_5 := decStates xRoots6 wBank 10 48 [0x34000a26dd1028bb,0x8051d6000e8051d,0x289f07c0a27c001,0x513e108144f8c0,0x4c0a27c0d0289f2c,0x1581457d680515f5,0x46d028bb2640a2bc,0x588a05176e90145d,0x3b2340a2ecd2028b,0x81475838051,0x33b40a2edd3028bb,0x775a8145da680517,0xc028eb0300a2,0x51f200870051f2,0x64011740a3e40217,0x10149491a010147,0x40b80a3e800004,0x56c57804358147d,0x2605ce70016a2bc0,0x1ce0000c0b9dc470,0x1301739c0020417,0x2e738042602e7a80,0x3ad6c05ca70016b0,0x13196738000a02e,0x2ce70000b32ce700,0x4659ce000526,0x2b723c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_5 : LevelN true n32_T 6 n32_d6_5 := n32_g6 (decHints n32_P 54 [0xf3ba7ff71df3bb7f,0xd7d8af74fc7f771d,0x706af30e6b02e6b7,0x248b1b5948244482,0x4f07b80381df2462,0x84480b0b840b0b7]) (by decide +kernel)
def n32_d6_6 := decStates xRoots6 wBank 10 48 [0x3096b929c79ae0a7,0x1a951365f01a951b,0x118e700011118e70,0x45b8702317600032,0x18eb0ac4629c3711,0x804231f2000022,0x4e426ce9084e436c,0x9760109e489d610,0x3700850244f30e09,0x1d628122598a0489,0x1030912ec0000891,0x2a121ce00804489f,0x2bc001a42433c001,0x4000b61219e3b848,0x10ee0001a02c244a,0x1822122460000c1,0xeb00064090eb000,0x5c121d60015212,0x2439c00270243ac0,0x19eb6848578015d0,0x7502433c0007c24,0x3e12196238485780,0x3ac00120243ac000,0xa048758000e048,0x10cb0000d090cb00,0x758015d956388001,0x76134eb00011134,0x69d6000ec269d400,0x7544]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_6 : LevelN true n32_T 6 n32_d6_6 := n32_g6 (decHints n32_P 113 [0x16f91f1c8001b500,0xc7b581df91f1c9af,0x1c91f7b681df91f1,0x48b5522dc6dc1e7b,0xf6b49780dfdc54f4,0xa81df881df1c4471,0xb7d7b7b1c981df7b,0x6aaf0e7daaf667de,0x6b4bafb5f0467d6b,0x6b11b221a1a116ba,0x1e54baf554dc5550,0xdf3b141a11b1155a,0x55e1511df1b1511]) (by decide +kernel)
def n32_d6_7 := decStates xRoots6 wBank 10 48 [0x1134eb00004134eb,0x5600134269c60000,0xc04d2ac007584d3,0x9a6584a26956,0x14eb0000475ceb23,0x28829d60008e8,0x5053ac90005053ac,0x599e005785597800,0x988b33c0008c8,0x1166780005916678,0x70001922ccf00011,0x44599e000524599,0x2f88f1e6bd23c000,0x43919e133b05784b,0x3c0002c7233c0009,0x10e467800148e46,0x47223c251c88f000,0x41845f0d0391363c,0x5b8af2cca72f4a,0x176ae8ee012ba5b8,0x73e401764bb1a9d9,0x76015805e8020157,0x1ec0c404bb009012,0x6151f21bd824fa02,0x743608c2a3741c06,0x7f0544f86c0c8546,0xa52b3b4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_7 : LevelN true n32_T 6 n32_d6_7 := n32_g6 (decHints n32_P 84 [0x17da5fcafe9f6b6b,0x6b1091df3b13b151,0xb1bd142fbbbb042f,0xdf0ba0491df001b1,0xaf0ba391df1b0591,0x82e08af0291df40d,0xe0771df0240eaf0b,0xcb9f0cbabcb51e71,0xb3af0e42df7b7ba0,0xdf10bdc8442d01b3,0xc91dfb91dfd91]) (by decide +kernel)
def n32_d6_8 := decStates xRoots6 wBank 10 48 [0x5001352bc0b4d4bd,0x723536c5d8049a97,0x1541b39c010096f3,0x20d9a63b83657800,0x30441b48c0d04,0xd9d6000c80d9d60,0x40007c1b32c000b8,0x2036758002403675,0x6b0001c06ceb0ac0,0xce0d976000280d9,0x6ccb0000d06ccb,0x46000aa4e9ce3880,0x1a49d32c001549d3,0x2948000893a75800,0x89d3ac000082927,0x718000a13a758000,0x477b08af00058274,0x29dc55800011dc75,0x45c0bb001702bc2,0x267a80011826768,0x50b42304cf576823,0x7a1c8265e9de0997,0x3f05b04c9f300132,0x30265f00405826,0x18133f002018133f,0x1c018030267e0020,0x132f4010100604d,0x19ea00032099da78,0x30641]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_8 : LevelN true n32_T 6 n32_d6_8 := n32_g6 (decHints n32_P 111 [0x1df7ba01cb5106b2,0x1df825da1df825e9,0xf55aa1e5449444ab,0xf11a5aa1afaf4fa,0xf50bf825e22df21e,0x4455410d7fabc22d,0x1b55a1e54faf5554,0xe0f1a1b1b111b1b1,0x111e0f0780f1e0f1,0x1b1b9b1df8251e7f,0xff3f370df7666000,0x1a1d]) (by decide +kernel)
def n32_d6_9 := decStates xRoots6 wBank 10 48 [0x5128132f44c04cbd,0x3e0f8264f9680997,0x27c2104c9f180132,0x6579ca0993e06826,0x4cbb120132ec2b04,0x997b618265d8380,0x4132f4e204cbd0dc,0x60265e8380997aed,0x404cf919c132f5d,0x17233838099f20e0,0x100c0104cf907013,0x2ee97669802099f,0x608ceeb107f0,0x41199e00102119ce,0x1c00088233b4000d,0xd0aa73800348aa6,0x4000082915525000,0x20aa73800010aa73,0x6700004154e70004,0x22a9ce000282a9,0x523c000505538c00,0xe4f8616314e0058,0x39c02140ef3d421b,0x2248725e80008872,0x10393e400004393b,0x6017a06ab04f8020,0x124]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_9 : LevelN true n32_T 6 n32_d6_9 := n32_g6 (decHints n32_P 78 [0x5f11af103f12d03f,0x1a1df7a1df86586d,0xff3f16cb2d8a1df5,0xfcb7a1df2dcb370d,0x1e0f005018a1df03,0xf8126f25f7fb91df,0xd0df60fed0df291d,0x18f08f1f7fba1dfe,0x85580b0b85111e0f,0x511f6b7d20df8622,0xb1df869af4]) (by decide +kernel)
def n32_d6_10 := decStates xRoots6 wBank 10 48 [0x4300bd00004300ed,0x4c96002021807c81,0x18263b8000680b0,0x4738041484c76800,0x2c8098e70007309,0x1b04c67ae21315e0,0xaf002c9098cf000,0x314e2384c57bbc13,0x6d23802098ed1602,0x4961da00044131,0x73b4000052c3b400,0x5e0059447800013b,0x32c8f0015e2b55e1,0x286800088d267801,0x86933c00008291a,0x67800020d2678000,0x11a4cf000141a4,0x4996000b03498e00,0xf0c2cc23c000506,0x14e022625b800f01,0x51bc007848f00131,0x43b95e0d0ee57d9,0x10772bc441dcaf0,0x6030b64f8023b95e,0x216ccf0e05b27,0x20b6678922d93e0,0x116ccf000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_10 : LevelN true n32_T 6 n32_d6_10 := n32_g6 (decHints n32_P 77 [0xb26b84f1b5f52d6b,0xf6b01184f11eb156,0x10b6b2b1df6b6b62,0x1df4e175f3e1cc5c,0x1dfc91df2e10b1e0,0xdfdd0df7bdd0df7b,0xf17b1df111e0f5b1,0xb1e1e0f4b1df6b1d,0xb6b2e10b228510b0,0x90df391df85e7f26,0xdf81fcb1df8b1df3,0xcb1]) (by decide +kernel)
def n32_d6_11 := decStates xRoots6 wBank 10 48 [0x70c05b23c0c16c9f,0x2020b66d84a2d91,0x788bb0040216cdd0,0x45d802023c47c808,0x31022f5021fc04b3,0x5d80c35176810fa0,0xbb0486a2edbc1a8,0x58024c0d46dbc635,0x46a3ac981a89,0x35156060d45d8,0x173cbb004021a8f9,0x166e803678167a80,0x1e402ce7006d00,0x405a58003ca0599e,0x141a02d2a0002906,0x20d016950002,0x538004020680b4e0,0x5016940180083405,0x180b3b8000041,0x2700000203016960,0x302cbd004040180b,0x1673802498167c90,0x3602ccf000730,0x6059da0011a059da,0x34000880b3b40011,0x5a8165e8000a0167,0xb3a4011200b3e4,0x700076016770000a,0x5c02ce]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_11 : LevelN true n32_T 6 n32_d6_11 := n32_g6 (decHints n32_P 80 [0x128f1bf7777b11e2,0xdf7ba01cb502bf00,0xf1ea28fe91dfafb1,0xffb1df622dfa0c1d,0x722df000c1dfa1b,0xb7710175b2c1df70,0x35b7b5f3bf4c1df5,0x133bf0cb4c1df17,0xf1111f32c1df35b1,0x72180f4bf80f1180]) (by decide +kernel)
def n32_d6_12 := decStates xRoots6 wBank 10 48 [0x402d380085c02cfc,0x20101696002010d,0x4040080b4e0000,0x2015a27e000f315e,0x181a4a801b48bd00,0x100c0d270000020,0x1a2ec83068bb004,0x51d6000380d1d685,0x501a3ac0011c1,0x345d85600834758,0x72bc003c01a3b8b5,0x7600809699f4003c,0x4934b4db006d42,0x32e47700296936,0x1e82bd735c8b700,0xe198758006615e0,0x4cc2ec82330bb000,0x51dc00044451da00,0x888a3b0000888,0x14a950000a14a758,0x50a53a80005029,0xc770000880c7700,0x2f936018be0304f0,0x44fbd20317ce800c,0x18f924c062edb701,0x4f83e0313e008940,0x9f6e00627c60018,0x680c4f84203]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_12 : LevelN true n32_T 6 n32_d6_12 := n32_g6 (decHints n32_P 108 [0x13d1df35b94f3313,0x71f5132c1df033bf,0xc1dfcb6c1dfa7b32,0x38f6d5b8e1df2ea5,0x1017c1df412cb85f,0x5b64f5b375bac1df,0xf0e5b0077f61df5b,0x5b5bcc1df5b5bf64,0x1df5d0dfdc0df12f,0xc1df024f80f4bfec,0xf80f4b1dfa1f18fd,0xffc1df0070f70f80,0xdf76b5b620f61f24,0x4194f3d1df38f971,0x1df16d1df148f6bf,0x68558f687bf6cb7d,0x68f]) (by decide +kernel)
def n32_d6_13 := decStates xRoots6 wBank 10 48 [0x30ac062bc780189f,0x72031760083e031b,0x1800636c48018bb6,0x2031b60e00c5d802,0x18fa204062f80d00,0x772600317c009520,0x2e018be00162018,0x180c950021700c7d,0x210c064e0000044,0x270060a2031f8008,0x1018ee0040414406,0x7c00052031dc0003,0x5c018ee0e0062,0x31f4010d8031f4,0x7801270063e80c1b,0x4031dc1b80c5,0x45018ee124062f8,0x31dc00008031dc00,0x11c063b8001080,0xc771200080c770,0x609401018ee0c001,0x5c0600c5f19c0317,0x2d8063b800030063,0x477000b980c77000,0x16018ee0002d01,0x31dc00006031dc0,0xbe240062f8000cc,0x315c4800c571a803,0xc00]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_13 : LevelN true n32_T 6 n32_d6_13 := n32_g6 (decHints n32_P 77 [0xf5fa1a4f258bf6cb,0xdf0af7b18e1df2af,0x4f78f5cb459bf9e1,0x4f5b9bf1bf10e6b0,0x88fcb1df6d8b1dfa,0xb1df6dba1df98f5b,0xbf76b5b6ba4f6b15,0x5b61f36ba61df6d9,0xd55fb4fb8f88fa8f,0x7bf0e6b333161df6,0x2df6d68f6d58f26d,0xdf8c0df6b6d8bf56,0xe81]) (by decide +kernel)
def n32_d6_14 := decStates xRoots6 wBank 10 48 [0x4000063b825018ae,0xc770a80000c7706,0x23800018ee350000,0x2031f400892031f4,0x28041a0063e80411,0x3254000020200c9,0x10192a00003004,0x60021c00c7e0a800,0x6c019380085c018f,0x42e80c7e002010,0x64e000004020192c,0x403270008080100,0x10192c00c010,0x2678008d02273868,0x402044d70003604,0x8a4606804089ae1,0xb1044eb00003110,0x99e001b4089ce00,0x210101135c0007c1,0x226b81a020226b8,0x703401044d708401,0x899e3c002089a,0x31c710001133c8c0,0xa4822738004a022,0x44c73a421044d700,0x1e6089ce000420,0x41131cbe0341135c,0x18000a0227580006,0x10452303401044d,0x20102298800018,0x23b800088113b403,0x2011547e0000115,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_14 : LevelN true n32_T 6 n32_d6_14 := n32_g6 (decHints n32_P 124 [0x3f8d1dfcaf5b6bcc,0x5d1df6b06d0e1dfe,0xdf6b6d1e1df2b1df,0xdf25f9d1dfcaf2b1,0xbf48f2b73226d2e1,0xf3abf88fb8f004f9,0xa8f5b78f2b5b5b6a,0x6896890e22df115b,0x8d8f8c8f36f9f1df,0x65866222dfcb4e8f,0x65866881df461e86,0x691f886340df0886,0xffaff8f88668a586,0x5aac4fcb1e5bafc8,0xf44c5ff8f99f1df5,0x2df9f1df2cf8f9c5,0x6b36f0d5]) (by decide +kernel)
def n32_d6_15 := decStates xRoots6 wBank 10 48 [0x1190eb00044190eb,0x5c00804321f20000,0x10643e800010643,0x45f000009d477002,0x7001010ea3e80c3a,0x1709e67802011d47,0x4f2bd0b13caf07c,0x7956580042799e49,0x67000b11d8eb2084,0x3b19e001343b1,0x6398002c4763a88c,0x18000ec670004d0e,0x4d8be00014754eb2,0x69b0fc0626c5f002,0x589b6e87f006d52e,0x3a17a002e8578396,0x10c26c2b4308f009,0x41505f1516b97c0e,0x592a0be1b0a82fad,0xf511e061505f5,0x6011752ec005d4af,0x7c1b1f84b804f497,0x741f398dd00ada2,0x2f59760203e731bc,0x28123e42e7acbe11,0x3c0244f8022]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_15 : LevelN true n32_T 6 n32_d6_15 := n32_g6 (decHints n32_P 92 [0xb6bbf1df151cf1df,0xeb50fef1dfeb6b35,0x4e0fe0fbce0f411,0xe11b221115b000b2,0x9b0b37b1e11b1151,0xb4fd1b48bbcbc95f,0xbcbabcb54bc1b1bc,0xb102dfa377302e10,0xfbbf1cab41cb514c,0xf0b50bc5fcb654cb,0xdb]) (by decide +kernel)
def n32_d6_16 := decStates xRoots6 wBank 10 48 [0x7048bb0041f048db,0x247d01a008246d9c,0x3e930048be004a90,0x2218249500217024,0x40210c124e00000,0x7d0000a052092540,0x42048ee0049c048,0x11dc00044091dc00,0x6e338122f8000501,0x1a80917c00066091,0x4048ea35000048ee,0x1802092540002,0x4e054000010492a0,0x4092700080436024,0x22048ec00c0100,0x3f86800002092580,0x6db2ec017b0bb7b0,0x31065b8004195e00,0x3320cb700c832dc1,0x2419e6021065d8,0x6204e7008832f403,0x7200002549d60016,0x2edc11fc01008a93,0x600002499d621126,0x40224cf9030932e,0x1719e00088171d60,0xebb702e2bc0007c,0x804171f20000217,0x1ed2bc0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_16 : LevelN true n32_T 6 n32_d6_16 := n32_g6 (decHints n32_P 128 [0xfb12dfa1cb5aab1a,0x54561df212df0067,0xfebf457b842dfcb5,0xf402dffb1df16509,0x512df08f612df705,0xccf9f42fbc16b1df,0x71f11f95f20797f7,0xdfe9f802df42fdbf,0x2df35ffbfe9f902,0xe80f61f0e80f42ff,0xf0cf80f80f502df0,0xfbccbfd51df1cf05,0xf912df80f702df09,0x77720f7775b777eb,0xfa1f7713f763f97f,0x337b10b9b337602d,0x2dfcb3e8f3d8fcb3,0xdf7b03562dfc4f22,0xd1df35c1df94f4c1,0x11e0f87f6c1df3]) (by decide +kernel)
def n32_d6_17 := decStates xRoots6 wBank 10 48 [0x30ac6b2bc422fcbd,0x760e0d65d8903597,0x40210d29005e32,0x24c13600dba5d800,0x10513e467144bd00,0x3b1f2062ec5e8380,0x4cf031642ec01011,0x1b40c9ce0006c0c,0x1935c210101935c0,0x4a0326381a020,0x1064c73a421064d7,0xe5f01a0c9ae0004,0x88193b400034193,0x47680000bdc76800,0x3449128bd000020e,0x20947c800008947,0xe903001128f9004,0x85a1da0000225,0xc2d0bd19cb42f40,0x1687c904021687c8,0x719c1c2d0f900404,0x6c1499e000e6149c,0x5800829494000,0x2768000a00414a52,0x27bced000220a,0x709da00004f81da0,0x400004e13b400008,0x6b7e4f800012d676,0x86de27c0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_17 : LevelN true n32_T 6 n32_d6_17 := n32_g6 (decHints n32_P 151 [0x2df002d44190df4b,0xa622df27f2bf3c72,0xba10e2daa1c1c4e,0x2df1bab1df1b00bf,0xdf1a1df5c32dfab3,0x32df52e866888232,0xf4d20df8042df88f,0x52e8668882cf981d,0x40df340df88142df,0x1f80b1df5242df83,0xaa88866888632df9,0xdf1e588342df5888,0xdf57bae7f1b0062,0xcbf119f3cf1b1f0c,0x103f1e1411e0f48f,0xba7b80c22df242d1,0x4f4cfda1df40d7f0,0xf4cfd91df1252df8,0xc0df7b1df652dff7,0xf7ba26f40262dfc,0x942df852df5d1df8,0x6868]) (by decide +kernel)
def n32_d6_18 := decStates xRoots6 wBank 10 48 [0x77c9f12dc00b7ca7,0x6e0b17a5bbe65e95,0x1fc672f4bb00cbd2,0x21c13e0f8704fb80,0x343827ee00e09f08,0x70870578561c15e0,0x5340e0bb070382ee,0x28e653800010e673,0x681ccb31e47329c2,0x7f11e011fc4f8,0xb88ab000045c4eb,0x8fa1d6005c64780,0xd8cf0dc3627c000,0x44784a1b11e00004,0x588f3543623c790d,0x1b1362406c4d8561,0x1f52bc1c0d89b1a0,0x5800bb95f720fe00,0x2f002e52bc015dcb,0x176240b85d8562e1,0x32bc00b98af0705c,0x58758cefb1760021,0x3ac01b9cbb0000c1,0x938]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_18 : LevelN true n32_T 6 n32_d6_18 := n32_g6 (decHints n32_P 102 [0xb7d0a1df58221122,0xa22df781df16b1c,0xdfb42df60b22df1b,0x685d9f6cb681c42,0x1e71b5001b50006f,0x480b0b84487af475,0x1b41b0b1b1b1e084,0xbb40df1b3e05af00,0x2df1b1b48b3c41b1,0x1240bfcb3c1e74e2,0xf5ba91dfbc662510,0x13a]) (by decide +kernel)
def n32_d6_19 := decStates xRoots6 wBank 10 48 [0x70ac5d2bc007dcaf,0x2e0e0ba5dbf02e95,0x85035c21008503,0x4b81a010a06b960,0x3c0030c5039cb014,0x578009b95e005d05,0x4af5a4372bd795e0,0x39ce1086e4bdd21b,0x610583739c000583,0x61b9ce0686e4b8,0x12bc6100c3739c00,0x24578006695e003f,0x27c003fc0239c002,0x6002000119eda804,0x6c023ac007e8023a,0x678000f80467800f,0x21008cf00094008,0x119e001600119e00,0x40000233c000340,0x4578e20000467a,0x4008e7184022bd79,0x4e001e2011ce003f,0x580239c00160023,0x4738007000473932,0xa6008eb2640300,0x11d600038011d60,0xeb001382bc00050,0x283a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_19 : LevelN true n32_T 6 n32_d6_19 := n32_g6 (decHints n32_P 95 [0x832df6252c4252c4,0x32df932df6f42df6,0x32dfaafb9f0e50f1,0xcf88556b26b26b21,0x8142df8532df6682,0xf8855532df22cf28,0xbd340df99668632d,0xdf288342df8732df,0x19f622f732df2632,0xf0450ff71df44af0,0xf6132df686877fa7,0xfeb184fa52df685c,0xb1932dfb52df832d,0xeafa]) (by decide +kernel)
def n32_d6_20 := decStates xRoots6 wBank 10 48 [0x7c4432c25ba8ab,0x875800240887580,0x14110eb0001c1,0x221960001a22196,0x2c00268b138c7100,0x4600058996129625,0x1063ac0011d063ac,0x592000a0c758000a,0x1f1249f2f001418e,0x1a2493e108924f8,0x70ac492beeb1249f,0x5a47800fe91f760f,0x33c000101f33c00b,0x60603e4f8000083e,0x3c2507c8f0c01f23,0x479aa0f91eff03e4,0xaf001ff2bc00750,0x495e005de5780177,0x433c00428af0013,0x4d00873800300,0x1010cf00094010cf,0x1e0001a0219e0004,0x433c00394043,0x579180000867a08,0x10e7184042bd6c01,0x1582c021ce000b00,0x2b00c0439c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_20 : LevelN true n32_T 6 n32_d6_20 := n32_g6 (decHints n32_P 131 [0x1c52dfa11a1b1b00,0x1df2d52df1aa5aa1,0x591df8251062df49,0xfab381df51262df0,0x5362df4554c8f5da,0x11a7b555a551e42e,0x1b10e1b11462df1b,0x1b0051e11b1b7f1b,0x1df57510711b17b1,0x558550b0b8555728,0xdfad2e10b850b0b5,0xb2e10b2e10b1a6d1,0x1cc10b110b2e10,0xc32dfb32df360]) (by decide +kernel)
def n32_d6_21 := decStates xRoots6 wBank 10 48 [0x70306027c0041caf,0x42008846b8003011,0x108d703401108d70,0x4579202115e3c002,0x8e71e04225cbc10,0x578017815e000662,0x4af000eb2bc004e8,0x695e005e45780178,0x2bc25234afbcc8,0x38578017a15e004,0x5070af0c01c2be01,0x4115e005ea5784,0x11caf6f80011ccf0,0x2395e2a08e57868,0x58af000d911ce735,0x1115e002c0578017,0x1433c30050af094,0x78002c028739d000,0x2f002f82bc00bdca,0x15e4840457800819,0x70009a004e72f202,0x280099e002be009c,0x33c000840133c002,0x3c0026780006802,0x4cf41000004cf00,0x460000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_21 : LevelN true n32_T 6 n32_d6_21 := n32_g6 (decHints n32_P 144 [0x1dfab16a6462e10b,0xbe32dfd61dfab1c6,0x51ccb59664d32dfc,0xbbb052d32dfc9f5,0x10bbb26100bbb313,0x5200bbb20200bbb6,0xaba842f6430bbb20,0xfa5f5a5f0b8442df,0x42df254eb29f061d,0xbb26103250eb38b4,0xfa42f0311162f30b,0xbbb65123434fd0d,0xd1dfbd0df61b60f3,0xfeb0df9d1dffbf18,0xfed6858fdd68ad1d,0xd32df8bfdbf68468,0xdf9d0dfa9f3c0df6,0xe1]) (by decide +kernel)
def n32_d6_22 := decStates xRoots6 wBank 10 48 [0x4cf1c400004cf,0x2738c20095e9700,0xd9004e7000580,0x6005f2578010195e,0x3c00becaf002fa2b,0x3fc0b0216e0016a5,0x433338b77707fbf0,0x30fe001da57dfa3f,0x6119caf000672be0,0x1600613e108184f8,0x73940c27c0d0309f,0x5f7f0184f8f00613,0x29c99030af0ac0c2,0x46384a4d14e185fe,0x300250cf2300026,0x12c0e5784b0391e0,0x400c088f0c30123c,0x1842478007484267,0x250848f0c02123f0,0x60a0693e00608478,0x3034cf000be034cf,0x1a47e0c0693e0027,0x348f0c00d23f070,0x9d97c4f84a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_22 : LevelN true n32_T 6 n32_d6_22 := n32_g6 (decHints n32_P 161 [0x2df1b1e1df3d0df,0xf2551a4ffd2e1dff,0x3dcb4f29f98ffd0d,0xd6365b30360cc3eb,0x160e32dfcbf2f7d2,0xcb6cb6cb68650f68,0x11b150f512251226,0xe50b6eb0df56851e,0xb0b82e50b6eb0df2,0xb6dd5a81df485580,0xb6dd2e50b6dd2e50,0xb5558550b0b82e50,0xdf886481df8850b0,0x68b81df868586681,0x5550b0b3e50b6ed5,0xb6ed555a4e50b6ed,0x40df57b55b0f4e50,0x51]) (by decide +kernel)
def n32_d6_23 := decStates xRoots6 wBank 10 48 [0x7c243023f080c08f,0x4a47ad2378e21811,0x948f2302523f0a0,0x20011f8600047e16,0x3c0023f0e0008fc3,0x37be637a5c0011f8,0x4253c4a75e46fc40,0x38618914e0062253,0x34160a73a000160c,0xc20b14e15842438,0x70ac0d21c25c4ca7,0x2410758c20194,0x298eb00004298eb0,0x600002531d600628,0x40a62ac0080ca63a,0x248da5d84b8a9561,0x4da3ac000106d3ac,0x49760625e5d80000,0x5b0040407cdb0704,0x20f996060020f9,0x4114db120452ec00,0x7600002241d63000,0x2ec044e4bb030482,0x6008c0021b602214,0x4e8042e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_23 : LevelN true n32_T 6 n32_d6_23 := n32_g6 (decHints n32_P 206 [0xb11e21e10b10b122,0xb2e10b10b1e10b10,0x2210b2e10b0b3e10,0xb11225ab111b1b11,0x111b1b11225ab1b1,0xdf11eb68522005ab,0x6e1e0f111e0f1252,0x8b457fb32df45995,0x42df888bf6f042df,0xb41c45e845958881,0xdf8511dc51e25e88,0x32df459950088142,0xb15f242df8b4e5fc,0x45995888342df888,0x551b522de88b5959,0xb88342df851e1b22,0xdf21fcf4c0df6b6,0xb0df36b1e2139f4c,0xf1af11af6b2d6b6f,0x1a11e0f2af67f177,0xf36b22113a1df21e,0x1d5]) (by decide +kernel)
def n32_d6_24 := decStates xRoots6 wBank 10 48 [0x70043aceb010bb,0xe021d6410085d80,0x3ac00088043ac001,0x2008086d8000a008,0x10db03401010db08,0x3c002021b6728020,0x4042ec2b004043ac,0x11a6000298b1d65a,0x30044248c0d0044,0x1d600002739d6000,0x41c3ac0007200,0x4e0e1d7030385d80,0x70ab0301c2ec001,0x20e1561803855c02,0x5c1c2ad3c070ab09,0x104558ce411778,0x4473ac00050473ac,0x580000994758a800,0x51bd3ac00328a,0x287580000828758,0x3001d6050eb00318,0x5000028658600a15,0x40cab00058050e33,0x4009e6e98025d800,0x4bbc64012ec0333,0x6d81a060026d8ce0,0xd004db2f80d004,0x1a009978d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_24 : LevelN true n32_T 6 n32_d6_24 := n32_g6 (decHints n32_P 168 [0xdf531110303f3f3f,0xab311558a1df57a1,0x42dfcb8cf97cf6cf,0xcb559c5f4455c5f5,0x2df542dfa55cbaaa,0x8251062df661df21,0x3f12d19bfbc461df,0xfbc1bc03f17e22df,0xf80f11411e0f7c1d,0xb99f51262df61f70,0x7ffc0dfb8f361dfa,0xf1552dff51dfecf4,0x1dfa111e08c1df47,0x88f80f007f51cfe5,0xf161f80f180f61f,0x1f512df1652df118,0x612df14cf2e1e0fa,0x852df2e1e0fdc1df,0x1b11e0f0d1dfd4f1,0x5cb7a1df1108cf11,0x40df7ba59af642df,0x8f504f09f55cf5a6,0x1e5542df1e54554f,0x55a]) (by decide +kernel)
def n32_d6_25 := decStates xRoots6 wBank 10 48 [0x2824ed1c400004cb,0x5a00005051da0000,0x51a3b4000093d3,0xbd1f2062f45e800,0x7403004383e40101,0x80436252012165,0xb3374502ccbd000,0x4802011667c83e01,0x2b174ad00402270f,0x382e972fc0ba568,0x73e4030040214131,0x20119a7c8020126,0x4922f401334b90,0xb68047680249172,0x8dd0020b008ed00,0x5ea140117a0083e0,0x400234023b4eb008,0x8e011da410045e,0x23b400088023b40,0x42008046e8000a0,0x1008dd2c001008dd,0x5a3c002011ba0680,0x4023b42b004023,0x2011ba5a8045e932,0x64014bc023e53b03,0x240047c8020f8046,0x4030044200931004,0x60047c802738047c,0x82008b90041]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_25 : LevelN true n32_T 6 n32_d6_25 := n32_g6 (decHints n32_P 117 [0x1aabf912df1a52df,0x1c0df36b6b1e11b1,0xb1bfd16bd9fcb6b0,0xb0fb0f0e1b2c4fd1,0xe1b2c4fd1b1bfd4,0x7b7b40ebc4b0fb0f,0x2c914bf42dfb52df,0xf1141144df1df22f,0x144ef1df19f6bfbb,0xc7f080f443bcaa01,0x2df1b1b91b1b2e43,0xf5fb12df1190b3b5,0xcf3d2c11aa9cf77f,0x4bcbc1144761df07,0x114]) (by decide +kernel)
def n32_d6_26 := decStates xRoots6 wBank 10 29 [0x1008f900014008e9,0x5206802011b29a00,0x92900003004024,0x112b2768a800002,0x1ced0002211ced00,0x2b01da1a0022,0x4222b400c6c223b4,0x225200044021d212,0x1d208b90d0000040,0x447480001844748,0x60d000050e915000,0x186797c00002679d,0x33cfc0040433cfa0,0x40203e171bc00804,0x102e3b8600102e37,0x7d0082285c7d0000,0x4022fcfc004040b8,0x10d67706e3597c00,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_26 : LevelN true n32_T 6 n32_d6_26 := n32_g6 (decHints n32_P 157 [0x70f80fec1df80f11,0xdf978febf559bc11,0xf42df4449f5cf9f1,0x2f17f93d997cf559,0xdfa52df80f3b5cf2,0x961df1be52df0062,0x262dfdc0df077ba,0x1df0dca8f7badcf4,0xc1df71b7c7f05b5f,0xb0f1b111b511b009,0x751700ac1df700,0x202df14107d0dfa7,0x36f55bf63f115114,0xdf5e52df00cf1df5,0xa511a51b1b001f52,0xcc1df13f55362df,0xdfa100511162df2e,0x70ffc1df0cf11462,0x35e1cc0df1cc0df1,0x6b06b16b116b5b]) (by decide +kernel)
def n32_d6 : List (List Nat) := ((((n32_d6_0 ++ (n32_d6_1 ++ n32_d6_2)) ++ (n32_d6_3 ++ (n32_d6_4 ++ n32_d6_5))) ++ ((n32_d6_6 ++ (n32_d6_7 ++ n32_d6_8)) ++ ((n32_d6_9 ++ n32_d6_10) ++ (n32_d6_11 ++ n32_d6_12)))) ++ (((n32_d6_13 ++ (n32_d6_14 ++ n32_d6_15)) ++ ((n32_d6_16 ++ n32_d6_17) ++ (n32_d6_18 ++ n32_d6_19))) ++ ((n32_d6_20 ++ (n32_d6_21 ++ n32_d6_22)) ++ ((n32_d6_23 ++ n32_d6_24) ++ (n32_d6_25 ++ n32_d6_26)))))
theorem n32_l6 : LevelN true n32_T 6 n32_d6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n32_l6_0 (LevelN_append n32_l6_1 n32_l6_2)) (LevelN_append n32_l6_3 (LevelN_append n32_l6_4 n32_l6_5))) (LevelN_append (LevelN_append n32_l6_6 (LevelN_append n32_l6_7 n32_l6_8)) (LevelN_append (LevelN_append n32_l6_9 n32_l6_10) (LevelN_append n32_l6_11 n32_l6_12)))) (LevelN_append (LevelN_append (LevelN_append n32_l6_13 (LevelN_append n32_l6_14 n32_l6_15)) (LevelN_append (LevelN_append n32_l6_16 n32_l6_17) (LevelN_append n32_l6_18 n32_l6_19))) (LevelN_append (LevelN_append n32_l6_20 (LevelN_append n32_l6_21 n32_l6_22)) (LevelN_append (LevelN_append n32_l6_23 n32_l6_24) (LevelN_append n32_l6_25 n32_l6_26)))))
def n32_x6 := toC16 n32_d6
set_option maxHeartbeats 0 in
theorem n32_len6 : 1277 = n32_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n32_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 1277) (nx := n32_x6) hs n32_cfg n32_l6 n32_len6 rfl
def n32_d7_0 := decStates xRoots6 wBank 10 48 [0x40533b400c70af,0x4c299da130a65780,0x3bc00044533bc000,0x148a676800a58a6,0x4cef0000214cef00,0x2299de000082,0x114ced0d0532bc,0x21d600296299dc00,0x44a43bc00090a,0x1487580001148778,0x7000013f4ef00001,0x2f936738007e95,0x26cef0000226cef0,0x6000024d9de00008,0xc9b39c000589b39,0xf15e0063a578000,0x7202bc79c7caf003,0x2e44578619095e3c,0x30c90af097232bc2,0x14e217e06a524f8,0x7019612fc215689f,0x4e161ee008ac161e,0xb0f70282c2fc230,0x60102e161ee1502e,0x4c2c2fc0005c2c39,0x161ce02046161ee0,0xbf0182c2fc0008c,0x7016]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_0 : LevelN true n32_T 7 n32_d7_0 := n32_g7 (decHints n32_P 795 [0x26621b11141f41f1,0xb2a5df0b10ebb1e1,0xf0ff0f110003e15,0x2e15b3e11b111011,0xcccc15118d1c33df,0x8d1d33df11134f11,0x62f162f111b1118d,0x1e0f5ccd260c2662,0xf116b1cccdcd1cc,0x52f5c5e1e3f1b11e,0x701dfcc134fe0f6b,0x44f5b019d001b5df,0x17f59f655df1001f,0xb5ccc15115c11b11,0x1f01f1b6e11b1cc6,0x1b1b036df1b01010,0x15b5b15ff6f1b44f,0xc1b1bb0f1b111b51,0x13b11b1cd116b5cc,0xf1ccab1ab15c1515,0xa2df1b02e11bcce0,0x510501df501df04,0x268c2062e011a010,0x2a4df9f5df701df,0xe1fe1f0f2f41f09d,0x57e5df6e5df01000,0x25f35f1f2fa0100,0xf72f1001b9d1e11e,0xd9d137f111b00f27,0x12662011b0100cc9,0x21b1e15b0bbbbb11,0x22212ebeb2681df6,0x5f86662261b61226,0x4dfaf5df101df224,0xdf305df73f2eb21a,0x2b5df49f4dfec3f4,0xdf4135df4d02eb00,0x555df2d65df204b5,0x507f2c0df665df1d,0x5df622212ebeb226,0x5f8661dc63e2628a,0x20022052ebeb2665,0x22561b51e2a82626,0xbeb16665f8660e1b,0x62662011b0122cce,0x166111eb0bbbbb16,0x201222101e1ebeb,0x2e1eb0bbbbb16620,0x311641df7136611b,0x1ab11151511b2e13,0x2c0df311b1e100ab,0xb111511b11b2e131,0x15111b1b1122ab1a,0x11b0113159f35ab,0x1b5b17b1a1115151,0x51511b2e131732e1,0x11b1e100ab1ab111,0x5df1b3e1312c0df3,0x1e151805df1b117b,0x22c95dfab1151fab,0x1435ab15111b1b11,0x116b5df1b101e13,0x95df7b11aa1e1510,0x5ab15111b1b11228,0x7b85ed6a4df50b0b,0xbed88ed6668b887b,0x1e0b495df0bed0b0,0xbed0b0bed0bed8b,0xf21e0b8b9af7bb5f,0x1df6142dff1f642d,0x48dd7a4df80b0be5,0xd88dd6668b847b7b,0xbc85df0bdd0b0bd,0xdd0b0bdd0bdd8b1e,0xdf20b0b8b161df0b,0xbf361df461df62c3,0x18d1df6fcf6542c1,0xf3b542df95f03b62,0x61df40d2dc0c561d,0x61b00226d52df265,0x13df228242622468,0xfa43df26943df2d0,0x212256261226213d,0x2b0c3df2c32b6228,0x6c661df26]) (by decide +kernel)
def n32_d7_1 := decStates xRoots6 wBank 10 48 [0x10b0bf000020b0ef,0x5877800020587789,0x39c0c0b0bf000010,0x618058578005b058,0x4040b0fb0942c2b,0x1295e00804161fa0,0x892fc38718bf003,0x49ee0102e449ee05,0x7729c892dc0229c8,0x4449de01022449,0x2224fd030892fc00,0x56008b40f1f60080,0x181e3ec000901e3,0x4778020903c7d802,0x6c25078af0000207,0x83c758180083c7,0xb700402078f9000,0x71f60627c5f9829f,0x77168592fc010113,0xac2c96e008ac2c9,0x7048592fc06164bf,0x182c97e000022c9d,0x164fd00404164fb0,0x457818e417e00804,0x7caf097272bc30c9,0x73800088be7384c2,0x217cef0001917c,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_1 : LevelN true n32_T 7 n32_d7_1 := n32_g7 (decHints n32_P 551 [0x76b15df078b5df6c,0x1076835df609b5df,0xf265661dffc345df,0xdf26226a64df475d,0x38262252122618a5,0xa2e15101401131fc,0x5ab11455111227b1,0x1511b1dc11131fc3,0xdc5511122ab1ab2e,0xb3b17c5df115ab11,0x1dc0223cc5c39fc4,0xbbbbb16cc5c61e20,0x61df6211221dc220,0xc63b642df203b67,0x9b2dfc9f40c42c9f,0x55ab2df0c96f9f52,0xcebeb0ca61df90c,0xc6f9f20c961df8b,0xc93b0c62c961df62,0x53be81df391df9f,0x150100582df1b0,0x1c3dfcb2e02251ba,0x4dfc61dfd61df05b,0x5b0944dfb44df026,0x6cff61df7ba05db5,0x605df0094dfbf5df,0x5131b7354f2e4df0,0x1b1b111b50e1b11b,0xb51e1b500b0f1bab,0xb64df70f5df1b1,0x54fa001507d5df01,0x1b1b1e0c61df6cf5,0x6df3b3bc64df5522,0xe3b93b526df3ba0,0xfd61dff61df55b3d,0x48f8c73b3b003b54,0x91df577cb7778c74,0xdb465420c1dfeb55,0x8b551e4224b9f3bf,0x2c3df232b6457f8b,0x4df36db3e5fdb62b,0x8bc5feb5db6543c4,0x7f65e5f64f21064f,0x2944b3b515375df5,0x5401551300397f6,0x985df7b55aa1e511,0x5155511eb6db0df5,0x5dc1b155138d8d31,0xdf5551fab1e5111b,0xb6db0df5785df885,0x8d2121215155511e,0x125522551115518d,0x32261174f558af21,0x226104df6bf3df32,0x2621262a04df8666,0xa4df2674f871df1e,0xf8666226684df618,0x22261e2971df984d,0xdf6b5c2111e206f1,0x5628af5f4dfec1e4,2]) (by decide +kernel)
def n32_d7_2 := decStates xRoots6 wBank 10 48 [0x117cef0000417cef,0x5c738682f95e0000,0x2fc001b8a70d0001,0x47d8ac2d17e06392,0x406168fe0041016,0x218b47d80c2d17c0,0x45a2fc42168bf004,0x617e018022d1f619,0x282fc1c830bb0720,0x1f6008162b1fa46e,0x7018562fc0106856,0x8ac778242b17,0x158bf0b401158f70,0x47e802020ac7d818,0x7c01340bf0040215,0x77800120c4779a03,0x1188ef00026188,0x91e4f8003115e00,0x1b148fb028522fc0,0xa45e8262917e020,0x6148fb018522fc13,0x5e30008291be0080,0x30522fc00010523,0x228a47d8002915e,0x48fe00404148fb01,0x5f9739497e0205c2,0xd2ca8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_2 : LevelN true n32_T 7 n32_d7_2 := n32_g7 (decHints n32_P 543 [0xf5dfd25df4d76b02,0x5df60ab5dff84dfc,0xf265df1d245df607,0xc5c62dc771dfdb0d,0xf0df871df2e51e15,0xe522521e5115dc5f,0x1df14af1acf21511,0xb11a7f11b4e11bf7,0x1481df8b1115af11,0xacf102fe6124fab1,0xad0dfc7f1b1ad0df,0xf18babab8b0eeb1b,0xb8b1ab2e11b1281d,0x18b8b1bab1b1b111,0x5dfdf5dfa36df1ab,0x4234397f27d2d6bb,0xd2f3091df2c91df2,0xdfd24dfbaf30139f,0x8d3dfe2fde3df3f3,0xf2bf24dfda3df2b3,0x3df2b3d3df2bcc3d,0xe74df2b2b6e3df4e,0xdf375df981df013b,0xdb6881dfbdbc2e35,0x1fa81df3eb5db363,0xb5ff5dfbdaaf71f1,0xcafbcb81df05db5d,0xcbc2c32b45df8c8c,0x528cbc1bc5b4df1b,0x22bc1dd5df1bc225,0xbcbc2c0ebc1c88bc,0x745df3b3b91f91f,0xdfa91df5e83dfcb3,0xaf42134df3af4b93,0x2d91df2494d64dfd,0x6542b936dfeaf1c8,0x1df65457f2dafeaf,0xd2b2632ba36df4b9,0x2b542bb36df427d2,0x654492b42bc36df9,0x6b23325544322354,0x903f0b9b9b0b6b11,0xe54445454d5f4f3f,0xbc82df183f011c41,0x33df1b82f8d011b1,0xf08f111b2b0111b4,0xb21f337ff7f1ba1d,0x62111b1b3308f0e6,0xbbbbb0b72ff7f26,0xf20f18f26f3cf84f,0xa1df11551b1b1120,0x80b80b7b7b8a1dfd,0xb7c1df2c1df8c1df,0x881df6c1df4c1df7,0x7bcb0e7b5c1df4bf,0x28b8b20e7bdbcb3e,0xdff1f8cf7327b7b2,0xf17ba3bd53df1d32,0xf5bf1cf2dfbd063d,0x7cc1df263df7dc1d,0xc1dfbd2d2d7ac1df,0xb3df6d74c3df3779,0xf2b5c3df0ec1df14,0xc1df0d1df5b1db3d,0x935df1c5dfe36dff,0xb2bf36df9c1df14d,0x3d37715bb25df4d2,0x622b111fb17935df,0xb10ebb116b116b26,0x6df2e10e5ba35df0,0xf11c5df531df3704,0xfd1f37146df1ac1d,0x46df7315bf16c5d,0x2bcc1df11e36df3d,0x713b3b711c82b]) (by decide +kernel)
def n32_d7_3 := decStates xRoots6 wBank 10 48 [0x406cc13ec04cacbf,0x8609de099825f80,0x304fb030c12fc000,0x23f808b297e00808,0x220d2ec68834bf59,0x804e7d8919617e3,0x4fb07c1009cdf05c,0x7020139fc0082013,0x3909cbf118272ec2,0xc139fc2d84e4f8,0x409cbe018272f801,0x4e7b82c0c84e7b8c,0x2fc4a09cbf00c190,0x65f83e1393e7104e,0x1c9f0842727c1c09,0x139761584e5781a1,0x4be00c0109cfb070,0x8fe409a25f85c13,0x7f1172d2fdcc1fcd,0x15e00048b31de990,0x3f40a040bf00166,0xb820778040502,0x40ef00817040fd0,0x200048081d600048,0x6c103ac0229c103f,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_3 : LevelN true n32_T 7 n32_d7_3 := n32_g7 (decHints n32_P 743 [0x4f53df71712b602b,0xd4103df2d2d538f5,0xdf284dfdf5df7265,0xf5df4427d42623c5,0xc5df3d5df5384dfe,0x471f64c5df49ccb5,0x116b26624cb12214,0x4f71f40b9b9b0b6b,0x9c9c37277654cb49,0xf1170f775519913,0x7993e9ccbababcb7,0x824dbdbcb9cb9575,0x32df11c457d2c11c,0xe1dfa115f1df1adc,0x1139f1d2fa8bfad0,0xe1df3d31118bf301,0xfe62df4471f66640,0x1f44471f71f66471,0x1df471f71f447b47,0xc611f52c3534447d,0x17b7b0b880b0eb52,0x528c81f181f353df,0x27b1953df181f225,0xb81f7b7b81f0e7b2,0x2be2f2e0df3f3df7,0x3dfea3df2b39d3df,0xe3df5b2b5b2b2bcc,0x5d6645d44335b5b7,0x1df212ba4df44334,0xf9d1df7d1df58f8d,0xd1dfa68f0252ca4d,0xeb1b1f113ea4df3a,0x2c3252523537bfbc,0xad1adfa4df1aaa7b,0xb1c55ad0b7b7b0ba,0xa0b0ba1125df1ad0,0xca7baa8bfaadaaad,0x2c45df238c38caa1,0xd5dd0b4df5442c34,0xb7b0b88dd666484d,0xb45d85df5dd0b0b7,0xdf4dddd444dd40b0,0x2b4df51e47b449d1,0xb88ed666484ed5ed,0x95df5ed0b0b7b7b0,0xded444ed40b0b455,0x7b1e4ad1df4a9f4e,0x3b4df11b1b44a444,0xf1fd225528cfd1fd,0xb8b888b22fd14a5d,0xf58ffdfd1bfdfd1,0x90f91f91f90f68f9,0xc21bc5b4df14491f,0xbc2255222bcbc8cb,0xc88bc22bc1ed5df1,0xf7b7bbcbc2c0ebc1,0xbf05db5db555ff5d,0xb11544df5ba9fbc7,0xdf498f0333bfb3bf,0x3498f133136631e1,0xb9b9b0b6b116b366,0xe4b4f42e1df4a4f0,0x30440233236631c3,0xb9b9b0b6b116b366,0x1c1c444fcf41efc0,0x2553443322392654,0xb9b9b0b6b116b233,0x3f8e1df2af9e1df0,0x2df21f91f91f3e59,0xfa982df882dfdc09,0x11136b6b311bb82d,0xe12216661231f31f,0xb8f525df0b10ebb1,0xdff1fd2f3111e0f1,0x26620d2f7303bc32,0x1f11b1044141c826,0x1ba82dfa982df1b2,0x682df11a0f1b1001,0x1bd82dfab5e15001,0x2df11001ecf00111,0xfb63df0157b2dfeb,0xd2dfa3e150012d2d,0x1e01000103]) (by decide +kernel)
def n32_d7_4 := decStates xRoots6 wBank 10 48 [0x504c102f413040bf,0x16081da02016081f,0x40fb018102fc000,0x200022081de0080c,0x18103f802044103f,0x77802090207d8087,0x2e040fd0002e040,0x1020778700817e01,0x3f00044040eb0000,0x80f8206f892081,0x40bf0001f040cf,0x8081de5c8205f89,0x2fc00004103bc000,0x578600815e06020,0x40af7f8102bc2504,0x7d802020207d9aa0,0x1040eb03001040,0x18207e8700817a00,0x103f4b3040bd008b,0x1ba5d0205e804280,0x4008103f41f00810,0x207e802010207e80,0x2040ed030020,0x81da00804081f2,0x3c040b8103f83400,0x578008415a002105,0xbf009332f4004cc,0x9397]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_4 : LevelN true n32_T 7 n32_d7_4 := n32_g7 (decHints n32_P 691 [0x73b04f0bf2dfbd3b,0x88fbd2d2d704f77,0xb000332b3377111e,0x2e12b13113033305,0x1e10e5b110110fb,0x3b3df6d2b4c3df33,0x5c3df01abff5f101,0x26bf0af01ab3df5b,0xf204df82621334df,0x44dfbd133b4b434d,0x844df3d44df1013,0x178fa8fcba01cb51,0x1374df46f574df31,0xf3d701674df730fb,0x4f4dfec7039ffa4d,0xdf01001274df36f1,0xc8f905dfa3e157e5,0x1100bf1df01001,0x615dfbd2b2b0010,0xdb5df344dfd36df7,0xf1615df1025df14d,0xdf111ad1374df188,0x51bb30f1fb5dff15,0xa1e1e0f1f8f1e151,0x11c82421db2db1e1,0xdf711c8312b32b2c,0x5df4d312b32b3f36,0xbffbf15df1d071e1,0xfb37025df3d3000a,0x1aa3e15151010031,0x10001fb125dfa1,0x512b11131fb31011,0xdfab1151fab3e151,0x1e11b111001fb225,0xe151512b11131fb3,0x25dfab117b0dfab3,0xb31e11b111001fb3,0x211226622b11131f,0x1fb425df8b118811,0x10146df111b11100,0x104f1db5dfd1f32b,0x74df04feb5df2b2b,0x5dfab3e156b1e015,0x11e06bf78f136ffb,0x1df3d2b39f77331e,0x6df11003bfb13b5f,0xb73b771306dfbd40,0x10077004b4b94b74,0x7333b9f1df206df1,0xfb13b98889222b97,0x6df4badad11001e,0x30f226df116df4b3,0x1aa4b0dff8f1130f,0x16df1d7000332b31,0x3bf5f371e0f5ffb1,0x6dfb8f2b36f77330,0x3b3b11f8f30ff0,0xb4b674dfecfc8f11,0xdf4b92b3b406df4,0xf11226df3c1e4b2a,0x1002a0df36f0afa8,0x19a0df13b3e11b11,0xe15110010119a0df,0xd36df3d11146df33,0x126623e03cc5c310,0x1df10bbbbb11cc5c,0x1a2e151513e017ef,0x51511e071df1df1a,0xf1df7571e0a1a2e1,0xa51159e0a7a7000c,0x31774df31a1a5a5,0xcf0bbbbb2e11e23e,0xb77330011221e019,0x1122003b9cf113b2,0x7265d3b3b]) (by decide +kernel)
def n32_d7_5 := decStates xRoots6 wBank 10 48 [0x22fc0a734bf59c7f,0x77978fe590fe1b96,0x5c0a2fc0205c0a3,0x4610147d82e05176,0x1c0a2fcc2028bb00,0x517601036051f65,0x40a2fc23028bf06c,0x51f601016051fc05,0x3f0680a2ec020680,0x43a8147f022051,0x70640a2fc2e028bf,0x76280145f8700517,0x80a3bc740080a3,0x47d808010147d800,0x3002028fb0040202,0x628145f8e8051760,0x401028bf0100a2fd,0x7ad00517e060145f,0x3f0580a2fc2d028b,0x15e018145f986051,0x303004028fb0000a,0x18008147d8080517,0x300a2ec01028bb0,0x4051f200804051fa,0x96a2fc0100]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_5 : LevelN true n32_T 7 n32_d7_5 := n32_g7 (decHints n32_P 545 [0x2662dbcb02203443,0xdf0b9b9b0b6b116b,0xdf49f71f71fcb102,0x2dfe42df6cbcb780,0x4e4df02202df3b24,0x3f802df402df28f2,0x328c28f133132239,0x1b95df1602df6b23,0xf0b9b9b0b6b6b93f,0x3f702df502df902d,0x330313b391f91f9,0xb6b116b26622bcb,0x9cbcb1efb0b9b9b,0x2662c9f7d7d832df,0xbf7d66629f3b3b26,0x32df7dc22df7d66c,0xbf630df7d1e3b7d1,0xd561df7d7d2bf7df,0x2df0fb2df7d3d7d7,0x2df532df22f77f85,0x3b1c2df3b512df63,0xdf7d0e3b2cf3b16f,0xcf932df3d2e3b732,0x2f852df07d3b43b1,0xbf232df0bf3b22fd,0x7b7b11550013b3be,0x7d0e3bd2f3b3b16f,0xdf332df3d2e3bd7f,0x317d3b2fb533b612,0xf511df3b8cf31103,0x2f77f0313f3b3163,0xb3b1e32b722df3b2,0x3d0e3b7d3b3b2cff,0x7d7d3b6224423bfb,0xb22f4cf313b822df,0xf3ba42df0a5f3b23,0x7db12dff1f3b342d,0xb23b22f252df033b,0x42df3be42df29063,0x3bd9f552df07d3b4,0x9f652df03fb212df,0xb3b22f09f3031cf1,0x3b22fd8f13f303b4,0xc42df3b09fd8f33b,0xa32df3b842df663b,0xe3b7d3b3b942df3b,0xd3be51df2647f3d2,0x773b3b12b333b7d7,0x3b3be8ffb32b002b,0x3bcbf26202df7e8f,0xbfbf2c6690f6229f,0x2df3bcb36fbdbf3,0x29f3b2cf1fe32dff,0x7d266226f1ff32df,0x33031fb3f1f042df,0xb011026622b19f0,0xdf3b3bfbfb0bbbbb,0x2bfa32df612dfb42,0x2bf1ff1f67fb32df,0x37bbfe22df222df3,0x6b33b22f1e33b4cf,0x7d4f22f7fbfb3b3b,0x1df731df3b3b7d7d,0xc4f85fa22df02b73,0x3b252df014b912df,0x7b11556b03b22f00,0x22f922df63fd2f7b,0xbe0dfb42dfc4f0cf,0x7dbe0dfbe0df3b3b,0x2b3bd2fd2f3b3b7d,0x622df19f85f0cf6b,0xdf3b3b7d7dbbfd4f,0xe3b33b0781dff42,0x92b4b3b3b4b674df,0x2fd2fbe0dfbe0df9,0xf87fb22df13f63fd,0xdf3b7cfbe0df652d,0x33bbe0dfbe0]) (by decide +kernel)
def n32_d7_6 := decStates xRoots6 wBank 10 48 [0x73bc1305cbf5a87f,0x582e778001302,0x5cbf0040b05cfd0,0x40b97e4082e5b80c,0x24173bc4c05cb70b,0xb9f61c02e5f8001,0x400008173bc021b0,0x482e5f85a0102e7b,0x6805cbf114172fc4,0x2e778000202e778,0x72bc0c05cbf00001,0x2e5784a0b95e1802,0x39c000b41739c790,0x63402e5d91c0002e,0x8173f401010173e,0x5197e00196538020,0xa32ec0028caf008,0x88c5b8542317e02,0x2118bf064462dc1,0x2231760008c578,0x7008912ec02244bf,0x5e3ce625784b9815,0x98243bc0008c243,0x758000584877800,0x11090ef0001a09,0x86121d60]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_6 : LevelN true n32_T 7 n32_d7_6 := n32_g7 (decHints n32_P 848 [0x203b2b00330313b3,0xb9b9b0b6b116b266,0x2d72530e3ba52df0,0x333df142122d262d,0x683df1242b52df26,0x2df6242420544623,0x996640c660c2e4c5,0x1e1df04224d52df,0x44267d4242881b1b,0xdf2248b664944794,0x490664e52df9f52,0xc888941b162df1b9,0x62df12428b8b1e41,0x4627d52421c82602,0xbf042424b7f7db7f,0x62fbf4f52df42622,0x6356262625623263,0x4462326334627732,0x2620c52df9c62625,0x3f4139c43627d626,0x44a4a411dc000519,0x1b1b0050493f009c,0x5510ddc139c9c3a4,0xabdc0ddc11dc1b1b,0xb51bdc0d009c9cdc,0x9c9c3b0fdc1b1b51,0x11dc1b1b5519dc13,0x9c9cdcabdccbdc,0xfdc1b1b51b51bdc9,0xe2824262622433b0,0x2248622006e52df1,0x2df1b2e282621b26,0xc38622006062dfb5,0x3369c563199139c9,0xababcb70f1170f77,0xfcb96767993e9ccb,0x49c942b5444a1fa1,0x5e20002005e20094,0x74e0462df7662df7,0xf1b1b562df1e0878,0x1b81b85e01e8362d,0xdbf4942490f03f4b,0x661d5f413223690f,0xbbbbb0b02200330,0x8b4556655ebeb49c,0x446b3663f3f43443,0x38b8b5567675549c,0x4ebdccb671f43cb4,0xb996648b662233cb,0x4cb4c62df71f1e4c,0x49f62df48b662294,0x949664d62df7d1df,0xb3b491c944072df4,0xbf02df4272df724f,0x60660220394f436c,0x40bbbbb0b411dc06,0x2dfebebc62df671f,0xc6dc4666d62df417,0x156b06600440cb4d,0x1f71f9272df47b11,0x4449444172dfcb47,0x243b03f3b44646cb,0x29fb72df49c72df0,0xd429f1af96872df4,0x72df55571f571f47,0x72df71f71f572dfa,0xeb7d6696972df7d7,0x630df630df8beb55,0xbf0df1b138d1b38b,0xbb0f0e1b51bdc111,0x120f1b1b83f1bab1,0x3b0f1b11b11b1b51,0xbdc111cd1b13cd1b,0xb1bab1bb0f0e1b51,0x6251b211b11b83f1,0x6b0111b01021f052,0xdf103cf13cccc01b,0xf1b303001b15b182,0x10051083f00018,0x1b6b00182df83fa0,0xb382df0e82df6220,0x782df0011eb4df01,0xa0010511e0]) (by decide +kernel)
def n32_d7_7 := decStates xRoots6 wBank 10 48 [0x1090ef00019090ef,0x5e00004121de0005,0x4243bc00010243,0x758000204875800,0x5000090eb0000309,0x9a758002695e2,0x1d72bc00134ab0d0,0x3b0578004591e00,0xb1c89f0a87227c0,0x43913e3a8e44f8,0x202cc23f8001c88f,0x4778043a9847f00,0x2fcbacc8bf000023,0x600004539de1bb9c,0x40229cfd030a72f,0x5fadc3f804b717e0,0x4bf1760e2f45d838,0x51fa4ae685f93999,0x1906c2a3f42306c2,0x721517a770545d8,0x10182a3f85b0a89f,0x541517c030545f00,0x1cc2a2dc4a0a8bd2,0x61b0544fa121517e,0x7c1f0a89f1b42a2f,0x468545]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_7 : LevelN true n32_T 7 n32_d7_7 := n32_g7 (decHints n32_P 937 [0xb0f82df622e7f1b2,0xf015082dfaf72df1,0xc0092df61f11b021,0xfb8fe72dfad72dfd,0x67f0ecf1b6b5c084,0x1111b1b3e06b0330,0xdf1282df83f1b21f,0xf0c4df301b31bc82,0x755113e06b301326,0x255601df601df001,0xdf500221b1221b1b,0x115500482df5382,0x60df51515a51b1b0,0x6b1e01155192df0,0x292dfab10051112e,0x21f1b03d0f1b311,0xbbbb0b0110266211,0x3b1be9f892df1b1b,0x1b51b1b1992df13b,0xf1bab1b1b111bdc,0x92df1a0f011b1b1b,0x2df1554e1692df15,0xdfab1115af1511a9,0x1be9f105fab11e92,0x17a1df1b11b3d1df,0xb0f1b111b1b51bdc,0x9f1e9fa0f11bab1b,0xe9f0ea0f492df55e,0x2e15151792dfabab,0xb5b92df5115ab1ab,0xf1b132231ab1ab5a,0xb0b0220066066175,0x1beb1bf92df1bbbb,0xb70ba78b1b116611,0xba0b40b1e0a0ba0,0xa2df7ba2df7a1b1b,0xf4e08a2df7471e07,0xaa2df5a2df449a2d,0x1bdc5e06a2df1b1b,0xb1df1b136b6b341b,0xbbbb0b001e21e01d,0x20002ea2df1b001b,0x4207703b1e70b872,0x71b3b2df1b7027,0xbcb80b80b77cb777,0x5b0244205b5b0773,0x5b0b2dfcb7cb705b,0x5b1e70b70b87870e,0x447200775b2df770,0x71b4b2df1b702277,0xb780b80b1e7cb700,0x73b2b2dfcb5bcb7c,0x3b212df3b000e3b7,0x8703b3b02442047f,0xb1e21e080b80b70b,0x2df72b2df781b1b0,0xdf1e24e01e21e00b,0x25e0fa2df1b1b1b2,0xcbabcb556fa3f1e,0xdfcbabcb52b144df,0xf4df2b2b446df6b2,0x5b1f4dfecfe4dfd,0xccb0cb8292b2b1cf,0xc501b402df0298c8,0x3bbb5df961df26a,0x3b126df9922d3b26,0x6df57c2c3bf16df,0x92c5592c11f3b60,0xb116b22c00092022,0xf11f11f0b9b9b0b6,0xc6ac92c050df8b2d,0x440ac437c7c34242,0xbaa7b01b1b06c2c0,0x65441c1e42c3e7c7,0x2dcb0cb829dbdb72,0xc2df92d4c2df11f4,0x23b71107703c2df5,0x700715e2df170275,0x611f771771777b78,0xf11f323df5511f66,0x11f11f50e11f6611,0xbf40df91e11f995,0x3df7b0c81f110b88,0x181f225527b81f55,0xf81f12281f1a53df,0xa3f0d0d81f81f181,0x3ad3df2be2fde3df,0xd3dfa3f2bfa3df2b,0xb8e3df4e0df2b2b3,0xacac669ac55332b2,0x1f194df4bb1f1133,0xb7774b4b3eb1f66b,0x4df1b70077027423,0x97777b7870071b8b,0xb32dc24234370d77,0xa73b7773c6c2df7c,0x1b70cb74707700b7,0x73c7770071b3c4df,0x8b5df4c2df5c2df7,0xd11ebdc43b15df34,0xfa0baad615dfa4ba,0xdf1ad0b955ad0b30,0x1adad10b0bad1225,0xb4b2b0df4b4badad,0xcb30845df033b33]) (by decide +kernel)
def n32_d7_8 := decStates xRoots6 wBank 10 48 [0x70842a27c1c0a8bf,0x6e158545781a1513,0x2f81c0a8bb3c42a2,0x50797f9a8fe35854,0x5cbfcd87f83c7f00,0x12de5fa6a3f8b99,0x40009b383bd6f1fc,0x18367d8001183677,0x6f0002606cef0102,0x160d9f6000160d9,0x33ec000441b3bc04,0x608836798080883,0x3f01b2dc6406cbb0,0xc8367785c0d976,0x6cef0101906cfb00,0x5f92a0d97e000520,0x4ef2e81b2fc3706c,0x20040d9f6000040d,0x7906caf0941b2bc0,0x560d95e6a836578,0x307c1b26c4906cbb,0x76340365d8900d97,0x300406cfb2e41b2,0xd976000080d9d6,0xd06c9b07]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_8 : LevelN true n32_T 7 n32_d7_8 := n32_g7 (decHints n32_P 1088 [0x3875df34bccb5df4,0x5b1f3c2df2d45df4,0xdd84dd715df49dd5,0xdd280df0b88dd666,0xbdd5e85df5dd0b0b,0x2e91edd5dddd50b0,0x815df49ed55380df,0xf0b88ed666ed84ed,0x5df5ed0b0bed095d,0xd5eded50b0bed569,0x11840df9bd2e91ee,0x21bfda15df1b0cfd,0x2fd16a5df1fd2255,0xdfd1fdfd18b888b2,0x790d0d93c4b0d4bf,0x1b70966707703b77,0x77b7a70071b7a5df,0xdf40cbc119977577,0xf1bc225522cbcad5,0x11c88bc22bc1fd5d,0x3c2df4bbcbc1bcbc,0x770003b7770d0d,0x66303303b7300333,0xe70b9b9b76b116b3,0xf023323663123991,0x116b36630a5fb15d,0xfcfc110b9b9b0b6b,0x300350f0c0c90c4b,0x16b36630330073b0,0x7791e70b9b9b76b1,0x2345344322342647,0xb9b9b0b6b116b233,0x9c2df8c2dfac2df0,0x3b3cc2df1033b2e4,0x266233b2b3033031,0x110b9b9b0b6b116b,0x733df21f3b4b3bfb,0x3dfab033dff23df5,0x313df82620600123,0x23df521f01057505,0x1133dfab033df1e,0x40fd73df52b5b32b,0x7102b2b5b10e73df,0xdf82620d34df015b,0xdf0d2df04d2dfcf3,0x51e4db4447050e34,0x40d2dfaa1b1b771e,0x51e494e4fc2df1c4,0x2df557b7b1100115,0x737732277957241d,0x3c7788772112112b,0x71171712e75044df,0xf1e11e3b4b2e3b3c,0x7b7b1155003b2d2d,0x2df584df826345df,0xdf57baec2df1b06d,0xa05d2df78d2df7c5,0x3fc94df5655df17b,0x2df407d2dfd94dfb,0xcb82920db07badc,0x675df36c346dfcb,0x8d2df41c4df8296c,0xb829302b32b901b0,0x2b32b3446dfcb0c,0x4dfec7b4dfef4df3,0x107332b3612df02c,0x51b1b112b1b31b73,0x8b4dfdc1b1b7a5df,0xb1b51fab0e1b111b,0xb1001b73c4dfb0f1,0x73b0f1b111b51b11,0xb951b1b112b1b31b,0x1b111b9b4dfdc1b1,0x4dfb0f1b1b3cab0e,0x1b51b11b1001b74c,0x2b1b31b73b0f1b11,0x2112221b6661b211,0xc4df8b1b1b881b1b,0x11b51b11b1001b75,0xd1b974df1bb0f1b1,0x1b1b951b211db1bf,0x1b1b881b1b211222,0x1b1b5d2df6c4df8b,0x1b4b41b11b1e40df,0xb0fb0f1b111b1b95,0x50077003e72b7334,0xa54ea4b3ea7b7117,0xe7b14b4b1a11aaa5,0xa13d2df1a1c551c1,0x557b1e15151a1a1a,0x4a74df5115a11a7b,0xc4441e2442cb4db4,0x1144d2df457c4df1,0x12b737737b7b1100,0x117ab4df97795771,0xdfa1f773cab7770f,0x94b71717700778c4,0x72772b7337b71175,0x111e70077887227,0x175b3484df7b7110,0xdb4df000702b033,0xb74df4a70075113e,0x2245954211db4bc4,0xc4df1c4888442112,0xf2c8d2df3c2df4b9,0xb110044414146d2d,0x556e4545493e47b7,0xbfc2df4545459954,0x5954459d2df541e7,0x44541e57b57b5545,0x45545454555a]) (by decide +kernel)
def n32_d7_9 := decStates xRoots6 wBank 10 48 [0x6ceb0000306ceb,0x56000524e9de2a00,0x9d2ac000a49d3,0x6001dc5580477176,0x647f5c07f0e1c72f,0x7e8460997f9d0ff9,0x42304cbd0102304c,0x78160997a058265f,0x7d064132fc1104cb,0x320997a02032099,0x7008132ff3b04cbf,0x7e060265f8020997,0x2fc2d04cbf768132,0x65f8060997e0b026,0x4cfb000132bcd304,0x6004099fa008080,0x104cfd008132f4,0x60265e8020997a06,0x5d1fc01010133e40,0x467d8000d04677b,0x327c0608cbf0041a,0x465f9021196e8604,0x2fc04144233f46b0,0x65f86c1193e1c046,0x5c08]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_9 : LevelN true n32_T 7 n32_d7_9 := n32_g7 (decHints n32_P 712 [0xdf50050502200050,0x1155001d2df50d2,0x9d2dfa511a51b1b0,0xeb4df1010001055,0x1ad2dfa10051114e,0xd2df411e2df031f1,0x70131f11e2df7bab,0xdf52e1e0f1fd2df0,0xaa1e1cd2df5112e2,0x2fe01e1dd2df7b11,0xd2df757170e2df10,0xa2e15151a7a7000e,0x3b1a1a5a5a5115a1,0x1117170e3b03b03b,0x1102552773b4e2df,0x2df104fe07b887b0,0xe287870001e2174e,0xac18185e28182e11,0xdb2c3953761df26,0x116b22c0002c2022,0x11f11f0b9b9b0b6b,0x40df6e2df2c7e2df,0x3b73003cbcb2c2ce,0xb76b116b23320330,0x2b730031e70b9b9,0x6b116b2700072033,0x2626623e70b9b9b7,0xde2df2d603df542d,0xdf2d669e2df2d666,0xdf0e2d503df2d5f2,0xf370df8e2df2dae2,0xdffe2df32b2d370d,0x77fe2df1e32b7331,0x1df8c0df7772d2d7,0x3df2d2d62275033,0xf7203df475df2d71,0x2dee2dfbd20f003d,0x3df2d903dfa03df1,0x2df2d403df662d80,0xdf703df2d370df6f,0x2d2d7f2df5e2dc03,0x3df0e2d726490df,0x7fe2df702b333b73,0xf2df732b002bd4f,0xf267d4f0f2df04f7,0x6762de2df2d9e2d,0xe2df8f2dfae2dfcb,0xbddf2df2d266226b,0x2dfd03dfcb367260,0xf2dfce2df9f2df7f,0xaf2dfe03dfcb5bde,0x3003bdff2dfde2df,0xcd007266203302b7,0xf7720f7770bbbbb7,0x5bf73018e2df6f2d,0x9fbbf71f2df32b7,0x2df7336b37733773,0x2b2d2d709f1e7fe,0x912df2f2df3f2df7,0x1b1b6b0770077000,0xdf04f7772f2df2e7,0x72d2dbd7720f7d03,0xbbf7773f2df76b2b,0x73f0df0077002d2d,0x3df5bf7774f2df1e,0x3003bd773f0df7e0,0x26620373007672b6,0x1e70b9b9b76b116b,0x93df0250777f03df,0x13df625b25050538,0xac437c7c30baa0b1,0x7c01b1b06ccb0440,0xc0c9661e52e4cb1e,0x220c213df11668b0,0x2dcb5262d4725211,0x47cb070df7623263,0xb043c04400baa0b4,0xdfcb44c2dfcb01b1,0x202602e43c444313,6]) (by decide +kernel)
def n32_d7_10 := decStates xRoots6 wBank 10 48 [0x8233bc5d08cbf,0x465f800220467780,0x3dc00010233bc490,0x8467785a02046,0x40232bc0c08cbf00,0x1e0465784a1195e1,0x2339c000b42339d,0x6802020467d91c00,0x1008233f45d08cb,0xaa53800148aa738,0x3bcaf010ef2fc00,0x221c96e011de5e80,0x392bc040e4bf0,0x2021805f8021c97a,0x3430cf0af010c02f,0xd04c778000584c7,0xaf00011098ef000,0x78000104c7785213,0x44098ef00074098e,0x1de00008131de000,0x5238262bc0000426,0x131da00004131d,0x77caf0012c2bc340,0x247800148d267800,0x7d311dde017c001a,0xee57bc22]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_10 : LevelN true n32_T 7 n32_d7_10 := n32_g7 (decHints n32_P 1034 [0x263356242c3263ac,0x65413df050250623,0x2522d72525a2df82,0x5ae2df5728e2df57,0x2625113df7c02600,0x505537c53622d626,0x55a57b511511093f,0x537c53115151227c,0xd5115111b0d51b5,0x3115151227c55ab5,0x1101104505537c5,0x115151227c55a57b,0x11e2825262256233,0xa4df6211e2562226,0x31e52261112e2828,0x403367cac6337c7c,0xaa7b01b1b06c2c04,0x441c46462c3e7c7b,0x216157c43b3b92b9,0x1e0f1713df2ed0df,0xdf11d13dfb13df2e,0xb11881e1cd2dfbd2,0xf102fe21e1513dfa,0xfed0df1ed0df813d,0x22613dfed0dfa13d,0xdc2df1c13df11e82,0x2df11913df8182e1,0x7257f3f01812e8d7,0xf50663223be2df54,0xb0bcd228d23320d5,0x566455eb57c0bbbb,0xf96b366335538b55,0x6123df447c7c5503,0x633579958b8b5569,0x55592c5668b8b226,0xe40df223df11f11f,0xf5523df07257092c,0x206638b2df53ce2d,0xb0b5115250006202,0xb223df611f50bbbb,0x565566655423df5e,0xb946b066005502c9,0x411f11f4523df1b1,0x2c1c43e54423df2c,0x3df1257f3f044646,0x4de2df5923df54a2,0x4452d5de2df3a1df,0x11f44823df44411f,0x1c1c8beb55eb4664,0x1f0df101130038b,0x1182f1a17b111515,0xcf131311152e182f,0x3df82f1e182f1113,0x8d16b5162f182fb2,0xd16bb23df18f0300,0xb11cd174f8d16228,0xf53e1d23df18d116,0x16b5c335c1e1533d,0xdf1018d34fd23df1,0xa2dfabea2df10db1,0x51733df01021f10f,0x26f06a2dfab362df,0xf021f10011b16b07,0x1221433dfc23df82,0x10d1633df1121211,0x1135ab15b52df52e,0xf84f016df6b31133,0x8d8d82f1152fd23d,0x1b18af633df134f1,0x2f162f18d6b5c111,0x101130033e151116,0xbb0b10012662021f,0x3df120f1833df1bb,0xf106632231151193,0xbbb0b12212662075,0x661b11eb1a33df1b,0x11df1bb1b3f8b111,0xe0f1043df1dd0dfc,0xb11643df343df2e1,0x11543df511dd2df7,0xb0bab0b3e1513df5,0x7b0b7b0b10bb3f1a,0xdf1ab110b8b0b50b,0x243df7b1dd0df143,0xdf55dd0df7bdd0df,0x7b1443df10e0bf33,0x17b1c557b1e15151,0xb11e0b5115e72df1,0xf4b10b116e0b10b0,0x10b8b558b1e7b181,0x7b17b10b0b1843df,0x10b7b557b1e15151,0x1e259590b110b0b1,0xb4b11e8981e25954,0x2248d1df943df414,0x414b11e8222a43df,0x1e21e81e281811e2,0x116e0b10b0b11e0b,0xb558b1ea14b4b10b,0xa10b0b1b43df10b8,0xa55a1e15151aa14b,0xb6b30b110b0b110b,0x3e20e7f10615c636,0x43df1e1221bbbb0b,0x18181e2f72df11f]) (by decide +kernel)
def n32_d7_11 := decStates xRoots6 wBank 10 48 [0x327c0216c9f1dc6f,0x36478022d93e020b,0x1a87b0046a2ec001,0x6f20165b8019e95e,0x141a02cfb7940b27,0x59f200834059f62,0x20680b3f801068,0x30165f8000d01677,0xb3f4010180b3f40,0x1de760165f802088,0x44380b3ec004380b,0x165e8025f8167e80,0x2ced1ac0b2fcbf0,0x64f8e60596e00052,0x2cef1700b2fc3602,0x88059de000e80,0xb2fc001140b3bc,0x816779a40597e24,0xb3ec0c02cbf0000,0x2020167d808228,0x52540b2f45c02cbd,0xa059fa00804059f,0x3f4010100b3f4011,0x2468165e80221016,0x40b3b40c0040b3f,0x7f002020167c8000,0x86c02c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_11 : LevelN true n32_T 7 n32_d7_11 := n32_g7 (decHints n32_P 820 [0x3e2df1e126b26b22,0xf118181e21ab1df1,0xf390df1390dfe43d,0xe2d43df390df053d,0xec2df1153df11e81,0x1e21e81e281811e2,0x11181f181f80b80b,0x3df81f81f0c453df,0xb12df853df7b4bc5,0x80b80b211225527b,0x653df0e7b81f7b7b,0x1853df17bb53df8c,0x12255281f7bee2df,0x53df80b80b7b7b21,0x3df81f7bb53df4bc,0xb753df253df81f85,0x21155112e7b17b17,0xb8180b80b2112255,0x8110b1e280b80b10,0x53df7b181f453df1,0x1753df14e27b81f6,0xf117b1e21e11e27b,0xb2dfc74df1e2082d,0xa763dfaa00553e0c,0x63df4bc63dff74df,0x363df981dfa63df5,0x5590094b000963df,0x63dfbc2df1ea1e09,0x591e0463dfbb2df6,0x4b1863df2ea1e095,0xb63df00955914b,0xa1a11e051511ea0,0x136b6b31e05a5a1e,0xb0b0026621e0115c,0x42a1510011001bbb,0x5b005b5b0773b924,0x97975b57b887b05b,0xc0baa0b0e5b073df,0xb443c05b5b0773b3,0x3df3c73c705b5b0c,0xb373df10110e5b17,0x3df2b573df117105,0xb772b573df010147,0x15b5c73df5b2b0e5,0xb2b3673df312f5b1,0x3a3f5b5b773df5b2,0xb873df573df1156f,0xb373df335b5b00f5,0x5b5b783df5b000e5,0x3df5b473dfcccc33,0xb23df273df5b5b77,0xdf35ba3f0182df5b,0xf66f315b7a3f0873,0x383df5b483df973d,0x1683df21429b73df,0x2b5b5b3102b8c2df,0x1173df40f073df53,0xb7246df12b5b102b,0x3df23fe63df912b4,0x94b717175b74b1f6,0x11751e713332e733,0x352f1735b2b3b3c7,0xf52f13131e1316b1,0xdf283df1152f273d,0x2442773b95e1583,0xb887b05b5b005b5b,0xb50e5bd73df97977,0x5b00baa0b773b3c5,0x705b5b0cb443c05b,0xf70e5be73df3c73c,0x1625df0783df356,0x6b0b2df40f1f73df,0xf5bcc3100cc725df,0xf40f462df511183d,0x3df3373df0117a2d,0xc64140c5df32b187,0x13b01383df483df2,0x473df76f710715b0,0x79e0df011873df3,0x6f710312b931df11,0x772b56f3117d0df8,0x915b5b2b335b5b00,0xdfacac3322cb7cac,0x3df86f74b3bcb383,0x3f5b7f0df76f3357,0x5b35b1e031170336,0xf23f95b4b874df33,0xb5b2277003b92c1d,0x5b515b5bf73df335,0x3f9e0df2b673df07,0xb1b7701012b76f36,0xb3773df5b2b2b5b1,0x55115b5b973df332,0x3cf083df23f23f11,0x7d0df7701012b86f,0x66f32b35b5b7d0df,0x2b37d0df5b2b2b5b,0xdf130cbcb1155133,0x983]) (by decide +kernel)
def n32_d7_12 := decStates xRoots6 wBank 10 48 [0x202cfe0100202cfe,0x7800004059dc0600,0x5552f4010080b3,0x47dbcc3f8d79f17e,0x411068fb0040606,0x780345fa1a0d17e0,0x41a3ec000641a3bc,0x780014834778020c,0x7b0dc1a2fc95068b,0x560d15e008040d1,0x31201a2ec45068bb,0x380d176008840d1f,0x68eb03001068fb0,0x6008040d1f200002,0x48bf79c7f0bb3f2f,0x5d9983fbd03f80cb,0xbf044062fc1c330,0x78022180c7dac403,0x3f170062fc19018b,0x17e2280c5f804031,0x63bc42018bf01006,0x7e0600c5f8000080,0x2fc2d018bf5cc062,0x45f8060317e0b00c,0x62bc3301]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_12 : LevelN true n32_T 7 n32_d7_12 := n32_g7 (decHints n32_P 664 [0xb2b1fe2df186f3b3,0x35c5c6b1e3fe2df3,0xbcccc5b5b11176f3,0x83df246df4b112b5,0x3c3c1155113313f9,0x2b1b1b7701015b2b,0x3c1155112b2b332b,0x240a74df6488223c,0xb266204403223447,0xbcb0b9b9b0b6b116,0xf2e0df1444c83dfc,0x3df093df305b1b3d,0x193df793df909f8,0x30293df2510bc4df,0xdf02af0893df2050,0xf1b0393df2620cc4,0x4510dc4df7bad43d,0xec4df6b7ba0693df,0x40593df273df0310,0x3dfcb0907ba613df,0x502df029208c0079,0x3573df4b04b3b01b,0xb11bfc4df18c1b33,0x12221b1b951b21b1,0xbfd1b1b8b1b81b21,0xf41b693df60f1b1,0xb112b5b4b0f1b1b6,0x12f5b115b5444df5,0xd4df5d4005b2b33,0xf45d331c41e22c44,0xba9e64df092c793d,0x22c4141d4df18c47,0xdf331c8842112255,0x3df4b074df004393,0xdf010002b0372b67,0x3df0e2ba00105f64,0x83df332b3773df47,0x18f493df1b1b1e0f,0xf3b674df03b02b3b,0x3df5b3d1e3b9174d,0x32b2b093df32b357,0x905592653b3b0330,0x6b116b2002322309,0x93df2c2c0b9b9b0b,0xb3dfbd3df69960f9,0x2f93df0b3df6d5bb,0x5b030033bcbe93df,0x9b0b6b116b266201,0xc5b0a3dfcbcb0b9b,0xbc22260f310018c2,0xb9b0b6b116b20023,0x1a3df2cbc2cbc0b9,0xf18c2c2c4a3df60f,0x122552bcbc141d4d,0x2cbc2cbc1c881c21,0x22c4a3df60f2a3df,0xa3df5bcb3df26266,0xdf03c3df461df26b,0xf7c3df0d3df01cb2,0x26342b2363df6c3d,0xb3dfac3df2b1d3df,0x53df6d5b9b3df5be,0xf2be2f4f3df305b2,0xf2b2b02b332bdc3d,0x5b0cf5b5e0df2d3d,0xd3df5be2fee3df31,0xd3df2b5b12b332b4,0xd3df24362b2775b5,0xf6deb3df6d3df2bb,0x3df7f3df31002b4b,0xdf2bf83df0f3df97,0x7ca3dfdd3df2bdd3,0xffd3df26f93df0cf,0xe3df2662266d5b3d,0xdf1e3dfcb065b620,0xf2c6660f6256d6b3,0xdf6db6d7b3df2e3d,0xf6d8b3df3e3dfd64,0x2312b330032bdd3d,0xbbbbb0b6b116b266,0xb873df2b2d3df2b0,0xe3df2b5b2b5d3df5,0x6d2b5b5bba3df2b0,0x6d2b]) (by decide +kernel)
def n32_d7_13 := decStates xRoots6 wBank 10 48 [0x1018fb00404018fb,0x7c00804031fa0180,0x8063f801008063,0x31fc0100c5f018,0x780c010063f80101,0x6002031fc0200c5,0x62f800004063b8,0x200c7d0000315c06,0x3f00402018fc0040,0x225fc203f803081,0x3044ef1ac112fc2e,0x3e00052089de0008,0x2fc5c044bf0d8112,0x60b004089ee4e022,0x10113bc03008113d,0x897e0f8224f8002,0x4f705804044f7114,0x2089de0180808,0x113dc16004113dc0,0x66008227b806008,0x4000113bc0c044bf,0x224b8a8000227786,0x25c000581139c210,0x600006089ce06822,0x4113cc01010113e,0x5f802010227e8060,0xbf4e4aa2fc022a8,0x855]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_13 : LevelN true n32_T 7 n32_d7_13 := n32_g7 (decHints n32_P 680 [0x2b66f8f3df31002b,0x52b6e0df0f3df2b,0xdf9f3df14a3df5db,0x3dfeb3df2b3df1f3,0xf8f3df34b2b05bfb,0xdf7f3df2b2b093d,0xaf7c3df304b5b5e,0x1f2df32b2be2fc4f,0xf3df3d8f85ffc3df,0xb2b6b35be2f332b4,0xfe2fec3dff5fa3f2,0x5e0df5e0dfe8fd8,0x2be2f2f2df5b5b30,0xdf73f2df8c3df32b,0xe2f335bee3df3222,0xe2f75b2e0df6b35b,0x2b5b5b2b5b70f2df,0x973df2bc4f2f2df0,0x2b2bfc1dff83df5b,0xe5b6bf5b6c3df003,0xf6bfabf15faf3df0,0x5f2f3dfc61df1f3d,0xf3e3df6d3df6d6d2,0xfbe3df7d3dfdafe5,0xb2b5b1e6dba1df00,0x5fe8f3f2df0f2df6,0xdf873df99f5e3df8,0xdf4d3df5b2b5bdc3,0xffd3dfe93df5bec1,0x3df6b5b3c3df361d,0x5b1e6d6b00f00fbe,0x3dfac3df5babf00f,0xc3df113df661df1e,0x6dc23df17f9e3dfb,0xc52df5b2e3df5b1e,0x5b282df5bae3df5b,0xce3dfed3df6d5b6d,0xb66f5e6d771df07f,0xf2df9c3df2b2b005,0xf6e0df6e0df5b5b4,0x6e0df6e0df2bfe3d,0x2b0d1df093df2b4b,0xb6f3df87f5f3df2b,0xaff5f5e0df5e0df2,0x5e0dfd61df9f3df0,0x1002ba3fa3f5e0df,0x312b3300335b2b33,0x9b9b0b6b116b2662,0x2fa0df62622b2b0b,0xf06240a74df02606,0x22d4df6b2602ac4d,0xdf826ed2df114df1,0xa0b3ccbcb3c44f33,0x447c4df4cb00ba,0xf3df474701b1b077,0xdf52924448bcb44c,0x624b6202602600d4,0x414df629df3df333,0x2825df6bef3df62c,0xf1df514df0a05df0,0x55ff3df8a2df826c,0x8b8b0ba1c1ca1991,0xb5ad0b110b8bad0b,0xb98b1c98b204df58,0x425b0c5df8b8b1c8,0x3000304df6726942,0xdf202c5df404df33,0xfba3df3364df2175,0x26cb464df226314d,0x62c4564df20504df,0xb2c664dfdb604df2,0x623b3c5df704df2c,0xdf10f62625c16262,0xf62871df492df004,0x4df62402608804d,0xdfddbe892e866689,0xb4dd304df49dddf3,0x4df888bddc04df8,0x45e849504df4888d,0x266212625e88b41c,0xb04dfc62df61e233,0x892e82e6d04df866,0x9edef3dfed6e8a3e,0xf04df8b4ed404df4,0xf4888014df888bed,0xfc2df49214df604d,0x5262de88b9cb8b,0xf314df2233282662,0xf3df22223df60d2d,0xdf866e04df382dff,0x64df3d5df0566014,0x9db864dfdb1e5937,0xb314df9414dfaa55,0xdfcb922dbdb9944d,0x16df3b326df99214,0x33ac414df3964dff,0xb80df614dfacac26,0x6004c5df0cb4610f,0x404]) (by decide +kernel)
def n32_d7_14 := decStates xRoots6 wBank 10 48 [0x6000aa2bc012a8bf,0x7e858c85f8045517,0x2fc04190bf008642,0x5d8003215e008c8,0x28bf010642f80119,0x77068000ec778027,0x401d00b70d0001d8,0x613eba0fe00e824f,0x281f8022a0be0650,0xfe00c225fbd42f9,0x7004fc2dd751fe11,0x3e398ea5b8030913,0x86c1d4fe0d8752,0x8697e060043a9fc,0x90d2f400434af01,0x12f65e800bd95e0,0x41c358bb0acd62bc,0x5839a11760f9cc4f,0x42048bf00443048f,0x2091f6198245f8,0x23f801008123f803,0x18008247f0020202,0x48be00001048ee0,0x2020247d018]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_14 : LevelN true n32_T 7 n32_d7_14 := n32_g7 (decHints n32_P 1169 [0x714df72db5bcb05b,0x94f925df0322366,0xbbbb0b6b666b3663,0xeb664acac614df0b,0xac6b36633accb3eb,0x2c9696cb9714dfac,0x60df69614b006df1,0x26335d660fa14df3,0x2c4b674b14df5d4,0x4df064df2db60fdb,0x8b2df3d4df1664c1,0xb6b666b300332231,0x5db14df550bbbbb0,0x1d2df914dfebeb66,0x4b1955482df814df,0x100164df4a3df12c,0x4df559a14df7b7b1,0x39950df44950df91,0x4c14df6b3663342c,0x5bcb02c5b67675d4,0xdff14df024df32db,0x15cd14dfa81dfe14,0x592df624df62fe4f,0xf824dfcc4af724df,0x5ccc5c15ce4f911d,0x4df15b62f4e11b6b,0x1551692df11b1192,0xccf71df1511a24df,0x1dfab11b24dfab11,0xe2bdb2db2dbdb191,0x77cb7cb0e2b32b31,0xbcbdbdbcbfbdbdb7,0xb7bcb88cb2dbdb2c,0x2b31e2b7b0b7b0b7,0xb7b777cb77b0e2b3,0xb8b1c0e7b1ccbfb7,0x36630b7b7b0b1c8,0x16b36630cbdb0022,0x434df0b9b9b0b6b1,0xcb999780df334df9,0x48ba0b8b0bacba0b,0xf4cb0fc40e6c36c3,0xbcb07ccb0044634d,0xcb4440041b534df1,0xfb34df934df5e344,0x1df95596b2df822d,0xcabab3ce01df11e0,0xdfa34df734df1e33,0x1df9559834df5d1,0x3cabab3ce01df11e,0x1ab2e151514b14b1,0x1df11e01df9559ab,0x5951153cabab3ce0,0xb11e0b1ab1ab5ab,0xad4b10b116e0b10b,0x4df10b8b558b1ea1,0x51aa14ba10b0b1c3,0xb0b110ba55a1e151,0xb2b3131005b0b110,0x23115b335b300335,0xb9b9b0b6b116b266,0x5115b2b5b2b2b4b0,0xdb2366312f5b115b,0x6b3700043022022c,0x34df0b9b9b0b6b11,0x4442c44d34df774e,0x31e2b52525541c1c,0xbdb7771710e2b32b,0x883c21123c3c1e1d,0x2b7b0b7b0b7b7b3c,0x7771710e2b32b31e,0x1c551c1155117b7b,0x744725b7770b110b,0x77ab4df770227,0x8770071b9b4df1b7,0x1e751e7977b7b778,0xf7700b0b77aa775b,0xcb77447700778c4d,0x1b4c4df1b70044df,0x4dfcb3c1e73c7007,0x5df7f34dfb34df93,0xf02236633764105c,0x661332221301a25d,0x212221fc0bbbbb11,0x6df6c0d338212252,0x22fcfc11fc4b4b21,0x30031fb350f0c0c9,0xebb3e12662330001,0x10001fbc34df0b10,0x3b2b4b7733101100,0x11003bfb114b3d3b,0x6df9d4df1b1fd1b,0x51b21b1b4b11b1b6,0x5a5df11b2221b1b9,0xb1b1b881b1b221b1,0xc4fd1e1bfd534df8,0x1bc44b0fb0f0e1b2,0x4b144806dfbd4df4,0xf1422245954260f4,0x1c48884422410e5d,0x117b7b40ebc634df,0x15dfaa1adad4bad1,0x55ad0b30fa0baad6,0xbad1325df1ad0b9,0xbad344df1adad10b,0x244df4b4badadaba,0xdfbd4dfbc1bcbc4b,0xc260fbc4b1bc4806,0xe5df1bc222bc595b,0xcbc888bcbc22bc11,0x2c1ebc2cbc234df1,0xa01cb51006d4df2c,0x44dff44df154df7b,0xdf24234394563dfe,0x4df3554df1c82f35,0xb6544c1df42fbc25,0xdf8bc5feb5134dfd,0x2f744df71f11f654,0xca05034df5db5504,0x644dfa54dfd54df1,0x44dfa3f4ba44dfbc,0x75b032b922dfa8ff,0xdf7d24dfe2f32b77,0x2b00f00f2e2b3922,0xf7e44df2b2b21f0e,0xffbf6ff54df77778,0xfb54df6cfa54df78,0x4df254df42f42f35,0x854df72feaf64f65,0xf2e2b1e42f08f27f,0xb773e2bf24dfe24d,0x2bdcf754dfa22dff,0x2b2e0df2ba93df0e,0x3de0dfde0df1e73e,0xde0dfde0df3]) (by decide +kernel)
def n32_d7_15 := decStates xRoots6 wBank 10 48 [0x120cbf00402048fc,0x3e1b1764f9063f80,0x2fc02204bf07cbb2,0x25fa0e4097e02102,0x24bf000812bc0120,0x5495e9c1525f8045,0x5302fc012a4bb000,0x9265d8026797e00,0x3fd107f0bb432fc0,0x17e0f85c4f804171,0x62fc010b8bf0102e,0x5c5d8001715e0605,0x8ec2fded1fc010,0x60097e5f8007615e,0x147f004bf2f4bf1f,0x10d65f8323597fa,0x4001acaf0306b2fc,0x78007815e021e05f,0x2510caf0000210ce,0x2219f66a886578,0x33e400004433ac0c,0x5e0068c578020108,0x1850bd002132]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_15 : LevelN true n32_T 7 n32_d7_15 := n32_g7 (decHints n32_P 917 [0x2ba3f0e2bd83df2b,0xdf33b22dfc54df3e,0x4dfa8ffbee0dfee0,0xe0dfee0dff61dfd5,0x2b210fe0dffe0dfe,0x3663db664df864df,0x6664df301db02002,0xb9b0b6b116b33db6,0x4dfb73df964df0b9,0xdfdb364df193df76,0xcbcbdb564dfdb464,0x7a73c7cb777c5fdb,0xc4df1b704707700b,0xd91551e7470071b5,0xb8b8b0baad1ca1a,0xb1425df1ad0b8bad,0x98badad558b0b0b8,0x40640a4f023fc11c,0x2b0c3dffc4b098f4,0x60c692c32bfcb4f0,0xdf02332ebfc66116,0x66b366302e1df835,0x13df60bbbbb0b6b6,0xdf6a64dfd52df62,0xbc64df103b077687,0x5df100661e01775,0xb006b36630330176,0x1e0b64df0bbbbb76,0x4df9c64df00582df,0x10b64df551c3dfb4,0xe0aa0055cb264df1,0xbb4f02c3dfc44df1,0xfc36dfb9f69232bd,0xdf091dfa36dfb36d,0x14b5b463055b4936,0xf074dfc73df174df,0x554e0f64df1b3d,0x1e0d93dfac93dfaa,0x4df6aa003afe64df,0x1efb133b3293b47,0x16b26623fb2b3033,0x3b1990b9b9b0b6b1,0xfd36df1e1674df03,0x4df374dfabab0e1d,0xdf025dfa1ad4b112,0x95590ba30f0bac32,0xdffb3b4b4b0b110b,0x4b77312bfb33bf36,0xf02b4c3dffb146df,0xc3df3b3b332b00d2,0xfbf36df1e17322f4,0x623fb2b303303b3b,0xbbbbb0b6b116b26,0xf274df2d2df574df,0xb14b674df111682d,0x574df5c3dfd44df4,0x3b674df04a0df,0xa0df3b3b7b7b1155,0x3303b774df1e14b4,0xb116b266203b2b00,0xf4b3b3b0b9b9b0b6,0x42c22df41242ac2d,0x411e244683df9c22,0x6b0330366319c2df,0x46df0bbbbb0b6b22,0x77b1ddb4302b5b02,0x733e74b7030314b,0x7666720133370370,0xb70e9b776b116b22,0xf7117594b71710b0,0x775b707703e700a1,0x7761f794b7771b1b,0x303a91df874dfa1f,0x720330372b31e70,0xb9b9b76b116b2700,0x675df347346df770,0x974df0b74df2d27,0x2b733b446df777ba,0x16f373b5b16f030,0x372b32e07446df0,0xbb76b006b2662033,0x509e1df08c000bbb,0xdf7c55225f2df502,0xe1df5036631e2893,0xbb0b6b226b233208,0x373d74dffbfb0bbb,0xb2e151511b111001,0x13731e11b1ab1a,0x181211226621b111,0x63dfa63df111b18b,0xdf1d74df07d4df7d,0x3df010006c3dfe44,0x100a00105b63df96,0x4df113b506df1e15,0x3b3bd74df7c3dff4,0xe3b9c63df3bcc2df,0xbcc35c31199003d1,0x5c02662011b01115,0x31111b0bbbbb10cc,0x2006601e2138d4df,0xb22140bbbbb2e102,0x1015b2b335b2b5b2,0x5b115b5115b5b770,0x12f]) (by decide +kernel)
def n32_d7_16 := decStates xRoots6 wBank 10 48 [0x4144bf01019144fd,0x8289f6000a25781,0x144bd008512f4010,0x289f2060a25e802,0x10bb011762fc0101,0xc93e1c0325f808b,0x4192fc5c064bf0d8,0x49de000040c9de2e,0x6f124192fc001101,0x80c9ee000080c9,0x13bc03010193dc16,0x5e060325f8000083,0x2bc25064af0c0192,0x2738420c92e9e032,0x1c0d064970001606,0x20327d800018327,0x193f45d064bd004,0x397e003dc5780201,0x3a2f4000e8af0134,0x985f8030a97a010,0x2130bd0004c2bc04,0x2515e020945f80,0x44a2e401128bd0,0x6021685e8085a17e,0x20a4ef0c3482b,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_16 : LevelN true n32_T 7 n32_d7_16 := n32_g7 (decHints n32_P 1094 [0x2b1084df184df2d4,0x17771703037063df,0x12662013331011,0x115111710bbbbb11,0xb7771133171d53df,0x3e700997773337f,0x1197111b1b5b7077,0x163df2e78c3df799,0xcbcbe22df7263df,0x53df2e79c3df7770,0xdf11cb71774f0dfe,0x4df384df764105c5,0x4df0033070033128,0x4dffca70038f7748,0x3df3d3b3b4df3b5b,0x2df3c3c71c4df735,0xaa3c0b444584df5c,0x9c4df43c00b0b8ba,0xc4df1b3c043c0044,0x1e48b3c2e40041b6,0x67ba0fc4df01d4df,0x9d4df0bd4dffcfc2,0x405dffc262c47ba0,0xfece43dfbcf4e2df,0x5df02a45df0453d,0x84df7baf43df1b0b,0xcb5df59a2df8261e,0xfa15df72875df07,0x9c5df2d553dfbd2,0x3df435df72975df2,0xf6f2df1653df4d05,0x20784df635df943d,0x4df7f2df5a735df7,0x409d5dfac3df6c88,0x53df1d153dfa65df,0xf013df3b96f26517,0x32d853df3d3b185d,0xfc45df101122136c,0x5df111510011ed5d,0x11aa11c43df1114a,0x193f51151953df7b,0xdf1e122136c35ab1,0xe2df1b11fd5dfd45,0x8d1116a5df111515,0xa53dfab1151fab11,0x36c35ab110d51151,0x110e5df41011221,0x100115a5df110510,0xb4511517b7b11aa1,0x59958886e4df885a,0xdf8b49d1df784df4,0x84df888b161dfa84,0x8ca5dfde8666888b,0x88b41c45e845951e,0xf622261e27e4df5e,0xf63e2da5df12a43d,0x866b84df8661d62d,0xdf459958889e4df8,0xc84df8b4ad1df884,0x6888d84df888b9af,0x8fa5df5e8aa6e866,0xde88b5959459951e,0x620022061e2ae4df,0x522a82220b5df1b2,0xd84df86655522565,0x2d5df4f03df69f66,0xc36c311b53dfd1f0,0x4806df42c0fc42e6,0x6df1b2c07c2c004,0xb1caaa2c7b0041b6,0x41c1c4442c6647b7,0x1d3bd16df3b626df,0x1cc35c396c4c53df,0xe45df0661eb0c0df,0x1221cc5c12266201,0xe1661f84df0bbbbb,0x3717b4d712b202b1,0x2e01094df13ce4df,0x10ebb3e126622e01,0x111660010b43df0b,0x3b094df11331000a,0x4b3d3b3b2b4b77,0x5b2b3b3b7b7b1166,0x7701012b2b332b2b,0xf661c41155111b1b,0x335df3728c10ac5d,0x23238f2df147b4d0,0xff45df106616c16c,0x1213336200113e5d,0xb10ebb118d112221,0x8b1e166641843df0,0xc11336ab61e52df6,0xdf516df4bfc4b6c6,0x6442e4b6c4b4b726,0x93cf52df98b8b116,0xdf1394df728c108c,0xbb1f113ee4df39f2,0x120020122210661e,0xdf294df10bbbbb2e,0xbd06df1e16611594,0x1fb1f47bf394df44,0x440414b014294dfb,0xb441144554111b1b,0x4be06df4b1661c4a,0x1df494df644df4b1,0x4df1495592b3dfb8,0xcabab1c250df4159,0x1250df1151514441,0x1149559ab1ab114b,0x51c51151cabab1c4,0x8c10ac5df14145ab,0xf1894df14a94df72,0x94df444b1f44af2d,0xf1794df14994df46,0x11eb4664b1f4af2d,0x2f03038babab8beb,0xf855df101152f115,0x9a5df5110011ce5d,0xb11aa1e1f13df511,0xcd115c31e1743df7,0x4df0e2df505df59f,0xcd143dfec813dfff,0xcd1d23df]) (by decide +kernel)
def n32_d7_17 := decStates xRoots6 wBank 10 48 [0x40a4ef000740a4ef,0x5e00008149de0008,0x4293bc00050293,0x149ce1a05257800,0x3400050293ac0016,0x5276800010527,0x1f02bc007bcaf0d0,0x2d6578007095e00,0x828af002092bc0,0x9a497e0027a578,0x70011a2bc00d28af,0x7e1c3e25f808bd17,0xe0bf004382fcbd1,0x41c17e0b0705f818,0x8732dc030e0bf7c,0x5f9fc2f8003994e0,0x4af001092bc02424,0x313e003e857800b8,0x751fc000d88f0083,0x17ebb8fe2e6965fb,0x42bc0c170bf0085c,0x2a5f8044a97e000b,0x254bf004952fc042,0x12a5796a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_17 : LevelN true n32_T 7 n32_d7_17 := n32_g7 (decHints n32_P 1058 [0x260705df01645df0,0x172f01b2dfb3f7b8,0x7ba913df40c05df0,0xfb3f562df510a4df,0xb010dc5df61faa2d,0xdf4da13df535df76,0x2df111b61f52f243,0x5dfb13dfa55df01e,0xbbc3df52f343df95,0xdfb65df1b09e5df1,0xcd5c5c443df1dc13,0x1e1ba5df53e1e0f1,0xdfd11df8e1c33df,0xf2e1e0f1e94df1fd,0xe2df411ee5dfa55d,0xfab11533df112512,0x2e1543df8b11aa5d,0x4df1f94df180f31f,0xe3f11170f9a3df05,0x1ee5df51101e2df1,0xe5dfab1e1d13df51,0x3131e1643dfab11d,0x59f7c2dfcd52f111,0xf826df816dff94df,0x13dfe94dffd2dfb8,0x43dfb3f82fd23df7,0x1711df1cdcd11cd0,0x5e1836df1b1711df,0xdf1373f37e1d33df,0x201b55df01e211a4,0x20bbbbb116612e21,0x341f382122511221,0x622e012e012a4df1,0x33df0b10ebb3e126,0x4df030310110010e,0x1f31f10111e0f13a,0xbbb1100126620113,0x1e151114a4df10bb,0x661eb15a4df2323,0x20011fe5dfd55df1,0xebb1e122211211e6,0x16661b1b33df0b10,0xf6ab61062df68b3e,0x113e0139d319f5d,0xf0bbbbb2e126621e,0x113e213eb31af5d,0xb116611e201d65df,0xdf35bf5df220bbbb,0xa51b1b663e053605,0xbbb0b511526621e0,0x6b36b3212b7770bb,0xdf055126cc612225,0xebb80b4e21205f65,0xdf52212e13df0b50,0xbbf3df6cc35c31c0,0x5566615cf5df665e,0xc221e62105075df0,0xdf160bbbbb0b2cc5,0x3d5dfcbdf5dfef5,0xb4df3b6b4df67461,0xe6c232329a4df3b4,0xdf090fba4df36361,0x3320090f90f8cda4,0xf14a5df1aa4df6b2,0xdf0b9b9b0b6b6b93,0xf90f91f91f90fca4,0x2f039f3bcc3df391,0x2022f7cc3df032bd,0xb4dfe62df3b23636,0xdf3b269a4df7c3d0,0xff5df3d1b4df672,0x73d2b4df2c66cb62,0xb773b7b4df95b979,0xb003b3b0c42423b3,0x3b3b00d7f3b0bf3,0x3df77b4df77b887b,0x1e287874e01e2d7,0xe23df1b1bc94df1e,0x85e05e20002001e8,0xc2dfbb4dfcb1b81b,0x8884881e41e0bcb6,0x1e44e0bcb4df0b0b,0x7e0b1e8de0b841e8,0xecbb4df3b3243cb3,0xc83df34342132df4,0x206602422442e24,0x4df0b4411dc02420,0x324220bbbbb8bbcb,0x1b11e0db4df6b36b,0x10033df1b1021fcc,0xbbbbb0b0026622e0,0xfcc35c3a00010051,0x11b21f3b3b1b0c4d,0xf1b1b1010e1b11b,0xc5c02661b6221b0a,0xb1bbbfb4df0b1b0c,0x7b0f1b111b51bbbb,0x3b2c4df3c5b3c73c,0x3ba0ba0b3b3b77,0xb0332df3b232df3b,0xc4df703b3b0cb44c,0x71e00b7a7e73df72,0xbaa0b000cf3df74,0xf313df44584df1e0,0x1e0133df1b1bd94d,0x5e0a1b1b0ba0b40b,0xac4df636341b1bdc,0xb300302204921214,0xdf60b9b9b0b6b116,0x60f38c3247ba01d4,0x4df06064cc4dfbc4,0x20023422260f34dc,0x2b0b9b9b0b6b116b,0xf2cf0302ba3f356f,0x783df0e2b2cf37e2,0xfdc3df2b32b2b3,0xd266230031b1b3e0,0x9ac0bbbbb0b8d11c,0x46703d5df9232693,0xcbcb2c02db0cb07,0x75df03e26363acac,0xb8d66cd3223049f1,0xbbbbb0]) (by decide +kernel)
def n32_d7_18 := decStates xRoots6 wBank 10 48 [0x77d8bf42c7fd307f,0x587d800010d87786,0x4021b0fb010021,0x3617606004361f6,0x8b32fc02d34bf03,0x4e17fa70fe598fe0,0x49c2ec00270af008,0x78bb0b17efb8fe00,0x7700002140efd3c7,0x4281ee16804281,0x3dcc3008503dc16,0x6e060a05f806010a,0x1fc024dcbf30c502,0x6bc0fe012f05fa6e,0x7c040dcbf008372f,0x578ce1b97e0086e5,0x4b7184372bc000dc,0x48fe0186e5b82c1b,0x3f2e8bf004ba2fdf,0xfe668fe0119a5fa,0x7008b74e0022fc92,0x113ee88045f9f,0x74008ef4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_18 : LevelN true n32_T 7 n32_d7_18 := n32_g7 (decHints n32_P 830 [0x239996965d5d6363,0x9b0b6b116b300332,0xdf63639006df0b9b,0xcbdb32c9224df3d4,0xb9b0b6b116b36633,0x4df26c90f4b6c0b9,0xb04d4df2c2df825e,0xdffb106dffb35b01,0x983df03bfb7305d4,0xf03bd2f4b3bec3df,0x5b0fb2df22f7ec3d,0x770e3b5d4dffc3df,0xfb7f1c2df0c2df3b,0xf33b14b27b7b00b7,0x77030317710406d,0x33094b7774b37073,0x9b9b76b116b26620,0x77931311e703030b,0x76b116b200203307,0x11506df3710b9b9b,0x1e07d4df31313e01,0xbb76b006b2662033,0x506df1782df00bbb,0xd3df154df004b14b,0x4b1506df107d4df0,0xb2df6d4df0094b00,0x48d4df1e1aa0055c,0x6b26620440443232,0xc36c0b9b9b0b6b11,0xd4df0bd4df62c43f,0x61e6c2323247ba0a,0x22c02c44434636c3,0xc6b22c3336c20422,0xc0b6b6b415a5df12,0x1c4440b0b1c0e9b2,0xe4df021dfbcf641c,0xdf6cb20c6123df20,0x3dfcbcd4df20c005,0xdf772df29b2df612,0xc9205df6906dfdd4,0x3b285df42ded4df2,0x90d0c0e4df910f29,0xdf990c0cab2df90c,0xf50f922972df9872,0x6df33b50f50ffd4d,0x3b2e4df133b30a0,0x266203b2b03b9303,0x3b0b9b9b0b6b116b,0x115cbf4df2317d0e,0xd4b32326c6c2323,0x6b2332095f875df0,0x6b0d16a5df13e4df,0x90d0d90b9b9b0b6b,0x3df4b5cbcf636c1,0x35df028c0902df04,0xf4b2b1d3df6c4b04,0x90a65df432b6c069,0xd4df403df4b60f29,0xe2118ca75df028f4,0x75df027e4df36363,0x2e26b23320702df9,0xe4df0bbbbb0b6b6b,0x14e21182971df22a,0xdf1b28e4dffd1bcf,0x86b3e21b802dfa75,0x11826af22be4df1e,0x99226627e4df9922,0xdf922da5df28e4df,0x2255886e4df89f62,0x9001e9662ae4df99,0x88220b5df2be4df9,0xdf1e1889e4df8922,0x2b03b4b30303bce4,0xb0b6b116b266203b,0xb3cb0993b3b0b9b9,0x6dfb1f0cbcb7032,0x2c9134b3b1fb1f6b,0xc93636b60dfde4df,0x2002022099c06df2,0x7f0b9b9b0b6b116b,0xdf111b1f1b1fb7fb,0xf36364b6324dfee4,0x4be06dfd06df4bb1,0x16b2662090f8c04b,0xb70750b9b9b0b6b1,0x73bfe4dfcb5bcb7c,0xf3b003b24423b3b7,0xb3b00732df3b532d,0x2ac2dfcb7b887b03,0xf4df3b940c832df4,0x4dfcb5bcb7cb7ec0,0xbaa0b3b3b773b1f,0x2df3b632df3b003b,0xf03b3b0cb44cb093,0x2df775df09cf416d,0x2b2dfeca32df00a5]) (by decide +kernel)
def n32_d7_19 := decStates xRoots6 wBank 10 48 [0x110023bdfa008bb,0x240117e368045f80,0x7c0227d2f008bf7,0x6240045f88a0117e,0x7c8d008bf348022f,0x2011de0e0045,0x534008bf3b4022fc,0x3004778000600477,0x23bc210089f000b,0x1de580044f8000b0,0x70340227c0030c02,0x11de00006011d,0x2bc8e000023bc540,0x45b9320115e15804,0x8fb3c4022ddfc00,0x3f83801176008080,0x4742bc251d0af4e0,0x2ea0578d03a1763c,0x4110eb1e7512bc2,0x1d600006221d6000,0x3001fb2ac5400044,0x589561a000589d,0xa62bc00820af0,0x6003bc578003695e,0xd487f000da2b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_19 : LevelN true n32_T 7 n32_d7_19 := n32_g7 (decHints n32_P 1105 [0x773b2f4df55b5757,0xf66b7f03b3b03b3b,0xdf7baa7b03b3b0b7,0xcf5c0c8fef1df716,0xdf105dfb32df06b5,0xf42b4bba2dfec662,0x42df4095f2b4542d,0xf16df126df022b46,0xf293b602cbb5df3b,0xf4df111ad1ada61d,0x16df4badad4b0df4,0xa4b30f4b4b226df1,0x30f0bac32df025df,0xa3f0b110b95590ba,0xf032b38cf5b32b4b,0x3c5df4bf16df326d,0x842df077429462c4,0x3942df0cb39013b0,0x6f42b4b626df033b,0x6f0a5f2b44a42df9,0x36fd74df2d3df37,0xf3b7cb032b3b42df,0x42df2c926df3b0d9,0xd4df72d3df062b9e,0x5dd626b55c2019f5,0x6f4dfdf3df9555dd,0x99916dfdddd480df,0xfb75df450f580df9,0x669688cd4df4e32d,0xb0b680df280df0b8,0x14df3480df90b550,0xddec6f4df2363626,0x424df7f4df555dd5,0xc75df49a16dfdddd,0xdf50fdd4df4f32df,0x80df0b50f6696fd4,0x14df0b550b0b50f2,0xf2f4df260e4df7c6,0xed5edec7f4dfa72d,0xdf8f4dfef3df9555,0x6dfb16df9eded940,0x75df49026df1e9a2,0x9688ed4df4042dfd,0xbf51df395df0b866,0x940df93d90b550b0,0xdf66de4df62b26df,0x26df3bec8f4df8b2,0xf0110833df3a4dfc,0x4df633df0cecaf4d,0x1fd266221a33df5a,0xdffdfd0cbcf111fd,0x185df1b0c4b4bd16,0xb211225521b342df,0x1fd50f0c0c98b888,0xdffdfd0cbcf111fd,0xb0c005df9f1dfe16,0x5521b442df285df1,0x5df50f8850f21122,0x55b575750f1e0c20,0x3b03b3b773bdf4df,0xa7b03b3b0966903b,0xbef4df55b57577ba,0x66903b3b03b3b773,0x86f7baa7b03b3b09,0x1bc1bc333104b4b3,0x6dfbcbc0c405df11,0x1df96f2c0c0c4b62,0xc881c21122552429,0x2b0773b605df55b1,0xb0b6b116b266203b,0x5df1001b3730b9b9,0xe1b111b9c1e1b184,0x2dfb0f1b1b51fab0,0x1b3731b1b51b3b,0xe1b111b9c1e1b191,0xb2dfb0f1b1b3cab0,0x777373771b1b51b4,0x7770f1179c1e7191,0x675b2dfa1f773cab,0x5df1001b71b37376,0x1b8d1b1236df1b75,0xb1bea5df51b1b1e1,0x1fab1e1b962dfdc1,0x1b5da2dfb0f1b1b5,0x1b373b0f1b1b111b,0x1b4b1b1cd1bcd100,0xdfdc1b1b951b1b11,0xf1b1b3cab1e1b862,0x3031b111bca2dfb0,0x336df0cc5df2e0,0xe0750083f0007011,0x814df5ff3df5a71,0x115500636df050,0xa51b1b1e05050220,0x12e055d05dfa511,0xf1010001100736df,0x5dfa10051004a2d,0xe21e0173f4df111e,0xe11e21e087870001,0x3b18185e2be08182,0xe11b924df1624df1,0xf05df1551a0f11b4,0x15df7b111a7f1511,0xe017611df11aa111,0xa7a7000004df7571,0x9e0a1a2e151513e0,0xb5df1a1a5a5a5115,0x1115b5b1b39d31b1,0x2b0f1b111b511010,0xb0bbbbb1b0110266,0xeb31b4c0df2b5df1,0xf11b14b5df1221b3,0x1b111b3e21b1d65d,0x1b0660200281b81b,0x5df349b5df0bbbbb,0xe6020211ebeb4383,0xbdc11406608b4111,0x2246b36b30bbbbb0,0x3dfdc4241e65df12,0x2221b04422606033,0xdf0b40ebb80b2200,0xfb0df488221b2762,0xdfebeb104df60303,0x84df41075df14ab5,0xb20020660dc42e66,0x303771b60bbbbb0,0x332773030703b077,0xb9b9b76b116b2]) (by decide +kernel)
def n32_d7_20 := decStates xRoots6 wBank 10 48 [0x7030492fc01124bf,0x7e018925f82c2497,0x388bf7f45fd4c492,0xb695e001c457808,0x101f27c0082caf00,0x3e478020f93e0,0x4bf7fc7f117542fc,0x297e0088a5f80822,0x551fc00114af0304,0x17e020905feac3fe,0x2bcb5120bf00448,0x7fab8fe9c8fe0009,0x500bf4287f004682,0x7ac0fe69a805b818,0x7c00348af3b4d22f,0x5c97e009725feb23,0x4042fd07010bf4fc,0x60085f8c00213eed,0x42fc00004043bc1,0x8778ce0217fad0,0x7000b6010ef0000c,0xb008778420213,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_20 : LevelN true n32_T 7 n32_d7_20 := n32_g7 (decHints n32_P 880 [0xdf032b70773d3df3,0x15dfcb6670fb73d3,0x362323df194dfbd7,0xf194dfbd815df236,0xbd915df2679c723d,0x8b881e0b1e7b5995,0xe0bc15df0b0b888,0x1e81e0b7b7b597b5,0x2fe0b1e85e0b88b,0xd7b3253503df52c3,0x552225993df3534,0x152002551e252606,0xbbb8bbc15df0b551,0xb36b31f06df250bb,0x2e101015c0120f6,0x12662982df121f01,0x1016df511bbbb0b1,0x11101011120f0303,0xb11001266211121f,0xaa1bbbb1bbd15df0,0xdb5dfae15dfaaaad,0xadabf2df1025df1a,0xb1c551c7b0b7b0b,0xb5dfa4b116df0b11,0xdfad025dfada8bfd,0xb5ea1a1af15df3b3,0xba11a1c55a117ba7,0x10b1c551ca0b30f0,0x5dfa1ad4f4df10b1,0x5ad0babab0baade1,0xf15df10e0b204df5,0x30f13d2dfa1fb5df,0xf7b0b1e151510b1,0x11905dfa1c55a0b3,0xb0b50bd82dfa82df,0x95b4b5115ab110b8,0xf5b33b3299bfc3f6,0x5105b003035b625d,0x9b0b6b116b26625b,0x12b775b35b5b0b9b,0xb38cf7e2f31105b3,0xf2b32b5b35b2b2b5,0x303115b5b00f4d3d,0x662c3fc3f1155110,0xb2b0bbbbb0b01102,0x303112b2b5b32b32,0xb26623c3c1155110,0x3630b9b9b0b6b116,0x66340402323acac6,0x40b9b9b0b6b116b3,0xdb22c4b472326434,0x3635d5d1cb2c2c12,0xdf14d2df2c5df226,0x5df1e26e2df1175,0x660300388e82dfa,0x6344c5df0bbbbb0b,0xb42c3db34925df63,0xb6b116b36631c4c,0x1770303770b9b9b,0x3727757370373001,0xe9b776b116b2733,0x216df1107770b0b7,0x4343293df5c5df4b,0x511020211dba25df,0xb116b26623c3c115,0x774757d0b9b9b0b6,0x703034448f474744,0x6277303044722b27,0xb0b9b9b76b116b26,0x221e01842df0775,0x200303071775df10,0xbbbbb76b006b233,0x21217cb1e7030377,0x6b116b2662303044,0x7132b31e70b9b9b7,0x3df52c6a4f41fb7,0x7b7b4d7b29e1df46,0x5df7bb25df0e7bad,0xcf2df1935df17b6c,0x551c0b7b7b0bad7b,0xdf4b2c340b110b1c,0xd3df30238c3bc703,0x62b777132b377005,0xbc4903df084df2c1,0x1fb775d3df2902df,0x4df1e4dd446b702,0xdf54ec5df4e25df3,0x44784dfdf2df5b75,0xb7b7b0b866847bdd,0xf94f667440b550b0,0x4de25d]) (by decide +kernel)
def n32_d7_21 := decStates xRoots6 wBank 10 48 [0xc043bc0d0109f,0x26021de728084f80,0x3bc34000043bc003,0x6158085791c00008,0x4423bc6017d071f,0x7b82c008847b8000,0x401108f700c01108,0x18845b8182117e19,0x3f4e87f0053a2fc3,0x1d65fc2e3f8030b9,0x73b48d2fceb1fc01,0x7e008385f8004695,0x1fc00070af19c1c2,0x88e779043feb6,0x222bc0011caf00,0xc0025f8000a15e0,0x4ce004bf2d4012fe,0x18009de9f8025f,0x127c002d8013bc0,0x13e0005a009df0c8,0x700016004ef08401,0x18027781a0093,0xcc013bc780049f0,0x95ebe00257800,0x24]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_21 : LevelN true n32_T 7 n32_d7_21 := n32_g7 (decHints n32_P 1123 [0x25df404df1e4ed44,0xf5d75df54fc5df4f,0x47bed44884dfef2d,0x550b0b7b7b0b8668,0x6362b14df344a40b,0x444ed444df25df23,0x5df540d5df4035df,0xb4664ed4ff2df5e7,0x4df0b550b0b7b7b0,0x679c823df694dfb1,0x6dfa11df4d035df2,0xdfd0f010892df043,0x8c4d235dfc7fc25,0xbfd1bfd2060f92df,0xf2d5df8c435df0e1,0x3df1185df15d2d,0x735dffdfd8c635df,0x8b888b211225528c,0x24835df44140df8c,0x116b266298f4722b,0x1ad4b10b9b9b0b6b,0xb8b558b1e0b1e7b,0x4b7b10b0b1a35df1,0x151510b10b17b7b1,0x110b7b557b1e0b1e,0xdf0b110b0b113e0b,0xdf09d5df6d3df254,0x145df5c1df1d66d5,0xc4b35df241bf6cb2,0x6cb2cc35df24a602,0x96f2dd35df20c1df,0xdf6c1df3d591df7d,0xb49664145dfdb575,0xdbdb553bf4db445d,0x910db044045df1c4,0x347c5df2c47b1d02,0x114345df2c3675df,0x421024b204b40202,0x2c000421c4114595,0xc0e9b3c0b6b116b2,0xb331002b41c0b0b1,0x32b303032b2b5b32,0xb0b6b116b2662551,0x1d2b69504b40b9b9,0xdf9316dfb91df47b,0x454445df232348c5,0x4b9404494060645,0x333421c455455415,0xdf0b6b116b2b91df,0x41c0b0b1c0e9b0e0,0x16df3942df07cbcb,0x3df3775df3f73df4,0x21e01b1b223e00a,0xbdb1df11545df1e2,0x2c2c610440bbbbb0,0xc5dfbc390f703df4,0xf3975df3393dfbc9,0x2df19d5df1221a3d,0x11b05df3e206066d,0x45df20021e8f82df,0x2b0bbbbb0be7f119,0x3112b2b5b32b32b,0xb26621c411551103,0x6df0b9b9b0b6b116,0x8c34bcac5df44b51,0x414b414f45df60f3,0x5541144406064644,0xb26621c4ab441144,0x2b0b9b9b0b6b116,0xf26df1b07d3df72f,0x5df15e5df109e5df,0xdf8b1df1d1a1dfc6,0x83df616dff7f355,0xb372f3493dfbc5df,0x161f61f6b61f6b36,0xdf01bcc0e26df011,0x31f0433df1b1b155,0x5df5511031f4e5df,0xdf215dfc82df1125,0xa1df666455df20a2,0x55df0b21ff7f220,0x9b1df0b7b1df0ebb,0xc5df183df7716df7,0xdfcc35c3354df30c,0xbf1df013e0cc6a3,0xdf413df44e84df00,0x1ea733df1b1b0a4,0x72f2662a0010513e,0xf0bbbbb0b21fcc5c,0xc5df80f283df816d,0x3454df3593df80fd,0xdf170f70f061f030,0xb1b01017d2df19e5,0xf262df55705df111,0x315df092df11c05d,0x72f26621a2dfabab,0x3570bbbbb0b21f00,0xfbd3df554df2cb2c,0x5df362b41f5df069,0xfdd3df2b3cb7257,0x3df6c0df3b42df70,0x2b62255205dcdced,0x7775752e2b32b31e,0x8668557b4555fb44,0xf30b550b0b7b7b0b,0x66445df260550e3d,0xd4ec5df9916dfd5f,0xdf46b3dfddb75dfd,0x94445454365df504,0xb35df557b41e52e4,0xb0b7b7b0b8664688,0xf01e3dfac440b550,0xd365df206062172d,0xa9ffc5df49b16df1,0x47b3dfedd75dfed4,0xe45454465df604df,0xb47b445545544492,0x664688c35df45547,0x40b550b0b7b7b0b8,0x294df02e3df5d44a,0x65df2662620423df,0xf41d5df9c16df1d4,0xb3dfaaff75df744d,0x5454565df704df48,0xf557b41e54449444,0xb46646045df4d35d,0xf440b550b0b7b7b0,0xd14df2b3e3df654d,0x6145df172df423df,0x32b31e2b1d565df2,0x55112e1b11b1002b,0xbeb11eb26621c411,0x32b32b31e2b8b888,0xb1006e3df8d3df2b,0x15df1155112e1b11,0x1df55e35df2a2df4,0xbe55df21f1120fc9,0x4b1dfaba]) (by decide +kernel)
def n32_d7_22 := decStates xRoots6 wBank 10 48 [0x7094012bc30004af,0x5e5e002578f20095,0xd000004ef354012,0x9de2a000009de,0x3c8e000013bcd400,0x5baac0096e158025,0x4b51fe181ff5c004,0x38fe768fe064085f,0x3f0b40c2fd3f1fc6,0x17e618185f82c061,0x42fcd3030bf00c0c,0x1857c0a0617e1981,0x578af0c35d2bc000,0x25b1ce3cebe5784b,0x1c8e000b639c000b,0x13453868001347,0x400d80af0009423c,0x7800a495e006c257,0xf3a42127c00d88a,0x15e1802c57800109,0x32bc003ccaf09416,0x1a4f97c0693e006c,0xcaf0000d23d3b0,0x60]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_22 : LevelN true n32_T 7 n32_d7_22 := n32_g7 (decHints n32_P 1343 [0xdf2b32b32b300e2b,0xb00011e07e3df9d3,0x5593fa00105101b1,0xa1f0df110f0df93f,0xf2b32b32b31e2b1e,0xb11b1008e3dfad3d,0xdfaf0df1155112e1,0xdf1120f0d550daf0,0xf0dfababaf0dfbf0,0x1b1002b32b31e2ba,0x93c3c1155112e1b1,0xcabab3ccd11cd955,0x1b1002b32b31e2b3,0x515df1155112e1b1,0x91df55f35df3a2df,0xabf55df61f1172fd,0xb32b31e2b5b1dfab,0x155112e1b11b1002,0x88b21122662cbcb1,0xc0f9e3df8d0df8b8,0x1155df992df01b11,0x281df065df21f010,0xe3df2d0df1d765df,0xf0933df4a4df000a,0x5df21f1131f1255d,0xfbe3df854df1d86,0x355df992df933df0,0xdf581df165df21f1,0xbce3df5c0df1d965,0xf66c55df260151bd,0xdf2d5df4bd16df75,0xb3dffd185dffd693,0x1b14b1b1dba65df9,0x1c1c1b1bdb444b0e,0x923c3c11db595911,0xb888b211222db595,0xe2b32b31e2b9db8,0xc411551144777171,0xbab8beb11eb46641,0x50e2b32b31e2b8ba,0x41c42e5fb4477757,0xb1c1c8beb55eb466,0x5fb771e2b5b32b38,0x9b0b6b116b266255,0xdf383dff16df0b9b,0x75df6363793df3d5,0xb36631ecb2c2cdb1,0xd2d0b9b9b0b6b116,0x75dfcb5b2275df67,0x9f3b02b03b0773b7,0xb9b0b6b116b2662d,0x75df2c60fbcbc0b9,0x94df68d2df69f8c9,0x8f90f903df762b67,0xb9b0b6b116b26622,0xb771e2b5b32b30b9,0xb0b6b116b2662cbf,0x662622662620b9b9,0xcb72df3b3db75df2,0x623dc75df2063b60,0x894df3dd75df2662,0x5df2668c68c923df,0x2b6dbe14df2b3de7,0xfe14df3df75df236,0x26275dfb72df923d,0xfdd3df2b3d085df,0x266219ffb773b2b0,0x30bbbbb0b6b116b,0x115151226c0df503,0x155a57b5511dc050,0x226c0df58d38d351,0x511dc1b51b115151,0xd3cd351155ab50d5,0xdc1b51bcd1cd122c,0x2351155ab5cb5511,0x8262622561252e23,0x626221b6111216e2,0x24df10c2282681df,0xf11b4e11ba24df17,0x51a92df11b11f05d,0x811585dfab111615,0x1b1bd0df411df118,0x84e21bbd0dfc25df,0xe11e21b1065df11e,0x81b1b111b1e28182,0x5f4df518187e281b,0xb0dfd25df45eb0df,0xdf80ba04df2e64e,0xf645265df51e0beb,0xb5685df0b1e6984d,0x540b47b0b1e61e50,0xf0b80b645f5e6dc5,0x11b1006b36b3ef0d,0xbb0b006662623e05,0x5c21eb6b36b31bbb,0xb2e6262dc0101112,0x36b3b04df61bbbb0,0x50552cc21615eb6b,0x6661666126662dc0,0xcc35c3250bbbbb0b,0x50552221225dc22,0x6cc5c6221213e2dc,0xbbbbb8bba85df0b5,0xbdd0b0bc04df8b0,0x8ba84df0bb85df0e,0xdf8280df80b280df,0x7b47b47b40b7b023,0x688b0b472df372df,0x4df51e0bdd0e0b68,0xe64dde25df45dd6f,0xbddb85df0bd04df2,0x84df645365df51e0,0xe50b8180df0b1e6b,0xdc5540b47b0b1e61,0x61df0b50b655f5e6,0x5515122ac353ac52,0xf7b551151e140505,0xc353ac55aa55d85d,0xdc1b51b55515122a,0x5dfe80df551151e1,0xe04df6551fab55e8,0x5151655eb6b36b3,0x6601b20602dc5202,0x3250bbbbb0b6661b,0x1e25151525522030,0xb5600621b020255,0x8b0bbbbb8bbf85df,0xf0e0bed0b0bf04df,0x4df7b5f5df0b195d,0x95df50b795df8bc8,0xb87b80b7b623df53,0xbb62dfa62df7b87,0x40df868b680b8b0b,0x6df1e0bed0e0b683,0xed0b795dfcb8b902,0xb295dfcbed395df,0xb1e0b50b0b8b97b9,0x80b0b90b57b87b87,0xb50e0b68b6868cb,0x25df45ed8f4df53e,0xdf0b014df2e64edf,0xf465df51e0bed195,0x84df69d2df457f5d,0xe50b5295df0b1e6d,0x5df40b87b0b1e61,0xe6a1e6192dfdc55d,0x5061df0b50b665f2,0x1515505005d3535d,0x51b1b00505050005,0xaa55595dfa55115a,5]) (by decide +kernel)
def n32_d7_23 := decStates xRoots6 wBank 10 48 [0x7d917c2bc2500caf,0x5e2a06057eca1815,0x2bc34094afd98302,0x257ed01295fb384a,0xafda8002bf691e,0x15e8200047ed60,0x2bf6d000afdb0,0x57ede0015fb7,0xc0008f184002bf7,0x5786846000679,0x1000cf1c40023f71,0x58379a80015e2a0e,0x29c8e0d0af1846f5,0x4538002c14e001e2,0xca7000e029c2b05,0xd1760014c558560,0x4492ec041b4bb006,0x208a5d8020f93600,0x1120bb010482ec0,0x8341f6346e45d8,0x4500fb004682ec01,0x87d8025c9760080,0x3ec1c010bb004420,0x1800808]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_23 : LevelN true n32_T 7 n32_d7_23 := n32_g7 (decHints n32_P 1561 [0x1511e5005d3535d5,0x1e1b5559c51b51b5,0xdf760df55115b0f5,0x13eb1551fab55695,0xb111b4e11b8d0df3,0x18b1161626212511,0x18d0df313133b118,0xb010104e11bd21df,0x385df1551c92df11,0x95df7b1117af1511,0x1e1012e01aa119,0x95dfa10051151010,0xc0df313eb61aa11a,0x1151b0101b1b5e15,0xc5c1a17b115ab151,0x5c15c11b62f162f5,0x11b11015df11b111,0x11485df1551d92df,0x5dfab15c1381df15,0x1320f1151fab11d9,0x511b1111b3e120f3,0xb11e95dfab111511,0x5c0df313eb6151fa,0x511151b110e1b5e1,0x70f11ab1ab115ab1,0x1b1111b3e161f313,0x1eb1ab1ab1151151,0xb6125c21116eb1eb,0x61392df11b010101,0xb1666ab666261266,0xe01bbbb1bbf95df0,0x6613e012e01e1012,0xbb0a5df0b1006262,0xc0df9f4df11bbbb1,0x1b3c0df135df1b13,0x1665df10b880b4e2,0xb1e20b182e11e21b,0xb5e20b1b81b1b111,0xe1d0f1d0f13b1810,0xb011011b11105c01,0xb0b11626251a0f11,0x60601b4e12e21bbb,0xbbbb0b8122202022,0x2623e01cc1e15e01,0x1112e21bbbb0b006,0xbb0b5e21b0106cc6,0x15c11100012e01bb,0x62625113e010001,0xbb1bb1a5df0b1a10,0x165c61e1212e21bb,0xe21b0101b111b21b,0x818228213e206f13,0xdf211df11bbbb0b1,0x9d0df235df1b19d0,0xb804df559d0df1b,0xb1765df10babab1e,0x51b0b1ab2e151511,0x1b7b1b1b111bdc1b,0x10b0b8b50b51150b,0xf1824df1211df1ab,0x15df11b4e11bb24d,0xf1551e92df11b111,0xb11481df1511585d,0x3e25e03e12e0bb1a,0xfaf4df11bbbb0b00,0xd0dfa01df1b13d0d,0xb904df553d0df1b3,0xdf865df10baab1e0,0x15151ad2df1b18f5,0x1bdc1b51b0b1ab2e,0x1b292df1b11e05df,0xb8b50b51150b1b7b,0x1b3e1a1a1a1a10b0,0x15115292df11b111,0x100f100f13bbb1a1,0x161626212a0f11b1,0xbbbb1bb3a5df0b11,0xfd335df1b1fd4b11,0x21df121fd955fd1b,0x1b14b18babab8b29,0x8b1ab2e14b514b51,0x111b162df41b951b,0x8b51158b1bab1b1b,0xcf11ab18b958b53c,0x21bfd435df1b1fdb,0x221b1a65df11e84e,0x228182e1222da5df,0x1b1b111b2220b5df,0x1882e206f2e281b8,0x6e11b10c1ff0df18,0x15ab151212111b1b,0xe057ef4df7112122,0xe61e0a7a70001e61,0xe69e0a5a551b1b51,0xdfff4df11ba1ba5,0x64fd0df535df41fd,0xf18babab8b0eeb1e,0xba5df111e641b65d,0x1e68b1ab1533df11,0x8b5e68b4ab4dc114,0x635df414b4b11ab1,0x2da5df229559458f,0x1814e2414b11e822,0xe81e2072df459548,0x22e8ca5df8981e21,0x1e61e057105df71e,0x1b51e61e0a7a7000,0x1ba5e69e0a5a551b,0x8f735df1b59951ba,0x220b5df2295591b6,0x595591b5991b1e82,0x1b81b4e21e81e295,0x22e8fa5df8981e28,0x1b14c0df305df11e,0x84e21b4c0df3b5df,0xe11e21b15b5df11e,0x81b1b111b1e28182,0x2b2b18185e281b,0xb3447771711e2b33,0x343667b411551332,0x336110049b5df444,0x2b2b8b8b116636,0x702b2bde3df32b3,0xb038e0df8e0df777,0xdf4b17b7b1155036,0x7babab7b4b14b226,0x3dfbafeb5df844df,0xfa1fb5df1a9559ab,0x5151aaa7b1a13a0d,0xb7baa14b13a0df11,0xa9559a11aab557ba,0xee3df35b35115a11,0x5b7171002b2b5b5b,0x343cbcb1155316b3,0x2df3d5df5d5d442c,0x6b32103df3c5df7e,0x26df1c1c22272732,0x3df3c5df95483df3,0xc14b2c1db2c5dfcb,0x100122db2dbdb442,0x73771c1c1e27b7b1,0xf1179c1e71917773,0xd1dfcb773cab7770,0x7fe3df302b77576,0x32b3002b2b132b77,0xf0d0df7771710e2b,0x597b7b1155110d0d,0xabab3c70f1170f95,0xe2b33002b2b7573c,0x332b3dbdb7771711,0x69f88227b7b11001,0x447c1dfd1f9491df,0xdf18c9c5df2c32c3,0x3df203df196f184,0xbc38c32300c03dfa,0xf1c881c211225522,0x312b72e0d]) (by decide +kernel)
def n32_d7_24 := decStates xRoots6 wBank 10 44 [0x1010fb0b401010fb,0x7601802021f60b00,0x4043ecd3004043,0x4798000080875866,0x6c0139cbb00c0110,0x558ce0e176008385,0x142ac821ec00070,0x93601818009f600,0x6b00003004eb0340,0x30d97a2a000009,0x5004382f4024f4bd,0x720112a5e8042e17,0x8b32f4010086c3,0x2010ba7e8bb0b17a,0x68bd00402140fd00,0x7e802020047e8025,0x48d008bd00442008,0x8047e818008047e,0x7d05801008fd0b40,0x2011fa61802011,0x23b433004023f403,0x2020047c8000080,0x88ad00c01008f90,0x45f0680000276800,0x86b2f8040b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_24 : LevelN true n32_T 7 n32_d7_24 := n32_g7 (decHints n32_P 1062 [0xbcb5f3f8c5df0553,0xdfc14dfd1fec5dfc,0xb55523df394dfd03,0x14dfd1ffc5df8c52,0xa23dfa94dfe03dfc,0xf0d5dff3fac5df55,0xb5523dff14df2bd1,0x2b2bd1f1d5dfcb2,0x7171000f3df32b30,0x1332b344f436df00,0xfbc5dfd1fd1f0155,0xfdb1f5df9426df26,0xdbdb994455db6d5d,0x22dbaaadb559db55,0x9526df995d5dfcb9,0x81df944dfcb2f5df,0xbaa00156e07d5dfe,0x4b626df55fb1dfac,0xfbc96fbc4a3df69f,0x4b4b1db9d5dfeb3d,0x7b110011dbdb4441,0x1c881c211225527b,0x5df2c60f2cbc2cbc,0x4df18d2df69f8cbd,0x3df203df196f4bb9,0x22552bcbcc03dfb0,0xc405df11c881c211,0x2a3dfbcbd5dfbc1b,0x2df19d5df11e84e2,0xdf1e28182e11e26d,0x5e21e8cb1df118d5,0xb1bc726df4b11818,0xc3a3dfbc2e5dfbc4,0x4df413e5df14955b,0x14b4b11cababbc52,0x4b1536df11515144,0xc41149559ab1ab11,0xab51c51151cabab1,0x826df505df114145,0x54df80f583df180f,0xdf8a3df80fae5df9,0xf114df80f580faa3,0x24df80fab80f0e70,0x1517d2df19e5df1c,0xab11e3f1836df115,0xfe91df554d5dfab1,0x8e5df0b1df114e5d,0x5df51156b1dfabab,0x3df1ab1ab5ab5be,0xf5db5db96f494dfd,0xdf959a26df954f5d,0xfb3dfcaf4f5dfa44,0xf5df7b214df95959,0xf457f5df547bb5f5,0x595595595444540d,0x5df9595540df557b,0x1df6f5df7b99555d,0x55aa957b45547bd5,0x6df45545540df595,0xdf51f3dfa54df5b2,0x51551e0914df5314,0x526d5df5551594df,0x55005521229d5df2,0x57f5df850df511a5,0xf3dfb54df1c26df5,0xf1115e5df3e14e02,0xb100511131f19e5d,0x2b2b5b2b118f5dfa,0xb0330305051e2b33,0x353661c42e5fb1b1,0x303303bbf5df55b5,0x7b7b3b3b66003b2b,0xf3df32b32b2b5b2b,0x30252df03b2b2b3,0xff5df39f0e3b036b,0xb4f3df32b33d1e3b,0x2b306b302b2b56f5,0xac33b3b077f03b3b,0x326b32acac9accb3,0xf9f20c102dff16df,0xf983df5b3b506df2,0x3b106df5f3dfc54d,0xe3b9db2df3bd2f3b,0x7333b3b2c2c003d1,0x206df77333b7774b,0xfc42e6c36c37b2df,0xc2c0044806df42c0,0x41b706df1b2c07,0x4447b7b1caaa2c7b,0xf34b2b41c1c4442c,0x32b7cf04b3b6f3d,0x2c3be16df3b926df,0x32b2b5b2b906df6c,0x33030cb0cb1e2b3,0x2cbcb1edb9fb1b1b,0x6df43331e033b882,0x8c1df1d426df3b62,0x3b416dfcb3cb395b,0x22033030552df03b,0xba3f3b0c3b2b3b3b,0x316df3b9933d2f02,0xdf3b2bac714df03f,0x14df1d916df3b272,0xf03f3bc72df3bac7,0xdf3b2c2c001da16d,0xc2b4024df2b1db16,0xf2b1dc16df272df2,0xb7f3df32b32b2b76,0x30652df0106df3b2,0x6df36ffb1b1b0330,0xd1df2fc26df54fb2,0x2b86f2b84f616df1,0xf2b2b8f3df32b33b,0xdf0330304b0506d,0x994b332b31d0df1d,0xf5f0df1d0df1d0df,0x9f3dfd54df555f0d,0x26dfa14df9414df9,0xdf9906df00a50dfb,0x6df5599c06df9b06,0xf93b3b4b626df942,0xf9a50df93d3da50d,0x6df0099a26dfb50d,0x136dfe54df700033,0xdf7477a3df5a3df7,0x1df2e0a7a7000514,0x36df2e0636df00bf,0xffaf44d26dfa5e07,0x1ea2b1df1b1be26d,0xba1ba4a4a41b1bdc,0x3dff54df1b436df1,0x11c0f1bc0f3b3baf,0xb0f1b1b01b0111b5,0x1b001b00e1bf26df,0xb34cf33b3e1bdc1b,0x1713b146df316b33,0x7306b303737fb3b7,0x852df00e3b7]) (by decide +kernel)
def n32_d7 : List (List Nat) := ((((n32_d7_0 ++ (n32_d7_1 ++ n32_d7_2)) ++ (n32_d7_3 ++ (n32_d7_4 ++ n32_d7_5))) ++ ((n32_d7_6 ++ (n32_d7_7 ++ n32_d7_8)) ++ (n32_d7_9 ++ (n32_d7_10 ++ n32_d7_11)))) ++ (((n32_d7_12 ++ (n32_d7_13 ++ n32_d7_14)) ++ (n32_d7_15 ++ (n32_d7_16 ++ n32_d7_17))) ++ ((n32_d7_18 ++ (n32_d7_19 ++ n32_d7_20)) ++ ((n32_d7_21 ++ n32_d7_22) ++ (n32_d7_23 ++ n32_d7_24)))))
theorem n32_l7 : LevelN true n32_T 7 n32_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n32_l7_0 (LevelN_append n32_l7_1 n32_l7_2)) (LevelN_append n32_l7_3 (LevelN_append n32_l7_4 n32_l7_5))) (LevelN_append (LevelN_append n32_l7_6 (LevelN_append n32_l7_7 n32_l7_8)) (LevelN_append n32_l7_9 (LevelN_append n32_l7_10 n32_l7_11)))) (LevelN_append (LevelN_append (LevelN_append n32_l7_12 (LevelN_append n32_l7_13 n32_l7_14)) (LevelN_append n32_l7_15 (LevelN_append n32_l7_16 n32_l7_17))) (LevelN_append (LevelN_append n32_l7_18 (LevelN_append n32_l7_19 n32_l7_20)) (LevelN_append (LevelN_append n32_l7_21 n32_l7_22) (LevelN_append n32_l7_23 n32_l7_24)))))
def n32_x7 := toC16 n32_d7
set_option maxHeartbeats 0 in
theorem n32_len7 : 1196 = n32_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n32_g8 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 1196) (nx := n32_x7) hs n32_cfg n32_l7 n32_len7 rfl
def n32_d8_0 := decStates xRoots6 wBank 10 48 [0x7000a42bc0014caf,0x7e00a1e5f8004d95,0x2fc170b0b709c2c2,0x5f8461616e15058,0x30bf0102c2fc020b,0x4497e00058578021,0x1e2fc2a078bf008,0x83c5d8000f15e01,0x1164bf0113e2fc0,0x22d17e000be578,0x7010522fc01158bf,0x4e5f8086097e290f,0x9cbf05c272fc100,0x21397e0c84e5f846,0xc272fc1609cbf00,0x150205f82e0817e0,0x40b040bd06c102ec,0x79cc0817e088205f,0x3f0b8102fcbb040b,0x17e0f8204f804081,0x2bc01040bf01010,0x205e802081760002,0x1331fc020]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l8_0 : LevelN true n32_T 8 n32_d8_0 := n32_g8 (decHints n32_P 3641 [0x3f44f15c5c27ff6f,0x1b24f1205df1b01d,0x15cf2f1256165210,0xdfabbb1bbabf01df,0x5f1bcc59fe3f1f01,0x15f59f559f1b59f2,0x1df59fab59f0ecc,0x511b05f137f35f1f,0x7f34f1f2f144f151,0x1bdc1b51bab1ab11,0x115b0f1bab1b1b11,0x1ab1ab5ab5f01df5,0x684df000c1fc1f00,0x200063e0384df000,0x1a0bb0bb000c1f00,0x45f7571e01755f,0x15100065f00a7a70,0x1e007f7e0a1a2e15,0x9f221a1a5a5a5115,0xf222784df22279f7,0x5df305df2202284d,0x262e2ff4df01e28b,0xa5df822bb2bbbb1e,0x1df1b12c0dfb5f13,0x11e84e21b2c0dfd5,0x2f51df221b1e51df,0x2061df228182e122,0xe281b81b1b111b22,0x1e2b181882e29af3,0x64df4b2b2b9d5df9,0x2b2b9b5df42b0c,0x475df855df2b32b3,0xa45df945df2b32b3,0x2b2b665df42b042b,0xf7b2b2ba1d2b2b00,0x1e2b32b31e2be55d,0x5fb447775752b2b4,0x88b255226621c42e,0xc6bf1dffc43368b8,0x6c43fcfc333fc6f,0xc7b4a40440ac4044,0x24fc1fc771df1fcf,0xc22fc14af1fc2266,0x4fcfc40efc8bfc8f,0x624241c1c1e46cf4,0x6406222446e62df4,0x243e28868863e204,0x4954f57f986e262e,0x1e41e8222e5f221e,0xb1e21e81e21e81e2,0xd3fcfc31d2dffc4,0xdac4b74b5c2df76c,0x4b3c4b8d4b970df8,0xc971dffc4bfc113c,0x1f71df1fc226624f,0xfcfc18bfc8fc22fc,0x4f90d4b4b0dfcfc1,0x4c6553df24c293c5,0x6462224c4c6223df,0x292263e286863e24,0x6cf97f414b4b189e,0x14b11e822274f224,0xe21e81e281811e24,0x4b0c0c34bd14df31,0xd4df3b4c4df3c4df,0xba70df5c94b3b4ba,0xfc1fc3cecec4b5c4,0xcfca70df871df111,0xf0c4b4b0c4bc7ff,0x624f61df7af450f5,0x57f98b888b211226,0x408c434e14df393c,0xdf46760044ab5df4,0x5df74646f35dfd25,0xfc7b44d404404472,0xf14a7f46af444fc4,0xfcfc497f4464f17a,0x8b888b2112266244,0xdb42b4024df2b41c,0xf745df404b414001,0xb1d1d4044044845d,0xc7affc4a7f4bc7f7,0x4b2e4141406f8aff,0x21c4114595411444,0xb211222d61df6664,0x124df63641c8b888,0x6405df6062223666,0xdf6661a5df3e6066,0x70df6bb6bb666b85,0xc6affc1fc871df17,0x18bfc8fc1e26624f,0xe1274f266224106f,0x114e5f266628b182,0x266265af28b884dc,0xf31818b6626770df,0x20e0c334b34bd14d,0xcf5c993b9bd4df3b,0x41dfecec95cacfa,0xdf881df9555fc5fc,0x9b81dffcfcacf981,0xc4481dfa81df499,0xb781df0c681df669,0x98b50f50f8beb55e,0x41dfacfacf581df,0x370702d2df773309,0x75d7774b79737733,0xb777bd73c78d720f,0xa5f1b70266207703,0x7757777b7870071b,0xb33b224df30d1e79,0xf4b3b3bad5df93b3,0xf3d4df3b03b0b64d,0xf1c4df3b03b06f4d,0xc3b3b5c90e3b2c4d,0x55b57573decec3b5,0x91df3b9773b091df,0x266203b3b03b3b4,0xc0e3b7b887b03b3b,0x3000424df0300,0x2e0a64df000884df,0x85df0002a5df0006,0x91df7a0bb0bb000a,0x78700026621e0570,0x52662000391df00a,0x2e023e0a88551b1b,0xba626262621e0baf,0x4b5e0524df001b81,0x95a8e0900fc5df00,0x291dfcaf959491df,0xdb55dbe81dfaaf,0xe50001ea000391df,0x2db552dba5a53e01,0x1e05a5a1e01ea1e0,0x964df7984df73003,0x4d70740472770330,0x75daf77eaf7e77b7,0xeb757591df47664e,0x2b4624df2b8b71c7,0xb404b454005db004,0xf7b1d1d40440442d,0xdfc91df4faf90a1d,0xd91dfb91dfb9fe91,0x5954554491e45454,0xdf43af66441c4554,0xb1c1c8beb55eba91,0x66326b26b63641c8,0x6864df666b84df6,0x2226660666605df6,0xf0df66bb6bbbb1e6,0xb0df7a1df5985dfe,0x624db0df8a1df45d,0x58b888b222f3f266,0xf55266603f2453cf,0x26628b885d5f5518,0x2266228b884dc554,0xe2b5888b62629af,0x5df2bbd5dff84df,0xb42b9d9d2bbb5df8,0x2b765df21f2b0db2,0x1e2b7b2b1d2b002b,0x84f0b1df2b2b32b3,0x77726f72b1df2b2b,0x5b1df26ffb21f21f,0xdf7e0df21f21faaf,0x7fb9f4b1df75f7e0,0xdf20f21f21f20ff,0x4df2b7e0dfbdbd7e,0x64499db4442bdb72,0x1d1d7b0dbdb0dbdb,0xf0c1df9b1df3bf7b,0x7ffb1dfcb1dfab1d,0xdbdb1dfdb1bfe7ff,0xbdbd61dfdb444949,0x422dbcbcb1edb99d,0xc2dbdb2a91df43af,0xdf5d1dfdbdb1c881,0xf3d1df772f5dfd24,0xda6f38fdb5df715d,0xb0d0fd0f08c448c9,0xbfc1df0e4d431df7,0xe5bfb5bfbf25df7,0xac1df48fd0f0d1df,0xcc1df75bf38f4b71,0x5b115bcb55cbfbfb,0x141f4b4bcbababcb,0x12561652192f1e4b,0xb16b1d0f1d0f16b,0xb4bab9b19b9b4bab,0xf5b1fb4b1045df0,0x4f15b9fb5fb5bfbd,0x13cfbabfbd0f5b19,0x2e151514b5b14b4b,0xb115b95b55bab1ab,0x5b115b12f5bab5b5,0x8c44415b15b5ab59,0xdf8c054df8cc84df,0x8c077644eb5dfd15,0x9c49c7b4d4d8c08c,0x9d1df68f8c7bf444,0x9c9cad1dfcb58fcb,0x8c8c2591df474227,0xf49ffb3131c881c2,0xb100d0f1fb3fb3a0,0x4b1fbfb622df1cff,0xcf0fb0cbfb5fb0fb,0xfcf3afb30ffb1e00,0xb4f0033fbfbf8ffb,0xf2ea1e090f4490f0,0xb00fb0fbfbf5fa98,0xa000a4f2e0b4f00f,0xc00229c363444323,0x464209c99c272df9,0xe0c72df09c0229c6,0xf3349c4443a88a1,0xc04a4a4e04490f49,0x90fa4f009c9c4009,0x7c323a400a2e0404,0xdf57c7c227c35395,0x4c67c28c7c57c523,0xc5033df57c2227c6,0x437c7c38b887c227,0x6c90f090f6bf0ac,0xe7c7baa7b090f93f,0x1f46cf490f1e7c40,0x236c6c90f93f91f9,0xc36c3e84df90f6c3,0x8c6c16c254df1226,0x6c1e54df16c22662,0x1e6c36c38b886c22,0xf0af90f0fc46c6c4,0x7c90f0090f90f39,0xf90f5f1df93f90f,0x7b90faaa90f7b009,0x4f90f4488f9e1df,0x91f90f91f91f90f,0xbbd5dff84df2b2b0,0xe1f02b744df4b2b2,0x2b32b39d9d2b32b3,0xdb2b42b92f815df,0xb1d2b1e0865df02b,0xb32b3002b02b2ba2,0xf0002bb8f9bf2b32,0xfa1e0c8fb4f3e0b4,0xcac1ea1e090f4490,0xac24ac5ac194df5a,0x366ac3ac322ac666,0xdf5ac2c15df4ac36,0xac8b88ac22ac5095,0xf0eac3ac3acac40e,0xf440404047c44488,0xb40440444fc1c42a,0x94df5004aa4478f7,0x225d6664205d55d3,0x5d0225d363664323,0x5d0a88a1e0795df0,0xecf45d343435d400,0x44abf404f0c8f05d,0xa0004040008e1df,0xaa44a8fa41e0a41e,0xf9c2296614442214,0x6464209009c9f62d,0x1ca1c888aa1e0229,0x541494441fbcb4fb,0x995f430f30fa4e0,0x900202dfcb4a4f,0xffb4ba41e0500049,0x2b4b773fbfb36d2d,0x4b1b0df8d0d4b90d,0xc4b4b32f3c4b4b8d,0xf0ff0ffb116c2df3,0xfb09fb5fb0fbd4f0,0xfb30ffb00fb1d8f1,0xb4b7fbfb1fbfb17b,0x3df04b04b1b0df74,0x4b4b12e2df4b1e5,0x1aaa13e054145100,0xe04b3e00f2dfa4ba,0x2df00955914b4b1d,0x11e051511ea00070,0x111e05a5a1e0a1a,0xbfb14b4b31013133,0x2e15151c0f4b4b34,0x1f0f0e4bab14bab,0x11515104b5b14b4b,0x1ab119a0df19a0df,0xfb5fb5bfb28f5bab,0xb9a0df5b12bf15b9,0x15b95b55b3cfbabf,0x115b12f5bab5b5b1,0x22115b15b5ab595b,0x32294b917f3dfcb9,0xc692db944399c3df,0x98b29780df222964,0x991553d3df8b9888,0x110fbfb0cbbbf01,0x9f02df7b30f30f7b,0x94780dfdbf5fb5fb,0x9cbcb99780df9949,0xfb1fb33141ffb41f,0xf94b94b2b4b774b,0xc4b4b20f4b6b0df2,0x4df3c4b4b7b0df3,0xfbfbf0ff0ffb011c,0x9fb5fb0fbd4f000,0x30ffb00fb1e8f1fb,0xb29f4b1fbfb17bfb,0x4b6b0df74b4b70ef,0x4bfb1a24dffb9331,0x22b9773fbfb333fb,0x8898b29780df2266,0xfb1fbfbc14df8b98,0xdf04b1fbfba22df9,0x2df1fb09fb0fbb12,0x7bfb30ffb00fb122,0xdf79971efb50efb,0xefb4b4b14bfb1978,0x4dfe24df4b3b3b30,0x41f41f3b94b94b13,0x6f9b0df46f4b4b3b,0x47f111c24df3c4b4,0x2dffcf232df4b14b,0xbf0ff0f47f041f21,0x559049f13f0003bf,0xb7b30f30f7b01109,0xdf341f41f3b4b4b3,0xb4df4b3b3b34bb24,0x4b90c01f4b2b4df1,0x4b4b5cf0ff0f5c0c,0x1fbdd4df3c4b0eec,0xf512df114b14bfb,0xbd7f16f4b3bfbfbf,0xff0f3b94b94b3b4,0x3f03c30f30f4b3bf,0xf7b01109559049f1,0x24df4b4b17b30f30,0x4baa1c04df4b4b1c,0xbaaacb5df315df4b,0x10b1958b18b54b19,0xdf4b10b14b15b0df,0xa98f09fa4b14bb22,0xdf1a95597babab7b,0x4b4ba15b0dfa1912,0xf1151517b1a1a4ba,0x5a7ba7ba14b15b0d,0x11aab557ba11a1c5,0xd24df232df35115a,0xf003329fd0f2f5df,0xda6f13f331e1f0c4,0x48c33d4fd0fd0f19,0xa09f0e4daa1e08c4,0xb0028fc22df215df,0x7100c4f00ebf000f,0x2df7802df113f4b,0xa1e0cb55cbfb0009,0x4be24df2ba30f30f,0xaa1e0db44db0002b,0x16f315dfa4b1da1d,0xb13ffb0b4fc4f04b,0x2e0905ae063fcbff,0xf30fa1e09559a0a,0xf1034df212df31a3,0x3f87f63f0003fb94,0xdf19cf1256165213,0xdf1015df124f14a5,0x1bbbb6a0df30f6a0,0xdf6a0df912dfabbb,0xf1fb0bf512df1415,0xbffb5fb0fbebf02b,0x6a0dffb30ffb000d,0x10702df087f63f00,0x1105f1132df11515,0xf0202df050ab130f,0x502df402df01612d,0xf6a0df5115a030f0,0x4b1130f1ab530f30,0x16b3e04b4b1134df,0x4b11a0df1054b195,0xdf3c4bab14ba4b10,0x7f4b14bd7f4b1cb5,0x109559fbf26f85f6,0x3caa3c1a0df0187f,0xb11a0df105151000,0xc01109559ab1a104,0x105a5901103caa3,0x22df3fb4b47f3fb1,0x7f16ffd5df822df7,0xff0f3b94b94b01fd,0xf3b0df30f4b3bf0,0xb9a0df4bb22df3c3,0xb9fb3bfbc22df3b4,0xfb0bff0f3bf02dff,0xb0dffb30ffbf0f3b,0x3b102dfe22df03b3,0xf3b602df99922df0,0xf30f3b0df3b1ef0,0x3b95f3b93b3b0df3,0xff0f3b3d3b30f2e,0xb930f30f3b0df3bf,0x4df4b31f0f3b30f3,0xb05e28e034b4b123,0x89b19b80b16b2e06,0x4b14b632df4b10b,0x8000532df001e21e,0x81813e03e23e01e,0x1e01e200fe]) (by decide +kernel)
def n32_d8_1 := decStates xRoots6 wBank 10 48 [0x72fc0a1fc02028bf,0x2e5f8160b97e1502,0x5cbf008172fc750,0xb95e0082e5f808,0x7ca31fc2d05cb700,0x390be000485788c3,0x40229cbf008c22fc,0x70461517e0d8545f,0x3f10c2a2fc0b0a8b,0x17e3a0545f832151,0x22fc160a8bf0042a,0x365f8460d97e0185,0x6cbf0441b2fc0b0,0x20d97e5d8365f8ea,0x1b2bc0206cbf06,0x18365d8080d9760,0x47f010132fcee1ec,0x30465f8341197e09,0x408cbf008232fcd,0x1195e008465f8,0x11fcef1fc2d08cb7,0x4c5787]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l8_1 : LevelN true n32_T 8 n32_d8_1 := n32_g8 (decHints n32_P 3799 [0xf102df34bb24df3,0xcf00e3b33fb3f0ff,0xfa0f5c0c990c02f7,0xfb43fecec43f5ca0,0xf642df8cffbb42df,0xf19f842df252df8c,0xdf562df77ffbfba0,0xf3b342df102df662,0xb042df462df5cf7c,0xd52dff42df142df3,0xfa0f3b242df481df,0x43ff1ff1f43f3ba0,0x3fa0fa0fd32df22f,0xf41fc42df3fb43f4,0xdf049f33bd0f9c1d,0x2df5cf03b3fb3e42,0x6a52df2932df9d46,0x6b3b2652df6a61df,0x1f0b43f6b3b1ea0f,0xffb0b43f9bf1f9bf,0xdf4cf3b642dffba0,0xdffb942df3bfb162,0xfa0f3ba42dffbb52,0xf1ffba0f3bfbf52d,0x62df852df3b43ffb,0xdfd9f442df3b49f3,0xf3b542dff61dfc52,0xf1ff1f43f3ba0fa0,0xbe52df552df3b43f,0xa0f3bf32dfe32df3,0xbf1f43f3ba0f0e3b,0x3ba0fa0f3b43f3d3,0x1f3b43ff1ff1f43f,0x9c249c4332a0f3bf,0xc2df0d39c9c33342,0xd0d8d775d0d4b0d3,0x9cd20df0d3c0d8d0,0x9c209c672df00c0e,0x72dfdc9c0229c646,0xe9c7b889c009c9cd,0xd70d754f0d1e9c90,0xf24942120dbd0e0,0x1310fa63df341421,0xc11cc5b5b55110f9,0xc0c9cb40f40f10fc,0x2210f09772df09c9,0xb887b0dcdc024696,0xb62df10f999c99c7,0x55b910f9c62df10f,0x210f12f10f10f55b,0x9c333429c249c433,0xd11cd7755199139c,0x10f0e9ccbababcbc,0xc9c182df872df9c0,0x9c0229c6469c2009,0xc9c009c9ce72dfdc,0xe9c99c1c7b9c8889,0xa1fa1fcb95757993,0x794df0c30c334df3,0x245d4df420c24b0c,0xb3b90c40b4df420c,0xfecec0c5c0c0c5c3,0x72df910f99c99c50,0xdf9c9c0c472df0c5,0x372df57f0c95f382,0x32dfd32dfb72df00,0x81df6220c0f32dfe,0x7b887b00c0c02465,0x430c3d0e0c3b0c3b,0x20448c48c3348c44,0xa3e033428c264633,0xdf8c40009c0044d4,0xb72df90282df0972,0x409c048c962df9,0xa88a1e024676227,0xb444db2bdb42ba40,0xdb26462db2901e4d,0x2df41d1da3e04442,0xf9c0282dfc62df38,0xdfdb4d62df9cb72d,0x4db00091e0a72,0x2464622dba2e0409,0xdf232a400a88a1e0,0x2894df2223222434,0x222000622644df22,0x222505df2225a5df,0x9c472df9c82bb2bb,0x2209c972df0b62df,0xf01e8000222f72df,0xe5f1e20202dfa72d,0x8a62dfdcdc172df2,0xdc0dc020022001e,0x2282e2082df22808,0x2e24223222321e82,0xc572df9c86e24226,0x222f72df2e21e499,0x24466072df2e41e8,0xe81e24066041e81e,0x4341e26888683e21,0x444bf4444b434242,0x46beb04363604666,0x49b49b40b46beb1e,0xdf4499c582df9c0b,0x82df4eb4661e4782,0x1e48b9c1c9c4eb46,0x1c8beb44eb466449,0xeb1e4eb41e648b1c,0xb64646eb6eb8b2e4,0x434a9f444344eb4e,0x41e6046660424240,0x40b46beb1e46beb0,0xdfb82df90b49b49b,0x4646442af1e49882,0xeb4c82df4eb982df,0xd82df448b1c1c8b4,0x44eb4466a82df1e4,0xb41e648b1c1c8beb,0x64eb46eb1e4eb44e,0x1b383f4eb4eb6464,0xb9cfef1df306b06b,0x7c1df4c1dfa94df1,0x1ff92df1b544df1b,0x21b6dc61b2dcc,0xbbbabb1b401dfb0f,0x3fa92df83f401df1,0x92dfb92df0492df8,0xfdc83f592df083fd,0xfaa83f000692df83,0xfc92df792df0401d,0xc892df0502df402d,0xb1b992df292dfdcd,0x1dfaa401df392df1,0xdcbaf0e92dfdc040,0xf007f00f92df1b00,0x1bdc401dfa0a401d,0xb0fdcaa401dfdc1b,0xb80b80b80b1ba1b,0xf8a2df1e01e21e08,0xe07a2df6a2df9a2d,0xe24e0aa2df001e21,0x3b69fa34df3bde01,0xb9d02f3b96f0a4df,0xf0c3b3b2f4df91e3,0x3b3b5c3b3b5c4d4d,0xdf76d4df3d3b0eec,0xba2df5bba2df7ca2,0xb000e3b773bda2df,0x42c142df3b042df3,0xc7baa7b03b3b02c4,0xcdd5df3a4df0c990,0xc3b0ccd4df3b690,0xecec0c5c0c0c5c0c,0x2df910f97c97c50f,0x2df2b2df7c7c0c0b,0x2c242df1b2df2c60,0x1df0c681df0c220c,0x50f8850f20c0c278,0x7700737389f77303,0x70077fe2df7703b7,0x71bbe2df1b702c74,0x7ec2df7737b7a700,0x7cc2df91e72b7337,0x78d720f72c2df0d7,0x74c2dfbd7732f3c7,0xfab2df74b3e74b77,0x323bd7720f799b2d,0x7c55227c3634c57c,0x67c247cb23df7c0c,0x133df57c2227c64c,0x97c538b887c227c5,0xd70d97ac0d3357c,0x90d90d8d0d0d8d6c,0x9b2df91e7c57c7c5,0xd20df90e0d4b0d0d,0xf33af3df4b330d0d,0x1514b14b103fe3e4,0x14b14b1ab1ab2e15,0xab162f11162f1515,0xc62f1162f9559ab1,0x5ab5951153cabab3,0xb4df7711162f162f,0xf170975707703b72,0x3737b7a70071044d,0xd79777fb77717717,0x4b3c73c78d720f70,0xc4df0d6c1194b777,0x246c854df6c0c6c4,0x26c1f54df16c2266,0x6c16c36c38b886c2,0xdf0d7fc0d6c6c16c,0x2df70d0ddc2df8c2,0xc2df0d0d8d7c0dbb,0xf3c0d0d8d8d0d0db,0xf4bdb2df3c0d0d32,0xd93c4b2e0d4bab2d,0xdf773033b77790d0,0x6620770007373705,0x70071b7f4df1b702,0xdf1e737397777b78,0xd720f79c1e74b7c2,0xa2dfbd7732f3c778,0x1f01f0e2b770d76,0xb2bbb5df805df2b0,0x32b39d9d2b303002,0xdf2b0db2b42b002b,0x2b002b2b965df8f0,0x2b2b4b0e2b7b2b1d,0xdfeb2df2b32b32b3,0xf7774b74b2b2bfb2,0xf994bfb8f0df8f0d,0xdf9f0df8f0df8f0d,0x8f0df8d0d990d9f0,0x3c3c9f0df8d8f0df,0x5dfac9ac559f0df,0x2322ac666ac24aca,0x5ac222ac36366ac3,0x8b88ac22ac5195df,0xac3ac3acac5acac5,0xd4bacac0c2df9ac3,0x82df7970d7c0d4b0,0xdf98dc80df94bfc8,0x9c2dfd80df98dc80,0xdf095d55932f3c99,0x225d6665d205db05,0xdf95d363665d35d3,0x5d5895df55d08a4,0xd5d55d5d57b885d0,0xf94b1e90e5d35d35,0xd7cb2df994b91c2d,0x460df9770d9c0d70,0xdf98d460df98dbd9,0x932f3c99ac2df560,0xf7c2240604c54020,0xc64255db47c4323d,0xb488844255222464,0x4504472c97623df8,0x7b01b1b044b00549,0x49d2df9b2df97baa,0x44b454548d2df2c4,0xdf4b5b441c41e544,0xf5b35bf63df3df3,0x5b5b955b5b11c0fc,0x5bcc11cc173df10f,0xf12f5b5b40f40f5b,0x15b001773b4b273d,0x5b5b09444b04b5b,0xd2df4b74b77baa7b,0x5b15b15bbd2df5bc,0x2c402012f5b115b5,0xc3df3224040ef3df,0x2464c64244db434a,0x3df8b48884424422,0x4b2c6e2df4b44dc,0xb07700441f2df42c,0x4ed2df7baa7b01b1,0xc449444dd2df4747,0x41c1c2e4fd2df442,0x112b73773634df77,0xd117104df9779577,0x4dfa1f77a2fab77c,0x72f2df7705b77720,0x1e2df9774477007,0xa770071bce2df1b7,0x1713e74b77b7b77a,0x7330a1f7117594b7,0x3773337070834df7,0x4222764c672772b7,0x7b14df8b77887727,0x2df7704b78e2df77,0xe2df1b704700773f,0x747777b7a70071bd,0x4df6c1c77474793e,0xdb4845df4b46c493,0x4211222464c64211,0x2df7354df8b48884,0xe2dfab2df4b4b77e,0xdf44b04443e2df44,0xf1b4b044b00446f2,0xaaa4b7b0041bee2d,0x544b1e41417b7b1c,0xdf3b341c1c411459,0x1f3b333b3b69fa34,0xb09d02f3b33001f0,0x3f4df91e3b333b03,0xb3b5c494df0c3b3b,0xf3d3b0eec3b3b5c3,0xdf4b5b4b74b7b94d,0x3b773b9e2df3bae2,0x42df3b003b3b4b3b,0x2c442c0442df3b3,0x1e3b97baa7b03b3b,0x3000c34df0303d,0x21e03b5df64e033f,0x6a5df000594df,0xbb0bbbb1e0994df,0xdf79e2df7c94dfa0,0x7470005f2df00bd2,0xf2e0a7a7000dd2df,0xd2df443e2df0702d,0xaad2df1b1b5e2df8,0xf2df2e08f2df001e,0x4a4a41b1bdca5e09,0x1f003000301ba1ba,0xe2df7de0154df00e,0x2df747000cd2df7a,0xa7a70005f2df00ed,0x74bac1df4f2df4b7,0xa1e09d2df444e2df,0x73e09d1df474471e,0x97e04a4a1e0aa7aa,0x459957e0400224e0,0xdf45454fd2df4545,0x1ea0008f2df000e2,0x1e054554b5545595,0x3e05a44546e0a5a5,0xfe0454457f2dfa44,0x4bbb2dfdf2df4b08,0x1e8000ef2df001e2,0x1e21e01e81e01e2,0x373007a6f730031e,0x7b6f08c7474b7703,0x7613df7e77b74d70,0xdf7f03df777c13df,0x3dfcc1df75bfb13,0xf7413df777403dfa,0x7bd720f7b6f7ad1d,0xff03df37070737bd,0x27073737079db13d,0xb72c03df676013df,0x6b20fb6f7b6fb6f6,0xf70bbd9b79bbd0b7,0xf603df7813dfd03d,0x3df7113df2e7703d,0xf20f7513dfb6f780,0xdfe03df7bd7bd7b6,0xdf7902df802dfa13,0x64f213dfb03df903,0xb6f20f503df303df,0x89fbdbd89f20fb6f,0x20f7962df7313df7,0xb6f20fbd7bd720f7,0x89fbdbd89f20fb6f,0x4500289f20fbd20f,0x60f293df30052429,0x1b1b0460f0440443,0x723df58c47baa7b0,0x84255226627c7c54,0x3df60f447c47c8b8,0x22e460f4f13df4e1,0x7c333527c297c533,0xb06c2c0440ac437c,0xc57c7c7baa7b01b1,0x57c7c633df823df7,0x2227c64c67c247c9,0xc7c227c5233df57c,0x47c123df8b7c8887,0x953441c1e42c3e7c,0x269633290c3350c9,0xc0c3b0c93b33520c,0xfecec0c5c0c0c5c0,0x3df0c95557c57c50,0xc9733df7c7c0c92,0x42dff23df40c4b0c,0x255224c696220c45,0xd34df30c0c8b888b,0x7208ce05df04438c,0xc97528c29e25df52,0xb4d4d8c08c8c08c8,0x8cd23df4447c47c7,0xd2df533df8cc23df,0xdf5f23df9423df59,0x48c503df403df303,0x255226627c7c497f,0xbdb92b8c8c8b888b,0x6002005db9950442,0xdb0dbdb0052db264,0x733df7b1d1d7b0db,0x3df7cf13df533df9,0x23dfdb9023df7cf2,0x44b4db4445945dbe,0xbcbcb3e51c1cdbdb,0x88b255224c69622d,0x2e34df232dbdb8b8,0x22f05df202622322,0x4df2227a5df3e202,0x3df582bb2bb222a8,0xdf7cc23df7c57c92,0x1e83e2333df22e13,0xf2e28d2df5e23df5,0x23df1e21e81e5274,0x3df221e8292df55a,0x223222321e84e243,0xc9586e24c2e29226,0xf2e247cd23df7c57,0xb545951e8222333d,0x46641e81e254c664,0x1e268683e21e81e2,0x5046663520d2537c,0x525363625054bf99,0xb8b6b5721df5956b,0x33df950b59b99b50,0xc47ca33df7c957cc,0xeb5b33df5eb0d667,0x8b7cd20df7c721df,0x1df5551e65445945,0x648b8b598b559572,0x658b41c4eb55eb46,0x395eb5eb68b68b65,0x504666354b2df995,0x9506004c62505292,0xb6b5a40df5956b52,0x99950b59b99b50b8,0xe1dfe33df45cb2df,0xbd33df4c64c64c48,0xba40dfeb5f33df5e,0xf958bb40dfb40df8,0x564c66695495043d,0xeb55eb46648b593e,0xa40df54c658b41c4,0x82f5eb5eb68b68b6,0xf43df1316b8d6b13,0xdf115df107d2df5c,0x656125017c1df5c1,0x1dfabd3f743df121,0x1d01df1bbabbb1d0,0xdf182fe43df843df,0xdf82fb43df82f443,0xd643df82f582f543,0xd01df82fab82f0e8,0x5151ad2df1c43df1,0x34f1f43df1743df1,0x55943dfab1ab117f,0x92df11a43dfa62df,0x5d01dfababd01df3,0xd01dfd5f51d43df1,0x1ab1ab5ab5]) (by decide +kernel)
def n32_d8_2 := decStates xRoots6 wBank 10 48 [0x32fc1a02cbf16c5f,0x165fa1c0597e0881,0x2cbf1d00b2fc020,0x20597e020165f88a,0x40b2f40002caf00,0x3faaa3f8040597c0,0x411068bf8707d870,0x78040d17e0c8345f,0x3f0041a2ec00068a,0x225f80c3f802031,0x4044bf008112fc43,0x895e008225f80,0xc112dc16044b70,0x7b98ee320fe550fe,0x7cfc1df741ed0c17,0x3a97e3a0ea5fc242,0x50d1fc021d4be004,0x117e0c9ac5faf63f,0x3b2fc432ecbf0041,0xfe548fe408fe009,0x2e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l8_2 : LevelN true n32_T 8 n32_d8_2 := n32_g8 (decHints n32_P 3448 [0xb80b80b80b80b80b,0xb2df953df4b5e280,0xb9e1dfa53df7b4bd,0xdf7b222c53df3e27,0xf00102fe27b4bb53,0xbd0f5b100f5b763d,0x63df0333563df005,0xf005b5ba93df5b2,0xaa7b05b5b060f446,0x3df373df5b135b7b,0x5b55b334b15b5bd7,0x5b40f5bcc11cc10f,0x335b333563df312f,0xb363df33663df5b3,0xf92215b5b463df5,0x433392210f6614c1,0x10f64c692494d3df,0x8b888b210f10f222,0xf10fe73df910f135,0xb10f773df5b4b110,0xf40f10fcc11cc335,0x3df1e3533393cb40,0xb910f10f910f9996,0xb0017792f5b4b3b4,0x5b5b09444b4b5b15,0x5b3f63df37baa7b0,0x3df5bc63df4b74b7,0xb5bc0fc0f5b35bb6,0xf5b5b955b5b11335,0xb5bcc11cc063df10,0xdf12f5b5b40f40f5,0x115b54b5b15b1163,0xbed4df3b33312f5b,0xfe4f5c0c4b90c3b4,0xf4e33cecec4b5ce4,0xf1339353563df356,0x3c3ab3e4fe4f3376,0xf66f5b4bf73df333,0xcc10f5510f5b642d,0xb93c40f40f3ccc11,0xb1615df5b9001773,0x66205b5b0005b4b5,0x7977b887b05b5b02,0xb473df5b3873df39,0xb4b5b1383df5b915,0x5b5bcc11cc10f3e5,0x2df12f5b5b40f40f,0xed4df4b5b5b55b7a,0x5b4b4b14b5b12b2b,0x4b92f5b94b94b00e,0x4b2b3cc3fc3f4b5b,0xf3263dfb73df4b2b,0x92f673df763df366,0xfc0f34b4b1083df1,0x5115b32b3c0f083d,0xc10f5510f3c3c115,0xf3c40f40f3ccc11c,0x715dfb73df033356,0x100c63dfd0fdb5df,0xfd0f19da6f66f00,0xf08c448c00f63dfd,0x4d4d7b0a11dfa11d,0x335b35b2e356f37b,0x3dfc73dfa11df5b3,0x1cd2df28f683df18,0x3df7603df166f4b7,0x11cc10f5510f3370,0x1f4bcb40f40fcbcc,0x4b1815df0012b2b0,0xb634df534df4b04b,0xd7b0c0fc0f0db44d,0x6f4bf73df2b7b1d1,0x3363dfc73df4b2b8,0xf973df763df366f,0xb0e5b4b4b14b5b1c,0xb5bc0fc0f5b94b94,0xc1155113c23f23f4,0xc11cc10f5510f3c3,0x376f33c40f40f3cc,0xf1a15df673df011e,0x256165210b63df94,0xf16b0ecc5c16bcc,0x340f40fbb1bb40f4,0x3e3663df5e376f33,0x583df973df11e3cc,0xdf15151bd2df2bf1,0x40f1443df1cc1073,0xb62df55473df40f1,0xe40f492df11573df,0x40f540f540f51151,0x1f86ff73df140f1,0x5b4b4b083df04b5b,0x734dfe63dfd63df0,0xb5b1ec0f5b94b94b,0x183df5b3c23f23f4,0x2b463df5b2b683df,0x2b863df32b483df3,0x3dfc0f5b963df2b9,0x2b23f2bc0f5b2b58,0x5b4b9a0df4b6f0df,0xf5b5bc62df95b99,0xf6f0df5b5bc0f5bc,0x83df6f0df12f5b23,0xc0fc0f5b9b1df992,0xdf23f23f6f0df5b,0xf0df5bc0fc0f5b6f,0xf5b23f5b923f23f6,0x1514b14b16b3e3c0,0xf4b1333ab1ab2e15,0xab2e151514b4b186,0x8cf983df783dfab1,0x4f11e4f9559ba2df,0xe4f95593cabab3ce,0x1153cabab3ce4f11,0x18e31ab1ab5ab595,0xe204b4b1b15df4b0,0xb19b80b16b2e26b6,0x83df4b106fe30b89,0x28818817e24b4b1c,0x215e08e39e21e85e,0xb16b2e06b0256165,0x8fe30ba9b19ba0,0xa15e09541454b15e,0x1e05a5ade0aaa1aa,0xea1e09444b1e01e3,0x2e04a4ade000fe31,0x342240604c60f402,0x64c6423394ec3df4,0xf348b8842442224,0xf0193df60f693df6,0xb0330044b93df460,0x4333437baa7b01b1,0xc4460f44093df1e3,0x94df60f40208c441,0xc14454df1224040f,0x211222464c6426c6,0xc60f3793df38b884,0xf0444393df46c46,0x460f0044d93df46,0xb0041b993df1b60f,0x3df7b7b1caaa60f7,0x33b41c4460f1e449,0x3b3b96f0a4df3b3b,0x2f3b03b0904df4b,0x41fb24df3b03b09d,0xc3b3b5c0c3b93b33,0x63df3333decec3b5,0x3df3e33b3563df35,0xb000e3b0a3df3b89,0xf0942df3b842df3,0xaa7b03b3b060f446,0x2a4df0003037b,0x20006000333804df,0xb0006b000c1f06b0,0x33663df2e3a0bb0b,0xf93df001e306e303,0xfe13df44393df000,0x1ea543df1b1b593d,0xb1bdc1e0592df6e0,0x1f001ba1ba4a4a41,0x900824df004b4e0e,0xa3df893df2babe0,0xf32b463df363df2b,0xb42bf83df32be93d,0xf93df00093df2,0x44493df000a2ba2b,0xc93df1ea3e0f13df,0x1e01ea1e0ab1df44,0xdf9d1c3df1e04a4a,0x2b005b0c0fc0f863,0xc1df815df00f83df,0xb44db32b2b04b4be,0xb1d1d7b000f00f0d,0x6c3dfbb3dfab3df7,0xf8b3df863dfeb2df,0x83df9bf5c3dfeb3d,0x3df1c3df1b3df2bf,0xb3df84f0b1df2b3c,0xf00f00f2c3df00f0,0xf0e5bfbf5b9a3d,0xdf9b3dffbfcbf00f,0xfc6fc6f00f00fe81,0x7fb91df6b3dffa3d,0x6dc6f5b00f00f5be,0xd3c3df1b3dfc6f6d,0x5b0ba3df3763df9,0xdf92fda3df35b32b,0xf23a3df35bd0fdc1,0x8a3df6c61df62b3d,0x6f6b5b1e00f6b5b2,0xbc6f9b6d9b6d0bc,0xdf2bdb3dfca3df2b,0xfea3df5b763dffb2,0x3df2b5bb8f2b0c3d,0xdf00f5b7a3df2b3b,0xf2b4c3df00f7b3,0x5bc6f2b6d2b00f5b,0x3dfaa3df5bcbf00f,0xf00f5b023df8af4b,0x5bc6f6d6dc6f5b00,0x2e5bd62df5b5b3df,0xb00f00f5b12f5b6d,0xf5bc6f6d6dc6f5,0x4df4cb0025500f5b,0x4401991004242d9,0x3df37baa7b011077,0x944bc3df575743fc,0x4244222464c64244,0xc41c4491e498b88,0xcdd5df3a4df0c0c3,0x9620c2704df4b0c0,0xb73fd14df0c20c26,0xc5c333b0cfd4df3,0x33350fecec0c5c0c,0xdf4e3df3e30c3939,0xbd3df40c0d3dff02,0x881df6220c4a42df,0x8b888b20c0c224c6,0x8c3450f0c0c1d3df,0xf8c0504df8c4a4df,0x2008c8ceb5dfd15d,0x33008c28c264600,0x3337b4d4d8c08c8c,0x2df2e3df1e343434,0xdf803df9bd3df9ed,0x278c6d3df338c5d3,0x88b28c8c224c6762,0xdfdb44140df8c8b8,0xfe15dfdb04bdb5a4,0xdb2db200dbdbfb5d,0xdb2db2575df955df,0xb02b2ba14df914df,0xe3df7b1d1d7b0dbd,0x93df2e3df963df4,0xb42b7a3df3bd3df3,0xf444949db7d3df42,0xb9d3df990edb8d3d,0xf2cbcb1edb3e3dfd,0xbdb222db64c6ad3d,0x323c5fdb8b888b2d,0x604df2227a4df222,0x23330222025df202,0xb2bb2226b222626b,0xdf1e322e328e382b,0xdd2dfdbf7d3dfbc3,0xfcc3df222fd3df22,0xf221e8643df15fe2,0xd3df2d3df2221e3d,0xf2e21e8692df45fd,0x4b2e26222e82e2f3,0xc0d3dfac7e24c3e2,0x63ac4ac5d3dfac9a,0xe8222fd3df224c36,0x41e84e2498d3df41,0x1e81e2982df464c6,0x6886ed3df84c81e2,0x202220292e263e28,0xd3df5d22285e24c2,0x35d45d6d3df495d1,0x82221e3df224c366,0xf493e3df9d3df41e,0x33df4c64c64cfd2d,0x1e21e84e21e81e2d,0xe2868860e3df84c8,0x3ac210f2cb396661,0x9fcb125df6e3df04,0xbeb3ac1e6310f04a,0xdfcb980df980df6,0xcb9bcb0b8b6beb98,0x3df5e3dfac0b8b9b,0xe3dfac90c2dfacae,0xdfeb10f1e6ac4ac7,0x80dfebac9e3df980,0x3df48baca80dfac9,0xdfeb10f6610f498e,0x6648b9cb8beb9980,0x6eb8b41c4eb44eb4,0xbeb8beb68b68b6eb,0xa4dfbe3df4b96668,0x22c344b94b2df2c9,0x5d0606360f34260f,0xc160df160df6beb3,0x2c0b8b6beb160df2,0xe3df5d0b8b9b2c9b,0xd1f3dfde3df495dc,0xfeb60f1e65d4ecf5,0xdfeb5dfe3df160d,0xdf48b5d260df5d16,0xf0e2df490f3dfee3,0xb9160dfeb60f6660,0xb46648b9260df8be,0xeb6eb8b41c4eb44e,0x38beb8beb68b68b6,0xfe31e25e01e21e,0xba0b1e39e01e85e0,0xe31e0a0b40b1e0a0,0x3df448f3df1e000f,0xfe3de01e3de012,0x4a1e01ea1e09444b,0xfe3de21e31e04a,0xe21e2df4bff3df4b,0x1e31e21e81e21e81,0xb7b0ba2f0ba2f0b,0xe31e0b8b0b8b0b7b,0x4b7b4b004df7b00f,0x11dfc11df0b98b8b,0xb7b0b1c7b8b7b0bc,0x5b7770b8b8b0b0b7,0x7373225df77303,0x467200779f4df770,0x71b8f4df1b702276,0x77977b7b77887700,0x179c1e7191777373,0xfa1f77a2fab77cd1,0xfc0f0e2b77578a2d,0xb2c5df325df2b0c0,0xf3dfcf3df2b002b2,0xb2b2b275df42b2bd,0xdfdf0df2b0ff3dfd,0xa1d2b2b002b2ba65,0xb4b2b004df7b2b2b,0x771710e2b32b31e2,0x3c1155114bdf0df7,0xab3ccd11cd95593c,0x9f3df33e4f333cab,0x4b14b109fe3af3df,0x4dfab1ab2e15151,0xca2dfb42df404df3,0xabab3ccd11cd9559,0xab3ccd11cd95593c,0xd5ab59cd11cd3cab,0xfc6173f4b311cd1c,0x4b1425df4b012223,0x6b2332e24b23204b,0xb89b19b80b16b2e2,0xfc4b1fc704df4b10,0xf3e2193dffc504df,0x4b18fc8fc222604d,0x281815e24b2224b1,0x11e286e21e84e292,0x1e03fbd0f141f4b3,0x5616521332e04b03,0x9baa0b16b2e06b02,0x1bf3df0b4ba9b19b,0xb1e04b1fb904df4b,0xb000804df009fb5f,0x1511e04b000afbaf,0x5a5ade0a1a13e05,0x4df2c6c3236c6c1e,0x4df6c1226c36c39b,0x6c4b16c6c664df55,0x16c2226c64c66c24,0x886c6c226c1064df,0x6c36c38f3df8b6c8,0xdf42c0fc41e6c46c,0x1b2c07c2c0044b04,0xaa2c7b0041ba04df,0xc4442c4447b7b1ca,0xc0f2b0001e2b41c1,0x2c5df325df2b0c0f,0x2b00f00f2b002b2b,0xdfdb2b2b375df42b,0x2bb65df72f2b05f3,0xb2b2ba1d2b2b002b,0x4df214df2b6f3df7,0x714df314df0e2b81,0xb3614df414df0e2b,0x2b514df72f2b2b32,0x2f77767f7e04df2b,0xaf114df67ffb72f7,0xe0dfce0df72f72fc,0xc91df014dff04dfc,0x1f72f72f61fcb1df,0xe0df42f42fce0df6,0x3733b4df7730377c,0x1704707701791007,0x737b7a70071144df,0x2266277fb2e75773,0x1e2b77798b787274,0x4b2b2b3e5dfec4df,0x5dfb25df2b0c83df,0xdf2b32b3002b2b4c,0xdf2b32b3975dfb55,0xb2b0db2b8c3df7c3,0x1d2b002b2bc65dfd,0x2b2b32b31e2b7b2b,0xbdbdb7779791e2b4,0xb22662cbcb1edb9f,0xbfc6668b888b2dbd,0xdffc4b4bfcd14df4,0xffc0c1e6fc4fce14,0xfc73febfc124df73,0x14df24b8bfc870df,0xff14df0420c3fc3d,0xfc0436f9f1dff35d,0x1e73f6beb30c1e63,0xf9b870df0b8b6beb,0x24df40b8b9b870d,0x223df0c64c60c44b,0x70df8beb73f73feb,0xdf464c648b870df8,0xb8b41c4eb44ebe62,0x60c6c70df0c6eb6e,0x700073feb73feb4c,0x8c1e673e097224df,0xb7a7a7000424df00,0xc2df76f4df324df4,0xe637003030004b9f,0xa0b76b2e06b038c1,0x524df000ba9b79b,0xe01ea1e08c668c00,0xbd0f4b1e06a6a00f,0x4b4bfbb24df4bfb4,0x8ffb2f5dfd24df3b,0xf3b9c3dffb9fb3bf,0xfb41f3bfb034df41,0x4df04b9b0dffb46f,0x24df33b03b3fb3b2,0xdf33ba0fc42df9df,0x3b21a3df69692924,0x9b0df6b3b1e41f6b,0xb0df9b46f9b46f0b,0xf134dfe24df3b0b9,0xb94b94b2e2df3b41,0x6f46f4b3b41f41f3,0xe3bf62df3b93b3c4,0x41f41f3b3d3b46f2,0x3b946f46f9b0df3b,0x41f3b41f]) (by decide +kernel)
def n32_d8_3 := decStates xRoots6 wBank 10 48 [0x73c07f1ac7f3b07f,0x7600086578042197,0x507f84c7f004432,0x25f8a23f8082897f,0x64bf010192fc0206,0xc96e00032578020,0x43a1fc03064b7058,0x78943f8983fc2a3f,0x3d1fe1b1fc000a4a,0x2123f8e63b8703fa,0x72547f1707f0d85f,0x3a3f9383f8043617,0x1fc371fc02140bf1,0x117e3a0045f974,0x30022fc01008bf01,0xb0045f85a0117e0,0x403008bf30c022fc,0x78003a15e0000457,0x6d1fe1a1fc00110a,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l8_3 : LevelN true n32_T 8 n32_d8_3 := n32_g8 (decHints n32_P 3623 [0x63df9c334df9c222,0x8222434df5e23e4a,0x4444d2df4444b41e,0x2023232023444643,0x9b89b80b86b2e26b,0x85e21e85e21e40b8,0x9fa34df70009e21e,0x73e0f63dfec2df76,0xc34df000ac3df74,0x79db34df37a7a72e,0x3030003f63df89f,0x6b02d83df6764270,0xba9b79ba0b76b2e0,0x323df44934df3e00,0x1e04a4ade01ea1e0,0x34df7c597c995222,0xe34df5e2293df7cd,0x9354c565351e8222,0x2322205df1df9950,0xb80b86b2e26b2223,0xe85e295950b89b89,0x4b4df39e21e85e21,0x3bf34df1117173b3,0xf5d2df3bf0ff0f3b,0xb5c0c3b90e3b6d2d,0xb773decec3b5c3b3,0xb3b03b3b444df3b4,0x7baa7b0110955903,0x4df100305b4df030,0xbc3df7571e017f3,0x63e0b2f00a7a700,0xdf0008a5df000200,0xdf0a0bb0bb000f53,0xa1a2e151512e0344,0xa51151e0792df6e0,0x6b4df001a1a5a5,0xdf4b14b444df4b10,0x3df2b1df244dfe04,0x344df0095599a,0xdfd53df004b001ea,0x4b1000abe0900e53,0x9559a1a13e09515,0x11e05a5a1e01ea1e,0x4b4b141347b4df43,0x8222644df3e21e41,0x202046144012221e,0xb80b16b2e26b202e,0x7e24414410b89b19,0xfe39e21e85e28181,0x5bd0f192f4b0111,0x21df16b125616521,0xb19bab0b16b14b1e,0x4b1744df4b10bab9,0x5bab1ab2e151515b,0x5bab5b5b115b95b5,0x5b5ab595b115b12f,0x70d0f8e7030315b1,0x8c74789f77007333,0xdf7b74d707831df0,0x944df77f44df7b44,0x844df74b71e44df7,0xf117cb75777423df,0x1370731cb7ab761,0x52e74b17c44df4b1,0x1df61f1a44df1797,0x1d0f4b13c7ab783,0x1652104b731334b7,0x14b1831df16b1256,0xbab9b19bab0b16b,0x4b74b1d44df4b4b1,0x7ab1ab2e195154b1,0xa1f7ab761f117975,0x61f161f5ab595115,0x16c16c0c35c4df31,0xf0c4b0c0c654df11,0x4df0c3b1d2df0d2d,0x2df3b0c0c5f4df2e,0xf4df0c0c5c0c0cdf,0xeec0c0c5c5c0c0c0,0xf6c6c953df50f0c0,0x4df40e0c4b4b764d,0x8b211226624d9fd5,0x4df350f0c0c98b88,0x4df4446c46c8c36c,0xdf035df8c0448c95,0xdf8c272008c8c6c5,0xf78c28c2875df335,0x5df8c8c08c8cd13d,0xe4d8c8c008c8ce3,0xdf564dfa53df7b8c,0xd54df4b844df14e2,0xb03dfa03df903df1,0x4df6c6c8c44a54df,0x888b211226628cb5,0x7c4df2b140df8c8b,0x564df4b764dfdb2b,0xdf6cd54df6c493df,0xfdb044dbc54dfaa3,0x400dbdb0d5dff45d,0x175dfdbdb0dbdb44,0xb1da1ddb7b00dbdb,0x44414b41b53df7bd,0x59111c1c0edb444b,0x64c6923c3c11db59,0xdb8b888b211222db,0xdf122329c4df2329,0xf6c954df6c16c654,0x2026221e84e2393d,0xf01e22d5df155df2,0xb5df9a5df4e2ef2d,0xe2853df753df1e21,0xc53df822bb2bbbb1,0x4df23e2df1c54df1,0x4df228182e12e226,0x92df11754df22246,0x1882e203f2e21e88,0xb4b1222bc4df2218,0x664c488fa54df414,0x21e8222264df224c,0xf1e2553df4c5e262,0x14e2414b17e25b5d,0xe2a82df464c64818,0x164df84c81e21e81,0x222cc4df3e286886,0x4c404fb54df45995,0xe8222464df224c66,0x24c22002e2026221,0x51e2a84e27b5df1e,0x81e29564c6594599,0xf84c81e21e84e21e,0x4b311e286886364d,0xdf4b14b134bdc4df,0xc664c1e04b14bb64,0xe01ea000a64df004,0x6b0251e6214e04b3,0xb19b9baa0b16b2e0,0x4b000653df0b4ba9,0xa1aa13e051e611e0,0xfe31e06a6a00fe0a,0x44b1255df4b0111,0x421df16b1251e621,0x9b19bab0b16b14b1,0x44b1c64df4b10b8b,0x6648b1ab2e151e61,0x1658b4ab4eb11eb4,0xb311eb1eb68b68b6,0xcf64df4b12136c24,0x6c46cd64df6c4b16,0xfeb1e64df16c4c66,0x16668b6cab6c821d,0x13d5df355df4b4b0,0x36334c621004b44b,0xf821df4b16b124b5,0xb16b6b4b14b10b5d,0x4b8b9b19b9b4bab0,0x614414b41453df0b,0x1821df114b56664c,0xc648b8b1ab8b114b,0xb4eb11eb072df464,0x68b63c8b61658b4a,0xd4df4b311eb1eb4c,0xc2df0e4b14b134b2,0x664c4abf074df411,0xdfeb1174df1eb4c,0xb016668babab8b15,0x6062104b421224b4,0x14b1150df16b1250,0xb8b9b19bab0b16b,0x1374df274df4b4b1,0x1ab2e151e614b44b,0x4ab4eb11eb46648b,0xb1eb68b68b61658b,0x6b1352f6bd3f311e,0xf152f084df774df1,0xf52fa74df52f073d,0xcc3df52f552f593d,0x1df52fb3f52f0ecd,0xfb74df01cc44f1b1,0xf14d5df755dff74d,0x2df0bf2dfaf2df9c,0x4b5df6e74df521cf,0xf1933df2833df561,0xb3fb11df114f743d,0xdfabbb1bbbbb11df,0xdf1353dfb11df253,0xdf151515e2df1c74,0x3df144f1184dfd74,0x55874dfab1b3f174,0x92df11974df172df,0x11dfb3fb3fb11df9,0xb3fb3fb11df5115b,0xf9513fe31b3f1ab5,0xf3e51e654959d5d,0x495475df9058b55,0x521df56b5251e625,0x9b59b50f0b56b595,0xc4eb55eb46640b8b,0xeb60c60c65658b41,0x35959ad5df955eb5,0x6db1e095396f4df9,0x1ea000884df00db6,0xa5aa53e051e656e0,0xe06b0251e6255e0a,0xba9b59ba0b56b2,0x3b13fe31e06a6ade,0x2df1cfbd5dff84df,0xdf194df254df3b62,0xff21df3b523df771,0xf3d3d031df3bf21d,0xdf9d094df03b031d,0xf2d84df03ba0fe42,0xff2df6381df6294d,0x6b3b1ef21df6b3b2,0xf9b3d9b3d0b031df,0xf3b394df3b0b031d,0xb3d031df2e3b272d,0xff21df3b031df3d3,0xf3d3d031df3bf21d,0x4df3d3b3d3b031d,0x173df2c2df494df1,0xe8000594df3e01e2,0x4e02001e85e01e21,0xc2df794df99e01e2,0xe4e83df434443493,0x8222894df2e24221,0x83e242e23e42221e,0x220022044464041e,0xb486b2e26b202242,0x89b9b889b8694df0,0x204dfbe21e87e20b,0xb273df4c2dfb94df,0xf44b14df1e00baa0,0xb000c94df00dc3d,0xdf44354df1e00baa,0xbde0a0b40b5e0623,0x373df2b96f0a4df2,0xb9d1a4df32bd73df,0x42b1e000fba3df32,0x2a4df00ec3df2b,0x4454df6e0a2ba2b0,0xe0301ea3e0723df4,0xd2df64642e94df32,0x9ba0ba6b2e06b023,0x1e04a4ade00ba9ba,0xf9acdd5df3a4dfac,0x4ccb3ac693ace73d,0xe2693dfac4a4dfac,0x92221e82227a4df3,0xe87e26e2df95a4df,0xcb575df6a4df0cb1,0x2e23208b2df832df,0x89b80b86b2e26b23,0xf79e21e85e20b89b,0x4b4df3783df7304d,0xbca4df783df5b3b3,0xf33b33b3bba4df3,0x3bda4df773f0f3bf,0xba0fa0f0e3bed5df,0x5c3b3b5c0c3b90e3,0xf3bea4df3decec3b,0x2c442c003b3bfa4d,0xdf3b7baa7b03b3b0,0xb4df4b73d0e3b372,0xc3df7476e04b4b74,0x7a7a70005b4df00f,0x37d0f4b34b4df4b,0xe09444b2e06b4df0,0x6427003030001ea1,0x6b2e06b027b2df67,0xade00ba9b79ba0b7,0xdf5e015fe31e04a4,0x823df1e4664df554,0xdf5e05ea5e0633df,0xb025b2df646428b4,0xa9ba9ba0ba6b2e06,0x1e04a4a1e0aae00b,0xf0c35c4df396c96c,0xcab4df0cbb4df910,0x2e5df6c6c34b30c0,0xcf0c0ccb4df922df,0xc0c3b0c5e4df3b6a,0xc0c1f4df0c0c5c0,0xf2c50fecec0c5c5c,0xdb4df2cf42dffb4d,0xc2220c0c0c4df0c,0xeb4df50f8850f20c,0x5c4df4b6c50f1e0c,0x6c4df6c2224b4b6c,0x29c4df5e2793df6c,0xb35c4df4c4b1e822,0xdf4b7c4df4b36c64,0x1e84e2bc4df227e2,0x875df8c4df0aa4df,0xfa2dfb32dfa32df,0xc4df26b222323222,0xb86b6b1e21b5df2a,0xc4df220b89b89b80,0xe31e286e21e84e2c,0xf93e5dfec4df913f,0xb3e87e28e2dfa22d,0xdfcb975dffc4df0c,0xe26b6e20ea2dfc32,0x20b89b89b80b86b2,0x395b97979e21e85e,0x73b7d4df3b30e4df,0xb6e5df3b1e4df3b7,0xdf001e3b632df3b4,0xb762df775df3b4e4,0x3b003b003b862df3,0x26620552df3b22f,0xc0e3b7b887b03b3b,0xeec3b3b5c3b3b5c0,0x3b0c3b9a2df3d3b0,0xb33356f356f3333b,0xe5df4f4df1e33b33,0xae2dfc22dfee5df4,0x3df4b02fc44df74b,0xf00ca4df813df7d0,0x162df4cf252dfa6,0xb9da6f02f004b4df,0xc448c003bd0fd0f4,0xd7b0701df701df08,0xf5c0c990c337b4d4,0xa31df5c701df701d,0xf2b4b2ba31dfecec,0xdf4bc0f86f4bf73d,0xf3214df3893df4f4,0x3dfbb3dfca3df302,0x4b2b2b01f3e4dfdb,0xbd7f16f4b444df3b,0xc7f9e5df764df0e3,0xf3b01f01f3b733df,0xda4df53f1d1d53,0x362df852df77f9d,0x3b32b39d9d02f303,0x1f01f0db44db00,0xf994bf0f7b1d1d7b,0xc990c53f53f01f01,0xec53f5c01f01f5c0,0xdf2b404df2b53fec,0xca3df983df66f983,0xf6e4dfdb3dfcb3df,0x2df7e5df2b2b441d,0x13df713dfd03dfe2,0x7cffa4df3bea4df8,0x4df00e3b462df5cf,0xb2dfa81dfc75dffb,0xf3b441df441df3b1,0xc7cfa0f02f3d3d02,0x41df441df5c0c990,0x33302fecec02f5c4,0xdf1e30c30c333535,0xb9f64df94b9998e5,0xdfa75df4c33df994,0x2669622bb4df4b52,0xc664b669225c4df,0x2df98b888b255222,0xdf33582df3b93b57,0x101df101df5c9a21,0xc5ac9ececa21df5c,0xf393930d3df9555a,0xf9e4dfae3df95e3d,0x4b99e5dfacacf80d,0xf450f50f0e0c4b0c,0x2cb4df4c52dfb75d,0xc363669323266962,0x93b8b888b2552220,0x80df94b4bb82df3b,0x80df95cf80df95cf,0xac9ecec9ec8e4df5,0xe3df95e3df555ac5,0xfacac141dfbe4dfa,0x5df4c33df999ae5d,0xf0cdb4df4d52dfc7,0x55eb20e0c6690c4d,0xf93b8b50f50f8beb,0x2df9e82df3b98d4d,0x5c141df95c9acff8,0xec9ecae4df241df9,0xd3df95555d55d9ec,0xdfde4dfce3df3931,0x5dfbe5df95d5d960,0x75df094b94b1e9fe,0x9622eb4df0e52dfd,0x691d4df90d4df266,0x4b2df93b2df6696,0xc3b0c3b7b887b055,0xd3d960df93b3b0e0,0x60df95c960df95c3,0xe39ecec9ecce4dfa,0xe35c7e376f3376f3,0xde5df3e4dff34df4,0x4df9e2df0bf512df,0x23df871df9e4df65,0xe3f5c084df774df9,0xdf1eece43df843df,0x9f185df6e4df0ba4,0xb4df0da2dff52df1,0xdf6981df6be4df2a,0xce3f5c5c6b5c20b2,0xcbbecbb0eec6b5cc,0x1dfde4df7d4dfece,0xe4df9d4df472df09,0x4df1eeca92df55fe,0xc7a1dfb5ffe4df7e,0x473df77d4df75ee,0x1e23e030925df03,0xf0e45df000878700,0xb874df1e23e0532d,0x22e01e8943df1b1,0x5a2df000ca5df00,0xa2df800bb0bbbb1e,0x1b81b85e29e0200a,0xb030573df79d4df7,0x47000bcf006b0306,0xa7a70002d3df7,0x32df00f5df0655df,0xdf0612df3e02cf03,0xb974dfa23df44754,0xf64e01eaa43df1b1,0xf00482df21e06b5d,0xbb0bbbb1e0901d,0x2e0df4df004a2dfa,0x41b1bdca6e0ef4df,0x710fe31ba1ba4a4a,0x75df4474749b5df4,0xeb44eb4664474b44,0x41e673338b1c1c8b,0x41e6074747eb747,0xb40b76beb47446b7,0x4646eb6eb0b49b79,0xdfad4df4b4eb4eb6,0x31e4ab5df444b5c2,0xeb46644434f35df4,0x1c1c8b4eb4405df4,0x424042444b1e48b,0x1c1c8beb44eb4664,0xb1e4eb41e646668b,0xbeb041e6048b2e4e,0xb49b40b46beb1e46,0xeb64646eb6eb0b49,0x4eb4]) (by decide +kernel)
def n32_d8_4 := decStates xRoots6 wBank 10 48 [0x707c5f3887f1247f,0x7e340fe240fe228f,0x2e47f3487f011402,0x6060085f8020217e,0x7c16010bf0b4042f,0x579a60217e018085,0x47f004422fc00010,0x78180097e0e0fe46,0x3f058012fc2d004b,0x15e198025f806009,0x2d8af0307f00001,0x3e0005a57c322f80,0x345f000162bc211,0x37af8378000195e,0x706f1e46f0946f0c,0x578680015e6a8de9,0x46f238002bc54000,0x28eeab0ee788ee15,0x4042ec681ef7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l8_4 : LevelN true n32_T 8 n32_d8_4 := n32_g8 (decHints n32_P 3330 [0xbb5df805df710fe3,0x905df07fe2df7d4f,0xf854df89f70d4f9d,0xfb23df971dfa05d,0xdf20fd31dfd31df2,0x7333e31dfbdbde31,0x720f7672df7b05df,0xc05df27bd7bd720f,0x31df6b72732df676,0xb20fd31df7d31dfd,0xf0bbd9b79bbd0b76,0xf20fd31dfd31df20,0x20fe31dfbdbde31d,0xf45995d31df20fbd,0xf935953946bfe05d,0x2f05df2e29222a3d,0x565059459951e822,0xe21e82e291e24c50,0x26b2220202221e8a,0x9b8d05df0b986b2e,0xdf4bbe20b89b9b88,0x215dfa4b6c2dfdd4,0x14df0b3c3c0baf5f,0xb0df0b3d3df8b8bc,0xdf0b5b0df415df5,0xa4bcb5df315dfa5b,0x8b4b0b4ba0b0f2df,0xb0b4b5b0df0b98b,0xbaa0b1ca8ba0ba7b,0xb8b2e0b8b0b8b0b0,0x5b4b2bed4df2b0b8,0xdf5b2bdb5df715df,0x32b9d915df35ba93,0x3df2b92b00fda3df,0x5b2ba15df92f5b4d,0xbc31df2bc3f2b92f,0x4b5b4b4b815df4b5,0x94b05b32b0815df3,0x3f4b5b4b92f5b94b,0x95b4bd0f4b3cc3fc,0x92f5b5b772df95b9,0x3fc31df5b5b92f5b,0x515dfc31df12f5bc,0xf6b5b2cf1df69692,0xf0bc31df6b5b1e92,0xbc31df9bc3f9bc3,0xc3fc31df5b92f95b,0x5d12f5bc3f5b9c3f,0x5df4773df5dfd4df,0x4b93df45deb5dfd1,0x5df3e24c2c35d643,0xdfe15df41e822202,0x4b2c1f2df4bbffb5,0xb2e1df575dff15df,0xe21e85e2003df2c4,0x26b2320202323e8c,0xb89b89b80b86b2e,0x325df4b712fe39e2,0x72f2df74b4b2c5df,0xb07d0f4b0325df4b,0xf31f31f70f94b94,0xf73333ca1fa1f4b7,0x2df872df97999f4d,0x31f731f61f70f718,0xca1f741df770f70f,0x6927741dfa1f3c73,0x1f31f6b720e1df67,0xa1f0b76b70f31f73,0xf70f0b741df9b79b,0xa1f741df70f31f31,0x31f70f31f70f9a1f,0x73c5df3e703031e7,0x5df778d1df235df7,0x8c763e730307cb52,0x5df477b74d7078c0,0x1c787278c2227762,0x26e0873df70e4df7,0x8787000925df003e,0x775df825df4b71e0,0x1e2103df74b7d1df,0xe0300030001e81e0,0xb2e06b022323222b,0x1e00b89b79b80b76,0x25df710fe31e01e2,0xf2df7b12df4c5dfb,0xdf975dfc25df4b73,0xe85e2203df74b6d1,0x2228878877e23331,0xb76b2e26b222020,0xe5df9e20b89b79b8,0xdf32e02b00183df4,0x3dfea3df3a6f3314,0xf1e0135df0c3dfeb,0xb9dd44df74b000c4,0xb2e0a13df7e03df4,0x82df0ac5df0c4f02,0x3325df3a0d1f2e02,0x4bd0f32b39d9da6f,0xd1da1e0db44dbd0f,0x4d4da1e08c448ca1,0xea3df0e3b2b3b2ba,0xf435df0c3dffb3df,0xdf4f2df7c5df631d,0x3df38fe44df7944,0x4cf2b2b77b13df7f,0x38fd0f162df062df,0xdafe75df525dfd0f,0xb631df631df3b58f,0xc448ca6f3d3da6f3,0xd7b0631df631df08,0x343334343337b4d4,0x5a75df548c5df334,0xd64dfd23df4113df,0x40404433a33df44,0x26676227782df44,0x2552228c06066402,0xb044041c338b888b,0x3df1e4ac4ac44d47,0x4735df7e3df3435d,0x3df5b75df549c5df,0xcac48c444a54df21,0xa25df4726624040a,0x552a9f48bf667664,0xb404401e48b888b2,0xd0044d4d44635df7,0xf343436d3df40005,0x935df1f3df4de3d,0x3df5d75df50ac5df,0xf44074df4b54df31,0x70a4040005d0e33d,0x3636643232667622,0xa41e0a88a1e0228c,0x4d4d44835dfa41e0,0xdf4de3df4445d444,0x54bc5df4b35df1f3,0x474df413df5e75df,0xdf4143df44574df4,0xf47782df445d4243,0x55eb248c4667625d,0x440778b1c1c8beb,0x344d4d44a35df7b4,0xdf01e303e303307e,0xf2df0ebfdc5df135,0x85df435dfa44df75,0xf513df794f0d1df1,0x23df6af735df954d,0xdf25fc35dfa74dfc,0x935df03331e4db43,0xdf0c1fbcf0972df0,0x274d04d0d92dfb92,0xf6b727bf676b35df,0xb4d4d76b000c1fc1,0x5df535df4d4dbb7b,0x5e4d8a1dfd51dfd3,0xf5c5df283df5e5df,0xfdb2ba55df2bc93d,0xa3df75f545dff04d,0x40db4949db145dff,0x5df00edb245df440,0x9db0db00d5dfdbf4,0xedbec5dfdb345df9,0xbdb0dbdb644cbcb1,0xf7bdb1da1ddb7b0d,0x4645df4445df8c1d,0x1c881c2dbdb222db,0x6e5df1e4df9c5fdb,0xcb1e0383df97c2df,0x8b1df775dfd45df3,0x5df001e24a3dfcb3,0xe03e26e01e8000e4,0xb05e28e027e01e83,0x89b89b80b86b2e06,0x4df4b1e01e21e00b,0xfb04df44b8c2df2e,0x439f0af6c5df035d,0x5df055df32cd93df,0x25a3df2c36b1df87,0x4b41e8222155df3e,0xf44b4b0d5dff45df,0x640f45df4c4b6f2d,0x5e801fe21e85e204,0x6b2e26b222020222,0xf9e20b89b89b80b8,0xdf7c5df483df7e5d,0xb614df414df2be93,0x3c3df1c3df1b3df2,0xf9dc55df1c3df00f,0x3df0e3b85f3b244d,0x9d9da13df913dfe0,0x262df852df85f13f,0xd291df5d5df362df,0xb2bae0dfae0df9d9,0x91dff75df545df32,0xdf3b9d9d3bfb1dfe,0x44dbae0df3d3dae0,0x7b1d1d7b09d9d0db,0x5df348c5df98e5df,0xdb42b42b3b3df3a7,0x4b91e45454f55df4,0x9540459545544944,0xbf666421c4554050,0x64c45df4b45df221,0x5524bf42c1df6646,0x4041c2b2b8b888b2,0xf99e5df41d1d7b04,0xdfacb75dfac49c5d,0xdf2b42b8d3df44b3,0xb4445454165df8e3,0x40401e5444db4444,0x5df1c455d82df440,0x664020266462224,0x8b888b255222db06,0xd065df7b404401e4,0x5df09be5df4a1d41,0xf5dd75df5d0c8fac,0xf2b42b9d3df45b3d,0x2e05000365dfee3d,0xdf4944274df44b49,0x2e04042e05000043,0xf2664622345dfa0a,0x22db66466422f45d,0x41e0a41e0a88a1e0,0x5df4a1d41d265dfa,0xdf014df4cc5df9ce,0xdf46b3df4b1dff75,0x5df2f3df2b42bad3,0x3df4949444545456,0x55d82df441e54404,0x64645df4445df1c4,0x1c8beb55eb24db46,0xdf7b404401e48b1c,0xe4df2b4a1d41d465,0x3df973df2bde5df3,0x2bdc5df135df058,0xdf3514df32bf93df,0xb3df32b185dfc55,0xb4c3df2c3df7b3df,0x7d3df2bf55df2,0x344df033f2b1d2b,0xdfc54df2e087f63f,0xc74dfe23df06f165,0x37f35f1f5dfd65df,0xf33f1d1d33fc43df,0xdf365df087fb2f63,0xf0a72df391df07d5,0x2df65f08d5dfe65d,0x5df33fa01d33f0c9,0xf6d91df6565df214,0xf555df455df2db1d,0xfdcf99ffa5dff65d,0xd33f33f7c1df6c1d,0x5df33f33fbb1dbb1,0xf3cfe51df075dfd5,0x1d1d33f33f1d1d33,0xf2b66f2b02f2b33f,0xdf00f1b3df3b2ba6,0xd3df2ba75df2b3c3,0x9d3b2b185df9d2bb,0x13f9d3b02f2b3d2b,0xfb13df89ff03df3b,0x23df7afb75dfd54d,0x3d3d02f3b9d9d3bf,0x3b462dfa0f5cf02f,0x2e3bb72df3bd75df,0x85df2675df3d3b3d,0x3b2da1df61a1df60,0xd0b02f6b3b1e9d6b,0x9d3b0b02f9b3d9b3,0x3b02f3d3d02f3b9d,0xc0df7e4df59d3b9d,0xdc6c0df535dfdc56,0x85df226b2326b232,0xdc5d55df51e83e25,0xe2281df2d85df222,0xdf2021e81e525af3,0xe8dc55dc3e202395,0x282bb2bb22262e21,0x6fe31e85e2685df2,0xf0b866849e55df40,0xb9321df0b0b97b0d,0x440b0b47b0b86680,0x1e0b6860b6860b0b,0xdf51e32332332be3,0x6333df2666245f55,0x2e5b33df2e6e64df,0x6f72df266628b88,0x4dc554682df60666,0x626585df23338b88,0x666b66626e11df26,0xb6bb6e11df66b222,0xdf8e4df95888b66b,0x68478f635df499c2,0xe85df0bed3df864c,0x85dff70df0b0bf9f,0xdf4f70df0bf70dff,0x84c66164df849065,0x70df0b0b8e70df0b,0xb0b47b0b86680b9f,0x84c60b6860b0b440,0x9e4df51e0b6f70df,0x6624ac735dfac5ac,0xdf6366636fd3df26,0x5df58b88ac2229e3,0x2e2662264df24516,0x6660626628b882e5,0xb884dc554c82df60,0x626f51df26626668,0x161df666c85df662,0xbb6f85df180df1e6,0xdf95888b66bbbb66,0xf835df49ac2dfce4,0xb0e3df864c684a8,0xdf0b0b961df495df,0xf0bf30df695dff30,0x96d5df265df4f30d,0x4c66364df87f2df4,0xdf0b0b9595df0b8,0xb87b0b86680b9f3,0xb6a84c60b0b440b,0xf51e0b6f30df84c6,0x5d935df055dde4d,0x3666361e3df26662,0x8b885d000fe3df6,0xf2df057d5df365df,0x74df62666464df28,0x8b882e5f33df2e61,0x5df4df02e200200,0x62000a080e92dfdc,0xf66a26626061df26,0xf1e6261df666295d,0xbb66bb6695dff50d,0x336bbe35888b66bb,0x66249665df41e36b,0xb888beb9995dfeb2,0x8b884eb44eb26628,0xe38b88eb62626262,0x865df01e36b336bb,0xaf095dfe54df00cf,0xa95df674df033df4,0xac21df343df561df,0x2df0795df0c21dfa,0xa0901df0b95df0c7,0xfc9fc95df285dfa0,0xdfc21dfaac21df1a,0x36bbe3c21dfaac21,0x965df044df1e36b3,0x5dff54dfbe2dfd8f,0xdf8d133dff71df19,0xdf1e51f14f14fd95,0xd72dfa5f895df7f4,0xf661dfe95dfaf4df,0xdf385df1e51f092d,0x51f3a1df761dff95,0x4b1e36b336bbe35e,0xb94bce2df4ba65df,0x3c4bcd4bd3fd3f94,0xe72df998f4df3c4b,0xf361df0a5dfbf4df,0x1df3c3c541df192d,0xdf9461df9485df54,0x3c3c541df93c9541,0xe36b336bbe3541df,0x233df44064df1e01,0x1e04a4ade01ea1e0,0x44df1e36b336bbe3,0xde2df222dfc65df1,0x19e21e85e21e85e2,0xfc35df1b18d0df5c,0xe2f558d0df1b8d0d,0x4f3dfcc3f3df0e5c,0x11dfabab8d0dfcc,0x32df11f5dfd65df1,0x4dfd74df151511b1,0x14f1f43df1f2f118,0x1b51bab1ab1f43df,0x5df01b1b111bdc,0xf1b01fa5df1105df,0x1b2a2df1a2df0a2d,0x512b5df15b0f1bab,0x1885df785df2518f,0x1df08fba1df65216,0xb1abf2fcc15ab501,0xdf011dfba5dfab1a,0xbbb011dfabbb1aa5,0xdfee4df1011df1b,0xdf02d0dfc1f012d,0xd0df4e0dd3df552d,0xdfe65df0801dfaa2,0xe151519f2df018d5,0x24f1fa5df1484df2,0xdc050ab1a1053df1,0xf92df1b00ef4df00,0xa0a0f92df901df1b,0x1df652161255115,0xdfab1a1ab0005a58,0xbb1da5df801dfea5,0x801df1bbbb801dfa,0xdf1b15c0dffe4df1,0x5e26621b5c0dfd35,0x21b1075df18b888b,0x2b5df11433df2666,0x2e6584df6d43df11,0xf266628b181153df,0x666061b111b082d,0xf228b1b81b3a2df6,0x6201df22e622685d,0x1df61818b222662,0xf4df4b66bb6bb62,0x35dfa04df4bbc2df,0xdf3e2993df5f1dfe,0x175df4b1e82221b5,0xe25b5df22ee2df4b,0xe84e27b5df221e84,0xdf3f4df91e286e21,0xf004c664c1e09cc2,0x64c1e01ea0003b5d,0x6a6ade01ea1e04c6,0x4b275df404fe31e0,0xdfd11dfeb4c664c4,0x6648b4b3c8bebd11,0x6eb8b41c4eb44eb4,0xbeb8beb68b68b6eb,0x4c664c1e004fe38,0x31e06a6ade01ea1e,0x2df4b2c5df4b06fe,0x1f31f70f94b94b2f,0xc5df3c4b3c4b70f3,0x1f31f70f1e1df990,0x1df3c3c741df70f3,0xdf70f31f31f70f74,0x70f31f70f93c9741,0xbee5df4f4df2b31f,0x2b000683dfc73df2,0xdf32b7c5df714df3,0xb8c5df2b5c3df8b3,0xbdc5dfe1f02e3df2,0xfd6f2bd1f2be1f02,0x7c5dff44df4bb44d,0xc13df613df4b48f,0xfa7f9c5df564df00,0x1fd6f01ee1f0533d,0x5df31c5dfd6fd1fd,0x4b48f32b7c5df32c,0xf9eaf9bc5df3c5df,0xfd6fd6f01ee1f068,0x5c5dfd6fd6fd1fd1,0x1f00c1dffafcc5df,0x6fd1fd1fd6f0e1fe,0xfd1fd6f0e1fe1f0d,0xa0d1f0d6fd1]) (by decide +kernel)
def n32_d8_5 := decStates xRoots6 wBank 10 4 [0x51f403004bb0707b,0x8045e8b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l8_5 : LevelN true n32_T 8 n32_d8_5 := n32_g8 (decHints n32_P 275 [0xdf4bdc2df5f4df4b,0x3df7b1df1d5dfd04,0x1e82222d5df3e26a,0xe26f2df4b0d5df4b,0xf959e21e85e21e85,0xd5df114df959fe5d,0x595db9b3df5b1df5,0xf3df959593e3dfdb,0xc650df057d5df500,0xb55955950001caa1,0xf50954b55374df94,0xdfdb1c5a5095650d,0xd5df92db9552ec5,0xa1c05502db4b5522,0xb0650df5951e01ca,0x650df59505aaa5d,0x9a56d5df750df91c,0xdf1e006fe3505095,0x1ea1e06b2df440e5,0xdf1e04a4a1e0aae0,0x4e5df2b86fc0ff73,0x2b0a3df3b2bee5df,0xdf32b7e5df814df3,0xb8e5df2b6c3dfab3,0xde5df01f2b4e3df2,0x53f2b1d2b01f3b2b,0x2df7e5df0ed5df3b,0x31e5df03b662df56,0x5df03b32b7e5df30,0xb2dfb81dfae5df2e,0xd1d53f3b1e01f3b2,0xf3bd7ff0f16f53f1,0x491df3bfe5dfbe5d,0x1f3b01f3b3b382df,0x3f3d3b1d53f3b3b0,0xa1dfce5df5e5df5,0x53f3b01f01f3b3bf,0xb01f01f3b53f1d1d,0xb1d3b53f1d1d53f3,0x1f3]) (by decide +kernel)
def n32_d8 : List (List Nat) := ((n32_d8_0 ++ (n32_d8_1 ++ n32_d8_2)) ++ (n32_d8_3 ++ (n32_d8_4 ++ n32_d8_5)))
theorem n32_l8 : LevelN true n32_T 8 n32_d8 := (LevelN_append (LevelN_append n32_l8_0 (LevelN_append n32_l8_1 n32_l8_2)) (LevelN_append n32_l8_3 (LevelN_append n32_l8_4 n32_l8_5)))
def n32_x8 := toC16 n32_d8
set_option maxHeartbeats 0 in
theorem n32_len8 : 244 = n32_d8.length := by decide +kernel
def n32_d9_0 := decStates xRoots6 wBank 10 25 [0x70787f0b07f43c7f,0x7e0b8fe080fe138f,0x1fc231fc1b1fc2a1,0x23f8223f8343f816,0xc7f2ec7f3587f1d,0x3a0fe010fe0c8fe2,0x42d1fc011fc041fc,0x378063f82c3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l9_0 : LevelN true n32_T 9 n32_d9_0 := levelStep_fast (nl := 244) (nx := n32_x8) (decHints n32_P 2105 [0x339e1df33388f3e3,0x379f330333602df3,0xe3922df121df336b,0x39b39b9b1e36b6b1,0x7e32be3c4f221df3,0x121df226624917f4,0x244226628b888b29,0x682826262e28b884,0x2234c4c65d1df4c3,0xc6044c6702df4062,0x4c6470dfeb6b24c4,0xdf8b9b69b84c66b2,0x5f44b44f25f4b570,0xf470df22662415f3,0x88b470df2470df37,0x24c62244bf2f48b8,0x88b24b470df22e3f,0x2442f6f264c628b8,0x626570df2e28b884,0x6d1df03082824c,0x8e1df00004f00030,0x6b2e06b04c2e0,0x907f45f9a09b09b,0x8a00055f0026621e,0xe0266200065f00a8,0x62629e023e0a88a1,0x3a9f333abf3e31e0,0x6b323334c333c1f3,0xb1e3a22df901df33,0x21df39b39b3336b6,0xdf561df0be307e3b,0x5f661df461df0161,0x1df901df0361df1,0xf0b21dfaab21df09,0x1df2e0261df0761d,0x901df0b21dfa0ab2,0x1dfaab21df0901df,0xdff61df34ba0a0b2,0x3d61dff51df4b7d1,0x924bc2f74f64f000,0x1eb2f6b0294c4b4c,0xa0dfa0a0df4b6b0,0xa0df57f3c9ba9b9b,0x61df8af54f4b28f0,0x161dfe5f0f9f4b9,0x7fb2f0c61df996cf,0xfaa0a0dfb2f0b2f9,0x1df074f64f000a0d,0x1eb2f094b94b0a6,0xa2e0c9f0903caa4b,0xa0a0df0b2fb2f0a0,0x228d1df232a0a09a,0x228bf222f5f22232,0x2226b01e26b1e04c,0x6af5af7af829b29b,0xf220261df4af006f,0x1e8202a7f20222c7,0xf6f1e20c9ff71df0,0x20022001e802202,0x22282201e208082e,0x2df3335c2e32020,0xb323334c33303338,0x6b1e3b22df14f336,0xe332f39b39b3336b,0xb81df00fe3a81df3,0xf881df961dfe81df,0xf8d981df44fcafaa,0xfbaf1e32f8d14f14,0xf14f8d6af07f091d,0x4f14f8d1e32f8d14,0xf8d14f8d1e32f8d1,0x30009d1df03014,0x1e0332df4c4e0c2f,0xb1e06b2e06b06bf2,0x91df0afa009b09b9,0x291df881dfeaf4,0x1df44591df0003af,0x2e01ea000b9f0039,0xe0a5f44daf0a61df,0xabe0a91df001ea1,0xd1df2321e04a4a1e,0x2df2024c223222a,0x26b2e26b1e202229,0xf0a1df9829b29b22,0x1df1a1dffaf9981d,0xf2e2d5f22e91df36,0xf91af91e82223a1d,0xe21e82e2e3f2e2a5,0x35c75f08fbe21e85,0x1df4b2bff7f04b33,0x4b4c924b0ba1dff5,0x4b6b2ecc6bcc294c,0xc9b40f9b40fb31df,0x3375f08f33b31df3,0x3933cf326f3a81df,0xf3cccc384fcc318f,0xf0b1df4bb31df340,0x4b291dff9f4b2b1d,0x40f40f4b1ecc94b9,0x1ecc06f99da1df3c,0xb31df40f40fb31df,0x940f40fb31df1ecc,0x78f000c1f001ecc,0x4c0003330d1df00,0x9b0006b2e06b0200,0x33cf39b1df3a09b0,0x37b1df343033003,0x7f00a3a3003ab1df,0xe91df448b1df000e,0x1e04a4ade01ea1e0,0xdf222a8f22279f22,0x3330222cbf202fc1,0x9b29b2226b2e26b2,0x1df318f3fb1df382,0x323322337b1df30c,0x1bf83832232c1df2,0xf22391dfc61df3bf,0x24c1df221e84e24b,0xc2e31e286e21e84e,0x1e3632dffbf1e3c,0x1e32cf4c1e39c1df,0xdfd3f336b3ac1df2,0xb9b1e36b6b1e3c22,0xdf335bfa2f339b39,0xbdc1df4b04fe3ec1,0x3fcd94b94b491df4,0xcc1df1ea2fcdd3fd,0xfcdd3fd3fcd7af99,0x2fcdd3fd3fcd1ea2,0x4e3d3fcdd3fcd1ea,0x5b1df1e3a32dfc8f,0x2df4c1e30336b1df,0x336b37c1df21e353,0x9b1e36b6b1e316f0,0x3e38c1dfa339b39b,0xaf4438f1e000fe30,0x4a1e0aae01ea1e0f,0xdf33336f3e31e04a,0x233033329f3334b1,0x6b1e3e22df2336b3,0x27e3839b39b3336b,0xdf6cf48f3d1dfbe3,0x21e85e21e85e2591,0xbf4b003039f0309e,0x3d1df1e04bb81df7,0x1ea00058f001bf44,0xb020004c3e0b2f00,0xa09b09b0006b2e06,0xa1e09444b2e068f0,0xf2321e04a4ade01e,0xf2e1df4b22329f1d,0xf461dfa4f38f4baa,0x1e8222b4f3e28b1d,0x832dfbbf22024c22,0x226b1e2b91df01e2,0x1e26b6b1e2232df2,0xb8a1df8229b29b9b,0x6e2fcf2daf4b98f4,0xe21e84e22af221e8,0x8f33ec1df331e286,0x1df375fcc08f75f0,0x1df39cf39b1df3cf,0xec35c5c395f5c3fb,0xfdf1df7bf333e6f3,0x1dfeaf8af54fb32d,0xe5c0a1df25f49f2e,0x5f1dfe6fecece6f1,0xdf871dfe8fef1df0,0x2df2f8f0681df971,0xc2781df4c27f4c10,0xce6fe6f6b2e5c6b5,0x1dfe6fe6f9bec9be,0xe5c5af45f202dfbf,0xf1e5ce6fecece6f1,0x1df1e5ce6fecece6,0xda1dfbafbf1dfcc,0x1e23e030f02df03,0xf0001e8000402df0,0x1e23e0771df0912d,0x2e06b022e01e81e0,0xf8009b09b9b1e06b,0x1e01e2de0200581d,0x3303326f3cf1df3,0xc1f30c1df347f32e,0xccf34d3c1f03d4f,0xf3af0e5f732df67f,0x8f212df1e1df0e1d,0xc91dff51dfe51dfe,0xdf35f1cfa4fd91df,0x4dccf0c1fc1f01a1,0xf0512df0333ccf4d,0x2df2dbfa04d2e04a,0x2061df4c99f4c61,0xccfccf6b01ec1f6b,0xf0ccfccf9b4d9b4d,0xccf4d4dccf0c1fc1,0xf1dfdc1dfc1f04d0,0xb1dfe81dfb32dfd,0xdf732df67f02b1df,0xb12df394fe7f0561,0xb1dfcb1df3b5fe8f,0x2f03bf17febf48fd,0xaaf4fc2f0c2fd8fc,0xe074f64f068f0f4f,0x2f01aff2f63f98f2,0xf64ff4faaf4f01ec,0xf0932df13f074fb2,0xc2f0c2f00f71df65,0xf209ff4fa0af4f00,0x2d51df4cdcf4c0c,0xf4ff4f6b01ec2f6b,0xc2f0f4ff4f9ba9ba,0xa0a0f4faaf4f0c2f,0x32334347f3939cf3,0x79f2385f79f32e23,0x64c6249ebf48b383,0xc4c64c69bf4cd5f2,0x888b279f79f2f3f4,0x4c604c7f264c628b,0xb8842442281df406,0xc626621df2e23338,0x6b279feb79f66b24,0x4c69b89b6621df8b,0x1cf49caf49f98282,0xc4bf264c624661df,0xf25c1df4c364c634,0xf2d70df622dfd70d,0x4963f48b888bd70d,0xd70df3e24c62fcf2,0xc60426628b888b29,0x8842442381df4064,0x70df24c224c4c68b,0xdfeb4c66b262622d,0xfe70df4c8b6b2d70,0x24c69b9b4c89b687,0x9091df202df9828,0x64c620761df512df,0x4c364c634c4c1df2,0x822dfc30df06c1df,0xb888bc30df0c30df,0x91df09932df13f08,0x6b8f4c24c662af2a,0xc30df003f4c4c64c,0x2e2002008b888b09,0xdf24c21e0a082e0,0xb4c66b06a2a620c3,0xdf4c8b6b0c30dfe,0xb9b4c89b6722dfe3,0x84f395f380804c69,0xf385f3ab1df3d4f3,0x8fbb3bb30e6b2c1d,0x2dfb4fb9f97fd8f5,0xbfecf3a1df37f62,0x2df1ebb7a1df24f,0x2dfa7f55f822df4,0x1ebb481df05fd7f5,0x9af34f132df222df,0x5ebb]) n32_cfg n32_l8 n32_len8 rfl (by decide +kernel)
def n32_d9 : List (List Nat) := n32_d9_0
theorem n32_l9 : LevelN true n32_T 9 n32_d9 := n32_l9_0
def n32_x9 := toC16 n32_d9
set_option maxHeartbeats 0 in
theorem n32_len9 : 25 = n32_d9.length := by decide +kernel
def n32_d10_0 := decStates xRoots6 wBank 10 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l10_0 : LevelN true n32_T 10 n32_d10_0 := levelStep_fast (nl := 25) (nx := n32_x9) (decHints n32_P 45 [0xf07f35f44f99f27f,0xd51df45ff2f17f9a,0xb061df6b6b37f24f,0x15fb5f55f1e9b0e6,0x5f05fe51df65fe3f,0x51dfdcf1e9b1e6b2,0xb1e9b1e6bf6f34ff,0x1e6b1e9b1e6]) n32_cfg n32_l9 n32_len9 rfl (by decide +kernel)
def n32_d10 : List (List Nat) := n32_d10_0
theorem n32_l10 : LevelN true n32_T 10 n32_d10 := n32_l10_0
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 11 := lowSearch n32_B n32_l10 (by decide +kernel)

def raw : Nat := 12369342799825910269
def wit : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 12]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [6, 11]⟩, ⟨.not, [16]⟩, ⟨.or, [15, 17]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n32_T) (V := 13) (p0 := 0) (p1 := 16) (p2 := 56) (p3 := 58)
    (by decide +kernel) (by decide +kernel) n32_B n32_L h hlt

end PEqualNP.Outside.V_meta_128686__k13

theorem PEqualNP.Outside.V_meta_128686__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12369342799825910269 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12369342799825910269 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128686__k13.upper, PEqualNP.Outside.V_meta_128686__k13.lower⟩
