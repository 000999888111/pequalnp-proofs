import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127497__k13

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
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
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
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
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Row := Fin 128
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simp [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,ite_eq_left c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
      have e' := avail_inv rfl e
      rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,ite_eq_left rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  dsimp at *; omega
theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,Bool.cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,Bool.cond_true,beq_iff_eq] using hx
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
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [ite_eq_left h] at e2 ⊢
        exact e2
      · rw [ite_eq_right h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,Bool.cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [Bool.cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61) (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stK {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
theorem stK_eq {α : Type} (n : Nat) (f : Nat → α) : stK n f = f n := by
  cases n <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (P.any (Nat.beq m))
          (stK (Nat.xor d m) fun dm => P.any (fun x => Nat.beq x m || Nat.beq x dm)) u)
        true (Nat.beq m d))
      true (Nat.beq m 0)
theorem avF_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avF u d P v = av u d P v := by
  unfold avF av
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> cases u <;> simp [h0, hd]
def cnF (d v : Nat) : Nat :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq m d))
      1 (Nat.beq m 0)
theorem cnF_eq (d v : Nat) : cnF d v = cn d v := by
  unfold cnF cn
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> simp [h0, hd]
def btreeGetF {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => stK i fun i =>
    Bool.rec (motive := fun _ => List α)
      (btreeGetF r (Nat.shiftRight i 1))
      (btreeGetF l (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)
theorem btreeGetF_eq {α : Type} (t : BTree α) (i : Nat) : btreeGetF t i = t.get i := by
  induction t generalizing i with
  | leaf xs => rfl
  | node l r ihl ihr =>
    unfold btreeGetF BTree.get
    rw [stK_eq]
    cases Nat.beq (Nat.land i 1) 0 <;> simp [ihl, ihr]
def h6AuxF (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    stK (Nat.land (Nat.xor (Nat.mul acc 3)
      (Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61)
        (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63)) 63) fun acc' =>
      h6AuxF acc' xs
theorem h6AuxF_eq (acc : Nat) (l : List Nat) : h6AuxF acc l = h6Aux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold h6AuxF h6Aux
    rw [stK_eq]
    exact ih _
def sumcF (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cnF d v) (sumcF d l)
theorem sumcF_eq (d : Nat) (l : List Nat) : sumcF d l = sumc d l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sumcF, sumc, cnF_eq, ih]
def mkCutsSF (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      Bool.rec (motive := fun _ => Option CutS) none
        (match bad2 (avF u d P) s with | some bs => some (d, L, pr, P, bs, sumcF d s) | none => none)
        (Nat.blt (Nat.add k pr) (Nat.add L sLen1))
theorem mkCutsSF_eq (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) :
    mkCutsSF u k s cs = mkCutsS u k s cs := by
  unfold mkCutsSF mkCutsS
  dsimp only
  congr 1; funext c
  rcases c with ⟨d, L, pr, P⟩
  have hav : avF u d P = av u d P := funext (avF_eq u d P)
  cases h : Nat.blt (Nat.add k pr) (Nat.add L (Nat.add s.length 1)) <;> simp [h, hav, sumcF_eq]
def mkCutsPF (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      Bool.rec (motive := fun _ => Option CutP0) none
        (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, !(mem1 a bs), !(mem1 b bs)))
        (allIn2 a b bs)
theorem mkCutsPF_eq (k a b : Nat) (cutsS : List CutS) :
    mkCutsPF k a b cutsS = mkCutsP k a b cutsS := by
  unfold mkCutsPF mkCutsP
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  cases h : allIn2 a b bs <;> simp [h, cnF_eq]
def mkCutsZF (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      stK (Nat.add lt (cnF d z)) fun ltz =>
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
          (let avz := avF u d P z
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
             (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
          (Nat.blt kp ltz)
theorem mkCutsZF_eq (u : Bool) (z : Nat) (cutsP : List CutP0) :
    mkCutsZF u z cutsP = mkCutsZ u z cutsP := by
  unfold mkCutsZF mkCutsZ
  congr 1; funext c
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  dsimp only
  simp only [stK_eq, cnF_eq, avF_eq]
  cases Nat.blt kp (Nat.add lt (cn d z))
  · rfl
  · cases av u d P z <;> cases ava <;> cases avb <;> rfl
def pairOKK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsPF k a b cutsS
  (opsOf u).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ u z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let remK := keeps.filter fun kk =>
            !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
              sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
          remK.isEmpty ||
            let cutsZ := mkCutsZF u z cutsP
            remK.all fun kk =>
              cutsZ.any (fun c => match c with
                | (kp, ltz, ca, cb, ava, avb, avz) =>
                  (!kk.1 || ava) && (!kk.2 || avb) &&
                  Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                    (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
              (let kid := kidN rest a b z kk.1 kk.2
               (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
               (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid))))
theorem pairOKK_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKK u k next un sepsS cutsS kws s p = pairOKF u k next un sepsS cutsS kws s p := by
  unfold pairOKK pairOKF
  dsimp only
  simp only [mkCutsPF_eq]
  congr 1; funext o
  simp only [stK_eq, mkCutsZF_eq, h6AuxF_eq, btreeGetF_eq, h6, Bool.or_assoc]
def stOKK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKK u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKK_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKK u T t k next st = stOKF u T t k next st := by
  unfold stOKK stOKF
  simp only [mkCutsSF_eq]
  congr 1; congr 1; funext p
  exact pairOKK_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKK u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (stOKK_eq u T t k next p ▸ List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨127, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨127, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨127, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨127, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨127, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨127, by omega⟩ h = true := by
      cases hb : bit ⟨127, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨127, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq


theorem wiresLe_of_all {r s : Row} {w0 : List Sig}
    (h : w0.all (fun w => !bit r w || bit s w) = true) : wiresLe r s w0 := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  by_cases hlt : i < w0.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hi ⊢
    have hm := List.all_eq_true.mp h w0[i] (List.getElem_mem hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
    rcases hm with h0 | h1
    · rw [hi] at h0; exact Bool.noConfusion h0
    · exact h1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none, bit_zero] at hi
    exact Bool.noConfusion hi

theorem one_drop_implies_one_not {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    1 ≤ gs.countP isNot := by
  by_contra hlt
  have h0 : gs.countP isNot = 0 := by omega
  have hno : ∀ g ∈ gs, isNot g = false := fun g hg =>
    Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
  have hfin := mono_exec gs w0 hleg hno hle01 outIdx
  rw [hout, hT0, hT1] at hfin
  exact Bool.noConfusion (hfin rfl)

theorem two_drops_implies_two_nots {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 r2 r3 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0) (hle12 : wiresLe r1 r2 w0) (hle23 : wiresLe r2 r3 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hT2 : bit r2 T = true) (hT3 : bit r3 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    2 ≤ gs.countP isNot := by
  have hge1 := one_drop_implies_one_not hleg hle01 hT0 hT1 hout
  by_contra hlt
  have h1 : gs.countP isNot = 1 := by omega
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := by
    rw [execute_append] at hout
    change (execute gs2 (w1 ++ [gv w1 g])).getD outIdx zero = T at hout
    rwa [hgv] at hout
  have hw01 : wiresLe r0 r1 w1 := mono_exec gs1 w0 hleg1 h1not hle01
  have hw12 : wiresLe r1 r2 w1 := mono_exec gs1 w0 hleg1 h1not hle12
  have hw23 : wiresLe r2 r3 w1 := mono_exec gs1 w0 hleg1 h1not hle23
  have hh_mono : ∀ {a b : Row}, wiresLe a b w1 → bit a h = true → bit b h = true := by
    intro a b hab
    cases hi : g.inputs with
    | nil => simp [h, hi, bit_zero]
    | cons idx _ => simp only [h, hi, List.map_cons, List.headD_cons]; exact hab idx
  cases hb1 : bit r1 h
  · have hb0 : bit r0 h = false := by
      cases h0 : bit r0 h
      · rfl
      · have := hh_mono hw01 h0; rw [hb1] at this; exact Bool.noConfusion this
    have hle_neg : wiresLe r0 r1 (w1 ++ [neg h]) :=
      wiresLe_append_not hw01 (by rw [bit_neg, bit_neg, hb0, hb1]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT0, hT1] at hfin; exact Bool.noConfusion (hfin rfl)
  · have hb2 : bit r2 h = true := hh_mono hw12 hb1
    have hb3 : bit r3 h = true := hh_mono hw23 hb2
    have hle_neg : wiresLe r2 r3 (w1 ++ [neg h]) :=
      wiresLe_append_not hw23 (by rw [bit_neg, bit_neg, hb2, hb3]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT2, hT3] at hfin; exact Bool.noConfusion (hfin rfl)

namespace LB
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w1:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w2:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w3:=0xffff0000ffff0000ffff0000ffff0000
def w4:=0xcccccccccccccccccccccccccccccccc
def w5:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w6:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w7:=0xffccffccffccffccffccffccffccffcc
def w8:=0xffffffff00000000ffffffff00000000
def w9:=0xff000000ff000000ff000000ff000000
def w10:=0xffffffffffff0000ffffffffffff0000
def w11:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w12:=0xffcc0000ffcc0000ffcc0000ffcc0000
def w13:=0xffffccccffffccccffffccccffffcccc
def w14:=0xff000000ff000000ff000000ff0000
def w15:=0x33003300330033003300330033003300
def w16:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w17:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w18:=0xffccccccffccccccffccccccffcccccc
def w19:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w20:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w21:=0x33330000333300003333000033330000
def w22:=0x330000003300000033000000330000
def w23:=0xff00f000ff00f000ff00f000ff00f0
def w24:=0xff00f000ff00f000ff00f000ff00f000
def w25:=0xfcfc0000fcfc0000fcfc0000fcfc
def w26:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w27:=0xfcfc0000fcfc0000fcfc0000fcfc0000
def w28:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w29:=0xff000000ff000000ff000000ff00
def w30:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w31:=0xffffff00ffffff00ffffff00ffffff00
def w32:=0xfcfcfc00fcfcfc00fcfcfc00fcfcfc
def w33:=0x22222222222222222222222222222222
def w34:=0x33ffff003300000033ffff00330000
def w35:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w36:=0xf3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0
def w37:=0xfc00fcfcfc00fcfcfc00fcfcfc00fcfc
def w38:=0xff030000ff030000ff030000ff030000
def w39:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w40:=0xffcc0000ffcc0000ffcc0000ffcc
def w41:=0xf000f000f000f000f000f000f000f00
def w42:=0xf0f0f0f0f0f00000f0f0f0f0f0f0000
def w43:=0x55555050555550505555505055555050
def w44:=0x3030000030300000303000003030000
def w45:=0xf0f00000f0f00000f0f00000f0f0000
def w46:=0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w47:=0xffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0
def w48:=0x3000300030003000300030003000300
def w49:=0xaaaa8888aaaa8888aaaa8888aaaa8888
def w50:=0xffccffccffcc0000ffccffccffcc0000
def w51:=0xffffffff00ff0000ffffffff00ff0000
def w52:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w53:=0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0
def w54:=0xffccffccffccccccffccffccffcccccc
def w55:=0xffffffffffcc0000ffffffffffcc0000
def w56:=0x330033003300000033003300330000
def w57:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w58:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w59:=0xccffccccccffccccccffccccccffcccc
def w60:=0xffffffff00330000ffffffff00330000
def w61:=0xcccc0000cccc0000cccc0000cccc
def w62:=0x3ff000003ff000003ff000003ff0000
def w63:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w64:=0xccff0000ccff0000ccff0000ccff0000
def w65:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w66:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w67:=0xfc00fc0cfc00fc0cfc00fc0cfc00fc0c
def w68:=0xfffffcfcfffffcfcfffffcfcfffffcfc
def w69:=0x2222000022220000222200002222
def w70:=0x33333300333333003333330033333300
def w71:=0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w72:=0xf0f0fff0f0f0fff0f0f0fff0f0f0fff0
def w73:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w74:=0xffff3300ffff3300ffff3300ffff3300
def w75:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w76:=0xffffffccffffffccffffffccffffffcc
def w77:=0xffffffffffffccccffffffffffffcccc
def w78:=0xaaaa0000aaaa0000aaaa0000aaaa
def w79:=0x33ffcc0033ffcc0033ffcc0033ffcc
def w80:=0xff00ff00ff000000ff00ff00ff0000
def w81:=0x2020202020202020202020202020202
def w82:=0x3ff00f003ff00f003ff00f003ff00f0
def w83:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def w84:=0x30303030303030303030303030303030
def w85:=0x88888888888888888888888888888888
def w86:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w87:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w88:=0xafaaafaaafaaafaaafaaafaaafaaafaa
def w89:=0xff00cc00ff00cc00ff00cc00ff00cc00
def w90:=0xfffcfffcfffcfffcfffcfffcfffcfffc
def w91:=0xffff8888ffff8888ffff8888ffff8888
def w92:=0xffaa0000ffaa0000ffaa0000ffaa
def w93:=0x550050005500500055005000550050
def w94:=0xaaffaa00aaffaa00aaffaa00aaffaa
def w95:=0xff00cc00ff00cc00ff00cc00ff00cc
def w96:=0x33000000330000003300000033000000
def w97:=0x33303330333033303330333033303330
def w98:=0x44444444444444444444444444444444
def w99:=0xaaaaffaaaaaaffaaaaaaffaaaaaaffaa
def w100:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w101:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w102:=0xcc00ff00cc00ff00cc00ff00cc00ff00
def w103:=0xccccffccccccffccccccffccccccffcc
def w104:=0xcececececececececececececececece
def w105:=0xeecceecceecceecceecceecceecceecc
def w106:=0xfafafafafafafafafafafafafafafafa
def w107:=0xfcfc00fcfcfc00fcfcfc00fcfcfc00fc
def w108:=0xfcfffcfcfcfffcfcfcfffcfcfcfffcfc
def w109:=0xff00ff00ff000000ff00ff00ff000000
def w110:=0xff55ff50ff55ff50ff55ff50ff55ff50
def w111:=0xffaa0000ffaa0000ffaa0000ffaa0000
def w112:=0xffaafaaaffaafaaaffaafaaaffaafaaa
def w113:=0xffffffff33330000ffffffff33330000
def w114:=0xfff00000fff00000fff00000fff0
def w115:=0x33cccc0033cccc0033cccc0033cccc
def w116:=0x33ffff0033cccc0033ffff0033cccc
def w117:=0xffff0000ffff0000ffff0000ffff00
def w118:=0x2aa02aa02aa02aa02aa02aa02aa02aa
def w119:=0xcff0c0c0cff0c0c0cff0c0c0cff0c0c
def w120:=0xf0000000f0000000f0000000f000000
def w121:=0x33333030333330303333303033333030
def w122:=0x33333333333300003333333333330000
def w123:=0x55505550555055505550555055505550
def w124:=0x88aa88aa88aa88aa88aa88aa88aa88aa
def w125:=0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
def w126:=0xaaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8
def w127:=0xcfcfcccccfcfcccccfcfcccccfcfcccc
def w128:=0xf000f000f000f000f000f000f000f000
def w129:=0xf0f0fffcf0f0fffcf0f0fffcf0f0fffc
def w130:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w131:=0xf0ff0000f0ff0000f0ff0000f0ff0000
def w132:=0xf3a2f0a0f3a2f0a0f3a2f0a0f3a2f0a0
def w133:=0xfc000000fc000000fc000000fc000000
def w134:=0xfc00ff00fc00ff00fc00ff00fc00ff00
def w135:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w136:=0xfcff0000fcff0000fcff0000fcff0000
def w137:=0xff00fc00ff00fc00ff00fc00ff00fc00
def w138:=0xffaafca8ffaafca8ffaafca8ffaafca8
def w139:=0xfff00000fff00000fff00000fff00000
def w140:=0xfff3f0f0fff3f0f0fff3f0f0fff3f0f0
def w141:=0xfffc0000fffc0000fffc0000fffc0000
def w142:=0xffffffffccff0000ffffffffccff0000
def w143:=0xffffffffff000000ffffffffff000000
def w144:=0xff00000000000000ff00
def w145:=0xf0000000f0000000f0000000f00
def w146:=0x3300000033000000330000003300
def w147:=0xeeee0000eeee0000eeee0000eeee
def w148:=0xa000a000a000a000a000a000a000a
def w149:=0x220022002200220022002200220022
def w150:=0x3300330033cccc003300330033cccc
def w151:=0x333300003333000033330000333300
def w152:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w153:=0xee00ee00ee00ee00ee00ee00ee00ee
def w154:=0xff00fc00ff00fc00ff00fc00ff00fc
def w155:=0x300ff000300ff000300ff000300ff00
def w156:=0x303f0f00303f0f00303f0f00303f0f0
def w157:=0x3aa03aa03aa03aa03aa03aa03aa03aa
def w158:=0x3f003f003f003f003f003f003f003f0
def w159:=0xc000c0c0c000c0c0c000c0c0c000c0c
def w160:=0xc0f0c0c0c0f0c0c0c0f0c0c0c0f0c0c
def w161:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w162:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
def w163:=0xf0f0f000f0f0f000f0f0f000f0f0f00
def w164:=0xf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c
def w165:=0xf0f0f0f0f0f0f000f0f0f0f0f0f0f00
def w166:=0x33333333333333003333333333333300
def w167:=0x50505050505050505050505050505050
def w168:=0x55552222555522225555222255552222
def w169:=0x55555555555555005555555555555500
def w170:=0xa2a0a2a0a2a0a2a0a2a0a2a0a2a0a2a0
def w171:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w172:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def w173:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w174:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w175:=0xcceecceecceecceecceecceecceeccee
def w176:=0xccffffffccffccccccffffffccffcccc
def w177:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w178:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w179:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w180:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w181:=0xf000ff00f000ff00f000ff00f000ff00
def w182:=0xf030f030f030f030f030f030f030f030
def w183:=0xf0f0f0f0f0f0fff0f0f0f0f0f0f0fff0
def w184:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w185:=0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w186:=0xfcfcfc00fcfcfc00fcfcfc00fcfcfc00
def w187:=0xfcffccccfcffccccfcffccccfcffcccc
def w188:=0xfcfff0f0fcfff0f0fcfff0f0fcfff0f0
def w189:=0xfeaafeaafeaafeaafeaafeaafeaafeaa
def w190:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w191:=0xff22ff22ff22ff22ff22ff22ff22ff22
def w192:=0xff33ff00ff33ff00ff33ff00ff33ff00
def w193:=0xffccff00ffccff00ffccff00ffccff00
def w194:=0xffff0f00ffff0f00ffff0f00ffff0f00
def w195:=0xffffffffffffff00ffffffffffffff00
def s1_T : Nat := 0x28282828282828282828282828282828
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,8,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (5,4)) (RL (5,2))) (RN (RL (3,1)) (RL (5,1)))) (RN (RN (RL (3,2)) (RL (3,4))) (RN (RL (5,7)) (RL (3,7))))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D0 : BTree StP := BL []
theorem s1_I0 : LevelNT true s1_T 0 s1_D0 := levelEmpty
noncomputable def s1_G1x0:=[([w85,w86],[1,4,2]),([w20,w33],[1,3])]
noncomputable def s1_D1:=(BL s1_G1x0)
theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := rfl
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0:=[([w86,w1,w4],[3,4,1,2,0]),([w20,w1,w4],[4,3,2,1,0]),([w85,w1,w0],[3,4,1,2,5,0]),([w33,w1,w0],[3,4,2,1,6,0])]
noncomputable def s1_D2:=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
noncomputable def s1_G3x0:=[([w1,w4,w0],[1,2,3,7,4,8,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0x6060606060606060606060606060606
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,7,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (1,0)) (RL (1,4))) (RN (RL (2,6)) (RL (1,3)))) (RN (RN (RL (2,3)) (RL (1,5))) (RL (2,0)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w20,w17],[1,2]),([w106,w5],[1,2])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w20,w4,w0],[4,1,2,5,3,0]),([w4,w0,w106],[4,5,2,1,3,0]),([w1,w0,w5],[1,2,3,6,0]),([w17,w1,w0],[1,2,3,5,0])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w1,w4,w0],[1,4,3,6,2,7,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,9,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (3,5))) (RN (RL (4,5)) (RL (4,6)))) (RN (RN (RL (4,0)) (RL (3,6))) (RN (RL (2,0)) (RL (1,5))))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D0 : BTree StP := BL []
theorem s3_I0 : LevelNT true s3_T 0 s3_D0 := levelEmpty
noncomputable def s3_G1x0:=[([w52,w0],[1,3])]
noncomputable def s3_D1:=(BL s3_G1x0)
theorem s3_C1x0 : K true s3_T s3_t 0 s3_D0 s3_G1x0 = true := rfl
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := (LL s3_B s3_W s3_I0 s3_C1x0)
noncomputable def s3_G2x0:=[([w52,w0],[1,3,2,5]),([w4,w52,w0],[2,6,4]),([w1,w52,w0],[2,5,1]),([w33,w4,w0],[6,2,1,3,0]),([w98,w1,w0],[4,7,1,3,0])]
noncomputable def s3_D2:=(BL s3_G2x0)
set_option maxHeartbeats 0 in theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
noncomputable def s3_G3x0:=[([w1,w4,w0],[1,4,2,3,7,8,9,0])]
noncomputable def s3_D3:=(BL s3_G3x0)
theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 63 (rfl)
def s4_T : Nat := 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  intro s hs; cases hs
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s4_t : Tabs := (0,8,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (5,7)) (RL (3,7)))) (RN (RN (RL (6,4)) (RL (5,4))) (RN (RL (3,2)) (RL (6,7))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D0 : BTree StP := BL []
theorem s4_I0 : LevelNT true s4_T 0 s4_D0 := levelEmpty
noncomputable def s4_G1x0:=[([w1,w58],[1,3,2])]
noncomputable def s4_D1:=(BL s4_G1x0)
theorem s4_C1x0 : K true s4_T s4_t 0 s4_D0 s4_G1x0 = true := rfl
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := (LL s4_B s4_W s4_I0 s4_C1x0)
noncomputable def s4_G2x0:=[([w1,w58,w0],[1,6,3,2,5]),([w17,w1,w4],[1,4,0]),([w84,w1,w0],[1,6,0]),([w1,w58],[1,8,2,3]),([w1,w58,w4],[1,4,7,5,2])]
noncomputable def s4_D2:=(BL s4_G2x0)
set_option maxHeartbeats 0 in theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := rfl
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
noncomputable def s4_G3x0:=[([w1,w4,w0],[1,2,5,4,6,3,7,0])]
noncomputable def s4_D3:=(BL s4_G3x0)
theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
theorem s4_L : LowN true s4_R s4_T 4 := lowSearchT s4_B s4_I3 63 (rfl)
def s5_T : Nat := 0xacacacacacacacacacacacacacacacac
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  intro s hs; cases hs
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,6,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RL (2,1)) (RL (5,1))) (RL (3,6))) (RN (RN (RL (2,0)) (RL (2,4))) (RL (5,4)))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D1 : BTree StP := BL []
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := levelEmpty
noncomputable def s5_G2x0:=[([w1,w4,w0],[2,4,5,1,3,6])]
noncomputable def s5_D2:=(BL s5_G2x0)
theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_C2x0)
theorem s5_L : LowN true s5_R s5_T 3 := lowSearchT s5_B s5_I2 63 (rfl)
def s6_T : Nat := 0x6ac06ac06ac06ac06ac06ac06ac06ac
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[1,0,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,3,[0,1,2])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s6_B s1_B s1_L rfl,mkSlice (w:=8) s6_B s2_B s2_L rfl,mkSlice (w:=1) s6_B s3_B s3_L rfl,mkSlice (w:=0) s6_B s4_B s4_L rfl,mkSlice (w:=0) s6_B s5_B s5_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (4,[])) (RL (1,[(1,0,2),(1,1,2)]))) (RL (0,[(2,0,1)]))) (RN (RN (RL (1,[])) (RL (0,[(2,0,1),(2,0,2)]))) (RL (1,[(2,1,2)])))) (RN (RN (RN (RL (0,[])) (RL (1,[(2,0,2)]))) (RL (0,[(2,0,2)]))) (RN (RL (2,[(1,0,1)])) (RL (0,[(0,0,1)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (1,[(1,0,2)]))) (RL (3,[(2,1,2)]))) (RN (RL (3,[(0,1,2)])) (RL (0,[(0,0,2)])))) (RN (RN (RN (RL (3,[])) (RL (1,[(2,0,2),(2,1,2)]))) (RL (2,[(2,0,1)]))) (RN (RL (1,[(1,1,2)])) (RL (0,[(0,0,2),(0,0,1)]))))))
def s6_t : Tabs := (21,25,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RN (RN (RL (2,6)) (RL (9,12))) (RN (RL (5,13)) (RL (10,14)))) (RN (RN (RL (10,11)) (RL (3,0))) (RL (7,6)))) (RN (RN (RN (RL (3,11)) (RL (7,12))) (RL (9,8))) (RN (RN (RL (9,1)) (RL (2,8))) (RL (2,1))))) (RN (RN (RN (RN (RL (5,4)) (RL (7,1))) (RL (3,1))) (RN (RN (RL (5,1)) (RL (10,12))) (RL (9,11)))) (RN (RN (RN (RL (2,0)) (RL (2,4))) (RL (10,6))) (RN (RN (RL (9,13)) (RL (10,0))) (RL (10,8)))))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D2 : BTree StP := BL []
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := levelEmpty
noncomputable def s6_G3x0:=[([w1,w73,w5,w2],[4,2,5,6,7,3]),([w63,w28,w4,w0],[13,15,3,9,1,7,27,41]),([w1,w66,w5,w2],[1,2,10,9,15,42,29,28]),([w30,w20,w17],[2,3,5,6,4,10]),([w63,w28,w0,w5],[3,7,1,2,9,31,27,41]),([w28,w1,w66,w5],[8,1,2,26,15,31,42]),([w1,w35,w5,w2],[1,2,10,5,8,15,3,29])]
noncomputable def s6_D3:=(BL s6_G3x0)
set_option maxHeartbeats 0 in theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
noncomputable def s6_G4x0:=[([w28,w1,w0,w5,w2],[1,14,2,33,26,7,15,6,31,0]),([w33,w1,w0,w5,w2],[3,1,4,7,13,5,27,12,28,29,0]),([w28,w1,w0,w5],[1,14,9,7,2,32,5,31,15,6,26,33,39,0]),([w30,w1,w0,w5],[9,7,5,10,1,4,32,2,33,11,6,35,36]),([w1,w4,w104,w0,w2],[13,1,3,2,5,10,4,18,7,12,28,27,26,30]),([w81,w1,w4,w0,w2],[3,2,5,7,1,11,10,6,4,12,34]),([w63,w1,w4,w0,w2],[4,1,7,11,3,2,15,17,40,12,29,0]),([w28,w1,w4,w0,w5],[3,2,9,7,13,1,5,31,39,27,0]),([w30,w1,w4,w0,w5],[3,11,9,5,7,1,2,20,4,36,32]),([w48,w1,w0,w5,w2],[2,11,3,7,6,1,12,24,30,26,0]),([w15,w1,w0,w5,w2],[2,11,1,3,29,12,30,26,28,0])]
noncomputable def s6_G4x1:=[([w28,w1,w4,w0,w66],[14,4,8,2,31,26,43,0]),([w1,w4,w0,w66,w2],[4,2,9,14,8,17,43,26,27,0]),([w1,w0,w16,w5,w2],[2,5,1,22,10,15,6,3,23,7,30]),([w30,w20,w4,w0],[2,4,10,35,1,13,11,5,44,27,46,0]),([w1,w4,w0,w35,w2],[4,2,5,3,9,8,30,28,26,0])]
noncomputable def s6_G4x2:=[([w1,w4,w0,w73,w2],[2,5,4,3,7,6,1,8,27,28,0]),([w17,w28,w1,w0],[3,2,14,4,8,6,31,39,1,5,37,38]),([w1,w4,w105,w0,w2],[2,5,1,3,6,26,14,8,28]),([w124,w1,w4,w0,w2],[6,4,3,1,10,26,11,16,8,27]),([w125,w1,w4,w0,w2],[10,1,16,6,5,25,26,27]),([w20,w17,w1,w2],[4,9,3,2,6,37,8,16,34,29,45,0]),([w1,w4,w65,w0,w2],[2,5,1,3,6,26,16,12,28]),([w28,w1,w4,w105,w0],[8,1,2,13,6,5,26,14,28]),([w17,w28,w1,w0,w2],[14,4,8,6,2,1,5,7,19,31,38]),([w30,w17,w1,w0],[10,6,4,3,9,11,5,35,2,1,37,38,36,0]),([w63,w1,w0,w5,w2],[7,1,3,11,32,2,4,12,40,0]),([w81,w1,w0,w5,w2],[3,7,2,5,11,1,4,21,12,27,34,0])]
noncomputable def s6_D4:=(BN (BN (BL s6_G4x0) (BL s6_G4x1)) (BL s6_G4x2))
set_option maxHeartbeats 0 in theorem s6_C4x0 : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x1 : K true s6_T s6_t 3 s6_D3 s6_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x2 : K true s6_T s6_t 3 s6_D3 s6_G4x2 = true := rfl
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LN (LN (LL s6_B s6_W s6_I3 s6_C4x0) (LL s6_B s6_W s6_I3 s6_C4x1)) (LL s6_B s6_W s6_I3 s6_C4x2))
noncomputable def s6_G5x0:=[([w17,w1,w0,w2],[2,5,7,28,29,4,6,8,1,37,30,38,0]),([w33,w1,w4,w0,w2],[1,8,3,9,5,4,13,28,27,16,29,26,30,0]),([w28,w1,w4,w0],[14,8,1,4,27,3,9,13,39,31,30,26,0]),([w30,w1,w4,w0],[10,6,1,4,27,30,3,9,11,2,5,35,36,0]),([w1,w0,w5,w2],[2,11,7,29,4,1,3,32,33,12,28,0]),([w1,w4,w0,w5,w2],[13,11,3,7,1,28,29,32,33,12,26,0]),([w28,w1,w4,w0,w2],[14,8,1,4,2,30,26,13,31,28,27,0]),([w15,w1,w4,w0,w2],[11,8,1,2,10,26,30,4,28,27,29,0]),([w20,w1,w4,w0,w2],[4,9,3,10,2,1,29,27,44,13,34,26,0]),([w41,w1,w4,w0,w2],[5,2,16,10,6,1,26,30,29,27,28,0])]
noncomputable def s6_D5:=(BL s6_G5x0)
set_option maxHeartbeats 0 in theorem s6_C5x0 : K true s6_T s6_t 4 s6_D4 s6_G5x0 = true := rfl
theorem s6_I5 : LevelNT true s6_T 5 s6_D5 := (LL s6_B s6_W s6_I4 s6_C5x0)
noncomputable def s6_G6x0:=[([w1,w4,w0,w2],[2,5,4,1,8,3,9,27,30,28,29,0])]
noncomputable def s6_D6:=(BL s6_G6x0)
theorem s6_C6x0 : K true s6_T s6_t 5 s6_D5 s6_G6x0 = true := rfl
theorem s6_I6 : LevelNT true s6_T 6 s6_D6 := (LL s6_B s6_W s6_I5 s6_C6x0)
theorem s6_L : LowN true s6_R s6_T 7 := lowSearchT s6_B s6_I6 5 (rfl)
def s7_T : Nat := 0x6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  intro s hs; cases hs
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s7_t : Tabs := (0,5,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RL (2,0))) (RN (RL (6,7)) (RL (5,7)))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D0 : BTree StP := BL []
theorem s7_I0 : LevelNT true s7_T 0 s7_D0 := levelEmpty
noncomputable def s7_G1x0:=[([w1,w174],[1,2]),([w171,w4],[1,2])]
noncomputable def s7_D1:=(BL s7_G1x0)
theorem s7_C1x0 : K true s7_T s7_t 0 s7_D0 s7_G1x0 = true := rfl
theorem s7_I1 : LevelNT true s7_T 1 s7_D1 := (LL s7_B s7_W s7_I0 s7_C1x0)
noncomputable def s7_G2x0:=[([w17,w1,w4],[1,2,5,3,0]),([w1,w58,w4],[1,2,4]),([w86,w1,w4],[3,4,2]),([w20,w1,w4],[3,4,1,5,0])]
noncomputable def s7_D2:=(BL s7_G2x0)
set_option maxHeartbeats 0 in theorem s7_C2x0 : K true s7_T s7_t 1 s7_D1 s7_G2x0 = true := rfl
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := (LL s7_B s7_W s7_I1 s7_C2x0)
noncomputable def s7_G3x0:=[([w1,w4,w0],[1,2,3,4,5,0])]
noncomputable def s7_D3:=(BL s7_G3x0)
theorem s7_C3x0 : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := rfl
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_C3x0)
theorem s7_L : LowN true s7_R s7_T 4 := lowSearchT s7_B s7_I3 63 (rfl)
def s8_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  intro s hs; cases hs
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,4,s8_C.map (mkCut true s8_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D1 : BTree StP := BL []
theorem s8_I1 : LevelNT true s8_T 1 s8_D1 := levelEmpty
noncomputable def s8_G2x0:=[([w1,w4,w0],[1,2,4,3])]
noncomputable def s8_D2:=(BL s8_G2x0)
theorem s8_C2x0 : K true s8_T s8_t 1 s8_D1 s8_G2x0 = true := rfl
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := (LL s8_B s8_W s8_I1 s8_C2x0)
theorem s8_L : LowN true s8_R s8_T 3 := lowSearchT s8_B s8_I2 63 (rfl)
def s9_T : Nat := 0x2ee02ee02ee02ee02ee02ee02ee02ee0
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[2,3,1]),(0x55555555555555555555555555555555,4,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,3,[0,1,2])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s9_B s7_B s7_L rfl,mkSlice (w:=0) s9_B s1_B s1_L rfl,mkSlice (w:=4) s9_B s8_B s8_L rfl,mkSlice (w:=8) s9_B s8_B s8_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (2,[])) (RL (0,[(2,1,2),(3,3,0)]))) (RL (0,[(0,0,2)]))) (RN (RL (1,[])) (RL (0,[(2,0,2)])))) (RN (RN (RN (RL (3,[])) (RL (0,[(2,1,2)]))) (RL (0,[(2,0,2),(3,3,1)]))) (RN (RL (0,[])) (RL (0,[(0,1,2)])))))
def s9_t : Tabs := (10,12,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RL (5,4)) (RL (13,14))) (RL (10,8))) (RN (RN (RL (5,1)) (RL (10,14))) (RL (6,14)))) (RN (RN (RN (RL (6,4)) (RL (5,3))) (RL (9,1))) (RN (RN (RL (9,8)) (RL (13,15))) (RL (6,2))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D2 : BTree StP := BL []
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := levelEmpty
noncomputable def s9_G3x0:=[([w1,w100,w4,w2],[1,2,4,5,3,13,21]),([w1,w4,w177,w0],[1,2,4,3,6,18,13])]
noncomputable def s9_D3:=(BL s9_G3x0)
theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := rfl
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_C3x0)
noncomputable def s9_G4x0:=[([w1,w58,w4,w0,w2],[1,6,7,5,4,2,8,10,3,17,15]),([w1,w4,w128,w0,w2],[1,2,12,4,5,14,13,16,15]),([w15,w1,w4,w0,w2],[3,1,4,2,14,6,8,13,22,0]),([w1,w101,w4,w0,w2],[1,3,11,2,4,14,7,20,15]),([w84,w1,w4,w0,w2],[6,1,4,7,5,13,3,14,19,0])]
noncomputable def s9_D4:=(BL s9_G4x0)
set_option maxHeartbeats 0 in theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LL s9_B s9_W s9_I3 s9_C4x0)
noncomputable def s9_G5x0:=[([w1,w4,w0,w2],[1,2,3,6,7,15,5,14,8,9,13,16,0])]
noncomputable def s9_D5:=(BL s9_G5x0)
theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LL s9_B s9_W s9_I4 s9_C5x0)
theorem s9_L : LowN true s9_R s9_T 6 := lowSearchT s9_B s9_I5 5 (rfl)
def s10_T : Nat := 0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := []
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  intro s hs; cases hs
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s10_t : Tabs := (0,7,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RL (1,0)) (RL (3,6))) (RN (RL (5,6)) (RL (3,7)))) (RN (RN (RL (2,0)) (RL (5,7))) (RL (4,0)))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D0 : BTree StP := BL []
theorem s10_I0 : LevelNT true s10_T 0 s10_D0 := levelEmpty
noncomputable def s10_G1x0:=[([w104,w0],[1,3]),([w4,w73],[1,3,2])]
noncomputable def s10_D1:=(BL s10_G1x0)
theorem s10_C1x0 : K true s10_T s10_t 0 s10_D0 s10_G1x0 = true := rfl
theorem s10_I1 : LevelNT true s10_T 1 s10_D1 := (LL s10_B s10_W s10_I0 s10_C1x0)
noncomputable def s10_G2x0:=[([w20,w4,w0],[2,3,1,5,0]),([w4,w0,w106],[2,3,4]),([w4,w52,w0],[4,5,2]),([w33,w4,w0],[4,5,3,1,0])]
noncomputable def s10_D2:=(BL s10_G2x0)
set_option maxHeartbeats 0 in theorem s10_C2x0 : K true s10_T s10_t 1 s10_D1 s10_G2x0 = true := rfl
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := (LL s10_B s10_W s10_I1 s10_C2x0)
noncomputable def s10_G3x0:=[([w1,w4,w0],[1,2,6,4,7,0])]
noncomputable def s10_D3:=(BL s10_G3x0)
theorem s10_C3x0 : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := rfl
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_C3x0)
theorem s10_L : LowN true s10_R s10_T 4 := lowSearchT s10_B s10_I3 63 (rfl)
def s11_T : Nat := 0x3ae03ae03ae03ae03ae03ae03ae03ae
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3]),(0x55555555555555555555555555555555,4,[1,3,2]),(0x33333333333333333333333333333333,3,[0,3,2])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s11_B s10_B s10_L rfl,mkSlice (w:=0) s11_B s2_B s2_L rfl,mkSlice (w:=0) s11_B s8_B s8_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (1,[])) (RL (2,[]))) (RN (RL (0,[])) (RL (0,[(1,0,2)]))))
def s11_t : Tabs := (4,15,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RL (7,6)) (RL (9,12))) (RN (RL (2,10)) (RL (8,0)))) (RN (RN (RL (3,10)) (RL (2,4))) (RN (RL (8,12)) (RL (7,13))))) (RN (RN (RN (RL (1,0)) (RL (5,12))) (RN (RL (2,0)) (RL (9,13)))) (RN (RN (RL (2,6)) (RL (9,10))) (RL (8,10))))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D2 : BTree StP := BL []
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := levelEmpty
noncomputable def s11_G3x0:=[([w71,w4,w0,w2],[6,1,9,5,10,11,16,17]),([w57,w1,w4,w2],[14,4,2,5,1,3,15,8])]
noncomputable def s11_D3:=(BL s11_G3x0)
theorem s11_C3x0 : K true s11_T s11_t 2 s11_D2 s11_G3x0 = true := rfl
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := (LL s11_B s11_W s11_I2 s11_C3x0)
noncomputable def s11_G4x0:=[([w1,w4,w0,w2,w7],[1,4,2,7,5,18,3,6,17,0]),([w15,w1,w4,w0,w2],[2,7,4,1,5,8,18,3,16,0]),([w4,w0,w2,w6],[6,9,4,12,10,3,2,1,16,19])]
noncomputable def s11_D4:=(BL s11_G4x0)
set_option maxHeartbeats 0 in theorem s11_C4x0 : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LL s11_B s11_W s11_I3 s11_C4x0)
noncomputable def s11_G5x0:=[([w1,w4,w0,w2],[2,6,4,13,16,7,17,1,8,5,3,18,0])]
noncomputable def s11_D5:=(BL s11_G5x0)
theorem s11_C5x0 : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := rfl
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LL s11_B s11_W s11_I4 s11_C5x0)
theorem s11_L : LowN true s11_R s11_T 6 := lowSearchT s11_B s11_I5 5 (rfl)
def s12_T : Nat := 0x3cec3cec3cec3cec3cec3cec3cec3cec
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x55555555555555555555555555555555,4,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s12_B s7_B s7_L rfl,mkSlice (w:=0) s12_B s4_B s4_L rfl,mkSlice (w:=4) s12_B s10_B s10_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (1,[])) (RL (0,[(2,0,2),(3,3,1)]))) (RL (2,[]))) (RN (RN (RL (0,[])) (RL (0,[(2,0,2)]))) (RL (0,[(0,0,2)]))))
def s12_t : Tabs := (6,13,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RL (5,4)) (RL (2,8))) (RN (RL (12,4)) (RL (12,8)))) (RN (RN (RL (5,1)) (RL (7,14))) (RL (6,14)))) (RN (RN (RN (RL (2,0)) (RL (10,9))) (RL (10,8))) (RN (RN (RL (10,14)) (RL (10,0))) (RL (2,1))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D2 : BTree StP := BL []
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := levelEmpty
noncomputable def s12_G3x0:=[([w1,w4,w182,w2],[2,1,5,3,4,8,6,18])]
noncomputable def s12_D3:=(BL s12_G3x0)
theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_C3x0)
noncomputable def s12_G4x0:=[([w1,w4,w0,w2,w7],[1,4,3,6,7,10,11,9,2,5,15,14]),([w15,w1,w4,w0,w2],[3,1,13,2,7,6,5,8,11,4,12,14,15]),([w1,w101,w4,w0,w2],[1,4,3,2,5,8,6,7,9,17,14]),([w152,w1,w4,w0,w2],[3,1,4,6,5,2,7,10,12,19,14,16,0])]
noncomputable def s12_D4:=(BL s12_G4x0)
set_option maxHeartbeats 0 in theorem s12_C4x0 : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := rfl
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LL s12_B s12_W s12_I3 s12_C4x0)
noncomputable def s12_G5x0:=[([w1,w4,w0,w2],[1,2,3,4,5,15,16,6,7,14,0])]
noncomputable def s12_D5:=(BL s12_G5x0)
theorem s12_C5x0 : K true s12_T s12_t 4 s12_D4 s12_G5x0 = true := rfl
theorem s12_I5 : LevelNT true s12_T 5 s12_D5 := (LL s12_B s12_W s12_I4 s12_C5x0)
theorem s12_L : LowN true s12_R s12_T 6 := lowSearchT s12_B s12_I5 5 (rfl)
def s13_T : Nat := 0xeee2eee2eee2eee2eee2eee2eee2eee2
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[3,0,1])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s13_B s5_B s5_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s13_t : Tabs := (1,0,s13_C.map (mkCut true s13_Z),RE,RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D2 : BTree StP := BL []
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := levelEmpty
noncomputable def s13_G3x0:=[([w1,w4,w0,w2],[1])]
noncomputable def s13_D3:=(BL s13_G3x0)
theorem s13_C3x0 : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := rfl
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LL s13_B s13_W s13_I2 s13_C3x0)
theorem s13_L : LowN true s13_R s13_T 4 := lowSearchT s13_B s13_I3 5 (rfl)
def s14_T : Nat := 0xaaecaaecaaecaaecaaecaaecaaecaaec
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := []
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  intro s hs; cases hs
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s14_t : Tabs := (0,9,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RN (RL (2,1)) (RL (6,10))) (RL (2,4))) (RN (RL (9,8)) (RL (2,8)))) (RN (RN (RL (2,0)) (RL (5,1))) (RN (RL (5,4)) (RL (9,1))))),RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D2 : BTree StP := BL []
theorem s14_I2 : LevelNT true s14_T 2 s14_D2 := levelEmpty
noncomputable def s14_G3x0:=[([w1,w4,w0,w2],[2,3,4,6,8,1,5,7,9])]
noncomputable def s14_D3:=(BL s14_G3x0)
theorem s14_C3x0 : K true s14_T s14_t 2 s14_D2 s14_G3x0 = true := rfl
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := (LL s14_B s14_W s14_I2 s14_C3x0)
theorem s14_L : LowN true s14_R s14_T 4 := lowSearchT s14_B s14_I3 5 (rfl)
def s15_T : Nat := 0x3aefcac03aefcac03aefcac03aefcac
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,1,17)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0x55555555555555555555555555555555,7,[3,1,2,4]),(0x33333333333333333333333333333333,6,[0,3,2,4]),(0xffff0000ffff0000ffff0000ffff0000,6,[0,1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0,1,4,3]),(0x55005500550055005500550055005500,4,[1,2,4]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,4,[1,4,3]),(0xffff0000ffff0000ffff0000ffff,4,[1,2,0,3]),(0x22222222222222222222222222222222,4,[2,4,3]),(0xf0f00000f0f00000f0f00000f0f0000,4,[0,1,3]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,4,[1,2,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,4,2]),(0xff000000ff000000ff000000ff,3,[0,1,2]),(0x55550000555500005555000055550000,4,[1,3,2]),(0x30303030303030303030303030303030,3,[0,3,4]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,3,[0,3,4])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s15_B s6_B s6_L rfl,mkSlice (w:=0) s15_B s9_B s9_L rfl,mkSlice (w:=16) s15_B s11_B s11_L rfl,mkSlice (w:=0) s15_B s12_B s12_L rfl,mkSlice (w:=8) s15_B s3_B s3_L rfl,mkSlice (w:=1) s15_B s7_B s7_L rfl,mkSlice (w:=0) s15_B s13_B s13_L rfl,mkSlice (w:=1) s15_B s7_B s7_L rfl,mkSlice (w:=16) s15_B s10_B s10_L rfl,mkSlice (w:=9) s15_B s3_B s3_L rfl,mkSlice (w:=0) s15_B s14_B s14_L rfl,mkSlice (w:=0) s15_B s5_B s5_L rfl,mkSlice (w:=16) s15_B s2_B s2_L rfl,mkSlice (w:=4) s15_B s8_B s8_L rfl,mkSlice (w:=6) s15_B s8_B s8_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (5,[])) (RL (2,[(1,1,3),(2,4,2)]))) (RL (8,[(1,0,2)]))) (RN (RL (2,[(1,0,3)])) (RL (0,[(1,1,2),(0,0,3)])))) (RN (RN (RN (RL (6,[])) (RL (0,[(1,1,2),(2,3,4)]))) (RL (1,[(3,1,2)]))) (RN (RL (1,[(1,0,1)])) (RL (0,[(2,0,2)]))))) (RN (RN (RN (RN (RL (13,[])) (RL (2,[(1,1,2),(1,2,3),(2,0,3)]))) (RL (3,[(1,1,3)]))) (RN (RL (1,[(0,1,3)])) (RL (2,[(1,2,3),(2,0,3)])))) (RN (RN (RN (RL (3,[])) (RL (0,[(1,1,2),(2,0,1),(1,5,2)]))) (RL (1,[(1,0,1),(3,1,2),(3,5,3)]))) (RN (RL (0,[(0,0,3)])) (RL (2,[(3,1,3)])))))) (RN (RN (RN (RN (RN (RL (11,[])) (RL (0,[(1,1,2),(3,1,3)]))) (RL (1,[(0,1,2)]))) (RN (RL (4,[(2,0,1)])) (RL (2,[(2,1,2),(2,0,3)])))) (RN (RN (RN (RL (9,[])) (RL (6,[(1,2,3)]))) (RL (0,[(0,0,3),(1,4,2)]))) (RN (RL (0,[(1,1,2),(0,0,4)])) (RL (1,[(2,1,3)]))))) (RN (RN (RN (RN (RL (14,[])) (RL (2,[(1,0,3),(2,1,2)]))) (RL (0,[(0,0,3),(1,4,1)]))) (RN (RL (0,[(1,1,2),(2,0,4)])) (RL (0,[(3,2,3)])))) (RN (RN (RL (0,[])) (RL (0,[(1,1,2)]))) (RN (RL (0,[(2,1,2)])) (RL (0,[(2,0,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (8,[])) (RL (3,[(2,1,3),(3,4,2)]))) (RL (7,[(0,1,2)]))) (RN (RL (2,[(1,0,3),(1,1,2)])) (RL (1,[(1,0,1),(3,1,3),(3,5,2)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(1,1,2),(3,1,3),(1,5,2)]))) (RL (1,[(3,1,2),(3,4,3)]))) (RN (RL (5,[(0,0,2)])) (RL (0,[(3,1,3)]))))) (RN (RN (RN (RN (RL (4,[(1,0,1)])) (RL (0,[(0,0,1)]))) (RL (0,[(1,1,2),(0,0,3),(1,5,2)]))) (RN (RL (5,[(0,1,2)])) (RL (3,[(1,0,3),(2,1,3),(3,5,2)])))) (RN (RN (RN (RL (2,[])) (RL (0,[(1,1,2),(0,0,1)]))) (RL (1,[(1,0,1),(3,1,2)]))) (RN (RL (1,[(1,0,1),(3,1,3)])) (RL (0,[(2,0,1),(1,4,2)])))))) (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(1,1,2),(2,0,1)]))) (RL (1,[(3,1,3),(3,4,2)]))) (RN (RL (1,[(1,0,1),(0,1,3)])) (RL (0,[(2,1,2),(0,0,3)])))) (RN (RN (RN (RL (7,[])) (RL (0,[(1,1,2),(0,3,4)]))) (RL (3,[(1,0,3),(0,2,3)]))) (RN (RL (1,[(3,1,3)])) (RL (0,[(3,1,3),(1,4,2)]))))) (RN (RN (RN (RN (RL (10,[])) (RL (2,[(1,1,2),(2,0,3)]))) (RL (1,[(0,2,3)]))) (RN (RL (9,[(1,0,1)])) (RL (0,[(2,0,2),(1,4,1)])))) (RN (RN (RL (12,[])) (RL (0,[(1,1,2),(2,0,3)]))) (RN (RL (1,[(1,0,1),(0,1,2)])) (RL (0,[(0,0,2)]))))))))
def s15_t : Tabs := (78,55,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RN (RN (RN (RL (5,4)) (RL (19,27))) (RN (RL (12,4)) (RL (21,29)))) (RN (RN (RL (12,6)) (RL (14,26))) (RL (10,8)))) (RN (RN (RN (RL (2,0)) (RL (3,1))) (RN (RL (15,28)) (RL (15,30)))) (RN (RN (RL (10,26)) (RL (12,9))) (RL (12,8))))) (RN (RN (RN (RN (RL (2,4)) (RL (23,28))) (RN (RL (18,20)) (RL (10,1)))) (RN (RN (RL (17,9)) (RL (13,28))) (RL (21,28)))) (RN (RN (RN (RL (19,26)) (RL (2,16))) (RN (RL (23,26)) (RL (25,9)))) (RN (RN (RL (7,6)) (RL (21,20))) (RL (2,1)))))) (RN (RN (RN (RN (RN (RL (17,16)) (RL (14,6))) (RN (RL (18,6)) (RL (23,27)))) (RN (RN (RL (25,26)) (RL (12,28))) (RL (18,22)))) (RN (RN (RN (RL (17,1)) (RL (10,6))) (RN (RL (24,26)) (RL (23,22)))) (RN (RN (RL (24,16)) (RL (15,26))) (RL (24,9))))) (RN (RN (RN (RN (RL (5,1)) (RL (24,8))) (RN (RL (25,28)) (RL (5,9)))) (RN (RN (RL (2,6)) (RL (18,0))) (RL (11,26)))) (RN (RN (RN (RL (18,26)) (RL (10,9))) (RL (24,28))) (RN (RN (RL (18,16)) (RL (2,8))) (RL (10,0))))))),RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D2 : BTree StP := BL []
theorem s15_I2 : LevelNT true s15_T 2 s15_D2 := levelEmpty
noncomputable def s15_G3x0:=[([w32,w21,w0,w6],[11,5,3,20,2,1,35]),([w5,w38,w6,w140],[5,10,1,2,3,56,61]),([w32,w44,w0,w6],[2,1,5,39,3,4,20]),([w36,w5,w9,w6],[3,5,20,11,23,7,8]),([w4,w0,w132,w9],[31,20,15,7,27,3,1,59])]
noncomputable def s15_D3:=(BL s15_G3x0)
set_option maxHeartbeats 0 in theorem s15_C3x0 : K true s15_T s15_t 2 s15_D2 s15_G3x0 = true := rfl
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := (LL s15_B s15_W s15_I2 s15_C3x0)
noncomputable def s15_G4x0:=[([w62,w0,w5,w6,w3],[1,2,7,19,3,16,5,11,4]),([w4,w0,w36,w9,w6],[5,20,11,7,27,1,10,31,2,8,58,0]),([w44,w0,w5,w9,w6],[7,1,2,10,11,4,23,3,5,8,61,0]),([w1,w36,w5,w9,w2],[3,1,24,13,9,6,2,21,58,60,61,57,0]),([w0,w5,w38,w6],[35,1,2,11,3,5,10,61,4,100,109,0]),([w4,w0,w5,w38,w6],[7,15,2,11,18,3,5,23,100]),([w1,w5,w2,w38,w140],[1,9,22,2,3,14,58,79,68,0]),([w32,w44,w1,w0,w2],[2,9,1,14,3,39,24,64,60,0]),([w32,w0,w5,w6,w3],[2,1,11,3,7,23,5,20,18,10,61,0]),([w4,w0,w37,w6,w3],[16,15,2,11,12,7,105,44,46,63])]
noncomputable def s15_G4x1:=[([w32,w4,w0,w6,w3],[12,20,2,15,7,11,10,63,59,0]),([w157,w0,w16,w5,w3],[11,21,2,1,3,7,38,8,4,32]),([w21,w0,w5,w9,w6],[11,3,5,27,1,2,7,10,4,8,0]),([w0,w133,w5,w6,w3],[3,1,2,11,7,23,4,18,10,8,21,5,39]),([w0,w134,w5,w6,w3],[21,3,5,1,2,7,23,4,19,9,11,16,59])]
noncomputable def s15_G4x2:=[([w0,w5,w38,w6,w3],[1,2,3,5,10,19,4,23,7,11]),([w5,w9,w6,w39,w3],[5,10,2,1,3,19,46,124,56]),([w5,w2,w6,w39,w3],[5,10,3,46,23,1,2,9,11,56]),([w5,w2,w46,w39,w3],[23,2,3,46,10,1,9,63,56,64]),([w4,w0,w132,w2,w3],[31,20,12,15,7,28,32,16,68,70,0]),([w32,w21,w1,w0,w2],[1,3,24,2,9,6,11,60,64,71,0]),([w158,w1,w16,w5,w3],[2,6,1,41,3,4,18,7,8,32,68,63]),([w0,w37,w5,w6,w3],[1,2,11,21,3,19,105,59]),([w35,w5,w2,w6,w3],[5,3,21,45,6,1,2,7,9,56]),([w36,w5,w2,w6,w3],[3,5,21,40,7,1,56,23,44,9,2,0]),([w16,w135,w5,w6,w3],[11,46,2,1,7,38,61])]
noncomputable def s15_D4:=(BN (BL s15_G4x0) (BN (BL s15_G4x1) (BL s15_G4x2)))
set_option maxHeartbeats 0 in theorem s15_C4x0 : K true s15_T s15_t 3 s15_D3 s15_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C4x1 : K true s15_T s15_t 3 s15_D3 s15_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C4x2 : K true s15_T s15_t 3 s15_D3 s15_G4x2 = true := rfl
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := (LN (LL s15_B s15_W s15_I3 s15_C4x0) (LN (LL s15_B s15_W s15_I3 s15_C4x1) (LL s15_B s15_W s15_I3 s15_C4x2)))
noncomputable def s15_G5x0:=[([w21,w0,w5,w2,w6,w3],[3,5,7,1,2,27,28,10,21,4,18,40,44,9,56,0]),([w17,w0,w9,w6,w3],[77,5,10,4,20,2,75,1,3,8,21,74,106]),([w14,w0,w5,w6,w3],[61,19,16,1,2,30,21,3,35,11,73,4,85,56,0]),([w57,w1,w5,w2,w3],[61,6,4,60,8,3,1,9,7,2,22,57,56]),([w4,w0,w9,w6,w18,w3],[4,1,11,12,15,10,7,58,23,18,8,28,2,67,73]),([w4,w0,w2,w6,w18,w3],[4,6,12,7,1,28,15,63,10,23,18,8,2,67]),([w1,w64,w0,w5,w2,w3],[1,9,2,8,16,3,19,64,7,4,32,62]),([w4,w0,w2,w46,w18,w3],[4,7,1,6,12,10,64,62,23,18,8,2,63,67])]
noncomputable def s15_G5x1:=[([w1,w0,w5,w2,w38],[61,6,2,9,1,14,3,22,60,4,97,64,121,0]),([w1,w4,w0,w5,w2,w38],[1,14,34,6,2,15,18,57,3,5,97,60,0]),([w26,w1,w0,w5,w9,w3],[2,1,3,11,14,9,22,32,8,79,29,18,57,63,60]),([w44,w1,w0,w5,w9,w2],[1,13,9,2,6,57,21,4,32,60,61,58,0]),([w32,w1,w0,w5,w2,w3],[2,6,9,1,14,3,24,18,22,57,65,64,61,0]),([w1,w4,w0,w37,w2,w3],[1,14,16,12,2,26,91,15,9,44,38,69,63,11,68,0]),([w14,w1,w0,w16,w5,w3],[1,2,3,19,16,9,79,8,11,4,58,57]),([w1,w0,w5,w136,w2,w3],[2,9,1,8,16,3,19,64,7,4,32,60]),([w26,w4,w0,w5,w6,w3],[2,15,11,27,28,12,101,10,18,56,63,0])]
noncomputable def s15_G5x2:=[([w4,w0,w16,w6,w3],[81,4,11,28,26,5,1,87,7,2,16,8,63,130]),([w4,w65,w0,w2,w6,w3],[4,30,12,7,1,15,6,10,58,23,18,8,2,67]),([w1,w4,w0,w36,w9,w2],[5,1,13,17,24,57,60,31,28,9,66,71,64,63,0]),([w0,w27,w5,w2,w6,w3],[19,7,1,2,3,47,5,6,4,23,10,21,40,39,9,30,61,0]),([w26,w0,w5,w6,w3],[61,3,2,1,11,21,35,19,40,10,5,45,81,101,0]),([w17,w0,w9,w2,w6,w3],[10,5,20,4,2,1,3,7,21,11,6,106,74]),([w17,w0,w9,w2,w46,w3],[10,5,20,4,1,9,6,3,7,21,11,57,86,75])]
noncomputable def s15_G5x3:=[([w21,w4,w0,w9,w6],[89,58,2,20,5,7,1,10,11,3,31,27,8,0]),([w14,w4,w0,w5,w6,w3],[1,2,27,28,7,30,12,15,11,3,5,46,85,59,0]),([w1,w27,w5,w2,w19,w3],[1,38,3,2,50,19,25,47,57,41,58]),([w62,w1,w0,w5,w2,w3],[1,9,2,14,16,3,19,64,6,4,0]),([w1,w0,w5,w2,w141,w3],[2,9,47,8,6,60,7,1,4,3,19,58,59,69]),([w17,w1,w53,w2,w3],[74,60,57,1,9,3,29,35,58,66,56])]
noncomputable def s15_G5x4:=[([w1,w0,w133,w5,w2,w3],[2,9,1,14,3,19,39,4,22,8,13,16,56,61,65,64,0]),([w1,w0,w16,w5,w9,w3],[2,9,1,14,11,3,60,4,18,39,13,77,81,59,57,58]),([w1,w0,w134,w5,w2,w3],[2,6,13,3,14,60,61,4,56,0]),([w4,w0,w35,w2,w6,w3],[5,30,45,7,1,2,6,51,31,21,63,20,8,59,56,0]),([w4,w0,w36,w2,w6,w3],[5,28,20,7,2,40,58,10,56,44,1,8,59,0]),([w4,w0,w9,w6,w39,w3],[5,10,20,1,58,57,43,73,108,56,0]),([w4,w0,w2,w6,w39,w3],[5,43,10,20,1,63,57,17,56,58,0]),([w4,w0,w2,w46,w39,w3],[5,27,10,20,17,64,57,56,62,63,0]),([w14,w17,w0,w6,w3],[74,16,1,30,2,21,35,7,4,20,85,11,3,58,75,61]),([w0,w16,w5,w6,w3],[11,21,2,1,3,81,35,5,16,61,4,19,9,87,0]),([w4,w0,w16,w5,w6,w3],[28,15,2,11,12,87,56,5,18,8,59]),([w1,w0,w5,w2,w12,w3],[2,9,54,8,6,62,57,7,1,4,58,59])]
noncomputable def s15_G5x5:=[([w0,w16,w5,w189,w2,w3],[6,21,2,3,1,14,79,4,7,61,63,81]),([w0,w16,w5,w2,w6,w3],[6,21,3,1,2,61,4,7,5,14,78]),([w1,w5,w2,w39,w3],[60,2,57,5,9,93,25,3,23,1,41,65,0])]
noncomputable def s15_G5x6:=[([w0,w5,w9,w6,w3],[3,5,10,1,2,11,35,99,19,61,4,8,73,75,103,127,104,0]),([w4,w0,w5,w9,w6,w3],[15,2,7,12,75,73,5,23,58,8,30,0]),([w1,w16,w135,w5,w2,w3],[1,6,41,2,14,61,60,67,0]),([w0,w5,w9,w2,w6,w3],[3,5,10,6,61,4,18,7,9,1,2,56,103,0]),([w0,w5,w9,w2,w46,w3],[3,10,1,9,6,4,77,18,64,31,7,61,11,57,63,0]),([w1,w5,w9,w2,w39,w3],[1,22,3,2,9,57,64,41,93,63,0]),([w1,w102,w0,w5,w2,w3],[1,6,13,3,25,16,2,14,62,35,4,56,61]),([w1,w0,w5,w2,w38,w3],[2,9,1,14,3,22,19,64,4,6,60,68,0])]
noncomputable def s15_G5x7:=[([w1,w35,w5,w2,w3],[60,2,6,33,5,9,13,3,29,1,37,16,56,132,57,0]),([w155,w1,w0,w5,w2,w3],[1,6,8,2,3,25,16,36,9,7,4,50,18,56,61,60]),([w1,w36,w5,w2,w3],[60,2,33,13,5,9,3,1,25,57,129,56,61,0]),([w48,w0,w5,w2,w6,w3],[21,30,1,2,7,4,23,3,5,51,9,6,82,59,0]),([w44,w0,w5,w2,w6,w3],[7,1,2,21,3,5,10,6,4,23,19,40,44,9,61,0]),([w15,w0,w5,w2,w6,w3],[6,3,5,30,1,2,7,59,35,4,23,18,39,8,56,133,0]),([w32,w1,w4,w0,w2,w3],[1,14,24,12,34,2,22,6,15,56,65,69,59,0]),([w21,w1,w0,w5,w9,w2],[1,6,3,9,13,2,57,11,4,32,67,58,62,0]),([w1,w16,w5,w19,w3],[79,6,41,1,2,16,38,14,3,8,57,58,61,0])]
noncomputable def s15_G5x8:=[([w1,w0,w37,w5,w2,w3],[2,9,1,14,6,13,3,19,91,64,0]),([w45,w4,w0,w9,w6],[77,5,10,12,27,4,58,88,18,7,1,15,8])]
noncomputable def s15_D5:=(BN (BN (BN (BL s15_G5x0) (BL s15_G5x1)) (BN (BL s15_G5x2) (BL s15_G5x3))) (BN (BN (BL s15_G5x4) (BL s15_G5x5)) (BN (BN (BL s15_G5x6) (BL s15_G5x7)) (BL s15_G5x8))))
set_option maxHeartbeats 0 in theorem s15_C5x0 : K true s15_T s15_t 4 s15_D4 s15_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x1 : K true s15_T s15_t 4 s15_D4 s15_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x2 : K true s15_T s15_t 4 s15_D4 s15_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x3 : K true s15_T s15_t 4 s15_D4 s15_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x4 : K true s15_T s15_t 4 s15_D4 s15_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x5 : K true s15_T s15_t 4 s15_D4 s15_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x6 : K true s15_T s15_t 4 s15_D4 s15_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C5x7 : K true s15_T s15_t 4 s15_D4 s15_G5x7 = true := rfl
theorem s15_C5x8 : K true s15_T s15_t 4 s15_D4 s15_G5x8 = true := rfl
theorem s15_I5 : LevelNT true s15_T 5 s15_D5 := (LN (LN (LN (LL s15_B s15_W s15_I4 s15_C5x0) (LL s15_B s15_W s15_I4 s15_C5x1)) (LN (LL s15_B s15_W s15_I4 s15_C5x2) (LL s15_B s15_W s15_I4 s15_C5x3))) (LN (LN (LL s15_B s15_W s15_I4 s15_C5x4) (LL s15_B s15_W s15_I4 s15_C5x5)) (LN (LN (LL s15_B s15_W s15_I4 s15_C5x6) (LL s15_B s15_W s15_I4 s15_C5x7)) (LL s15_B s15_W s15_I4 s15_C5x8))))
noncomputable def s15_G6x0:=[([w14,w1,w4,w0,w5,w2,w3],[1,2,17,13,26,12,57,15,34,83,62,6,58,59,0]),([w1,w102,w4,w0,w2,w3],[58,29,25,6,13,1,49,37,2,12,14,62,4,56,18,70,114,0]),([w17,w0,w2,w6,w3],[56,5,35,21,10,80,45,1,6,2,3,4,20,9,74,86,126,0]),([w15,w71,w4,w0,w2,w3],[62,30,58,45,2,67,8,3,5,59,63]),([w41,w88,w4,w0,w2,w3],[60,58,10,30,56,17,4,59,3,63,62,57])]
noncomputable def s15_G6x1:=[([w1,w0,w5,w2,w90,w3],[61,6,60,2,8,3,7,9,1,29,19,48,25,22,14,63,57,0]),([w1,w0,w27,w5,w2,w3],[57,1,9,25,19,131,3,8,14,47,2,7,4,60,6,36,61,58,95,0]),([w1,w4,w0,w27,w5,w2,w3],[1,8,17,57,62,6,47,2,14,7,95]),([w88,w4,w0,w2,w3],[56,17,5,67,26,66,1,10,4,7,69]),([w120,w1,w4,w0,w2,w3],[60,57,22,17,6,49,63,64,24,13,3,4,70,56,62]),([w1,w4,w0,w9,w2,w18,w3],[1,4,24,22,15,64,2,63,12,8,13,11,94,59,69,65,0]),([w48,w1,w4,w0,w2,w3],[60,58,36,33,12,4,6,8,62,25,29,14,70,56]),([w44,w1,w4,w0,w2,w3],[60,58,14,26,4,33,57,62,24,6,70,64,56]),([w71,w4,w0,w2,w3],[56,34,67,66,5,1,16,4,20,8,3,69,68]),([w96,w1,w4,w0,w2,w3],[62,2,6,24,33,13,5,4,8,64,63,22,14,36,37,3,32,70,56]),([w1,w4,w65,w0,w2,w3],[60,8,13,2,12,6,62,4,33,1,17,92,111,63,0])]
noncomputable def s15_G6x2:=[([w4,w0,w9,w2,w6,w3],[58,10,20,12,59,1,72,15,71,67,56,57,0]),([w4,w0,w9,w2,w46,w3],[5,4,66,10,20,1,12,64,72,63,15,71,67,56,57,0])]
noncomputable def s15_G6x3:=[([w26,w1,w0,w5,w2,w3],[61,6,2,1,3,14,19,25,22,60,57,29,32,82,96,0]),([w21,w1,w0,w5,w2,w3],[62,2,14,57,13,25,67,3,7,1,9,61,122,58,0]),([w17,w1,w0,w9,w2,w3],[1,57,22,9,4,24,76,107,63,3,13,74,66,64,56,0]),([w1,w4,w0,w2,w12,w3],[58,22,66,26,76,8,59,7,6,62,68,0]),([w21,w1,w4,w0,w9,w2],[58,24,76,15,13,17,37,4,57,66,3,9,59,67,63,71,89,60,0])]
noncomputable def s15_G6x4:=[([w26,w1,w4,w0,w5,w2,w3],[2,6,62,14,1,96,12,25,13,63,57,0]),([w4,w0,w9,w6,w3],[5,4,10,72,12,15,7,27,89,99,20,71,75,63,59,77,84,0]),([w57,w1,w4,w0,w2,w3],[60,59,8,25,13,1,4,6,120,7,17,56,66,63,64,0]),([w4,w0,w2,w46,w3],[56,67,66,5,1,4,7,71,3,21,18,11,68,64,70]),([w15,w4,w0,w2,w6,w3],[58,45,30,12,59,5,2,43,63,80,39,1,8,56,125,0]),([w92,w4,w0,w2,w6],[59,5,18,67,56,40,4,7,11,1,72,71]),([w14,w1,w0,w5,w2,w3],[61,57,1,9,2,36,16,19,13,6,4,3,60,83,0]),([w41,w4,w0,w2,w6,w3],[58,10,56,30,2,15,12,4,63,59,28,18,17,67,119,0]),([w45,w4,w0,w2,w6,w3],[88,5,1,58,10,27,12,4,15,43,20,56,7,8,0]),([w1,w4,w0,w16,w2,w3],[58,2,13,82,90,37,14,1,56,60,63,48,52,18,0]),([w1,w4,w0,w2,w18,w3],[62,2,6,17,12,33,4,13,22,1,94,63,29,26,64,65,0]),([w4,w0,w2,w111,w6],[59,5,18,67,56,10,20,7,11,84,72])]
noncomputable def s15_G6x5:=[([w1,w0,w16,w5,w2,w3],[2,6,13,3,14,1,16,82,60,61,19,4,57,48,90,58,56,65,0]),([w1,w4,w0,w16,w5,w2,w3],[2,6,13,12,62,14,90,5,56,78,59,0]),([w1,w4,w0,w9,w2,w39,w3],[5,1,22,24,57,64,31,98,42,66,63,0])]
noncomputable def s15_G6x6:=[([w4,w0,w2,w111,w6,w3],[58,10,20,56,12,72,67,5,84,59]),([w1,w4,w0,w53,w2,w3],[60,59,16,57,13,1,17,5,27,19,66,0]),([w1,w4,w64,w0,w2,w3],[58,2,16,33,26,4,83,1,37,8,55,62,36,38,56,70,64,0]),([w21,w4,w0,w2,w6,w3],[58,20,2,67,7,27,5,28,1,10,3,31,53,8,56,0]),([w1,w4,w0,w27,w2,w3],[58,57,26,33,1,5,37,4,8,64,62,32,38,70,56,60]),([w1,w4,w0,w35,w2,w3],[60,8,13,2,5,6,29,33,117,17,62,1,63,24,56,59,64,69,0]),([w1,w4,w0,w36,w2,w3],[60,8,13,57,1,115,62,7,24,17,56,64,63,59,0]),([w1,w5,w2,w19,w3],[61,6,2,5,1,38,41,57,3,23,65,60,0]),([w1,w4,w5,w2,w19,w3],[61,6,62,2,12,38,57,1,23,52,60,65,58]),([w1,w4,w0,w131,w2,w3],[58,57,17,26,16,37,4,1,49,62,9,70,56,60])]
noncomputable def s15_G6x7:=[([w0,w5,w2,w6,w3],[56,5,21,6,10,3,7,1,2,61,73,4,23,9,80,78,0]),([w4,w0,w5,w2,w6,w3],[56,7,28,6,15,2,80,12,61,73,58,23,18,8,59,78,0]),([w97,w1,w4,w0,w2,w3],[60,59,6,8,29,26,62,1,7,17,66]),([w48,w1,w0,w5,w2,w3],[60,36,2,8,6,16,78,3,9,14,7,1,4,61,19,32,56,82,57,58,0]),([w44,w1,w0,w5,w2,w3],[60,2,14,13,57,5,33,128,6,1,4,25,9,61,0]),([w15,w1,w0,w5,w2,w3],[62,36,2,8,16,6,3,123,34,59,65,7,1,19,56,57,61,58,0]),([w1,w0,w5,w2,w7,w3],[61,6,62,2,8,12,1,9,7,26,48,22,57,67,58,0]),([w14,w17,w1,w0,w2,w3],[74,57,1,9,16,83,2,4,24,6,3,64,66,0]),([w1,w4,w59,w0,w2,w3],[62,59,4,1,26,17,36,8,7,16,66,64,65]),([w1,w0,w5,w9,w2,w3],[57,1,22,9,3,104,6,63,2,61,4,18,60,56,76,64,0]),([w1,w4,w0,w5,w9,w2,w3],[1,17,6,12,57,15,34,62,76,18,13,66,64,71,56,78,63,0])]
noncomputable def s15_G6x8:=[([w14,w4,w0,w6,w3],[59,72,5,12,7,27,15,4,28,43,11,85,88,0]),([w45,w1,w4,w0,w9,w2],[58,57,42,17,1,15,4,12,37,34,71,56,62,77,0]),([w1,w4,w0,w2,w39,w3],[60,57,5,6,1,17,22,49,98,24,42,62,56,64,0]),([w1,w4,w0,w2,w139,w3],[58,22,24,66,57,17,12,59,27,62,65])]
noncomputable def s15_D6:=(BN (BN (BN (BN (BL s15_G6x0) (BN (BL s15_G6x1) (BL s15_G6x2))) (BL s15_G6x3)) (BL s15_G6x4)) (BN (BN (BL s15_G6x5) (BL s15_G6x6)) (BN (BL s15_G6x7) (BL s15_G6x8))))
set_option maxHeartbeats 0 in theorem s15_C6x0 : K true s15_T s15_t 5 s15_D5 s15_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C6x1 : K true s15_T s15_t 5 s15_D5 s15_G6x1 = true := rfl
theorem s15_C6x2 : K true s15_T s15_t 5 s15_D5 s15_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C6x3 : K true s15_T s15_t 5 s15_D5 s15_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C6x4 : K true s15_T s15_t 5 s15_D5 s15_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C6x5 : K true s15_T s15_t 5 s15_D5 s15_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C6x6 : K true s15_T s15_t 5 s15_D5 s15_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C6x7 : K true s15_T s15_t 5 s15_D5 s15_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C6x8 : K true s15_T s15_t 5 s15_D5 s15_G6x8 = true := rfl
theorem s15_I6 : LevelNT true s15_T 6 s15_D6 := (LN (LN (LN (LN (LL s15_B s15_W s15_I5 s15_C6x0) (LN (LL s15_B s15_W s15_I5 s15_C6x1) (LL s15_B s15_W s15_I5 s15_C6x2))) (LL s15_B s15_W s15_I5 s15_C6x3)) (LL s15_B s15_W s15_I5 s15_C6x4)) (LN (LN (LL s15_B s15_W s15_I5 s15_C6x5) (LL s15_B s15_W s15_I5 s15_C6x6)) (LN (LL s15_B s15_W s15_I5 s15_C6x7) (LL s15_B s15_W s15_I5 s15_C6x8))))
noncomputable def s15_G7x0:=[([w1,w0,w5,w2,w3],[1,14,6,102,9,68,13,5,2,3,19,57,7,65,59,0]),([w1,w4,w0,w5,w2,w3],[15,8,13,65,102,6,68,12,14,2,17,57,26,7,60,59,0]),([w14,w1,w4,w0,w2,w3],[59,16,26,2,4,69,1,17,13,42,57,6,34,66,83,0]),([w41,w1,w4,w0,w2,w3],[1,25,6,112,68,13,5,58,17,26,57,4,62,59,31,27,65,0]),([w45,w1,w4,w0,w2,w3],[57,1,17,5,110,4,25,42,62,12,31,7,29,69,60,56,65,59,0]),([w4,w0,w2,w6,w3],[5,4,28,10,7,15,12,67,72,27,43,6,59,56,70,80,68,69,0]),([w1,w4,w0,w9,w2,w3],[1,5,4,69,84,22,24,34,57,76,12,15,66,63,6,0]),([w1,w4,w0,w2,w19,w3],[59,6,5,1,68,17,29,2,16,62,24,27,57,4,66,65,60,0]),([w15,w1,w4,w0,w2,w3],[1,29,6,118,26,65,36,58,8,34,2,16,62,59,31,7,5,116,56,0]),([w17,w1,w0,w2,w3],[8,1,6,86,9,68,13,65,29,5,24,57,31,3,7,4,59,0]),([w1,w4,w0,w2,w7,w3],[66,12,6,1,65,8,25,26,15,22,4,34,62,92,7,5,59,69,0]),([w21,w1,w4,w0,w2,w3],[2,24,8,113,4,65,69,62,14,37,13,1,57,7,3,25,17,59,58,0])]
noncomputable def s15_D7:=(BL s15_G7x0)
set_option maxHeartbeats 0 in theorem s15_C7x0 : K true s15_T s15_t 6 s15_D6 s15_G7x0 = true := rfl
theorem s15_I7 : LevelNT true s15_T 7 s15_D7 := (LL s15_B s15_W s15_I6 s15_C7x0)
noncomputable def s15_G8x0:=[([w1,w4,w0,w2,w3],[1,5,4,8,13,70,17,42,69,12,6,15,68,25,29,65,7,0])]
noncomputable def s15_D8:=(BL s15_G8x0)
theorem s15_C8x0 : K true s15_T s15_t 7 s15_D7 s15_G8x0 = true := rfl
theorem s15_I8 : LevelNT true s15_T 8 s15_D8 := (LL s15_B s15_W s15_I7 s15_C8x0)
theorem s15_L : LowN true s15_R s15_T 9 := lowSearchT s15_B s15_I8 48 (rfl)
def s16_T : Nat := 0x2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := []
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  intro s hs; cases hs
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s16_t : Tabs := (0,8,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RL (2,1)) (RL (2,0))) (RN (RL (5,1)) (RL (3,6)))) (RN (RN (RL (5,4)) (RL (5,6))) (RN (RL (5,7)) (RL (2,6))))),RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D0 : BTree StP := BL []
theorem s16_I0 : LevelNT true s16_T 0 s16_D0 := levelEmpty
noncomputable def s16_G1x0:=[([w178,w0],[1,2]),([w4,w179],[1,6])]
noncomputable def s16_D1:=(BL s16_G1x0)
theorem s16_C1x0 : K true s16_T s16_t 0 s16_D0 s16_G1x0 = true := rfl
theorem s16_I1 : LevelNT true s16_T 1 s16_D1 := (LL s16_B s16_W s16_I0 s16_C1x0)
noncomputable def s16_G2x0:=[([w86,w4,w0],[1,4,3]),([w167,w4,w0],[1,4,2,7,0]),([w4,w52,w0],[3,5,1,6,2,0]),([w33,w4,w0],[7,3,1])]
noncomputable def s16_D2:=(BL s16_G2x0)
set_option maxHeartbeats 0 in theorem s16_C2x0 : K true s16_T s16_t 1 s16_D1 s16_G2x0 = true := rfl
theorem s16_I2 : LevelNT true s16_T 2 s16_D2 := (LL s16_B s16_W s16_I1 s16_C2x0)
noncomputable def s16_G3x0:=[([w1,w4,w0],[2,5,4,8,3,0])]
noncomputable def s16_D3:=(BL s16_G3x0)
theorem s16_C3x0 : K true s16_T s16_t 2 s16_D2 s16_G3x0 = true := rfl
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := (LL s16_B s16_W s16_I2 s16_C3x0)
theorem s16_L : LowN true s16_R s16_T 4 := lowSearchT s16_B s16_I3 63 (rfl)
def s17_T : Nat := 0x2ac02ac02ac02ac02ac02ac02ac02ac
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,2,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,3,[0,1,2])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s17_B s1_B s1_L rfl,mkSlice (w:=1) s17_B s3_B s3_L rfl,mkSlice (w:=0) s17_B s16_B s16_L rfl,mkSlice (w:=0) s17_B s5_B s5_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (3,[])) (RL (0,[(2,0,2)]))) (RL (1,[(1,0,1)]))) (RN (RN (RL (0,[])) (RL (0,[(0,0,1)]))) (RL (0,[(2,0,1)])))) (RN (RN (RN (RL (2,[])) (RL (1,[(2,0,1)]))) (RL (2,[(0,0,2)]))) (RN (RN (RL (1,[])) (RL (0,[(0,0,2)]))) (RL (2,[(2,0,1)])))))
def s17_t : Tabs := (12,25,s17_C.map (mkCut true s17_Z),(RN (RN (RN (RN (RN (RL (2,6)) (RL (3,10))) (RN (RL (5,1)) (RL (3,0)))) (RN (RN (RL (9,11)) (RL (3,11))) (RL (7,11)))) (RN (RN (RN (RL (5,4)) (RL (5,15))) (RL (3,1))) (RN (RN (RL (2,0)) (RL (3,8))) (RL (9,12))))) (RN (RN (RN (RN (RL (2,10)) (RL (2,8))) (RL (7,6))) (RN (RN (RL (9,8)) (RL (5,0))) (RL (2,1)))) (RN (RN (RN (RL (9,13)) (RL (9,0))) (RL (5,13))) (RN (RN (RL (9,1)) (RL (7,1))) (RL (7,15)))))),RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D1 : BTree StP := BL []
theorem s17_I1 : LevelNT true s17_T 1 s17_D1 := levelEmpty
noncomputable def s17_G2x0:=[([w118,w5,w19],[3,11,1,8,14])]
noncomputable def s17_D2:=(BL s17_G2x0)
theorem s17_C2x0 : K true s17_T s17_t 1 s17_D1 s17_G2x0 = true := rfl
theorem s17_I2 : LevelNT true s17_T 2 s17_D2 := (LL s17_B s17_W s17_I1 s17_C2x0)
noncomputable def s17_G3x0:=[([w1,w66,w5,w2],[1,3,11,13,2,4,14,27]),([w30,w20,w4,w19],[3,7,1,11,27,5,29]),([w170,w4,w0,w2],[10,14,1,4,2,12,28]),([w118,w0,w5,w2],[3,8,2,1,14,11,9,27,0]),([w126,w4,w0,w2],[10,6,14,1,4,5]),([w28,w1,w5,w19],[4,3,1,6,26,8,14,30]),([w30,w1,w5,w19],[7,1,11,3,8,6,20,9,27]),([w123,w5,w2,w19],[14,4,3,15,1,8,27]),([w1,w16,w5,w19],[3,11,1,8,13,14,4,2,0]),([w26,w48,w1,w0],[3,6,11,18,1,9,4]),([w26,w15,w1,w0],[3,6,4,1,12]),([w1,w35,w5,w2],[1,3,11,6,4,2,30,27])]
noncomputable def s17_G3x1:=[([w1,w73,w5,w2],[7,3,8,2,9,28,27]),([w26,w1,w5,w19],[6,1,8,3,26]),([w1,w130,w5,w2],[1,7,3,6,2,11,8,5]),([w57,w1,w5,w2],[3,6,1,9,5,2,28]),([w30,w20,w17,w2],[11,9,15,5,7,8]),([w87,w5,w2,w19],[14,4,3,2,27,30]),([w126,w0,w5,w2],[3,6,2,14,4,1,13,5])]
noncomputable def s17_D3:=(BN (BL s17_G3x0) (BL s17_G3x1))
set_option maxHeartbeats 0 in theorem s17_C3x0 : K true s17_T s17_t 2 s17_D2 s17_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s17_C3x1 : K true s17_T s17_t 2 s17_D2 s17_G3x1 = true := rfl
theorem s17_I3 : LevelNT true s17_T 3 s17_D3 := (LN (LL s17_B s17_W s17_I2 s17_C3x0) (LL s17_B s17_W s17_I2 s17_C3x1))
noncomputable def s17_G4x0:=[([w148,w1,w4,w0,w2],[11,1,4,7,2,9,8,3,6,5,31]),([w87,w1,w4,w0,w2],[5,1,4,7,2,12,3])]
noncomputable def s17_G4x1:=[([w28,w1,w0,w5,w2],[1,5,3,2,6,26,8,14,17,9,31,0]),([w30,w1,w0,w5,w2],[1,7,11,2,30,3,9,5,27,0]),([w26,w1,w4,w0,w2],[6,10,4,1,5,2,8,28,27,0]),([w33,w1,w0,w5,w2],[2,8,1,7,10,29,13,28,33,0]),([w97,w1,w4,w0,w2],[10,6,1,4,2,12,5]),([w1,w4,w104,w0,w2],[10,1,8,3,2,12,22,7,11,24,28,29]),([w81,w1,w4,w0,w2],[2,8,1,3,10,6,11,9,22,7,13,32]),([w63,w1,w4,w0,w2],[12,2,7,1,6,3,14,15,36,27]),([w1,w0,w5,w2,w7],[3,6,1,5,2,13,26,28,27,0]),([w48,w1,w0,w5,w2],[3,6,2,5,8,9,1,13,26,0]),([w15,w1,w0,w5,w2],[3,6,1,2,5,13,27,26,28,0])]
noncomputable def s17_G4x2:=[([w1,w0,w16,w5,w2],[3,6,1,8,9,5,2,18,30,28,27,26,0]),([w20,w1,w4,w2,w19],[7,5,4,3,12,1,27,26,29,0]),([w28,w1,w4,w0,w19],[5,7,4,3,6,26,8,31,29,0]),([w30,w1,w4,w0,w19],[7,12,4,2,11,15,29,5,26,27,0]),([w1,w4,w0,w2,w190],[3,1,4,5,7,6,2]),([w123,w4,w0,w2,w19],[14,10,5,4,12,3,31,13,9,8,0])]
noncomputable def s17_G4x3:=[([w1,w4,w0,w66,w2],[7,3,12,2,5,4,15,31,26,0]),([w1,w4,w0,w2,w90],[3,1,4,12,2,10,7,9,8,29,0]),([w87,w4,w0,w2],[14,10,1,4,2,12,5,31,28]),([w1,w5,w2,w19],[6,7,4,3,1,13,30,27,28,0]),([w1,w4,w5,w2,w19],[3,4,1,12,10,6,13,28,27,30,26]),([w30,w20,w4,w0,w2],[7,3,2,11,1,6,5,27,29,26,0]),([w1,w4,w0,w35,w2],[7,3,2,12,4,14,15,5,29,28,26,0])]
noncomputable def s17_G4x4:=[([w1,w4,w0,w73,w2],[3,8,7,2,9,10,15,1,4,28,29,0]),([w26,w1,w0,w5,w2],[6,3,1,8,2,4,5,27,28,26,0]),([w20,w17,w1,w2],[7,5,2,8,9,3,4,32,27,35,0]),([w63,w1,w0,w5,w2],[8,12,1,30,2,3,7,36]),([w81,w1,w0,w5,w2],[2,8,1,3,6,7,25,13,29,33,32,0])]
noncomputable def s17_G4x5:=[([w149,w1,w4,w0,w2],[9,1,2,7,5,3,11,8,10,6,4]),([w30,w33,w4,w0,w2],[1,9,2,10,6,7,34,4,29,26]),([w1,w4,w105,w0,w2],[3,1,2,9,10,17,26,5,4,28]),([w1,w4,w175,w0,w2],[10,6,1,4,2,11,7,19,26,29]),([w172,w1,w4,w0,w2],[4,1,7,5,21,2,10]),([w124,w1,w4,w0,w2],[11,9,2,1,7,26,6,19,4,29]),([w125,w1,w4,w0,w2],[11,9,2,12,1,7,26]),([w1,w4,w65,w0,w2],[3,1,2,9,10,6,26,5,13,28]),([w1,w4,w0,w130,w2],[3,7,6,2,12,11,9,1,0]),([w87,w4,w0,w2,w19],[14,5,10,4,12,13,1,2,27,29,0]),([w1,w0,w5,w2,w90],[3,6,2,1,4,13,18,5,8,30,26,0])]
noncomputable def s17_G4x6:=[([w30,w17,w1,w0,w2],[11,9,7,4,2,6,3,8,1,5,20,0]),([w33,w1,w0,w2,w7],[1,9,2,7,5,10,23,4,28,26,29]),([w17,w28,w1,w0,w2],[5,7,4,9,3,1,6,8,17,2,31]),([w1,w4,w0,w2,w191],[7,10,6,1,4,5,2]),([w30,w41,w1,w4,w0],[7,9,1,11,2,8,5,4,26,29]),([w57,w1,w4,w0,w2],[3,5,6,12,2,1,10,9,28,26,0])]
noncomputable def s17_D4:=(BN (BN (BN (BL s17_G4x0) (BL s17_G4x1)) (BN (BL s17_G4x2) (BL s17_G4x3))) (BN (BN (BL s17_G4x4) (BL s17_G4x5)) (BL s17_G4x6)))
theorem s17_C4x0 : K true s17_T s17_t 3 s17_D3 s17_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s17_C4x1 : K true s17_T s17_t 3 s17_D3 s17_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s17_C4x2 : K true s17_T s17_t 3 s17_D3 s17_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s17_C4x3 : K true s17_T s17_t 3 s17_D3 s17_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s17_C4x4 : K true s17_T s17_t 3 s17_D3 s17_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s17_C4x5 : K true s17_T s17_t 3 s17_D3 s17_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s17_C4x6 : K true s17_T s17_t 3 s17_D3 s17_G4x6 = true := rfl
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := (LN (LN (LN (LL s17_B s17_W s17_I3 s17_C4x0) (LL s17_B s17_W s17_I3 s17_C4x1)) (LN (LL s17_B s17_W s17_I3 s17_C4x2) (LL s17_B s17_W s17_I3 s17_C4x3))) (LN (LN (LL s17_B s17_W s17_I3 s17_C4x4) (LL s17_B s17_W s17_I3 s17_C4x5)) (LL s17_B s17_W s17_I3 s17_C4x6)))
noncomputable def s17_G5x0:=[([w17,w1,w0,w2],[2,3,8,27,28,7,5,9,6,4,1,35,0]),([w33,w1,w4,w0,w2],[1,4,2,12,10,7,28,29,33,26,0]),([w1,w4,w0,w2,w19],[3,7,5,4,6,12,27,10,16,29,26,28,0]),([w1,w0,w5,w2],[3,6,2,8,27,7,5,1,30,13,28,0]),([w1,w4,w0,w5,w2],[10,6,2,8,1,28,27,30,13,26,0]),([w28,w1,w4,w0,w2],[5,4,1,7,3,2,26,29,6,10,31,37,0]),([w30,w1,w4,w0,w2],[7,1,9,11,2,6,29,5,4,34,26,27,0]),([w1,w4,w0,w2,w7],[10,1,6,9,2,5,16,3,28,4,26,29,27,0]),([w15,w1,w4,w0,w2],[6,4,1,3,11,21,26,7,28,5,2,16,29,27,0]),([w20,w1,w4,w0,w2],[7,2,8,5,1,3,27,10,29,32,12,26,0]),([w41,w1,w4,w0,w2],[6,10,5,7,9,12,1,26,27,4,16,29,28,0])]
noncomputable def s17_D5:=(BL s17_G5x0)
set_option maxHeartbeats 0 in theorem s17_C5x0 : K true s17_T s17_t 4 s17_D4 s17_G5x0 = true := rfl
theorem s17_I5 : LevelNT true s17_T 5 s17_D5 := (LL s17_B s17_W s17_I4 s17_C5x0)
noncomputable def s17_G6x0:=[([w1,w4,w0,w2],[3,7,1,4,2,12,5,6,28,10,29,27,0])]
noncomputable def s17_D6:=(BL s17_G6x0)
theorem s17_C6x0 : K true s17_T s17_t 5 s17_D5 s17_G6x0 = true := rfl
theorem s17_I6 : LevelNT true s17_T 6 s17_D6 := (LL s17_B s17_W s17_I5 s17_C6x0)
theorem s17_L : LowN true s17_R s17_T 7 := lowSearchT s17_B s17_I6 5 (rfl)
def s18_T : Nat := 0x2ef02ef02ef02ef02ef02ef02ef02ef0
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[2,3,1]),(0x55555555555555555555555555555555,4,[1,2,3]),(0x33333333333333333333333333333333,3,[0,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,3,[0,1,2])]
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s18_B s7_B s7_L rfl,mkSlice (w:=0) s18_B s16_B s16_L rfl,mkSlice (w:=0) s18_B s5_B s5_L rfl,mkSlice (w:=8) s18_B s8_B s8_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (3,[])) (RL (1,[(1,0,1)]))) (RL (0,[(2,1,2)]))) (RN (RN (RL (0,[])) (RL (1,[(0,0,2)]))) (RL (1,[(3,0,2),(1,3,1)])))) (RN (RN (RN (RL (2,[])) (RL (0,[(2,0,2)]))) (RL (1,[(3,0,2)]))) (RN (RN (RL (1,[])) (RL (0,[(0,1,2)]))) (RL (0,[(2,1,2),(3,3,0)])))))
def s18_t : Tabs := (12,15,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RN (RL (9,8)) (RL (6,3))) (RN (RL (10,2)) (RL (10,14)))) (RN (RN (RL (13,15)) (RL (13,12))) (RN (RL (4,0)) (RL (7,15))))) (RN (RN (RN (RL (10,8)) (RL (11,3))) (RN (RL (4,12)) (RL (6,14)))) (RN (RN (RL (9,1)) (RL (5,3))) (RL (6,2))))),RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D2 : BTree StP := BL []
theorem s18_I2 : LevelNT true s18_T 2 s18_D2 := levelEmpty
noncomputable def s18_G3x0:=[([w15,w1,w35,w2],[1,12,10,22,3,2,6,16]),([w15,w1,w100,w2],[1,7,5,2,23,3,4,16]),([w1,w4,w35,w2],[1,3,10,6,22,18,17,16]),([w1,w100,w4,w2],[1,2,5,4,23,16,17,19])]
noncomputable def s18_D3:=(BL s18_G3x0)
set_option maxHeartbeats 0 in theorem s18_C3x0 : K true s18_T s18_t 2 s18_D2 s18_G3x0 = true := rfl
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := (LL s18_B s18_W s18_I2 s18_C3x0)
noncomputable def s18_G4x0:=[([w1,w4,w128,w0,w2],[1,3,2,5,7,4,9,6,16,18,19]),([w15,w1,w0,w2],[1,7,2,3,5,20,14,16,21,17,0]),([w1,w4,w0,w5,w2],[1,4,5,8,3,9,2,6,17,24,18]),([w15,w1,w4,w0,w2],[7,20,16,8,21,17,0]),([w1,w101,w0,w2],[1,7,13,27,6,2,4,3,11,5,17,26,20]),([w84,w1,w4,w0,w2],[4,1,6,2,8,3,25,5,17,19]),([w41,w1,w4,w0,w2],[2,1,3,6,7,15,4,9,16,19,18])]
noncomputable def s18_D4:=(BL s18_G4x0)
set_option maxHeartbeats 0 in theorem s18_C4x0 : K true s18_T s18_t 3 s18_D3 s18_G4x0 = true := rfl
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := (LL s18_B s18_W s18_I3 s18_C4x0)
noncomputable def s18_G5x0:=[([w1,w4,w0,w2],[1,2,7,4,18,5,3,6,8,16,19,17,0])]
noncomputable def s18_D5:=(BL s18_G5x0)
theorem s18_C5x0 : K true s18_T s18_t 4 s18_D4 s18_G5x0 = true := rfl
theorem s18_I5 : LevelNT true s18_T 5 s18_D5 := (LL s18_B s18_W s18_I4 s18_C5x0)
theorem s18_L : LowN true s18_R s18_T 6 := lowSearchT s18_B s18_I5 5 (rfl)
def s19_T : Nat := 0x3aa03aa03aa03aa03aa03aa03aa03aa
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0x33333333333333333333333333333333,3,[0,3,2])]
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s19_B s8_B s8_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s19_t : Tabs := (1,0,s19_C.map (mkCut true s19_Z),RE,RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D2 : BTree StP := BL []
theorem s19_I2 : LevelNT true s19_T 2 s19_D2 := levelEmpty
noncomputable def s19_G3x0:=[([w1,w4,w0,w2],[1])]
noncomputable def s19_D3:=(BL s19_G3x0)
theorem s19_C3x0 : K true s19_T s19_t 2 s19_D2 s19_G3x0 = true := rfl
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := (LL s19_B s19_W s19_I2 s19_C3x0)
theorem s19_L : LowN true s19_R s19_T 4 := lowSearchT s19_B s19_I3 5 (rfl)
def s20_T : Nat := 0x3aafcac03aafcac03aafcac03aafcac
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,1,17)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0x55555555555555555555555555555555,7,[3,1,2,4]),(0x33333333333333333333333333333333,6,[0,3,2,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0,3,1,4]),(0x55005500550055005500550055005500,4,[1,2,4]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,4,[1,4,3]),(0x22222222222222222222222222222222,4,[2,4,3]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,4,[1,2,4]),(0xffff0000ffff0000ffff0000ffff0000,4,[0,1,2,3]),(0xf000f000f000f000f000f000f000f,3,[0,1,4]),(0xff000000ff000000ff000000ff,3,[0,1,2]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,3,[0,3,4]),(0xf0f00000f0f00000f0f00000f0f0000,3,[0,3,1]),(0x33330000333300003333000033330000,3,[0,3,2])]
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s20_B s17_B s17_L rfl,mkSlice (w:=0) s20_B s9_B s9_L rfl,mkSlice (w:=0) s20_B s18_B s18_L rfl,mkSlice (w:=8) s20_B s3_B s3_L rfl,mkSlice (w:=1) s20_B s7_B s7_L rfl,mkSlice (w:=1) s20_B s7_B s7_L rfl,mkSlice (w:=9) s20_B s3_B s3_L rfl,mkSlice (w:=16) s20_B s19_B s19_L rfl,mkSlice (w:=0) s20_B s5_B s5_L rfl,mkSlice (w:=0) s20_B s5_B s5_L rfl,mkSlice (w:=6) s20_B s8_B s8_L rfl,mkSlice (w:=16) s20_B s8_B s8_L rfl,mkSlice (w:=16) s20_B s8_B s8_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (9,[])) (RL (0,[(3,1,3)]))) (RL (0,[(1,1,2),(0,3,4)]))) (RN (RN (RL (0,[])) (RL (2,[(3,1,2)]))) (RL (0,[(1,1,2)])))) (RN (RN (RN (RL (4,[])) (RL (2,[(0,2,3)]))) (RL (1,[(3,1,3),(3,4,2)]))) (RN (RN (RL (2,[(1,0,1),(3,1,3)])) (RL (0,[(1,1,2),(1,1,3)]))) (RL (0,[(1,2,3),(3,0,4)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (0,[(2,0,2),(1,4,1)]))) (RL (1,[(0,2,3)]))) (RN (RN (RL (3,[(2,0,1)])) (RL (0,[(1,1,2),(2,3,4)]))) (RL (0,[(1,1,2),(1,2,3),(3,0,5)])))) (RN (RN (RN (RL (4,[(0,1,2)])) (RL (2,[(1,0,1),(3,1,2)]))) (RL (1,[(3,2,3)]))) (RN (RL (1,[(1,0,1),(3,1,3)])) (RL (0,[(1,1,3),(2,4,2)])))))) (RN (RN (RN (RN (RN (RL (8,[])) (RL (0,[(1,2,3),(0,0,3)]))) (RL (1,[(1,0,1),(0,1,3)]))) (RN (RN (RL (7,[(1,1,2)])) (RL (0,[(1,1,2),(1,1,3),(2,5,2)]))) (RL (0,[(1,1,2),(0,0,4)])))) (RN (RN (RN (RL (2,[])) (RL (0,[(0,0,2)]))) (RL (5,[(0,1,2)]))) (RN (RL (2,[(0,1,3)])) (RL (0,[(0,0,1)]))))) (RN (RN (RN (RN (RL (12,[])) (RL (0,[(1,2,3)]))) (RL (1,[(2,2,3)]))) (RN (RN (RL (1,[(3,1,3)])) (RL (1,[(2,1,3)]))) (RL (1,[(1,0,1),(3,1,2)])))) (RN (RN (RN (RL (6,[(1,0,1)])) (RL (0,[(1,1,2),(1,2,3),(3,3,4)]))) (RL (0,[(1,1,2),(1,3,4)]))) (RN (RL (0,[(1,1,3)])) (RL (0,[(3,2,3),(1,4,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (10,[])) (RL (0,[(2,0,3),(1,4,1)]))) (RL (2,[(3,2,3)]))) (RN (RN (RL (0,[(1,2,3),(0,4,0)])) (RL (0,[(1,1,2),(3,1,3)]))) (RL (1,[(0,1,2)])))) (RN (RN (RN (RL (6,[])) (RL (0,[(2,0,1),(2,4,3)]))) (RL (2,[(3,1,3),(1,4,2)]))) (RN (RL (1,[(0,1,3)])) (RL (1,[(3,1,3),(1,4,2)]))))) (RN (RN (RN (RN (RL (11,[])) (RL (1,[(2,1,2)]))) (RL (1,[(1,0,1),(3,1,3),(3,5,2)]))) (RN (RN (RL (0,[(0,0,3)])) (RL (1,[(1,1,3)]))) (RL (0,[(1,1,2),(2,0,4)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(1,1,2),(1,2,3),(0,3,4)]))) (RL (0,[(1,1,2),(3,3,4)]))) (RN (RL (2,[(1,1,2)])) (RL (0,[(3,2,3)])))))) (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(2,0,2)]))) (RL (0,[(2,1,2)]))) (RN (RN (RL (2,[(3,1,3)])) (RL (0,[(1,1,2),(3,1,3),(1,5,2)]))) (RL (1,[(1,0,1),(0,1,2)])))) (RN (RN (RN (RL (7,[])) (RL (2,[(1,0,1),(3,1,3),(3,5,2)]))) (RL (2,[(1,0,1),(0,4,3),(3,1,3)]))) (RN (RL (0,[(2,0,3)])) (RL (0,[(2,0,1)]))))) (RN (RN (RN (RN (RL (3,[(1,0,1)])) (RL (0,[(1,2,3),(2,4,1)]))) (RL (0,[(1,1,2),(1,2,3),(0,5,0)]))) (RN (RN (RL (1,[(1,0,1)])) (RL (2,[(3,1,3),(3,4,2)]))) (RL (0,[(0,0,3),(1,4,1)])))) (RN (RN (RN (RL (0,[(1,1,2),(1,2,3)])) (RL (0,[(1,1,2),(1,2,3),(0,0,3)]))) (RL (1,[(3,1,2)]))) (RN (RL (1,[(1,1,2)])) (RL (0,[(3,1,3),(1,4,2)]))))))))
def s20_t : Tabs := (89,59,s20_C.map (mkCut true s20_Z),(RN (RN (RN (RN (RN (RN (RL (5,4)) (RL (19,1))) (RN (RL (7,6)) (RL (2,8)))) (RN (RN (RL (12,6)) (RL (23,28))) (RN (RL (12,8)) (RL (13,26))))) (RN (RN (RN (RL (24,16)) (RL (19,18))) (RN (RL (15,26)) (RL (10,0)))) (RN (RN (RL (17,1)) (RL (25,29))) (RL (11,26))))) (RN (RN (RN (RN (RL (2,4)) (RL (10,9))) (RN (RL (25,28)) (RL (10,6)))) (RN (RN (RL (25,26)) (RL (15,28))) (RN (RL (10,8)) (RL (14,20))))) (RN (RN (RN (RL (2,0)) (RL (21,29))) (RN (RL (24,28)) (RL (7,27)))) (RN (RN (RL (24,26)) (RL (25,9))) (RL (23,26)))))) (RN (RN (RN (RN (RN (RL (17,16)) (RL (12,28))) (RN (RL (17,9)) (RL (24,22)))) (RN (RN (RL (2,6)) (RL (2,16))) (RN (RL (10,26)) (RL (11,27))))) (RN (RN (RN (RL (2,18)) (RL (23,27))) (RN (RL (14,26)) (RL (5,9)))) (RN (RN (RL (19,27)) (RL (14,28))) (RL (21,28))))) (RN (RN (RN (RN (RL (5,1)) (RL (15,30))) (RN (RL (2,1)) (RL (13,28)))) (RN (RN (RL (12,4)) (RL (12,9))) (RL (24,9)))) (RN (RN (RN (RL (19,26)) (RL (24,0))) (RN (RL (3,1)) (RL (12,26)))) (RN (RN (RL (24,8)) (RL (25,27))) (RL (14,6))))))),RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D1 : BTree StP := BL []
theorem s20_I1 : LevelNT true s20_T 1 s20_D1 := levelEmpty
noncomputable def s20_G2x0:=[([w67,w47,w3],[8,20,1,2]),([w25,w82,w6],[3,8,20,2,1])]
noncomputable def s20_D2:=(BL s20_G2x0)
theorem s20_C2x0 : K true s20_T s20_t 1 s20_D1 s20_G2x0 = true := rfl
theorem s20_I2 : LevelNT true s20_T 2 s20_D2 := (LL s20_B s20_W s20_I1 s20_C2x0)
noncomputable def s20_G3x0:=[([w5,w38,w6,w11],[2,7,1,3,8,4,18,62,67]),([w67,w6,w3,w11],[7,8,1,2,4,18,0]),([w25,w62,w0,w6],[3,2,1,6,4,41,8,62]),([w1,w67,w9,w11],[7,1,5,4,20,21,16,71,67]),([w5,w9,w47,w11],[20,11,5,18,103]),([w93,w67,w3,w11],[20,8,1,2,9,18,0]),([w25,w16,w6,w11],[21,3,18,8,20,1,9,62,0]),([w82,w5,w6,w3],[8,2,1,3,7,4,21,0]),([w37,w6,w3,w11],[1,8,2,3,62,18,67]),([w23,w5,w47,w3],[20,8,3,11,1,2,0]),([w32,w5,w6,w11],[2,18,3,1,62]),([w25,w82,w1,w2],[3,2,27,5,20,11,71,60,0])]
noncomputable def s20_D3:=(BL s20_G3x0)
set_option maxHeartbeats 0 in theorem s20_C3x0 : K true s20_T s20_t 2 s20_D2 s20_G3x0 = true := rfl
theorem s20_I3 : LevelNT true s20_T 3 s20_D3 := (LL s20_B s20_W s20_I2 s20_C3x0)
noncomputable def s20_G4x0:=[([w62,w0,w5,w6,w3],[1,2,41,29,3,7,4,21,67,62,0]),([w0,w5,w2,w138,w3],[8,1,6,3,20,11,29,19,31,21,9,70]),([w94,w4,w0,w18,w3],[1,10,6,4,18,17,19,62]),([w26,w5,w6,w3,w11],[2,1,3,21,8,35,11,62,67,0]),([w25,w0,w16,w6,w3],[3,1,8,2,18,4,6,31,9,62,67,0]),([w43,w5,w24,w3],[20,15,2,9,22,72,61,99]),([w23,w4,w0,w47,w3],[20,8,36,19,17,30,11,6,21,63,62,0]),([w4,w0,w24,w110,w3],[20,51,11,19,4,8,66,63,68,60]),([w14,w4,w0,w47,w3],[20,19,17,10,8,11,30,62,6])]
noncomputable def s20_G4x1:=[([w23,w1,w27,w5,w3],[3,1,14,37,2,4,61,16,60,71]),([w1,w37,w2,w3,w11],[1,9,2,3,5,60,71,33,74,0]),([w5,w9,w6,w11],[11,7,2,18,3,8,1,62,5,28,72,84,0]),([w4,w5,w9,w6,w11],[1,18,6,8,30,17,19,2,5,28,62]),([w93,w23,w5,w3,w11],[20,21,11,2,1,8,9,28,72,0]),([w156,w1,w27,w5,w2],[1,9,14,37,3,2,5,4,33,70,60]),([w1,w5,w2,w38,w11],[1,9,2,3,5,60,4,13,74,71,62,0]),([w1,w67,w2,w3,w11],[7,1,5,4,22,20,2,71,33,67,0]),([w0,w37,w6,w3],[2,1,3,18,8,43,67,4,97,62,135,0]),([w4,w0,w37,w6,w3],[10,17,2,29,8,97,21,60])]
noncomputable def s20_G4x2:=[([w43,w5,w9,w2,w11],[20,15,1,9,22,72,3,5,47,74]),([w25,w5,w2,w6,w11],[28,3,21,11,2,1,8,7,9,62,0]),([w14,w5,w6,w3,w11],[7,1,2,11,8,62,3,67,0]),([w23,w5,w6,w3,w11],[7,1,11,8,21,9,62,2,67,0]),([w32,w0,w5,w6,w3],[2,1,18,6,3,31,8,19,62,0]),([w5,w2,w47,w3,w11],[20,11,8,1,2,21,9,3,68,0]),([w83,w5,w2,w6,w3],[3,6,4,11,29,2,1,8,31,21,9]),([w25,w62,w1,w0,w2],[2,3,9,1,5,6,4,60,61,65,0]),([w43,w5,w24,w2,w3],[20,15,2,22,13,51,72,61,75])]
noncomputable def s20_G4x3:=[([w82,w1,w5,w2,w3],[3,2,5,22,1,4,61,60,62,64,0]),([w32,w4,w0,w6,w3],[10,19,2,17,8,18,6,11,60]),([w4,w0,w2,w138,w3],[20,19,10,11,8,6,29,60,76]),([w23,w1,w5,w9,w11],[1,15,9,22,72,60,2,21,16,67,74,0]),([w4,w0,w9,w47,w3],[20,19,10,11,5,36,63,62]),([w5,w2,w110,w3,w11],[20,11,21,9,1,5,51,68,67,62,75]),([w4,w0,w9,w47,w11],[20,11,19,8,30,10,5,62,60,103,63,0]),([w16,w5,w6,w3,w11],[21,3,2,1,8,7,35,9,4,62,67,0]),([w23,w1,w5,w24,w3],[1,15,22,3,2,62,4,72,60,74,67]),([w1,w107,w5,w2,w11],[2,5,3,13,14,1,16,71]),([w25,w1,w16,w2,w11],[2,22,3,15,5,33,20,11,16,60,61,0]),([w43,w27,w5,w2,w3],[37,9,14,1,20,2,15,35,13,61])]
noncomputable def s20_G4x4:=[([w5,w9,w6,w3,w11],[11,7,1,2,5,21,3,62,84,67]),([w5,w24,w6,w3,w11],[11,7,1,21,72,9,2,3,67]),([w0,w5,w38,w6,w3],[1,2,3,7,11,4,31,6,8,18,0]),([w5,w24,w112,w3,w11],[11,21,1,8,2,3,60,9,72,74]),([w0,w16,w6,w3,w68],[3,1,6,29,8,31,2,21,4,9,35,20,24,18]),([w119,w1,w108,w2,w3],[1,14,9,2,4,3,44,66,61,70]),([w27,w5,w2,w6,w11],[8,1,7,3,28,21,35,11,37,6,9,62]),([w0,w37,w5,w6,w3],[1,2,18,29,3,41,21,68,97,63]),([w26,w1,w5,w9,w11],[2,18,3,1,5,14,21,16,61,60]),([w32,w1,w5,w2,w11],[2,13,9,3,1,5,16,60,0]),([w23,w1,w67,w3,w11],[1,22,7,5,61,4,20,2,16,67,74,71,0]),([w36,w5,w2,w6,w3],[3,7,19,6,29,68,31,8,9])]
noncomputable def s20_D4:=(BN (BN (BN (BL s20_G4x0) (BL s20_G4x1)) (BL s20_G4x2)) (BN (BL s20_G4x3) (BL s20_G4x4)))
set_option maxHeartbeats 0 in theorem s20_C4x0 : K true s20_T s20_t 3 s20_D3 s20_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C4x1 : K true s20_T s20_t 3 s20_D3 s20_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C4x2 : K true s20_T s20_t 3 s20_D3 s20_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C4x3 : K true s20_T s20_t 3 s20_D3 s20_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C4x4 : K true s20_T s20_t 3 s20_D3 s20_G4x4 = true := rfl
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := (LN (LN (LN (LL s20_B s20_W s20_I3 s20_C4x0) (LL s20_B s20_W s20_I3 s20_C4x1)) (LL s20_B s20_W s20_I3 s20_C4x2)) (LN (LL s20_B s20_W s20_I3 s20_C4x3) (LL s20_B s20_W s20_I3 s20_C4x4)))
noncomputable def s20_G5x0:=[([w0,w5,w2,w6,w3,w13],[8,2,1,6,11,43,41,3,60,4,5,28,62,67,0]),([w43,w5,w2,w3],[74,1,20,13,2,9,15,5,61,64,78,0]),([w25,w1,w5,w2,w11],[61,2,5,13,22,3,1,9,14,15,16,138,78,60,62,0]),([w1,w4,w188,w2,w3],[61,60,47,7,12,14,24,16,64,3,76,71]),([w93,w23,w4,w0,w3,w11],[20,36,19,1,8,11,30,5,21,44,28,65,72,61,0]),([w17,w0,w9,w6,w3],[72,7,11,4,1,19,94,2,3,5,28,62,84]),([w94,w4,w0,w9,w3],[7,4,19,1,6,11,62,18,17,35,2,10,63,5,0]),([w1,w4,w27,w2,w11],[66,60,22,16,14,37,5,10,4,6,61,68]),([w1,w4,w0,w137,w3],[66,61,60,65,63,3,64]),([w43,w4,w0,w24,w2,w3],[20,34,72,61,66,65,75,60,0]),([w99,w4,w0,w9,w3],[60,66,65,69,7,1,5,3,14,38])]
noncomputable def s20_G5x1:=[([w0,w5,w2,w6,w3,w68],[8,1,2,6,3,11,19,31,21,42,7,9,29,28,67,62,0]),([w1,w0,w186,w5,w2,w3],[1,5,13,37,14,3,2,65,4,38,22,16,61,60]),([w43,w4,w0,w9,w2,w11],[35,17,12,34,65,72,20,4,47,66,63,61,69,0]),([w14,w0,w5,w6,w3],[67,1,2,43,28,41,3,7,11,84,4,62,88,0]),([w57,w1,w5,w2,w3],[67,13,4,6,1,9,14,61,3,2,15,64,65]),([w83,w1,w5,w2,w3],[61,2,14,6,15,4,9,65,1,26,142,0])]
noncomputable def s20_G5x2:=[([w21,w0,w5,w2,w6,w3],[3,35,30,1,2,8,6,11,28,4,21,33,9,29,68,60,0]),([w23,w1,w5,w3,w11],[1,7,78,9,112,5,61,22,3,2,16,68,74,0]),([w1,w27,w185,w5,w2,w3],[1,9,2,5,14,37,13,61,65]),([w4,w0,w9,w6,w18,w3],[10,19,1,6,18,17,4,62,11,29,64,0]),([w4,w0,w2,w6,w18,w3],[10,29,4,8,1,17,11,60,31,21,12,2,64,62]),([w1,w64,w0,w5,w2,w3],[1,9,2,14,27,3,16,61,4,65,60]),([w4,w0,w2,w46,w18,w3],[10,8,12,4,11,60,66,61,21,64,62])]
noncomputable def s20_G5x3:=[([w14,w1,w0,w16,w5,w3],[1,2,3,26,16,5,9,74,14,4,22,61,62]),([w25,w4,w0,w2,w6,w3],[10,19,11,2,8,17,28,6,41,33,5,18,60,68,63]),([w83,w4,w0,w2,w6,w3],[11,6,36,1,8,2,4,19,41,17,43,44,5,60,64,63,0]),([w1,w5,w9,w2,w11],[2,7,15,9,3,62,13,1,22,24,139,5,16,68,79,67,0]),([w14,w1,w5,w2,w3,w11],[1,15,2,9,3,22,60,5,62,55,74,61,0]),([w1,w4,w5,w9,w2,w11],[17,12,6,22,13,2,23,62,9,16,66,68,67,0]),([w1,w0,w5,w136,w2,w3],[2,9,1,14,27,3,16,61,4,62,71])]
noncomputable def s20_G5x4:=[([w14,w4,w0,w6,w3,w13],[2,4,17,10,8,30,29,1,6,11,21,28,60,94]),([w4,w0,w2,w47,w3,w11],[20,8,11,19,17,36,68,30,10,5,77,0]),([w26,w1,w0,w5,w9,w3],[2,1,3,18,5,6,74,14,25,61,60,0]),([w32,w1,w0,w5,w2,w3],[2,13,9,1,5,6,3,23,64,70,60,0]),([w1,w0,w37,w2,w3],[67,33,46,2,9,1,5,3,100,60,71,147,0]),([w1,w4,w0,w37,w2,w3],[1,5,10,32,26,2,100,17,22,70,60,71,0]),([w26,w4,w0,w5,w6,w3],[2,17,18,6,30,10,114,62,21,68]),([w23,w1,w5,w2,w3,w11],[2,15,22,61,60,62,112,1,68,74,78,0]),([w25,w1,w0,w16,w2,w3],[2,3,15,5,1,33,60,4,11,50,16,67,61,98,0])]
noncomputable def s20_G5x5:=[([w4,w0,w16,w6,w3],[62,1,29,10,7,8,4,24,6,18,17,60,31,21,12,63,113]),([w4,w65,w0,w2,w6,w3],[10,6,4,8,13,1,17,60,35,31,21,12,28,64]),([w4,w127,w0,w2,w6,w3],[4,6,10,8,1,17,11,29,60,31,21,5,63,64]),([w43,w4,w0,w24,w3],[72,61,34,5,66,77,0]),([w14,w4,w0,w6,w3,w11],[2,7,1,11,19,8,30,60,62,63,0]),([w0,w27,w5,w2,w6,w3],[8,1,3,2,28,37,7,4,31,11,6,35,42,9,18,62,83,67,0]),([w25,w48,w1,w0,w2,w3],[2,9,14,1,16,61,27,48,11,23,5,60]),([w25,w15,w1,w0,w2,w3],[23,2,3,48,32,1,16,33,27,11,9,8,60,63,61]),([w4,w0,w9,w6,w11],[11,7,19,1,72,30,6,8,18,62,17,5,28,60,84,0])]
noncomputable def s20_G5x6:=[([w4,w0,w89,w6,w3],[62,1,11,10,7,6,18,8,4,17,60,31,21,5,63,133]),([w4,w0,w24,w6,w3],[72,7,10,11,4,60,6,8,1,17,18,31,21,5,64,63]),([w23,w4,w0,w6,w3,w11],[7,1,8,11,19,36,30,2,5,62,21,60,63,0]),([w4,w103,w0,w2,w6,w3],[10,6,4,8,13,1,17,60,35,31,21,5,29,64]),([w26,w1,w5,w2,w3,w11],[2,22,3,1,5,27,15,74,61,62,78,0]),([w1,w0,w107,w5,w2,w3],[1,5,2,13,14,3,6,25,38,16,65,73,0]),([w4,w0,w24,w112,w3],[72,7,10,11,4,60,6,8,18,31,21,64,66,61,76,69]),([w95,w4,w0,w6,w3,w13],[10,1,4,17,29,8,6,11,60,43,21,28]),([w94,w4,w0,w9,w6,w3],[7,4,19,11,6,10,35,63]),([w26,w0,w5,w6,w3],[67,6,3,2,1,18,43,41,35,11,62,44,114,136,0])]
noncomputable def s20_G5x7:=[([w14,w4,w0,w5,w6,w3],[1,2,30,29,8,28,10,17,3,21,62,88,63,0]),([w154,w1,w0,w5,w3],[67,61,65,9,1,6,25,42,64,60,69]),([w29,w1,w5,w2,w11],[62,27,2,3,13,22,14,1,5,24,78,68,9,40,0]),([w1,w27,w5,w2,w19,w3],[1,9,37,38,27,13,16,2,15,6,60,42,5,62,67]),([w1,w27,w5,w2,w3,w11],[1,9,14,37,3,2,5,78,13,61,93,60,0]),([w114,w1,w5,w2,w3],[62,1,15,2,14,24,9,6,13,3,4,5,61,64,96]),([w62,w1,w0,w5,w2,w3],[1,9,2,5,3,26,61,67,4,22,62,60,0]),([w1,w0,w5,w2,w141,w3],[2,9,14,1,3,13,61,37,4,60,70,63,71]),([w17,w1,w53,w2,w3],[80,61,1,9,15,25,2,3,60,41,70,40,69,64,65]),([w160,w1,w0,w2,w3],[80,61,2,6,14,9,1,3,25,23,64,60]),([w159,w1,w53,w2,w3],[80,61,1,4,9,39,15,2,3,60,66,69])]
noncomputable def s20_G5x8:=[([w92,w4,w0,w9,w6,w3],[7,4,19,11,10,35,63,5,60]),([w119,w1,w0,w2,w3],[80,6,1,46,2,14,9,4,23,3,64,60,61,0]),([w4,w0,w9,w6,w3,w11],[11,7,19,1,2,60,5,36,62,84,63,0]),([w4,w0,w24,w6,w3,w11],[11,7,19,1,36,8,2,72,5,60,63,77,0]),([w4,w0,w2,w47,w3],[10,19,20,30,17,52,6,11,8,68,77,73,0]),([w4,w0,w24,w112,w3,w11],[11,7,19,36,72,60,5,66,62,61,69,77,0]),([w4,w0,w36,w2,w6,w3],[7,6,19,8,2,37,60,11,35,33,1,5,29,68,63,0]),([w14,w17,w0,w6,w3],[80,1,43,2,41,8,7,11,4,19,62,88,3,67]),([w0,w16,w5,w6,w3],[29,3,1,2,18,62,7,67,6,31,4,21,9,8,111,113,0]),([w4,w0,w16,w5,w6,w3],[6,17,2,8,18,10,111,21,12,29,62,63]),([w1,w0,w5,w2,w12,w3],[2,9,14,1,3,13,61,37,4,65,60,63]),([w117,w1,w4,w0,w3],[60,65,63,66,69,3,61])]
noncomputable def s20_G5x9:=[([w121,w4,w0,w2,w6,w3],[10,19,6,17,8,1,7,29,11,35,33,5,60,63,68]),([w1,w16,w5,w2,w3,w11],[2,3,22,5,1,62,61,15,4,74,60,68,75,0]),([w23,w1,w4,w0,w24,w3],[1,65,61,66,60,69,77,72,63,0]),([w1,w5,w2,w39,w3],[61,2,13,62,15,38,9,1,24,6,3,70]),([w23,w1,w4,w0,w9,w11],[1,7,12,34,65,32,20,36,16,72,63,69,66,61,60,0]),([w25,w0,w5,w2,w6,w3],[3,2,1,8,28,11,7,6,19,31,33,9,18,62,83,67,0]),([w1,w5,w24,w3,w11],[7,2,15,9,22,61,99,5,1,62,68,67,0]),([w23,w1,w5,w3],[67,3,2,5,1,7,16,61,71,64,78,0])]
noncomputable def s20_G5x10:=[([w5,w2,w6,w3,w11],[7,11,8,2,21,3,1,68,9,67,83,62,75,0]),([w0,w5,w9,w6,w3],[72,7,11,3,1,2,8,18,6,62,4,31,5,67,94,0]),([w4,w5,w2,w6,w3,w11],[30,1,10,21,19,8,17,2,68,43,57,3,60,5,83,67,0]),([w4,w0,w5,w9,w6,w3],[17,2,8,6,18,10,94,31,5,28,62,0]),([w1,w0,w5,w137,w3],[61,2,18,65,9,7,6,62,24,4,64,63]),([w1,w72,w5,w2,w3],[65,9,1,7,3,61,14,6,24,62,13,5,64]),([w1,w53,w5,w2,w3],[67,61,2,3,9,1,15,41,60,40,64,70,65]),([w1,w0,w108,w2,w3],[67,61,2,6,14,9,1,3,4,60,71,64,101]),([w1,w4,w0,w107,w2,w3],[17,5,13,10,14,6,66,65,38,16,76,64]),([w1,w53,w108,w2,w3],[74,61,3,1,9,15,39,2,6,60,73,101])]
noncomputable def s20_G5x11:=[([w1,w5,w9,w2,w3,w11],[1,15,9,2,3,60,5,22,59,74,62,68,75,79,0]),([w1,w5,w24,w2,w3,w11],[2,15,22,62,1,99,60,61,68,67,0]),([w1,w27,w5,w2,w11],[1,9,7,13,14,61,22,16,37,24,27,137,6,3,78,62,0]),([w1,w0,w5,w2,w38,w3],[2,9,1,5,3,6,4,61,62,33,13,60,0])]
noncomputable def s20_G5x12:=[([w1,w35,w5,w2,w3],[62,25,1,61,14,2,9,13,6,24,23]),([w1,w36,w5,w2,w3],[61,2,14,6,7,9,3,1,27,26,143,33,64,65,67,0]),([w23,w1,w4,w5,w3],[67,61,5,1,16,66,18,64,69,65]),([w44,w0,w5,w2,w6,w3],[1,2,8,6,3,7,11,28,4,31,21,35,33,9,29,62,67,0]),([w32,w1,w4,w0,w2,w3],[1,5,23,13,10,6,2,12,17,62,9,0]),([w1,w0,w187,w2,w3],[61,60,47,10,4,14,12,6,76,64]),([w1,w16,w5,w19,w3],[67,13,2,24,1,38,62,6,9,50,14])]
noncomputable def s20_G5x13:=[([w4,w0,w9,w6,w3,w13],[4,1,19,11,2,60,10,17,5,29,18,88]),([w4,w0,w89,w6,w3,w13],[4,1,10,8,17,6,11,29,60,31,21,5,18,63]),([w1,w0,w37,w5,w2,w3],[2,9,1,5,13,26,3,22,100,70,63,0]),([w25,w1,w5,w2,w19,w3],[2,1,9,3,38,15,13,61,50,5,98,60]),([w1,w0,w16,w2,w3,w68],[2,5,3,6,15,1,24,26,61,11,20,4,27,33,67,0]),([w4,w0,w2,w6,w3,w68],[19,10,11,8,1,6,29,41,17,43,7,4,5,28,63,60,0]),([w45,w4,w0,w9,w6],[72,7,11,10,30,6,4,60,18,19,8,1,17,5]),([w43,w5,w2,w3,w11],[9,20,78,1,68,35,61,2,3,22,74,0]),([w4,w0,w2,w110,w3,w11],[20,11,19,12,36,5,68,60,4,63,71,75,0])]
noncomputable def s20_D5:=(BN (BN (BN (BN (BL s20_G5x0) (BN (BL s20_G5x1) (BL s20_G5x2))) (BN (BL s20_G5x3) (BL s20_G5x4))) (BN (BN (BL s20_G5x5) (BL s20_G5x6)) (BL s20_G5x7))) (BN (BN (BL s20_G5x8) (BL s20_G5x9)) (BN (BN (BN (BL s20_G5x10) (BL s20_G5x11)) (BL s20_G5x12)) (BL s20_G5x13))))
set_option maxHeartbeats 0 in theorem s20_C5x0 : K true s20_T s20_t 4 s20_D4 s20_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C5x1 : K true s20_T s20_t 4 s20_D4 s20_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C5x2 : K true s20_T s20_t 4 s20_D4 s20_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C5x3 : K true s20_T s20_t 4 s20_D4 s20_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C5x4 : K true s20_T s20_t 4 s20_D4 s20_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C5x5 : K true s20_T s20_t 4 s20_D4 s20_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C5x6 : K true s20_T s20_t 4 s20_D4 s20_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C5x7 : K true s20_T s20_t 4 s20_D4 s20_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C5x8 : K true s20_T s20_t 4 s20_D4 s20_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C5x9 : K true s20_T s20_t 4 s20_D4 s20_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C5x10 : K true s20_T s20_t 4 s20_D4 s20_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C5x11 : K true s20_T s20_t 4 s20_D4 s20_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C5x12 : K true s20_T s20_t 4 s20_D4 s20_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C5x13 : K true s20_T s20_t 4 s20_D4 s20_G5x13 = true := rfl
theorem s20_I5 : LevelNT true s20_T 5 s20_D5 := (LN (LN (LN (LN (LL s20_B s20_W s20_I4 s20_C5x0) (LN (LL s20_B s20_W s20_I4 s20_C5x1) (LL s20_B s20_W s20_I4 s20_C5x2))) (LN (LL s20_B s20_W s20_I4 s20_C5x3) (LL s20_B s20_W s20_I4 s20_C5x4))) (LN (LN (LL s20_B s20_W s20_I4 s20_C5x5) (LL s20_B s20_W s20_I4 s20_C5x6)) (LL s20_B s20_W s20_I4 s20_C5x7))) (LN (LN (LL s20_B s20_W s20_I4 s20_C5x8) (LL s20_B s20_W s20_I4 s20_C5x9)) (LN (LN (LN (LL s20_B s20_W s20_I4 s20_C5x10) (LL s20_B s20_W s20_I4 s20_C5x11)) (LL s20_B s20_W s20_I4 s20_C5x12)) (LL s20_B s20_W s20_I4 s20_C5x13))))
noncomputable def s20_G6x0:=[([w17,w0,w2,w6,w3],[68,7,41,43,11,83,44,1,2,62,3,4,19,9,18,80,95,0])]
noncomputable def s20_G6x1:=[([w1,w0,w5,w2,w3,w13],[65,1,12,61,15,6,64,3,2,5,8,42,26,148,70,60,62,67,0]),([w14,w1,w4,w0,w5,w2,w3],[1,2,12,26,10,16,67,82,61,17,32,22,40,65,70,62,60,0]),([w1,w102,w4,w0,w2,w3],[60,27,25,6,66,4,62,24,39,5,64,10,63,33,40,61]),([w23,w1,w4,w0,w2,w3,w11],[1,7,34,65,61,66,62,116,22,68,69,60,0])]
noncomputable def s20_G6x2:=[([w15,w71,w4,w0,w2,w3],[60,61,28,44,2,64,32,3,63,62]),([w146,w1,w4,w0,w2,w3],[66,62,25,32,14,61,60,27,12,16,3,76,64,71]),([w95,w1,w4,w0,w2,w3,w13],[1,10,26,4,17,12,6,61,65,60,42,16,64,0]),([w41,w88,w4,w0,w2,w3],[62,35,28,61,68,2,60,12,3,4,63]),([w145,w1,w4,w0,w2,w3],[65,27,12,61,60,14,66,25,77,16,3,64]),([w1,w4,w0,w24,w3],[86,1,77,24,15,10,12,61,18,23,66,34,60,64,0]),([w1,w4,w181,w0,w2,w3],[60,27,25,34,65,1,24,14,5,10,61,62,64,4,76]),([w29,w1,w4,w0,w9,w3],[60,66,25,65,12,14,69,7,5,9,20,1,3,38,0]),([w99,w4,w0,w2,w3],[64,6,69,7,4,23,68,1,2,3,71,76,0]),([w29,w99,w4,w0,w2,w3],[60,35,44,66,65,69,7,1,8,5,3,76,62,0]),([w1,w4,w103,w0,w2,w3],[66,61,10,13,2,5,26,14,4,25,125,71,0]),([w1,w4,w53,w2,w3],[63,7,10,1,16,12,61,15,39,69,117,79,70,73,60,0])]
noncomputable def s20_G6x3:=[([w1,w0,w5,w2,w90,w3],[67,13,61,2,14,9,3,1,25,49,27,15,5,89,60,65,0]),([w1,w0,w27,w5,w2,w3],[2,9,14,3,1,13,27,92,132,5,37,16,65,61,4,42,62,67,60,73,96,0]),([w1,w0,w5,w2,w3,w68],[61,2,5,6,65,14,106,26,15,1,23,42,13,68,60,62,67,0]),([w1,w4,w0,w27,w5,w2,w3],[1,5,37,14,10,13,61,2,96,12,65,70]),([w114,w1,w4,w0,w2,w3],[66,63,62,27,25,12,69,65,8,0]),([w88,w4,w0,w2,w3],[64,68,12,7,69,1,2,11,4,45,8,3]),([w120,w1,w4,w0,w2,w3],[60,15,61,2,39,12,25,13,23,16,24,6,3,4,76,64,65]),([w29,w1,w4,w0,w2,w11],[62,66,34,14,24,45,7,23,5,68,12,63,39,71,69,61,60,0]),([w14,w1,w4,w0,w2,w3,w11],[2,7,12,1,65,60,66,62,20,9,61,63,69,0]),([w1,w4,w0,w9,w2,w18,w3],[1,10,23,15,12,6,13,17,4,62,26,18,66,115,63,0]),([w163,w1,w4,w0,w2,w3],[65,63,61,16,5,60,8,3,4,18,69])]
noncomputable def s20_G6x4:=[([w48,w1,w4,w0,w2,w3],[61,16,60,2,14,12,7,4,15,25,5,24,13,3,76,64,62]),([w44,w1,w4,w0,w2,w3],[61,5,2,60,7,58,10,4,14,6,13,24,33,76,64,65,66]),([w71,w4,w0,w2,w3],[64,6,32,68,69,7,1,2,4,19,3,48,30]),([w96,w1,w4,w0,w2,w3],[60,23,61,12,2,14,7,13,15,16,24,6,3,76,64,66,62]),([w1,w4,w65,w0,w2,w3],[61,2,13,12,10,14,4,16,15,60,128,89,64,71,0]),([w1,w4,w127,w0,w2,w3],[61,1,5,10,6,4,12,15,65,14,122,60,42,26,64,63,70,0])]
noncomputable def s20_G6x5:=[([w4,w0,w9,w2,w6,w3],[60,11,19,10,63,6,1,62,17,13,8,12,64,87,0]),([w4,w0,w9,w2,w46,w3],[60,11,19,10,69,6,17,62,20,13,8,81,64,66,0])]
noncomputable def s20_G6x6:=[([w26,w1,w0,w5,w2,w3],[67,6,2,1,3,5,13,140,27,15,25,22,53,62,61,65,107,0]),([w23,w1,w4,w0,w3,w11],[65,1,12,7,61,116,66,34,22,25,16,68,77,69,0]),([w21,w1,w0,w5,w2,w3],[61,2,5,6,7,3,64,1,9,26,93,8,27,33,67,71,62,141,0]),([w17,w1,w0,w9,w2,w3],[62,15,1,37,4,23,9,6,85,72,3,16,18,66,95,60,64,80,0]),([w1,w4,w0,w2,w12,w3],[60,15,23,69,13,10,85,63,8,12,61,66,70,0])]
noncomputable def s20_G6x7:=[([w26,w1,w4,w0,w5,w2,w3],[2,13,61,5,1,6,107,10,16,62,0]),([w43,w4,w0,w2,w3],[64,68,12,15,69,17,20,5,4,70,22,71,0]),([w15,w4,w0,w2,w6,w3],[60,44,28,10,6,63,7,62,30,17,21,32,118,73]),([w40,w1,w4,w0,w2,w3],[66,63,10,32,27,65,1,8,69]),([w21,w1,w0,w2,w3,w13],[66,1,4,12,60,65,64,8,7,61]),([w1,w4,w0,w9,w2,w11],[62,17,12,7,45,13,6,34,24,32,126,71,16,68,61,60,66,63,86,79,0]),([w41,w4,w0,w2,w6,w3],[62,35,28,1,10,6,63,60,4,17,36,12,134,64,0]),([w45,w4,w0,w2,w6,w3],[60,11,2,68,30,17,8,36,10,4,19,52,5,64,0]),([w1,w4,w0,w16,w2,w3],[62,26,4,1,13,5,7,110,60,61,64,20,49,54,22,70,0])]
noncomputable def s20_G6x8:=[([w4,w0,w9,w6,w3],[7,4,11,17,2,19,102,6,10,8,62,30,63,60,5,72,87,0]),([w29,w4,w0,w2,w6,w3],[60,35,44,10,6,63,1,62,17,13,19,5,81,64,0]),([w25,w1,w4,w0,w2,w3],[66,17,10,12,48,14,45,13,105,65,33,16,60,70,63,61,0]),([w57,w1,w4,w0,w2,w3],[61,63,13,15,14,12,4,6,1,27,64,60,69,71,89,0]),([w83,w1,w4,w0,w2,w3],[65,61,1,6,12,14,104,26,120,60,71,0]),([w4,w0,w2,w46,w3],[64,68,12,7,69,1,11,4,19,8,3,76,70]),([w1,w4,w0,w89,w2,w3],[62,15,4,24,23,1,12,6,2,102,10,61,63,64,18,66,0]),([w1,w4,w0,w24,w2,w3],[62,34,15,4,24,23,1,77,66,10,61,2,60,64,0]),([w41,w1,w4,w2,w3,w11],[60,15,61,45,12,39,2,23,7,68,63,22,34,69]),([w45,w1,w4,w2,w3,w11],[65,60,12,25,61,68,66,8,10,4]),([w1,w4,w0,w2,w18,w3],[61,2,13,12,10,14,4,26,15,60,115,25,66,0])]
noncomputable def s20_G6x9:=[([w14,w1,w4,w0,w2,w3,w13],[2,10,17,12,32,4,66,60,65,6,16,61,85,63,69,0]),([w14,w1,w0,w5,w2,w3],[67,1,2,46,16,9,3,65,79,4,60,40,62,61,82,0]),([w1,w0,w5,w2,w3,w31],[67,65,1,3,5,16,14,2,26,4,22,18,9,60,145,61,62,0]),([w1,w4,w0,w5,w2,w3,w31],[17,5,16,10,14,66,26,65,38,18,12,61,63,69,73,60,62]),([w29,w17,w1,w0,w2,w3],[66,62,27,25,4,6,13,14,5,9,16,3,40,64,95,69])]
noncomputable def s20_G6x10:=[([w25,w1,w4,w0,w5,w2,w3],[1,12,2,5,61,13,65,8,66,64,70,60]),([w43,w4,w0,w2,w3,w11],[61,5,68,34,20,66,1,4,12,70,71,69,76,0]),([w92,w4,w0,w2,w6,w3],[63,7,10,6,4,64,68,8,35,19,60,11,5,81,0]),([w1,w0,w16,w5,w2,w3],[62,26,1,3,2,5,13,7,74,110,4,22,49,61,68,73,109,65,0]),([w1,w4,w0,w16,w5,w2,w3],[1,26,13,5,61,2,109,62,64,75,70,63,0]),([w1,w4,w0,w9,w2,w3,w11],[7,1,12,65,60,66,20,9,34,63,61,68,75,69,79,62,0]),([w1,w4,w0,w24,w2,w3,w11],[7,34,65,61,62,66,77,60,68,63,0]),([w1,w4,w0,w2,w3,w68],[66,61,1,5,106,6,26,65,8,42,7,4,13,63,64,60,0]),([w15,w1,w0,w2,w3,w13],[60,61,25,6,48,32,14,15,4,63,64,46,2,3,69,62]),([w4,w0,w2,w6,w3,w11],[68,7,30,11,1,52,19,2,8,36,60,17,5,63,64,62,75,0]),([w23,w1,w4,w0,w3],[63,79,32,7,25,15,69,66,16,64,22,61,0]),([w29,w14,w1,w4,w0,w3],[60,2,25,65,69,66,12,9,14,39,3,63,62,0])]
noncomputable def s20_G6x11:=[([w4,w0,w2,w111,w6,w3],[60,11,19,64,8,10,6,68,7,81,2,63]),([w1,w4,w0,w72,w2,w3],[61,65,13,1,12,27,14,24,62,6,25,66,0]),([w1,w4,w0,w53,w2,w3],[61,63,7,1,79,12,15,69,30,40,73,65,0]),([w21,w4,w0,w2,w6,w3],[60,19,2,64,8,30,7,6,1,36,11,3,20,5,68,0]),([w1,w5,w2,w19,w3],[67,13,2,7,1,9,6,3,15,38,61,73,70,0]),([w1,w4,w5,w2,w19,w3],[67,13,61,2,12,10,38,91,1,54,23,70,60,66]),([w1,w5,w2,w3,w11],[2,7,5,75,15,9,3,61,1,22,78,8,70,73,67,0]),([w1,w4,w5,w2,w3,w11],[66,61,10,2,5,22,68,23,64,8,1,46,56,12,75,60,67,0])]
noncomputable def s20_G6x12:=[([w1,w4,w64,w0,w2,w3],[60,2,23,14,12,7,47,82,1,24,4,61,10,16,46,63,70,64,0]),([w1,w4,w0,w27,w2,w3],[60,2,14,12,7,10,4,13,96,92,20,61,70,42,64,0]),([w17,w1,w0,w2,w3,w31],[80,66,4,1,65,60,3,5,8,18,9,69,62]),([w1,w4,w0,w35,w2,w3],[61,62,14,1,12,13,6,7,2,91,63,60,0]),([w1,w4,w0,w36,w2,w3],[61,2,5,6,7,14,66,123,26,23,1,33,60,64,71,63,0]),([w25,w1,w0,w5,w2,w3],[65,1,9,3,15,13,105,5,2,8,23,33,16,92,61,98,68,67,62,0]),([w1,w4,w0,w131,w2,w3],[60,2,15,39,79,10,4,24,12,61,47,64,16,22,63,0]),([w29,w45,w1,w4,w0,w2],[60,25,65,17,34,14,5,7,24,10,16,12,66,4,68,61,69,62])]
noncomputable def s20_G6x13:=[([w0,w5,w2,w6,w3],[68,7,6,28,3,11,8,1,2,67,62,4,31,21,9,83,75,0]),([w4,w0,w5,w2,w6,w3],[68,6,28,8,17,2,83,10,67,60,31,21,5,62,63,75,0]),([w29,w1,w0,w5,w2,w3],[65,27,1,3,14,5,6,2,74,62,9,4,38,13,40,68,75,61,146,0]),([w29,w1,w4,w0,w5,w2,w3],[17,5,13,10,14,6,66,65,61,12,16,38,40,64,75,70,63,69,0]),([w97,w1,w4,w0,w2,w3],[61,63,10,12,16,25,69,62,8,7,60,71,91]),([w121,w1,w4,w0,w2,w3],[66,61,10,1,12,45,14,6,7,33,26,131,64,71,70,0]),([w1,w0,w5,w2,w7,w3],[67,13,61,2,14,9,89,1,49,15,64,60,65,0]),([w14,w17,w1,w0,w2,w3],[80,1,46,9,2,4,82,23,15,62,65,3,60,40,61,70,69,67,0]),([w1,w0,w5,w9,w2,w3],[62,15,1,3,2,9,6,13,74,4,18,68,75,60,65,72,85,86,61,0]),([w1,w4,w0,w5,w9,w2,w3],[1,12,6,10,13,62,17,2,85,61,9,16,18,86,63,64,75,65,0])]
noncomputable def s20_G6x14:=[([w48,w1,w0,w5,w2,w3],[61,16,2,14,9,13,62,7,1,5,24,4,53,68,75,63,65,0]),([w44,w1,w0,w5,w2,w3],[61,2,5,6,7,144,9,3,1,26,13,8,4,27,33,93,65,67,62,92,0]),([w15,w1,w0,w5,w2,w3],[62,16,61,2,14,32,1,3,64,63,68,75,65,60,0]),([w1,w59,w0,w2,w3],[63,4,7,1,16,12,14,61,10,23,69,73,60,82,101,0]),([w1,w4,w59,w0,w2,w3],[61,63,4,1,12,16,10,82,8,66,6,69]),([w70,w1,w4,w0,w2,w3],[66,63,61,16,5,60,8,3,7,18,69])]
noncomputable def s20_G6x15:=[([w4,w0,w2,w6,w3,w13],[64,10,8,6,44,17,36,2,11,60,30,19,1,5,63,68,90,0]),([w14,w4,w0,w6,w3],[63,7,10,19,8,17,29,2,30,11,88,36,18,84,60,81,0]),([w45,w1,w4,w0,w9,w2],[60,25,6,1,34,7,12,13,62,17,24,10,32,68,23,4,61,63,72,65,0]),([w1,w4,w0,w9,w2,w3,w13],[17,10,12,66,4,32,60,65,26,13,61,64,90,63,69,82,0]),([w1,w4,w0,w89,w2,w3,w13],[1,10,12,6,4,61,26,65,60,13,64,90,63,0]),([w1,w4,w0,w24,w3,w11],[65,1,7,12,61,77,66,22,34,62,68,60,63,0]),([w1,w4,w0,w2,w39,w3],[61,62,15,1,39,12,2,24,6,13,23,38,60,77,70,0]),([w1,w4,w0,w2,w3,w74],[66,60,32,10,65,24,7,4,14,62]),([w1,w4,w0,w2,w139,w3],[60,15,23,69,13,10,62,12,63,30,61,73,71]),([w1,w4,w0,w2,w3,w194],[66,60,12,10,14,65,24,7,4,62]),([w1,w4,w0,w9,w3,w31],[60,65,66,63,14,3,38,69,62,0])]
noncomputable def s20_D6:=(BN (BN (BN (BN (BN (BL s20_G6x0) (BN (BL s20_G6x1) (BL s20_G6x2))) (BN (BN (BL s20_G6x3) (BL s20_G6x4)) (BL s20_G6x5))) (BL s20_G6x6)) (BN (BN (BL s20_G6x7) (BL s20_G6x8)) (BL s20_G6x9))) (BN (BN (BL s20_G6x10) (BN (BL s20_G6x11) (BL s20_G6x12))) (BN (BN (BL s20_G6x13) (BL s20_G6x14)) (BL s20_G6x15))))
theorem s20_C6x0 : K true s20_T s20_t 5 s20_D5 s20_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C6x1 : K true s20_T s20_t 5 s20_D5 s20_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C6x2 : K true s20_T s20_t 5 s20_D5 s20_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C6x3 : K true s20_T s20_t 5 s20_D5 s20_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C6x4 : K true s20_T s20_t 5 s20_D5 s20_G6x4 = true := rfl
theorem s20_C6x5 : K true s20_T s20_t 5 s20_D5 s20_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C6x6 : K true s20_T s20_t 5 s20_D5 s20_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C6x7 : K true s20_T s20_t 5 s20_D5 s20_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C6x8 : K true s20_T s20_t 5 s20_D5 s20_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C6x9 : K true s20_T s20_t 5 s20_D5 s20_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C6x10 : K true s20_T s20_t 5 s20_D5 s20_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C6x11 : K true s20_T s20_t 5 s20_D5 s20_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C6x12 : K true s20_T s20_t 5 s20_D5 s20_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C6x13 : K true s20_T s20_t 5 s20_D5 s20_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C6x14 : K true s20_T s20_t 5 s20_D5 s20_G6x14 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C6x15 : K true s20_T s20_t 5 s20_D5 s20_G6x15 = true := rfl
theorem s20_I6 : LevelNT true s20_T 6 s20_D6 := (LN (LN (LN (LN (LN (LL s20_B s20_W s20_I5 s20_C6x0) (LN (LL s20_B s20_W s20_I5 s20_C6x1) (LL s20_B s20_W s20_I5 s20_C6x2))) (LN (LN (LL s20_B s20_W s20_I5 s20_C6x3) (LL s20_B s20_W s20_I5 s20_C6x4)) (LL s20_B s20_W s20_I5 s20_C6x5))) (LL s20_B s20_W s20_I5 s20_C6x6)) (LN (LN (LL s20_B s20_W s20_I5 s20_C6x7) (LL s20_B s20_W s20_I5 s20_C6x8)) (LL s20_B s20_W s20_I5 s20_C6x9))) (LN (LN (LL s20_B s20_W s20_I5 s20_C6x10) (LN (LL s20_B s20_W s20_I5 s20_C6x11) (LL s20_B s20_W s20_I5 s20_C6x12))) (LN (LN (LL s20_B s20_W s20_I5 s20_C6x13) (LL s20_B s20_W s20_I5 s20_C6x14)) (LL s20_B s20_W s20_I5 s20_C6x15))))
noncomputable def s20_G7x0:=[([w41,w1,w4,w0,w2,w3],[1,15,6,127,70,7,16,39,60,10,61,2,4,12,63,20,129,34,0]),([w45,w1,w4,w0,w2,w3],[2,15,12,121,5,7,70,60,34,1,61,25,10,104,23,20,8,63,0]),([w4,w0,w2,w6,w3],[7,4,6,11,36,10,8,17,64,2,19,68,30,63,76,0]),([w1,w4,w0,w9,w2,w3],[1,7,4,81,15,23,62,32,85,63,10,6,17,2,86,5,18,60,87,0]),([w15,w1,w4,w0,w2,w3],[1,25,6,119,16,73,4,14,62,32,23,60,2,63,20,3,7,61,70,0]),([w29,w1,w4,w0,w2,w3],[1,27,25,87,10,65,13,39,7,69,6,23,60,17,14,66,4,12,40,64,70,81,0]),([w17,w1,w0,w2,w3],[14,9,6,1,95,73,4,23,70,7,15,2,16,20,3,0]),([w1,w4,w0,w2,w7,w3],[69,10,6,73,17,32,14,23,1,15,4,13,89,61,7,27,63,0])]
noncomputable def s20_G7x1:=[([w1,w0,w5,w2,w3],[1,9,13,108,5,70,7,15,2,3,6,16,8,22,73,0]),([w1,w4,w0,w5,w2,w3],[17,5,6,2,32,73,108,70,16,10,61,8,22,63,0]),([w14,w1,w4,w0,w2,w3],[63,4,2,7,26,34,1,12,10,79,15,23,82,5,6,32,40,69,60,73,70,81,0]),([w1,w4,w0,w2,w3,w13],[17,10,5,73,90,12,6,25,65,48,2,1,26,61,8,32,7,22,71,70,63,0]),([w1,w4,w0,w2,w3,w11],[7,1,5,130,70,15,34,66,12,61,45,20,8,2,4,73,63,0]),([w1,w4,w0,w2,w19,w3],[63,13,7,1,70,12,25,2,6,15,23,39,61,91,4,69,0]),([w1,w4,w0,w2,w3,w31],[63,4,7,1,16,5,2,66,10,15,34,14,26,65,39,18,12,6,69,73,70,87,0]),([w21,w1,w4,w0,w2,w3],[2,23,12,124,4,73,5,60,6,24,1,61,27,26,93,15,8,3,63,0])]
noncomputable def s20_D7:=(BN (BL s20_G7x0) (BL s20_G7x1))
set_option maxHeartbeats 0 in theorem s20_C7x0 : K true s20_T s20_t 6 s20_D6 s20_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s20_C7x1 : K true s20_T s20_t 6 s20_D6 s20_G7x1 = true := rfl
theorem s20_I7 : LevelNT true s20_T 7 s20_D7 := (LN (LL s20_B s20_W s20_I6 s20_C7x0) (LL s20_B s20_W s20_I6 s20_C7x1))
noncomputable def s20_G8x0:=[([w1,w4,w0,w2,w3],[1,7,4,32,6,76,34,5,15,23,2,10,17,73,70,8,0])]
noncomputable def s20_D8:=(BL s20_G8x0)
theorem s20_C8x0 : K true s20_T s20_t 7 s20_D7 s20_G8x0 = true := rfl
theorem s20_I8 : LevelNT true s20_T 8 s20_D8 := (LL s20_B s20_W s20_I7 s20_C8x0)
theorem s20_L : LowN true s20_R s20_T 9 := lowSearchT s20_B s20_I8 48 (rfl)
def s21_T : Nat := 0x1a001a001a001a001a001a001a001a
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,2,3])]
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s21_B s2_B s2_L rfl,by simp⟩
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s21_t : Tabs := (1,0,s21_C.map (mkCut true s21_Z),RE,RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D3 : BTree StP := BL []
theorem s21_I3 : LevelNT true s21_T 3 s21_D3 := levelEmpty
noncomputable def s21_G4x0:=[([w1,w4,w0,w2],[1])]
noncomputable def s21_D4:=(BL s21_G4x0)
theorem s21_C4x0 : K true s21_T s21_t 3 s21_D3 s21_G4x0 = true := rfl
theorem s21_I4 : LevelNT true s21_T 4 s21_D4 := (LL s21_B s21_W s21_I3 s21_C4x0)
theorem s21_L : LowN true s21_R s21_T 5 := lowSearchT s21_B s21_I4 5 (rfl)
def s22_T : Nat := 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a
def s22_R : List Nat := [0,1,2]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := []
theorem s22_Y : ∀ s ∈ s22_Z, SliceN true s22_R s22_T s := by
  intro s hs; cases hs
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s22_t : Tabs := (0,8,s22_C.map (mkCut true s22_Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RN (RL (3,5)) (RL (1,2)))) (RN (RN (RL (4,6)) (RL (3,7))) (RN (RL (4,0)) (RL (3,2))))),RE)
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s22_D0 : BTree StP := BL []
theorem s22_I0 : LevelNT true s22_T 0 s22_D0 := levelEmpty
noncomputable def s22_G1x0:=[([w180,w0],[1,2]),([w1,w173],[1,3,2])]
noncomputable def s22_D1:=(BL s22_G1x0)
theorem s22_C1x0 : K true s22_T s22_t 0 s22_D0 s22_G1x0 = true := rfl
theorem s22_I1 : LevelNT true s22_T 1 s22_D1 := (LL s22_B s22_W s22_I0 s22_C1x0)
noncomputable def s22_G2x0:=[([w1,w58,w0],[1,2,3,4,6,0]),([w84,w1,w0],[1,5,3]),([w1,w52,w0],[3,4,1]),([w98,w1,w0],[3,4,7,2,0])]
noncomputable def s22_D2:=(BL s22_G2x0)
set_option maxHeartbeats 0 in theorem s22_C2x0 : K true s22_T s22_t 1 s22_D1 s22_G2x0 = true := rfl
theorem s22_I2 : LevelNT true s22_T 2 s22_D2 := (LL s22_B s22_W s22_I1 s22_C2x0)
noncomputable def s22_G3x0:=[([w1,w4,w0],[1,2,4,6,8,5,0])]
noncomputable def s22_D3:=(BL s22_G3x0)
theorem s22_C3x0 : K true s22_T s22_t 2 s22_D2 s22_G3x0 = true := rfl
theorem s22_I3 : LevelNT true s22_T 3 s22_D3 := (LL s22_B s22_W s22_I2 s22_C3x0)
theorem s22_L : LowN true s22_R s22_T 4 := lowSearchT s22_B s22_I3 63 (rfl)
def s23_T : Nat := 0x7a807a807a807a807a807a807a807a8
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0x33333333333333333333333333333333,4,[0,3,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[3,0,1])]
theorem s23_Y : ∀ s ∈ s23_Z, SliceN true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s23_B s3_B s3_L rfl,mkSlice (w:=2) s23_B s22_B s22_L rfl,mkSlice (w:=0) s23_B s16_B s16_L rfl,mkSlice (w:=0) s23_B s4_B s4_L rfl,by simp⟩
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s23_t : Tabs := (4,6,s23_C.map (mkCut true s23_Z),(RN (RN (RN (RL (5,4)) (RL (5,1))) (RL (10,11))) (RN (RN (RL (8,0)) (RL (8,12))) (RL (3,1)))),RE)
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s23_D4 : BTree StP := BL []
theorem s23_I4 : LevelNT true s23_T 4 s23_D4 := levelEmpty
noncomputable def s23_G5x0:=[([w1,w4,w0,w2],[1,3,2,8,5,6,7,10,4,9])]
noncomputable def s23_D5:=(BL s23_G5x0)
theorem s23_C5x0 : K true s23_T s23_t 4 s23_D4 s23_G5x0 = true := rfl
theorem s23_I5 : LevelNT true s23_T 5 s23_D5 := (LL s23_B s23_W s23_I4 s23_C5x0)
theorem s23_L : LowN true s23_R s23_T 6 := lowSearchT s23_B s23_I5 5 (rfl)
def s24_T : Nat := 0x2a802a802a802a802a802a802a802a8
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s24_Y : ∀ s ∈ s24_Z, SliceN true s24_R s24_T s := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s24_B s3_B s3_L rfl,by simp⟩
def s24_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s24_t : Tabs := (1,0,s24_C.map (mkCut true s24_Z),RE,RE)
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGoodT s24_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s24_D3 : BTree StP := BL []
theorem s24_I3 : LevelNT true s24_T 3 s24_D3 := levelEmpty
noncomputable def s24_G4x0:=[([w1,w4,w0,w2],[1])]
noncomputable def s24_D4:=(BL s24_G4x0)
theorem s24_C4x0 : K true s24_T s24_t 3 s24_D3 s24_G4x0 = true := rfl
theorem s24_I4 : LevelNT true s24_T 4 s24_D4 := (LL s24_B s24_W s24_I3 s24_C4x0)
theorem s24_L : LowN true s24_R s24_T 5 := lowSearchT s24_B s24_I4 5 (rfl)
def s25_T : Nat := 0x3560356035603560356035603560356
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s25_Y : ∀ s ∈ s25_Z, SliceN true s25_R s25_T s := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s25_B s3_B s3_L rfl,by simp⟩
def s25_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s25_t : Tabs := (1,0,s25_C.map (mkCut true s25_Z),RE,RE)
theorem s25_W : TabsP true s25_R s25_T s25_t := ⟨cutsGoodT s25_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s25_D3 : BTree StP := BL []
theorem s25_I3 : LevelNT true s25_T 3 s25_D3 := levelEmpty
noncomputable def s25_G4x0:=[([w1,w4,w0,w2],[1])]
noncomputable def s25_D4:=(BL s25_G4x0)
theorem s25_C4x0 : K true s25_T s25_t 3 s25_D3 s25_G4x0 = true := rfl
theorem s25_I4 : LevelNT true s25_T 4 s25_D4 := (LL s25_B s25_W s25_I3 s25_C4x0)
theorem s25_L : LowN true s25_R s25_T 5 := lowSearchT s25_B s25_I4 5 (rfl)
def s26_T : Nat := 0xa226c000a226c000a226c000a226c
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,1,17)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,7,[0,1,4,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,7,[0,1,4,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0,3,1,4]),(0xffff0000ffff0000ffff0000ffff,6,[0,2,3,1]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,4,[1,4,3]),(0x33333333333333333333333333333333,5,[0,2,3,4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1,2,3,4]),(0x22222222222222222222222222222222,4,[2,3,4]),(0xaaaa0000aaaa0000aaaa0000aaaa,4,[2,3,1]),(0xaa00aa00aa00aa00aa00aa00aa00aa,4,[1,4,2])]
theorem s26_Y : ∀ s ∈ s26_Z, SliceN true s26_R s26_T s := by
  unfold s26_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s26_B s6_B s6_L rfl,mkSlice (w:=0) s26_B s17_B s17_L rfl,mkSlice (w:=4) s26_B s21_B s21_L rfl,mkSlice (w:=0) s26_B s23_B s23_L rfl,mkSlice (w:=1) s26_B s3_B s3_L rfl,mkSlice (w:=0) s26_B s24_B s24_L rfl,mkSlice (w:=1) s26_B s25_B s25_L rfl,mkSlice (w:=1) s26_B s3_B s3_L rfl,mkSlice (w:=1) s26_B s3_B s3_L rfl,mkSlice (w:=1) s26_B s3_B s3_L rfl,by simp⟩
def s26_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (1,[(0,0,1)]))) (RN (RL (0,[(1,1,2),(3,4,0)])) (RL (0,[(2,0,3),(1,0,2),(1,1,2)])))) (RN (RN (RL (1,[(1,1,2),(0,0,1)])) (RL (0,[]))) (RL (0,[(2,1,2),(2,0,3)])))) (RN (RN (RN (RL (4,[])) (RL (3,[(3,0,3)]))) (RN (RL (0,[(0,0,1),(1,4,2)])) (RL (0,[(2,0,2),(2,0,3)])))) (RN (RN (RL (1,[(1,1,2)])) (RL (1,[(3,0,1)]))) (RL (1,[(2,0,2)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (1,[(1,1,2),(2,1,2)]))) (RN (RL (0,[(2,1,2)])) (RL (6,[])))) (RN (RN (RL (2,[(1,2,3)])) (RL (1,[(1,1,2),(2,0,1)]))) (RL (0,[(1,0,2),(1,1,2),(0,0,5)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(1,0,1),(2,4,3)]))) (RL (1,[(2,0,2),(2,1,2)]))) (RN (RN (RL (0,[(1,1,2),(2,0,3)])) (RL (0,[(1,1,2),(0,0,1)]))) (RL (0,[(2,0,2),(2,1,2)])))))) (RN (RN (RN (RN (RN (RL (8,[])) (RL (0,[(1,1,2),(2,1,2)]))) (RN (RL (1,[(1,1,2),(3,4,0)])) (RL (2,[(1,0,3),(1,2,3)])))) (RN (RN (RL (1,[(2,1,2)])) (RL (0,[(1,0,1)]))) (RL (0,[(1,0,2),(1,1,2)])))) (RN (RN (RN (RL (5,[])) (RL (1,[(1,0,1),(2,4,3)]))) (RL (1,[(0,0,1),(1,4,2)]))) (RN (RN (RL (0,[(1,1,2)])) (RL (1,[(1,0,1)]))) (RL (0,[(2,0,3),(2,0,2),(2,1,2)]))))) (RN (RN (RN (RN (RL (9,[])) (RL (1,[(2,0,1)]))) (RN (RL (3,[(0,0,3)])) (RL (2,[(2,0,3)])))) (RN (RN (RL (2,[])) (RL (0,[(1,1,2),(2,0,1)]))) (RL (0,[(2,0,2)])))) (RN (RN (RN (RL (4,[(1,0,1)])) (RL (0,[(2,0,1)]))) (RL (0,[(0,0,1),(1,4,2),(1,1,2)]))) (RN (RN (RL (0,[(1,1,2),(0,0,4)])) (RL (0,[(2,0,3)]))) (RL (0,[(0,0,1)])))))))
def s26_t : Tabs := (53,28,s26_C.map (mkCut true s26_Z),(RN (RN (RN (RN (RN (RL (3,7)) (RL (6,20))) (RN (RL (3,11)) (RL (17,1)))) (RN (RN (RL (6,7)) (RL (6,4))) (RL (6,10)))) (RN (RN (RN (RL (6,14)) (RL (19,7))) (RN (RL (9,1)) (RL (5,7)))) (RN (RN (RL (19,11)) (RL (19,18))) (RL (17,21))))) (RN (RN (RN (RN (RL (2,0)) (RL (3,1))) (RN (RL (9,8)) (RL (3,0)))) (RN (RN (RL (17,16)) (RL (2,1))) (RL (2,16)))) (RN (RN (RN (RL (5,4)) (RL (5,21))) (RN (RL (2,18)) (RL (6,22)))) (RN (RN (RL (5,1)) (RL (9,11))) (RL (17,25)))))),RE)
theorem s26_W : TabsP true s26_R s26_T s26_t := ⟨cutsGoodT s26_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s26_D3 : BTree StP := BL []
theorem s26_I3 : LevelNT true s26_T 3 s26_D3 := levelEmpty
noncomputable def s26_G4x0:=[([w168,w49,w0,w2,w13],[1,9,8,11,4,30,3])]
noncomputable def s26_D4:=(BL s26_G4x0)
theorem s26_C4x0 : K true s26_T s26_t 3 s26_D3 s26_G4x0 = true := rfl
theorem s26_I4 : LevelNT true s26_T 4 s26_D4 := (LL s26_B s26_W s26_I3 s26_C4x0)
noncomputable def s26_G5x0:=[([w1,w0,w2,w91,w13],[10,1,9,6,3,8,2,14,29,11,4,52,17,21]),([w33,w49,w0,w2,w3,w13],[1,4,9,14,8,11,29,5,3,17,7,2]),([w69,w49,w4,w0,w2,w3],[1,9,6,5,15,16,4,10,3,14,30,29]),([w78,w61,w20,w2],[29,13,1,30,58,2,4,25,9,24]),([w49,w0,w2,w75,w13],[8,3,9,2,10,1,4,6,30,11,55,21,5,14,78,0]),([w20,w2,w75,w13],[36,13,2,77,11,1,10,8,4,5]),([w69,w49,w0,w2,w3,w13],[1,9,8,11,17,29,6,3,14,7]),([w49,w1,w0,w2,w91,w13],[8,3,9,1,10,2,30,6,4,14,11])]
noncomputable def s26_D5:=(BL s26_G5x0)
set_option maxHeartbeats 0 in theorem s26_C5x0 : K true s26_T s26_t 4 s26_D4 s26_G5x0 = true := rfl
theorem s26_I5 : LevelNT true s26_T 5 s26_D5 := (LL s26_B s26_W s26_I4 s26_C5x0)
noncomputable def s26_G6x0:=[([w61,w1,w0,w2,w13],[29,3,63,5,62,10,1,8,11]),([w161,w1,w4,w2,w3],[29,3,12,30,21,67,4,23,18,9,20,7]),([w49,w1,w4,w0,w2,w3,w13],[8,3,4,1,12,11,30,9,29,5,10,19,7,0]),([w69,w1,w4,w0,w2,w3,w13],[1,9,6,8,11,5,30,3,15,16,4,29,0]),([w1,w4,w0,w2,w91],[29,3,50,49,4,2,1,6,9,8,22,14,0])]
noncomputable def s26_G6x1:=[([w61,w20,w1,w2,w3],[29,13,1,30,16,2,53,15,4,24,14,10,25,20,38,0]),([w78,w61,w1,w0,w2],[30,2,3,15,51,29,59,1,31,0]),([w147,w1,w4,w0,w2],[30,29,3,32,5,6,20,1,9,2,7,27,18,35]),([w153,w1,w4,w0,w3],[29,12,66,30,5,10,1,18,24,13,7,19,32]),([w1,w4,w184,w2,w3],[32,30,34,5,13,12,10,21,18,9,25,7]),([w1,w0,w2,w75,w13],[36,3,2,1,54,6,14,8,11,17,31,0]),([w20,w4,w2,w3,w75],[33,2,13,29,32,6,30,10,7,12,0]),([w162,w1,w4,w2,w3],[33,2,13,29,32,4,6,30,17,7,40]),([w49,w1,w0,w2,w3,w13],[30,3,8,1,14,9,2,44,10,4,17,21,11,5,7,37,39,29,0]),([w69,w1,w0,w2,w3,w13],[1,9,30,8,11,5,46,45,3,6,29,4,2,17,7,0])]
noncomputable def s26_G6x2:=[([w85,w1,w0,w2,w3,w13],[29,1,9,4,17,37,75,6,8,11,48,5,18,10,13,7,65,0]),([w33,w1,w0,w2,w3,w13],[30,3,11,1,14,8,5,2,29,71,72,17,7,34,0]),([w20,w1,w2,w3,w13],[30,13,15,2,43,11,14,8,4,36,10,5,7,39,29,37,0]),([w69,w1,w4,w0,w2,w3],[30,3,11,1,8,5,6,45,46,29,4,19,7,0]),([w49,w1,w4,w0,w2,w3],[30,3,8,12,1,9,2,10,44,29,4,28,5,21,7,35,40,0]),([w1,w4,w0,w2,w3,w91],[29,3,1,10,2,9,6,50,49,8,48,22,4,19,7,0]),([w20,w1,w4,w2,w3,w13],[30,13,15,11,4,43,1,8,5,29,12,36,10,39,7,37]),([w78,w20,w4,w2,w3],[30,6,16,2,13,81,18,12,4,1,33,5,29,80,0])]
noncomputable def s26_D6:=(BN (BN (BL s26_G6x0) (BL s26_G6x1)) (BL s26_G6x2))
set_option maxHeartbeats 0 in theorem s26_C6x0 : K true s26_T s26_t 5 s26_D5 s26_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s26_C6x1 : K true s26_T s26_t 5 s26_D5 s26_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s26_C6x2 : K true s26_T s26_t 5 s26_D5 s26_G6x2 = true := rfl
theorem s26_I6 : LevelNT true s26_T 6 s26_D6 := (LN (LN (LL s26_B s26_W s26_I5 s26_C6x0) (LL s26_B s26_W s26_I5 s26_C6x1)) (LL s26_B s26_W s26_I5 s26_C6x2))
noncomputable def s26_G7x0:=[([w1,w0,w2,w3,w13],[10,42,41,6,3,1,31,11,2,17,8,30,4,7,20,0]),([w1,w4,w0,w2,w3,w13],[4,41,3,42,31,5,11,1,29,8,6,12,19,7,30,0]),([w20,w1,w4,w2,w3],[2,9,12,76,18,20,1,15,13,4,16,33,5,29,30,35,40,0]),([w61,w1,w4,w0,w2,w3],[29,1,9,5,10,31,47,38,12,6,13,15,16,0]),([w78,w1,w4,w0,w2,w3],[30,2,15,3,16,57,56,12,6,1,23,29,31,0]),([w85,w1,w4,w0,w2,w3],[29,1,9,61,60,4,2,6,15,16,5,18,22,10,14,13,31,0]),([w1,w4,w52,w0,w2,w3],[29,3,12,74,30,70,5,22,2,1,19,7,34,31,0]),([w33,w1,w4,w0,w2,w3],[29,12,3,1,64,68,5,2,15,16,26,23,34,79,31,0]),([w98,w1,w4,w0,w2,w3],[32,12,34,3,73,30,5,2,26,4,1,19,7,0]),([w61,w1,w0,w2,w3],[5,38,3,16,47,6,1,15,30,2,29,14,31,0]),([w1,w4,w0,w2,w3,w75],[29,3,33,2,32,31,6,1,19,7,12,35,0])]
noncomputable def s26_D7:=(BL s26_G7x0)
set_option maxHeartbeats 0 in theorem s26_C7x0 : K true s26_T s26_t 6 s26_D6 s26_G7x0 = true := rfl
theorem s26_I7 : LevelNT true s26_T 7 s26_D7 := (LL s26_B s26_W s26_I6 s26_C7x0)
noncomputable def s26_G8x0:=[([w1,w4,w0,w2,w3],[4,35,3,20,16,2,69,12,1,5,15,18,6,31,0])]
noncomputable def s26_D8:=(BL s26_G8x0)
theorem s26_C8x0 : K true s26_T s26_t 7 s26_D7 s26_G8x0 = true := rfl
theorem s26_I8 : LevelNT true s26_T 8 s26_D8 := (LL s26_B s26_W s26_I7 s26_C8x0)
theorem s26_L : LowN true s26_R s26_T 9 := lowSearchT s26_B s26_I8 48 (rfl)
def s27_T : Nat := 0x1efe1efe1efe1efe1efe1efe1efe1efe
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
def s27_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s27_Y : ∀ s ∈ s27_Z, SliceN true s27_R s27_T s := by
  unfold s27_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s27_B s7_B s7_L rfl,by simp⟩
def s27_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s27_t : Tabs := (1,0,s27_C.map (mkCut true s27_Z),RE,RE)
theorem s27_W : TabsP true s27_R s27_T s27_t := ⟨cutsGoodT s27_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s27_D3 : BTree StP := BL []
theorem s27_I3 : LevelNT true s27_T 3 s27_D3 := levelEmpty
noncomputable def s27_G4x0:=[([w1,w4,w0,w2],[1])]
noncomputable def s27_D4:=(BL s27_G4x0)
theorem s27_C4x0 : K true s27_T s27_t 3 s27_D3 s27_G4x0 = true := rfl
theorem s27_I4 : LevelNT true s27_T 4 s27_D4 := (LL s27_B s27_W s27_I3 s27_C4x0)
theorem s27_L : LowN true s27_R s27_T 5 := lowSearchT s27_B s27_I4 5 (rfl)
def s28_T : Nat := 0x3affca803affca803affca803affca8
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,0,16)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
def s28_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,3,4,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0,4,1,3]),(0x55555555555555555555555555555555,6,[3,1,2,4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1,2,4,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,4,1,2]),(0x55005500550055005500550055005500,4,[1,2,4])]
theorem s28_Y : ∀ s ∈ s28_Z, SliceN true s28_R s28_T s := by
  unfold s28_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s28_B s18_B s18_L rfl,mkSlice (w:=0) s28_B s12_B s12_L rfl,mkSlice (w:=0) s28_B s23_B s23_L rfl,mkSlice (w:=1) s28_B s27_B s27_L rfl,mkSlice (w:=0) s28_B s14_B s14_L rfl,mkSlice (w:=8) s28_B s3_B s3_L rfl,by simp⟩
def s28_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (5,[])) (RL (3,[(0,2,3)]))) (RN (RL (0,[(1,0,1)])) (RL (1,[(0,1,3)])))) (RN (RN (RL (2,[])) (RL (0,[]))) (RN (RL (1,[(1,0,3),(0,1,3)])) (RL (0,[(2,1,2)]))))) (RN (RN (RN (RL (4,[])) (RL (2,[(3,0,3)]))) (RN (RL (1,[(1,0,3)])) (RL (0,[(0,1,2)])))) (RN (RN (RL (3,[])) (RL (1,[]))) (RN (RL (0,[(1,0,1),(0,1,2)])) (RL (1,[(3,1,3)]))))))
def s28_t : Tabs := (16,21,s28_C.map (mkCut true s28_Z),(RN (RN (RN (RN (RN (RL (21,20)) (RL (5,9))) (RL (10,2))) (RN (RN (RL (18,20)) (RL (18,22))) (RL (25,26)))) (RN (RN (RN (RL (19,26)) (RL (25,28))) (RL (10,8))) (RN (RL (16,20)) (RL (24,28))))) (RN (RN (RN (RN (RL (3,2)) (RL (24,9))) (RL (16,0))) (RN (RL (18,26)) (RL (3,1)))) (RN (RN (RN (RL (5,1)) (RL (21,28))) (RL (5,4))) (RN (RL (24,26)) (RL (12,8)))))),RE)
theorem s28_W : TabsP true s28_R s28_T s28_t := ⟨cutsGoodT s28_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s28_D4 : BTree StP := BL []
theorem s28_I4 : LevelNT true s28_T 4 s28_D4 := levelEmpty
noncomputable def s28_G5x0:=[([w4,w0,w9,w6,w3],[11,4,21,12,13,10,20,3,2,1,19,30,28,6,18,29,23,31])]
noncomputable def s28_D5:=(BL s28_G5x0)
theorem s28_C5x0 : K true s28_T s28_t 4 s28_D4 s28_G5x0 = true := rfl
theorem s28_I5 : LevelNT true s28_T 5 s28_D5 := (LL s28_B s28_W s28_I4 s28_C5x0)
noncomputable def s28_G6x0:=[([w4,w0,w2,w6,w3],[22,7,10,14,26,27,4,2,13,5,3,1,24,0]),([w1,w4,w0,w9,w2,w3],[22,4,11,2,8,15,35,34,9,1,23,5,6,25,0]),([w29,w1,w4,w0,w2,w3],[22,7,11,2,16,8,1,23,36,37,9,3,6,5,25])]
noncomputable def s28_D6:=(BL s28_G6x0)
set_option maxHeartbeats 0 in theorem s28_C6x0 : K true s28_T s28_t 5 s28_D5 s28_G6x0 = true := rfl
theorem s28_I6 : LevelNT true s28_T 6 s28_D6 := (LL s28_B s28_W s28_I5 s28_C6x0)
noncomputable def s28_G7x0:=[([w1,w4,w0,w2,w3],[12,33,32,9,24,14,4,6,8,1,7,10,22,3,5,17,0])]
noncomputable def s28_D7:=(BL s28_G7x0)
theorem s28_C7x0 : K true s28_T s28_t 6 s28_D6 s28_G7x0 = true := rfl
theorem s28_I7 : LevelNT true s28_T 7 s28_D7 := (LL s28_B s28_W s28_I6 s28_C7x0)
theorem s28_L : LowN true s28_R s28_T 8 := lowSearchT s28_B s28_I7 48 (rfl)
def s29_T : Nat := 0xfaaba000faaba000faaba000faaba
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12),(4,0,16)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
def s29_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,2,3,4])]
theorem s29_Y : ∀ s ∈ s29_Z, SliceN true s29_R s29_T s := by
  unfold s29_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s29_B s11_B s11_L rfl,by simp⟩
def s29_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s29_t : Tabs := (1,0,s29_C.map (mkCut true s29_Z),RE,RE)
theorem s29_W : TabsP true s29_R s29_T s29_t := ⟨cutsGoodT s29_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s29_D5 : BTree StP := BL []
theorem s29_I5 : LevelNT true s29_T 5 s29_D5 := levelEmpty
noncomputable def s29_G6x0:=[([w1,w4,w0,w2,w3],[1])]
noncomputable def s29_D6:=(BL s29_G6x0)
theorem s29_C6x0 : K true s29_T s29_t 5 s29_D5 s29_G6x0 = true := rfl
theorem s29_I6 : LevelNT true s29_T 6 s29_D6 := (LL s29_B s29_W s29_I5 s29_C6x0)
theorem s29_L : LowN true s29_R s29_T 7 := lowSearchT s29_B s29_I6 48 (rfl)
def s30_T : Nat := 0x3aafca803aafca803aafca803aafca8
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
def s30_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,3,2,4])]
theorem s30_Y : ∀ s ∈ s30_Z, SliceN true s30_R s30_T s := by
  unfold s30_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s30_B s9_B s9_L rfl,by simp⟩
def s30_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s30_t : Tabs := (1,0,s30_C.map (mkCut true s30_Z),RE,RE)
theorem s30_W : TabsP true s30_R s30_T s30_t := ⟨cutsGoodT s30_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s30_D5 : BTree StP := BL []
theorem s30_I5 : LevelNT true s30_T 5 s30_D5 := levelEmpty
noncomputable def s30_G6x0:=[([w1,w4,w0,w2,w3],[1])]
noncomputable def s30_D6:=(BL s30_G6x0)
theorem s30_C6x0 : K true s30_T s30_t 5 s30_D5 s30_G6x0 = true := rfl
theorem s30_I6 : LevelNT true s30_T 6 s30_D6 := (LL s30_B s30_W s30_I5 s30_C6x0)
theorem s30_L : LowN true s30_R s30_T 7 := lowSearchT s30_B s30_I6 48 (rfl)
def stop_T : Nat := 0x536fffe053611000536fffe05361100
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,16,20),(3,0,8),(4,1,17),(5,1,33)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x55555555555555555555555555555555,9,[5,3,1,4,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,9,[5,3,1,4,0]),(0xffffffff00000000ffffffff,9,[4,3,2,0,1]),(0x33333333333333333333333333333333,8,[5,2,0,4,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[5,0,3,1,4]),(0xf0f0f0f000000000f0f0f0f00000000,5,[1,3,0,4]),(0xffff000000000000ffff000000000000,5,[0,1,3,2]),(0x55555555000000005555555500000000,5,[1,3,2,4]),(0xcc00cc00cc00cc00cc00cc00cc00cc00,4,[5,0,2,4]),(0x33330000000000003333000000000000,4,[0,2,3]),(0x333300000000000033330000,4,[0,2,3]),(0x3333000033330000333300003333,4,[5,3,2,0]),(0xff00000000000000ff000000000000,4,[0,2,1]),(0xff00ff0000000000ff00ff00000000,5,[0,2,1,4]),(0xff00000000000000ff0000,4,[0,2,1]),(0xcc00cc00cc00cc00cc00cc00cc00cc,4,[5,0,2,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,7,[5,0,2,4,1])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s15_B s15_L rfl,mkSlice (w:=0) stop_B s20_B s20_L rfl,mkSlice (w:=0) stop_B s26_B s26_L rfl,mkSlice (w:=0) stop_B s28_B s28_L rfl,mkSlice (w:=4) stop_B s29_B s29_L rfl,mkSlice (w:=32) stop_B s27_B s27_L rfl,mkSlice (w:=48) stop_B s25_B s25_L rfl,mkSlice (w:=32) stop_B s27_B s27_L rfl,mkSlice (w:=10) stop_B s19_B s19_L rfl,mkSlice (w:=48) stop_B s3_B s3_L rfl,mkSlice (w:=16) stop_B s3_B s3_L rfl,mkSlice (w:=0) stop_B s14_B s14_L rfl,mkSlice (w:=48) stop_B s3_B s3_L rfl,mkSlice (w:=32) stop_B s27_B s27_L rfl,mkSlice (w:=16) stop_B s3_B s3_L rfl,mkSlice (w:=2) stop_B s19_B s19_L rfl,mkSlice (w:=0) stop_B s30_B s30_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (14,[])) (RL (0,[(3,2,3),(0,1,3)]))) (RN (RL (0,[(1,0,3),(0,1,5),(1,2,6)])) (RL (2,[(1,1,4),(1,0,4)])))) (RN (RN (RL (1,[(1,1,2),(2,1,2),(1,0,3)])) (RL (0,[(1,0,3),(0,1,5)]))) (RN (RL (0,[(1,1,2),(0,3,5),(1,2,6)])) (RL (0,[(1,2,3),(1,0,3)]))))) (RN (RN (RN (RL (4,[])) (RL (0,[(2,1,3),(1,5,4),(1,0,3)]))) (RN (RL (1,[(3,2,3),(1,5,0)])) (RL (0,[(1,1,2),(0,3,5),(1,0,3),(1,2,7)])))) (RN (RN (RL (2,[(0,0,1)])) (RL (0,[(3,1,3),(1,5,0),(3,2,5)]))) (RN (RL (1,[(0,1,3),(1,5,0)])) (RL (0,[(1,1,2),(1,0,3),(3,1,6)])))))) (RN (RN (RN (RN (RL (9,[])) (RL (1,[(1,1,2),(2,1,2),(0,3,5)]))) (RN (RL (1,[(1,1,2),(3,1,3),(1,6,0)])) (RL (0,[(1,1,2),(0,3,5),(1,1,3),(2,7,2)])))) (RN (RN (RL (1,[(1,1,2),(0,3,5)])) (RL (1,[(2,1,3)]))) (RN (RL (0,[(1,1,2),(1,1,3),(2,6,2)])) (RL (0,[(3,2,3),(1,5,1)]))))) (RN (RN (RN (RL (2,[(1,1,4),(0,0,5),(1,4,6)])) (RL (0,[(1,0,3),(1,2,5),(3,4,6)]))) (RN (RL (0,[(1,1,2),(1,0,3),(3,4,6)])) (RL (2,[(1,1,4),(0,0,5),(2,0,5)])))) (RN (RN (RL (1,[(0,1,3),(1,5,2),(1,0,3)])) (RL (0,[(1,1,2),(0,1,3),(1,6,0)]))) (RN (RL (0,[(1,1,3),(2,5,2)])) (RL (0,[(1,1,2),(1,2,3),(0,3,5),(1,0,7)]))))))) (RN (RN (RN (RN (RN (RL (8,[])) (RL (1,[(1,0,3),(3,2,3)]))) (RN (RL (0,[(1,1,2),(1,1,3)])) (RL (2,[(1,1,4),(0,0,1),(1,6,4)])))) (RN (RN (RL (0,[(1,1,2),(2,3,5)])) (RL (0,[(2,1,3),(1,5,4)]))) (RN (RL (0,[(1,1,2),(0,3,5),(2,3,5)])) (RL (1,[(2,1,2),(3,1,3)]))))) (RN (RN (RN (RL (4,[(1,2,3),(1,0,4)])) (RL (0,[(1,0,3)]))) (RN (RL (0,[(2,1,2),(2,3,5),(1,0,6)])) (RL (1,[(1,1,2),(1,0,3),(1,2,6)])))) (RN (RN (RL (0,[(1,1,2),(1,0,3)])) (RL (1,[(1,1,2),(2,1,2),(1,6,3)]))) (RN (RL (0,[(0,1,3),(1,0,3)])) (RL (1,[(2,1,2),(1,3,5)])))))) (RN (RN (RN (RN (RL (5,[])) (RL (0,[(0,1,3),(1,5,2),(2,3,6)]))) (RN (RL (0,[(1,1,2),(1,1,3),(0,3,5)])) (RL (1,[(1,1,2),(2,3,5),(1,2,6)])))) (RN (RN (RL (4,[(1,2,3)])) (RL (0,[(2,1,3),(1,5,2)]))) (RN (RL (1,[(1,1,2),(0,3,5),(1,0,3),(3,6,7)])) (RL (1,[(3,2,3),(1,5,0),(3,1,5)]))))) (RN (RN (RN (RL (0,[(1,1,2),(0,3,5),(1,0,6)])) (RL (0,[(1,0,3),(3,4,5)]))) (RN (RL (1,[(1,1,2),(1,2,3)])) (RL (0,[(1,2,3)])))) (RN (RN (RL (2,[(3,0,1)])) (RL (0,[]))) (RN (RL (1,[(1,0,3),(1,1,3)])) (RL (0,[(2,1,2),(1,1,3)])))))))) (RN (RN (RN (RN (RN (RN (RL (11,[])) (RL (0,[(3,2,3),(3,1,3)]))) (RN (RL (1,[(1,1,2),(3,3,5)])) (RL (0,[(1,1,2),(1,2,3),(1,0,3)])))) (RN (RN (RL (1,[(1,1,2),(2,3,5),(1,0,6)])) (RL (1,[(1,0,3),(0,1,5)]))) (RN (RL (0,[(1,1,2),(0,3,5),(1,2,6),(1,0,3)])) (RL (2,[(1,0,4)]))))) (RN (RN (RN (RL (2,[(1,1,4),(0,0,5)])) (RL (0,[(1,0,3),(3,1,3)]))) (RN (RL (0,[(1,1,2),(1,0,3),(0,5,6)])) (RL (3,[(0,3,4),(1,5,0)])))) (RN (RN (RL (0,[(0,1,3),(1,5,2)])) (RL (0,[(1,0,3),(3,1,5)]))) (RN (RL (0,[(0,1,3),(1,1,3)])) (RL (0,[(1,1,2),(1,2,3),(2,3,5)])))))) (RN (RN (RN (RN (RL (3,[(2,3,4)])) (RL (0,[(0,1,3),(1,5,2),(1,1,3)]))) (RN (RL (0,[(1,1,2),(3,1,3)])) (RL (1,[(1,1,2),(3,1,3),(1,6,2)])))) (RN (RN (RL (0,[(1,1,2),(0,3,5)])) (RL (0,[(1,0,3),(2,1,3)]))) (RN (RL (0,[(1,1,2),(3,3,5),(1,4,6)])) (RL (1,[(3,2,3),(3,1,5)]))))) (RN (RN (RN (RL (1,[(1,1,2),(0,3,5),(1,0,3)])) (RL (0,[(1,1,2),(2,1,2),(1,6,3)]))) (RN (RL (1,[(1,1,2),(1,3,5)])) (RL (1,[(3,2,3)])))) (RN (RN (RL (0,[(3,2,3),(1,5,0)])) (RL (0,[(1,1,2),(0,1,3),(1,0,3)]))) (RN (RL (0,[(1,1,3),(3,1,3)])) (RL (0,[(2,1,2),(1,0,3),(3,2,6)]))))))) (RN (RN (RN (RN (RN (RL (12,[])) (RL (0,[(0,1,3)]))) (RN (RL (1,[(1,1,2),(3,1,3)])) (RL (0,[(1,1,2),(3,1,3),(3,3,5)])))) (RN (RN (RL (0,[(1,1,2),(3,3,5),(1,0,3)])) (RL (2,[(3,0,1),(1,5,2)]))) (RN (RL (0,[(1,1,2),(0,3,5),(1,3,5),(3,6,7)])) (RL (0,[(3,2,3),(0,1,3),(1,6,2)]))))) (RN (RN (RN (RL (1,[(2,1,2),(1,1,2),(0,6,3),(1,0,3)])) (RL (0,[(1,0,3),(1,2,5)]))) (RN (RL (1,[(2,1,2),(1,0,3)])) (RL (0,[(1,1,2),(1,0,3),(1,2,6),(0,5,7)])))) (RN (RN (RL (0,[(0,1,3),(1,5,2),(1,0,3)])) (RL (0,[(1,1,2),(0,1,3)]))) (RN (RL (0,[(1,1,2),(0,3,5),(1,0,3),(2,1,2)])) (RL (2,[(2,0,4)])))))) (RN (RN (RN (RN (RL (3,[(0,3,4),(1,0,3)])) (RL (0,[(1,1,2),(2,1,2),(2,3,5)]))) (RN (RL (1,[(1,1,2),(1,1,3)])) (RL (2,[(1,1,4),(0,0,5),(1,0,4),(3,6,7)])))) (RN (RN (RL (1,[(1,1,2),(1,2,3),(0,3,5)])) (RL (0,[(3,1,3),(3,2,5)]))) (RN (RL (2,[(1,1,4),(2,1,4),(1,6,0),(0,0,5)])) (RL (0,[(1,1,2),(0,1,3),(1,6,2)]))))) (RN (RN (RN (RL (0,[(1,1,2),(2,3,5),(1,0,6)])) (RL (0,[(1,0,3),(0,1,5),(1,2,6),(0,3,7)]))) (RN (RL (2,[(1,1,4)])) (RL (1,[(1,2,3)])))) (RN (RN (RL (1,[(1,1,2),(3,3,5),(1,0,3)])) (RL (0,[(1,1,2),(2,1,3),(1,6,4)]))) (RN (RL (0,[(1,1,2),(1,0,3),(2,1,2)])) (RL (0,[(2,1,2),(3,1,3)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RL (10,[])) (RL (1,[(3,2,3),(0,1,3)]))) (RN (RL (0,[(1,1,2),(3,3,5),(2,3,5)])) (RL (1,[(1,1,2),(1,2,3),(1,0,3)])))) (RN (RN (RL (2,[(1,1,4),(1,0,4),(0,0,5)])) (RL (0,[(1,1,2),(2,1,2)]))) (RN (RL (1,[(1,1,2),(0,3,5),(1,2,6)])) (RL (1,[(1,0,3),(1,2,3)]))))) (RN (RN (RN (RL (2,[])) (RL (0,[(1,0,3),(3,2,5)]))) (RN (RL (0,[(1,1,2),(1,0,3),(3,5,6)])) (RL (1,[(1,1,2),(0,1,3),(1,6,2)])))) (RN (RN (RL (2,[(2,1,4)])) (RL (1,[(3,1,3),(1,5,0),(3,2,5)]))) (RN (RL (0,[(1,1,2),(0,3,5),(2,1,2)])) (RL (1,[(1,1,2),(1,2,3),(2,3,5)])))))) (RN (RN (RN (RN (RL (3,[])) (RL (1,[(1,1,2),(2,1,2),(2,3,5)]))) (RN (RL (0,[(2,1,2)])) (RL (0,[(1,1,2),(3,1,3),(1,6,2)])))) (RN (RN (RL (1,[(1,1,2),(2,3,5)])) (RL (0,[(3,1,3),(2,1,3)]))) (RN (RL (0,[(1,1,2),(0,3,5),(1,0,3),(3,4,7)])) (RL (0,[(3,2,3),(3,1,5)]))))) (RN (RN (RN (RL (1,[(1,1,2),(1,0,3)])) (RL (2,[(3,0,4)]))) (RN (RL (0,[(1,1,2),(3,1,3),(0,3,5)])) (RL (0,[(1,1,2),(0,3,5),(3,1,3),(1,7,2)])))) (RN (RN (RL (2,[(0,0,1),(1,5,4)])) (RL (1,[(1,1,2),(0,1,3),(1,6,0)]))) (RN (RL (1,[(1,1,3),(2,5,2)])) (RL (0,[(1,1,2),(1,2,3),(0,3,5),(2,6,7)]))))))) (RN (RN (RN (RN (RN (RL (16,[])) (RL (2,[(0,0,4)]))) (RN (RL (2,[(1,1,4),(2,0,1)])) (RL (0,[(1,1,2),(0,1,3),(1,6,2),(1,0,3)])))) (RN (RN (RL (0,[(1,1,2),(1,3,5)])) (RL (1,[(1,1,2),(2,1,2)]))) (RN (RL (0,[(1,1,2),(0,3,5),(1,3,5)])) (RL (0,[(3,2,3),(0,1,5)]))))) (RN (RN (RN (RL (3,[(1,0,3)])) (RL (1,[(1,0,3)]))) (RN (RL (0,[(2,1,2),(1,0,3)])) (RL (0,[(1,1,2),(1,0,3),(1,2,6),(0,5,6)])))) (RN (RN (RL (1,[(1,1,2),(1,0,3),(2,3,5)])) (RL (1,[(1,1,2),(2,1,3)]))) (RN (RL (1,[(0,1,3),(1,0,3)])) (RL (0,[(1,1,2),(1,2,3),(3,3,5)])))))) (RN (RN (RN (RN (RL (3,[(0,3,4)])) (RL (1,[(0,1,3),(1,5,2),(2,3,6)]))) (RN (RL (0,[(2,1,2),(1,3,5)])) (RL (5,[(1,0,1),(0,3,4)])))) (RN (RN (RL (0,[(1,1,2),(1,2,3),(0,3,5)])) (RL (0,[(3,1,3),(1,5,2)]))) (RN (RL (0,[(1,1,2)])) (RL (1,[(2,1,2),(2,3,5)]))))) (RN (RN (RN (RL (0,[(1,1,2),(0,3,5),(1,0,3)])) (RL (4,[(1,0,4)]))) (RN (RL (6,[(1,1,2)])) (RL (0,[(1,2,3),(3,2,3)])))) (RN (RN (RL (0,[(3,1,3),(1,5,0)])) (RL (0,[(1,1,2),(2,1,3)]))) (RN (RL (0,[(2,1,3)])) (RL (1,[(2,1,2),(1,1,3)])))))))) (RN (RN (RN (RN (RN (RN (RL (15,[])) (RL (0,[(1,0,3),(3,2,3)]))) (RN (RL (1,[(1,0,3),(0,1,5),(1,2,6)])) (RL (0,[(1,1,2),(1,2,3),(0,5,6)])))) (RN (RN (RL (2,[(2,0,1)])) (RL (0,[(3,1,3)]))) (RN (RL (0,[(1,1,2),(0,3,5),(2,3,5),(1,0,7)])) (RL (0,[(3,2,3)]))))) (RN (RN (RN (RL (2,[(1,1,4),(2,0,5)])) (RL (1,[(1,0,3),(3,1,3)]))) (RN (RL (0,[(2,1,2),(3,5,3)])) (RL (0,[(1,1,2),(1,0,3),(1,2,6)])))) (RN (RN (RL (1,[(0,1,3),(1,5,2)])) (RL (1,[(3,1,3)]))) (RN (RL (0,[(0,1,3),(1,1,3),(3,5,6)])) (RL (1,[(1,1,2),(1,2,3),(3,3,5)])))))) (RN (RN (RN (RN (RL (6,[])) (RL (0,[(0,1,3),(1,5,2),(1,1,3),(3,6,7)]))) (RN (RL (1,[(2,1,2)])) (RL (0,[(1,1,2),(2,3,5),(1,2,6)])))) (RN (RN (RL (0,[(1,1,2),(3,1,3),(1,6,0)])) (RL (1,[(1,0,3),(2,1,3)]))) (RN (RL (0,[(1,1,2),(0,3,5),(1,0,3),(3,6,7)])) (RL (0,[(3,2,3),(1,5,0),(3,1,5)]))))) (RN (RN (RN (RL (7,[])) (RL (1,[(1,0,3),(3,2,5)]))) (RN (RL (0,[(1,1,2),(1,2,3)])) (RL (0,[(2,1,2),(3,1,3),(1,6,0)])))) (RN (RN (RL (2,[(1,0,1)])) (RL (0,[(1,1,2),(0,3,5),(1,2,6),(1,0,6)]))) (RN (RL (0,[(1,1,3),(1,0,3)])) (RL (0,[(2,1,2),(1,0,3),(3,4,6)]))))))) (RN (RN (RN (RN (RN (RL (13,[])) (RL (1,[(0,1,3)]))) (RN (RL (0,[(1,1,2),(3,1,3),(1,6,0),(0,3,5)])) (RL (0,[(1,1,2),(3,1,3),(1,0,3)])))) (RN (RN (RL (0,[(1,1,2),(3,3,5)])) (RL (0,[(1,1,2),(2,1,2),(1,6,3),(0,3,5)]))) (RN (RL (1,[(1,1,2),(1,1,3),(2,6,2)])) (RL (1,[(3,2,3),(0,1,5)]))))) (RN (RN (RN (RL (2,[(1,1,4),(2,1,4)])) (RL (0,[(1,0,3),(1,1,5)]))) (RN (RL (5,[(1,0,1)])) (RL (2,[(1,1,4),(3,0,4)])))) (RN (RN (RL (0,[(1,1,2),(1,0,3),(2,3,5)])) (RL (1,[(1,1,2),(0,1,3)]))) (RN (RL (1,[(1,1,3)])) (RL (0,[(1,1,2),(1,2,3),(0,3,5),(1,0,3)])))))) (RN (RN (RN (RN (RL (1,[])) (RL (2,[(1,1,4),(1,0,1),(2,6,4)]))) (RN (RL (2,[(1,1,4),(0,0,1)])) (RL (0,[(1,1,2),(0,3,5),(1,0,3),(1,2,7),(3,6,8)])))) (RN (RN (RL (0,[(1,1,3)])) (RL (1,[(3,1,3),(3,2,5)]))) (RN (RL (0,[(0,1,3),(1,5,0)])) (RL (0,[(1,1,2),(1,0,3),(0,1,6)]))))) (RN (RN (RN (RL (1,[(1,1,2),(0,3,5),(1,0,6)])) (RL (2,[(2,0,2)]))) (RN (RL (1,[(1,1,2)])) (RL (0,[(1,2,3),(2,5,1)])))) (RN (RN (RL (1,[(3,1,3),(1,5,0)])) (RL (1,[(1,1,2),(0,3,5),(1,2,6),(1,0,3)]))) (RL (1,[(1,0,3),(3,1,5)])))))))))
def stop_t : Tabs := (255,69,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (18,19)) (RL (18,32))) (RL (12,22))) (RN (RL (34,10)) (RL (20,28)))) (RN (RN (RL (24,28)) (RL (38,14))) (RN (RL (34,2)) (RL (17,3))))) (RN (RN (RN (RN (RL (18,22)) (RL (8,2))) (RL (35,9))) (RN (RL (18,10)) (RL (38,6)))) (RN (RN (RL (20,16)) (RL (17,19))) (RN (RL (20,22)) (RL (49,51)))))) (RN (RN (RN (RN (RN (RL (8,9)) (RL (33,3))) (RL (20,4))) (RN (RL (35,27)) (RL (40,32)))) (RN (RN (RL (33,1)) (RL (45,13))) (RN (RL (8,16)) (RL (18,0))))) (RN (RN (RN (RL (8,0)) (RL (18,16))) (RN (RL (12,6)) (RL (36,60)))) (RN (RN (RL (12,28)) (RL (26,10))) (RN (RL (41,51)) (RL (34,16))))))) (RN (RN (RN (RN (RN (RN (RL (8,10)) (RL (43,25))) (RL (12,14))) (RN (RL (12,4)) (RL (21,13)))) (RN (RN (RL (12,9)) (RL (38,30))) (RN (RL (41,25)) (RL (40,0))))) (RN (RN (RN (RL (36,32)) (RL (46,54))) (RN (RL (41,9)) (RL (43,27)))) (RN (RN (RL (36,4)) (RL (24,25))) (RN (RL (24,16)) (RL (24,10)))))) (RN (RN (RN (RN (RN (RL (33,32)) (RL (34,0))) (RL (43,51))) (RN (RL (34,32)) (RL (41,57)))) (RN (RN (RL (12,13)) (RL (38,22))) (RN (RL (12,10)) (RL (38,54))))) (RN (RN (RN (RL (17,1)) (RL (24,0))) (RN (RL (18,2)) (RL (17,25)))) (RN (RN (RL (35,19)) (RL (49,19))) (RN (RL (17,16)) (RL (17,11)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D3 : BTree StP := BL []
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := levelEmpty
noncomputable def stop_G4x0:=[([w34,w42,w1,w18,w7],[5,3,13,4,70,1])]
noncomputable def stop_D4:=(BL stop_G4x0)
theorem stop_C4x0 : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LL stop_B stop_W stop_I3 stop_C4x0)
noncomputable def stop_G5x0:=[([w34,w42,w1,w4,w12,w7],[5,3,13,4,2,1,71,70,0]),([w34,w1,w0,w18,w7,w10],[3,5,4,13,21,70,1,10,7,72,0]),([w1,w0,w12,w193,w54,w10],[3,13,1,5,8,70,4,10,14,21,74]),([w116,w1,w0,w7,w10],[3,2,5,33,7,4,13,17,70,12,277,23,18,276]),([w34,w42,w1,w4,w2,w12],[5,3,2,1,71,4,9,72,70]),([w150,w1,w0,w50,w7,w3],[3,13,2,5,70,4,37,6,7,10,1]),([w34,w1,w0,w2,w12,w54],[3,5,13,1,70,4,9,10,21,71,74,72]),([w42,w1,w12,w18,w7,w10],[3,1,5,13,7,70,2,8,4,0]),([w34,w1,w176,w0,w12,w7],[3,5,4,13,2,70,1,10,23,33,71]),([w34,w15,w1,w0,w12,w7],[3,5,2,13,4,70,1,37,23,33,7,10]),([w34,w1,w0,w12,w7,w77],[3,5,4,13,7,70,1,10,2,23,33,72]),([w116,w1,w0,w12,w7,w10],[3,13,4,5,17,2,70,1,10,41,33,7])]
noncomputable def stop_D5:=(BL stop_G5x0)
set_option maxHeartbeats 0 in theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LL stop_B stop_W stop_I4 stop_C5x0)
noncomputable def stop_G6x0:=[([w1,w0,w50,w54,w7,w3,w10],[3,13,1,31,5,70,7,2,10,4,6,11,14,94,73]),([w1,w4,w0,w12,w7,w60],[3,13,8,73,38,72,14,4,21,12,7,5,169,76,1,2,18]),([w1,w4,w0,w12,w7,w51],[78,3,5,8,13,74,38,36,12,7,14,1,141,4,18,21,72,70]),([w151,w1,w0,w18,w3,w8],[70,73,3,13,27,209,76,12,72,18,7,19]),([w1,w4,w0,w2,w12,w51],[70,3,9,72,74,15,8,12,14,141,1,82]),([w1,w4,w0,w2,w12,w60],[76,3,5,72,74,15,8,12,14,169,1,82])]
noncomputable def stop_G6x1:=[([w1,w0,w12,w7,w13,w55],[76,3,13,7,5,72,318,12,4,19,18,11,42,14,31,73,70]),([w1,w0,w12,w7,w13,w10],[70,3,13,7,5,72,11,317,12,4,19,18,14,42,31,21,73]),([w56,w1,w4,w0,w2,w50,w3],[3,5,1,6,7,2,70,11,71,4,10,9,73]),([w1,w0,w18,w7,w3,w10],[70,3,13,23,7,72,5,11,12,4,14,18,267,1,2,8,73]),([w1,w0,w18,w7,w3,w55],[76,3,13,23,7,8,5,11,257,72,12,4,18,1,2,14,73,77]),([w1,w0,w50,w7,w3,w77],[70,3,6,7,17,5,283,31,2,12,1,4,41,18,23,42,37,11,8,103,0]),([w1,w0,w54,w7,w3,w10],[70,3,6,2,7,5,11,284,31,12,1,4,23,18,14,42,94,73]),([w56,w1,w4,w0,w50,w7,w3],[3,5,19,6,1,4,2,71,11,10,31,7,77,73]),([w80,w1,w4,w0,w50,w7,w3],[3,9,11,2,6,1,70,7,71,10,4,28,74])]
noncomputable def stop_G6x2:=[([w34,w1,w4,w0,w2,w12,w7],[3,5,13,8,1,2,4,24,70,9,72,74,10,21,0]),([w34,w1,w4,w0,w12,w7,w10],[3,5,2,13,4,7,1,71,10,70,72,178,0]),([w115,w1,w0,w2,w12,w7,w8],[13,3,22,9,8,2,4,76,1,10,33,17,72,70,73]),([w1,w0,w2,w12,w18,w10],[70,3,9,72,34,8,168,12,1,18,14,7,44,16,2,36,24,74]),([w42,w1,w4,w2,w12,w7,w10],[3,1,5,13,14,70,43,9,4,2,8,71,15]),([w1,w4,w0,w109,w12,w7,w10],[1,9,2,12,13,8,71,46,4,28,70,14,21,94,74,73]),([w1,w0,w2,w12,w54,w10],[70,3,9,2,13,1,18,8,16,44,12,14,34,228,7,31,24,74,94,0]),([w1,w4,w0,w2,w12,w54,w10],[1,12,5,8,13,71,9,70,14,74,24,94]),([w34,w1,w4,w0,w2,w12,w10],[3,5,2,7,1,13,70,4,71,10,9,178,0]),([w115,w1,w0,w12,w7,w8],[3,5,11,2,7,13,17,31,33,8,32,76,64,12,14,23,1,18,319,72]),([w1,w0,w12,w18,w7,w10],[3,13,8,5,1,7,23,14,72,12,4,70,168,18,261,73,21,0]),([w1,w0,w12,w7,w10,w77],[3,13,70,7,5,278,31,17,2,12,4,42,18,41,23,1,21,103,94,72,0])]
noncomputable def stop_G6x3:=[([w79,w1,w4,w0,w7,w8],[71,1,5,38,11,13,12,73,8,4,27,50,78,172,70]),([w79,w1,w4,w0,w2,w8],[70,3,5,74,8,13,76,172,12,71,1,86,73]),([w1,w59,w0,w12,w7,w8],[70,4,13,72,12,5,38,7,76,18,287,1,33,21,73,79])]
noncomputable def stop_G6x4:=[([w42,w1,w4,w12,w7,w10],[3,1,13,2,5,71,7,42,175,4,41,14,275,8,15,70,92,0]),([w56,w1,w4,w0,w12,w7,w10],[3,5,13,4,2,1,17,70,8,10,37,41,21,7,71,77]),([w80,w1,w4,w0,w12,w7,w10],[3,9,2,1,13,7,70,10,4,28,22,43,15,71,73]),([w15,w1,w0,w12,w7,w10],[70,3,13,5,188,23,14,92,1,4,31,37,10,21,73,84,0]),([w1,w0,w2,w12,w18,w7,w10],[3,9,1,13,8,70,4,74,10,72,14,36,24]),([w79,w1,w4,w0,w2,w12,w8],[1,5,2,3,76,13,74,70,10,73]),([w1,w0,w12,w7,w74,w8],[163,3,13,5,2,33,27,31,50,11,8,12,1,4,23,14,21,37,237,73,180]),([w70,w1,w0,w12,w7,w8],[71,4,5,38,73,13,270,78,2,12,1,21,37,27,50,70]),([w34,w1,w4,w0,w12,w7],[3,5,13,14,2,7,21,4,72,8,51,177,1,12,15,18,73,23,20,71,0]),([w42,w1,w4,w2,w12,w10],[71,3,1,5,20,7,44,2,13,175,9,51,70,8,15,82,92,0]),([w56,w1,w4,w0,w2,w12,w10],[3,5,1,2,13,22,70,4,9,71,8,10,43,15,73]),([w34,w1,w4,w0,w2,w12],[72,5,1,14,7,2,8,12,24,20,15,51,177,9,13,18,4,34,74])]
noncomputable def stop_G6x5:=[([w79,w1,w4,w0,w12,w7,w8],[1,5,13,4,78,73,3,71,10,72,70])]
noncomputable def stop_D6:=(BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BN (BL stop_G6x2) (BL stop_G6x3)) (BN (BL stop_G6x4) (BL stop_G6x5))))
set_option maxHeartbeats 0 in theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x1 : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x2 : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x3 : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x4 : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
theorem stop_C6x5 : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x2) (LL stop_B stop_W stop_I5 stop_C6x3)) (LN (LL stop_B stop_W stop_I5 stop_C6x4) (LL stop_B stop_W stop_I5 stop_C6x5))))
noncomputable def stop_G7x0:=[([w1,w0,w7,w3,w10,w77],[70,3,7,282,281,6,4,5,41,23,10,31,21,285,0]),([w15,w1,w0,w7,w3,w10],[70,3,102,196,23,14,6,19,4,5,17,31,37,10,20,8,0]),([w14,w1,w4,w0,w7,w3,w51],[70,74,3,7,2,9,15,12,11,113,18,72,4,14,19,77,71]),([w1,w4,w0,w2,w50,w7,w3,w10],[1,9,12,16,2,6,71,11,4,70,28,14,19,88,73,0]),([w169,w4,w0,w2,w3,w10],[71,12,82,2,77,48,11,97,43,28,9,6,19,8]),([w70,w1,w0,w2,w7,w3,w8],[71,73,4,6,15,20,12,11,174,2,173,16,77,74]),([w21,w1,w0,w2,w18,w3,w8],[71,73,3,72,12,76,74,13,8,2,16,24,300,70]),([w166,w1,w0,w2,w3,w10],[71,3,77,2,97,82,22,1,28,10,9,6,43,19,17,15,81])]
noncomputable def stop_G7x1:=[([w1,w0,w12,w7,w3,w13,w8],[76,3,13,72,5,17,115,116,4,103,10,1,8,80,0]),([w1,w4,w0,w7,w3,w55],[98,19,11,101,76,8,17,12,13,23,5,7,1,4,6,72,88,280]),([w42,w1,w4,w7,w3,w10],[71,3,7,158,2,6,5,4,19,41,14,157,1,90,11,31,35,77,102,0]),([w56,w1,w4,w0,w7,w3,w10],[71,3,5,6,4,19,23,7,151,17,12,18,41,77,11,1,2,31,37,42,21,92,90,84,0]),([w1,w4,w0,w7,w3,w143],[78,1,5,21,18,255,8,17,11,254,4,6,10,19,75]),([w80,w1,w4,w0,w7,w3,w10],[71,3,6,2,18,9,4,16,22,310,70,12,23,43,19,1,44,15,82,92,90,75,0]),([w22,w1,w0,w2,w18,w3,w8],[70,72,210,211,74,2,24,32,13,8,10,76,16,73,71]),([w164,w1,w4,w2,w3,w10],[71,3,7,82,34,77,222,6,1,14,35,81,85])]
noncomputable def stop_G7x2:=[([w1,w4,w0,w2,w3,w55],[78,82,98,8,48,2,3,6,7,1,9,10,28,77,85,86]),([w56,w1,w4,w0,w2,w3,w10],[71,3,5,18,34,4,16,6,22,151,70,12,7,43,11,1,2,44,15,82,90,84,0]),([w1,w4,w72,w2,w3,w10],[71,3,18,48,2,6,77,214,1,30,11,16,44,8,86]),([w165,w1,w4,w2,w3,w10],[71,3,18,2,82,77,97,10,28,6,1,14,35,81,85]),([w1,w4,w183,w2,w3,w10],[71,3,18,2,82,77,97,1,6,8,81,85,86])]
noncomputable def stop_G7x3:=[([w42,w15,w1,w4,w3,w10],[71,7,3,1,77,321,39,42,29,19,11,2,20,14,41,35,82,102])]
noncomputable def stop_G7x4:=[([w70,w1,w0,w7,w3,w8],[71,4,20,6,2,174,11,12,21,173,5,37,19,75,73,0]),([w117,w1,w4,w0,w3,w8],[70,4,20,6,71,185,11,12,29,27,56,1,50,19,81,86,75]),([w1,w4,w0,w12,w7,w3,w55],[78,12,5,13,1,23,7,8,17,72,98,4,101,19,11,76,71,84,0]),([w1,w4,w0,w12,w7,w3,w10],[71,12,5,1,23,13,17,72,99,14,96,4,19,8,70,84,89,0]),([w1,w4,w0,w2,w12,w3,w55],[76,72,1,12,34,9,18,101,98,8,78,13,16,87,84]),([w1,w4,w0,w2,w12,w3,w10],[70,72,1,12,34,9,14,18,96,99,71,16,8,89])]
noncomputable def stop_G7x5:=[([w1,w0,w7,w3,w74,w8],[163,3,6,20,11,224,250,4,5,33,2,17,10,31,37,79,75,0]),([w1,w0,w18,w3,w31,w8],[70,4,6,20,11,208,29,27,7,74,12,1,50,18,36,17,72,76,75,0]),([w1,w4,w0,w2,w12,w7,w3,w55],[1,9,12,11,2,13,8,76,4,72,28,78,16,74,70,84]),([w1,w4,w0,w2,w12,w7,w3,w10],[1,9,12,2,70,13,11,72,4,71,28,14,16,8,74,89]),([w1,w0,w18,w7,w3,w13,w8],[70,4,73,72,13,12,76,7,265,18,2,19,21,83])]
noncomputable def stop_G7x6:=[([w22,w1,w4,w0,w7,w3,w60],[78,73,32,13,21,100,104,72,10,3,2,33,5,19,76,71,0]),([w1,w4,w0,w50,w7,w3,w10],[71,12,5,6,1,23,7,19,152,11,4,18,14,88,2,31,42,77,92,90,73,0]),([w1,w4,w0,w9,w7,w3,w10],[70,12,9,23,7,72,4,11,256,13,2,18,14,1,46,71,19,8,90,92,139,73,0]),([w1,w4,w0,w2,w7,w3,w55],[78,12,13,4,16,11,9,34,98,101,76,1,6,19,74,8]),([w42,w1,w4,w2,w7,w3,w10],[71,3,5,4,16,14,158,6,9,43,2,70,157,90,1,11,19,35,102,0]),([w1,w4,w0,w109,w7,w3,w10],[70,12,9,23,18,16,1,11,71,6,309,4,2,14,46,44,19,8,82,90,92,74,73,0]),([w56,w1,w4,w0,w2,w7,w3,w10],[3,5,16,4,6,22,2,70,9,71,11,1,10,43,19,15,84,73,0]),([w1,w0,w2,w18,w3,w10],[70,3,2,126,18,124,6,14,1,9,16,10,36,17,8,73,0]),([w1,w4,w0,w2,w18,w3,w10],[71,12,1,5,16,14,126,124,70,72,66,9,74,8,84,0]),([w1,w0,w2,w54,w3,w10],[70,3,2,137,18,134,6,14,1,9,16,10,31,17,8,73,0]),([w1,w4,w0,w2,w54,w3,w10],[71,12,1,5,26,11,137,134,16,6,77,74,9,14,8,84,0])]
noncomputable def stop_G7x7:=[([w22,w1,w4,w0,w2,w3,w60],[76,72,3,2,5,104,100,15,73,32,13,71,10,16,74,0]),([w1,w4,w0,w2,w50,w3,w10],[71,12,1,6,34,18,9,16,11,152,70,2,14,7,44,88,82,90,73,0]),([w22,w1,w4,w0,w2,w3,w51],[70,72,3,2,9,246,247,16,15,71,32,13,74,10,78,0])]
noncomputable def stop_G7x8:=[([w1,w59,w0,w7,w3,w8],[70,4,6,7,17,271,2,12,21,272,11,5,19,79,0]),([w22,w15,w1,w0,w7,w3,w8],[70,3,6,11,73,212,207,23,32,13,8,33,37,10,20,19,21,213,77]),([w15,w122,w1,w0,w3,w10],[71,2,3,77,320,39,19,23,29,12,42,17,41,20,21,79])]
noncomputable def stop_G7x9:=[([w1,w0,w12,w7,w13,w8],[3,13,11,115,116,103,23,8,5,17,1,70,4,6,7,10,33,72,19,80,0]),([w22,w1,w0,w7,w3,w13,w8],[76,72,32,13,73,312,311,10,33,19,21,83,70]),([w1,w4,w0,w12,w7,w76,w8],[71,4,6,73,11,38,171,21,12,1,5,27,50,8,35,78,70,72,0]),([w22,w1,w4,w0,w2,w7,w3,w10],[32,13,3,2,9,11,70,72,71,1,10,28,14,15,88,74]),([w22,w1,w4,w0,w7,w3,w10],[71,3,5,32,13,2,123,14,125,72,70,1,10,19,31,73,21,88]),([w1,w4,w0,w2,w7,w3,w51],[78,74,4,6,12,113,142,77,2,9,8,75,70,71,0]),([w1,w4,w0,w2,w7,w3,w60],[78,73,3,11,6,100,104,10,4,77,2,74,5,8,76,0]),([w1,w4,w0,w2,w12,w76,w8],[71,4,6,74,11,24,171,5,12,1,76,15,20,8,35,72,0]),([w1,w0,w18,w7,w3,w8],[3,13,8,17,308,279,266,11,70,23,73,7,6,4,10,1,5,27,19,72,79,0]),([w22,w1,w4,w0,w2,w3,w10],[70,3,72,2,13,14,123,125,71,32,1,10,28,9,15,88,74]),([w15,w1,w4,w0,w3,w51],[78,3,7,77,9,48,289,17,36,12,29,38,14,2,18,20,8])]
noncomputable def stop_G7x10:=[([w1,w4,w0,w2,w12,w7,w10],[3,5,14,2,1,13,84,96,99,70,74,4,9,71,10,15,77,89,88,0]),([w40,w22,w1,w4,w0,w2,w8],[70,74,3,13,52,15,135,76,8,71,12,35,73,0]),([w1,w4,w0,w2,w3,w142],[78,82,154,2,3,9,7,1,6,48,77,10,28,75,87]),([w40,w22,w1,w4,w0,w7,w8],[71,73,11,32,13,36,38,12,135,21,33,2,8,35,78,40,55,70,72,0]),([w22,w1,w4,w0,w2,w12,w8],[73,32,13,15,11,72,14,12,8,74,76,35,24,170,1,20,16,71,0])]
noncomputable def stop_G7x11:=[([w1,w0,w12,w18,w7,w3,w8],[72,1,5,17,7,8,4,6,11,167,2,76,166,10,27,94,73,83,0]),([w1,w4,w129,w7,w3,w8],[71,4,114,8,38,1,11,17,176,5,13,70]),([w40,w1,w4,w0,w2,w10],[71,3,70,2,16,108,8,44,12,29,9,14,19,1,49,30,40,87]),([w1,w0,w2,w12,w18,w3,w8],[70,72,9,1,11,12,2,166,18,8,167,76,27,17,83,73,0]),([w22,w1,w4,w0,w12,w7,w8],[73,32,13,14,38,72,11,8,21,12,7,286,35,170,1,2,33,20,18,71,0]),([w40,w1,w4,w0,w7,w10],[71,3,132,14,108,17,42,5,4,13,84,1,10,70])]
noncomputable def stop_G7x12:=[([w15,w1,w0,w12,w7,w3,w8],[70,3,6,11,9,183,2,206,1,4,20,8,73,37,10,83,76,0]),([w1,w0,w7,w3,w13,w10],[70,3,7,6,263,14,264,17,4,5,10,19,2,31,21,0]),([w1,w0,w2,w12,w18,w7,w3,w8],[3,5,76,13,74,8,1,4,72,10,73,70,0]),([w1,w4,w0,w12,w7,w10],[3,5,99,96,84,17,1,14,13,2,71,4,7,10,19,20,21,89,88,0]),([w1,w4,w0,w12,w7,w31,w8],[71,4,6,74,11,38,8,146,21,1,12,5,34,27,50,35,78,73,70,72,0]),([w1,w4,w0,w2,w12,w10],[84,1,5,12,96,99,20,18,14,71,2,13,9,27,15,70,74,77,89,0]),([w1,w4,w129,w2,w7,w3,w8],[71,4,3,8,76,2,13,15,114,176,11,74,1,44,78]),([w14,w1,w4,w0,w2,w12,w8],[70,72,1,5,74,11,2,12,159,8,76,15,47,71,0]),([w1,w4,w0,w2,w12,w31,w8],[70,4,6,74,11,47,146,20,5,12,1,15,78,8,35,73,72])]
noncomputable def stop_G7x13:=[([w22,w1,w59,w0,w7,w3,w8],[70,73,273,274,72,32,13,76,10,2,33,19,21,0]),([w1,w0,w2,w12,w7,w13,w8],[70,3,6,22,9,115,2,116,8,73,1,83,10,4,15,76,0]),([w14,w1,w4,w0,w7,w3,w10],[70,12,72,2,7,4,5,11,13,14,18,269,1,23,15,149,73]),([w40,w1,w4,w0,w2,w7,w10],[70,3,9,2,8,16,108,132,71,4,13,74,44,19,1,10,28,14,84]),([w15,w1,w4,w0,w3,w142],[78,3,7,77,9,48,154,17,19,12,29,42,14,2,18,20,8]),([w22,w1,w4,w0,w2,w3,w113],[71,73,3,306,305,2,16,15,76,32,13,10,74,5,70,84,72])]
noncomputable def stop_G7x14:=[([w1,w4,w0,w7,w3,w60],[78,1,5,21,7,100,17,104,4,6,23,10,33,19,77,79,71,0]),([w1,w4,w72,w7,w3,w8],[71,4,114,8,38,1,11,41,260,5,13,75]),([w1,w4,w0,w7,w3,w51],[78,12,18,142,23,36,113,17,4,6,9,1,31,8,77,79,71,0]),([w40,w14,w1,w4,w0,w7,w8],[71,74,52,13,4,15,76,12,2,40,268,55,73,72,78]),([w40,w1,w0,w7,w13,w8],[70,3,313,17,11,315,23,8,13,4,5,38,7,10,83,76]),([w14,w1,w4,w0,w12,w7,w8],[74,13,4,11,8,15,1,72,14,12,7,78,35,47,159,2,18,19,70,0]),([w1,w4,w0,w2,w3,w60],[78,1,7,82,2,9,61,3,100,6,11,10,28,77,87])]
noncomputable def stop_D7:=(BN (BN (BN (BN (BL stop_G7x0) (BN (BN (BL stop_G7x1) (BL stop_G7x2)) (BL stop_G7x3))) (BL stop_G7x4)) (BN (BL stop_G7x5) (BN (BN (BL []) (BN (BL stop_G7x6) (BL stop_G7x7))) (BL stop_G7x8)))) (BN (BN (BN (BL stop_G7x9) (BL stop_G7x10)) (BL stop_G7x11)) (BN (BL stop_G7x12) (BN (BL stop_G7x13) (BL stop_G7x14)))))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
theorem stop_C7x3 : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x4 : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x5 : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x6 : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x7 : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x8 : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x9 : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x10 : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x11 : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x12 : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x13 : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x14 : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x1) (LL stop_B stop_W stop_I6 stop_C7x2)) (LL stop_B stop_W stop_I6 stop_C7x3))) (LL stop_B stop_W stop_I6 stop_C7x4)) (LN (LL stop_B stop_W stop_I6 stop_C7x5) (LN (LN levelEmpty (LN (LL stop_B stop_W stop_I6 stop_C7x6) (LL stop_B stop_W stop_I6 stop_C7x7))) (LL stop_B stop_W stop_I6 stop_C7x8)))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x9) (LL stop_B stop_W stop_I6 stop_C7x10)) (LL stop_B stop_W stop_I6 stop_C7x11)) (LN (LL stop_B stop_W stop_I6 stop_C7x12) (LN (LL stop_B stop_W stop_I6 stop_C7x13) (LL stop_B stop_W stop_I6 stop_C7x14)))))
noncomputable def stop_G8x0:=[([w15,w1,w4,w0,w2,w3,w10],[70,3,9,156,14,26,155,22,91,77,2,1,10,5,20,25,6,8,0]),([w122,w1,w4,w0,w2,w3,w10],[71,3,7,5,225,2,215,16,26,1,53,9,77,10,68,6,24,79,74,0]),([w1,w4,w0,w2,w3,w10,w195],[71,82,221,2,48,3,77,22,10,28,9,6,43,19,17,7,15,130,91,95,0]),([w14,w1,w4,w0,w7,w3,w8],[80,1,17,140,4,139,144,6,23,70,9,11,7,15,13,75,10,62,40,19,71,72,0]),([w1,w4,w0,w2,w3,w10,w77],[71,3,7,77,220,48,82,20,25,10,5,67,2,9,6,53,24,223,95,0]),([w14,w1,w4,w0,w2,w3,w51],[70,3,2,9,133,15,131,7,1,10,28,74,40,17,26,78,75,77,87,72,0])]
noncomputable def stop_G8x1:=[([w1,w4,w0,w7,w3,w10],[3,5,122,95,91,7,30,1,2,6,19,17,14,4,71,10,39,8,93,0]),([w1,w4,w64,w0,w2,w3,w8],[70,3,2,11,6,18,80,153,52,12,29,7,15,1,17,76,75,85,86,81,87,0]),([w1,w4,w0,w2,w192,w3,w8],[71,302,22,15,34,20,24,1,12,13,9,11,30,49,7,16,78,73,74,85,86,80]),([w1,w4,w0,w2,w3,w143],[181,45,182,75,8,78,20,12,5,25,7,6,24,87,2,1,4,9,27,79,82,0]),([w29,w1,w4,w0,w2,w3,w10],[71,3,2,77,241,14,22,240,7,26,1,10,28,9,6,19,8,81,0]),([w42,w1,w4,w2,w3,w10],[3,1,2,7,39,226,13,26,71,16,14,9,6,43,82,5,227,53,70,95,35,229,0]),([w144,w1,w4,w0,w2,w3,w10],[71,3,2,77,82,97,11,7,1,10,28,9,6,14,19,58,8,129,81,95,0]),([w80,w1,w4,w0,w2,w3,w10],[70,3,2,9,26,197,248,16,43,1,5,7,10,6,58,15,71,75,74,0])]
noncomputable def stop_G8x2:=[([w1,w0,w7,w3,w13,w8],[3,13,39,11,161,162,262,7,6,1,17,36,4,5,2,70,10,79,75,0]),([w1,w4,w0,w7,w3,w76,w8],[71,4,6,17,107,160,11,21,1,5,10,23,33,27,7,8,19,70,80,0]),([w15,w1,w4,w64,w0,w3,w8],[70,3,20,11,9,153,307,15,80,18,2,51,1,10,5,26,75,81,76,93,0]),([w1,w4,w0,w2,w7,w3,w31,w8],[70,74,4,6,11,138,148,2,80,10,75,26,15,71,0]),([w29,w14,w1,w4,w0,w3,w8],[70,3,2,6,71,239,18,40,55,81,7,12,29,15,17,30,49,1,75,0]),([w1,w4,w0,w2,w3,w76,w8],[71,4,6,45,107,11,24,12,9,15,22,70,29,20,49,30,7,8,16,81,85,86]),([w15,w1,w4,w0,w3,w74,w8],[71,4,6,45,11,147,314,20,22,15,12,75,9,7,5,52,0]),([w15,w1,w4,w0,w3,w31,w8],[71,4,6,45,11,322,323,20,22,15,12,36,9,75,2,7,5]),([w14,w1,w4,w0,w2,w7,w3,w8],[70,74,4,6,11,2,12,15,144,140,71,75,26,80,93,0])]
noncomputable def stop_G8x3:=[([w1,w4,w0,w7,w3,w31,w8],[71,4,6,34,25,148,138,21,1,11,5,22,80,10,75,33,27,36,0]),([w1,w0,w2,w7,w3,w13,w8],[70,3,6,11,161,162,24,2,22,9,4,62,75,10,79,57,16,25,0]),([w1,w4,w0,w2,w7,w3,w76,w8],[71,73,4,6,11,15,12,107,160,8,16,70,74,80,0]),([w14,w15,w1,w4,w0,w3,w8],[70,3,20,11,9,324,15,298,80,51,2,7,1,10,5,19,75,71,93,76,0]),([w1,w4,w0,w2,w3,w74,w8],[71,4,6,45,75,20,22,12,147,52,29,9,15,11,49,30,7,85,86,81,0]),([w1,w4,w0,w9,w3,w31,w8],[71,4,6,45,11,184,20,75,12,29,9,27,7,46,49,30,50,18,15,36,17,81,0])]
noncomputable def stop_G8x4:=[([w22,w1,w4,w0,w2,w7,w3,w8],[73,32,13,15,11,52,12,89,106,111,2,6,70,74,8,69,71,83,72,0]),([w96,w21,w1,w4,w0,w2,w3,w8],[71,73,46,9,24,299,301,2,72,78,70,8,10,16,80,77,0]),([w22,w1,w4,w0,w7,w3,w8],[3,5,11,106,111,89,6,32,80,21,17,71,13,7,8,1,10,20,2,40,19,72,83,0]),([w1,w4,w0,w2,w7,w3,w10],[3,5,91,122,95,16,25,70,14,22,6,26,4,2,9,71,1,10,8,93,0]),([w95,w1,w4,w0,w2,w3,w8],[70,3,2,25,6,80,24,293,11,18,51,12,29,15,1,16,85,86,81,76]),([w22,w1,w4,w0,w2,w3,w8],[106,11,111,89,80,1,6,24,3,13,20,71,32,9,70,8,10,28,21,17,16,72,74,83,0]),([w15,w1,w4,w0,w3,w10],[1,9,3,156,155,91,18,56,70,17,26,22,20,6,2,10,5,39,14,8,77,93,0]),([w1,w4,w0,w9,w2,w3,w10],[70,3,2,9,187,186,14,7,1,5,16,10,46,6,26,36,17,8,91,84,73,81,105,0]),([w1,w4,w0,w109,w2,w3,w10],[70,3,2,9,232,26,230,16,14,1,5,7,10,46,6,22,17,8,71,91,73,0])]
noncomputable def stop_G8x5:=[([w70,w1,w4,w0,w2,w3,w8],[71,1,22,5,24,190,15,25,191,12,20,9,80,16,81,78,0]),([w21,w1,w4,w0,w9,w2,w3,w8],[71,73,3,9,76,24,12,2,198,72,199,8,46,16,80,78,70,0]),([w1,w4,w0,w2,w3,w113],[91,1,5,18,150,128,30,61,12,2,6,47,76,22,9,77,75,87]),([w1,w4,w59,w0,w2,w3,w8],[70,3,6,80,25,24,243,45,11,18,12,29,7,15,2,17,16,76,85,86,81,0])]
noncomputable def stop_G8x6:=[([w40,w1,w4,w0,w2,w3,w8],[71,70,3,22,2,109,8,11,12,29,9,6,15,1,49,30,35,40,81,86,85,75,79,0]),([w21,w1,w0,w2,w3,w13,w8],[71,6,3,7,70,291,24,60,2,81,12,18,20,39,29,34,79]),([w21,w1,w4,w0,w2,w3,w10],[71,3,7,5,202,2,201,20,1,16,9,14,26,10,65,6,54,24,81,77,203,74,0]),([w1,w4,w0,w9,w7,w3,w8],[3,17,9,83,252,6,149,36,253,23,46,4,75,71,8,11,1,10,7,15,72,70,80,0]),([w1,w0,w2,w18,w3,w8],[120,11,121,127,75,12,2,9,6,1,51,8,24,25,70,27,16,0]),([w1,w4,w0,w2,w18,w3,w8],[83,1,5,25,120,121,127,12,75,6,24,11,7,9,27,17,16,70,72,71,80,0]),([w22,w21,w1,w4,w0,w2,w3,w8],[71,73,303,304,2,72,78,32,70,13,15,10,20,59,16,24,74,83,89,0]),([w1,w4,w0,w2,w12,w7,w3,w8],[3,25,13,2,8,1,83,9,88,112,110,70,4,6,74,11,71,10,28,17,72,75,0]),([w40,w1,w4,w0,w7,w3,w8],[71,3,11,136,17,23,109,8,6,4,5,7,21,1,10,40,83,70,75,0]),([w1,w4,w0,w2,w3,w31,w10],[70,2,12,6,71,194,14,22,193,20,1,4,28,9,26,36,7,15,77])]
noncomputable def stop_G8x7:=[([w14,w1,w4,w0,w3,w31,w8],[70,4,20,6,11,71,192,12,29,47,7,30,49,1,15,18,26,17,75,81]),([w22,w14,w1,w4,w0,w2,w3,w8],[70,72,2,32,7,13,11,74,244,245,71,10,40,26,15,76,73,89,0]),([w14,w21,w1,w4,w0,w2,w3,w8],[70,72,78,2,3,74,12,13,54,47,80,71,200,73,76]),([w1,w4,w0,w12,w7,w3,w8],[3,5,17,6,112,88,83,110,1,2,4,71,8,7,11,10,20,21,27,72,80,0]),([w1,w4,w0,w2,w3,w13,w10],[71,12,18,295,29,14,70,294,25,6,1,63,16,2,26,24,0]),([w1,w4,w0,w2,w12,w3,w8],[83,1,5,88,12,110,112,20,11,6,18,71,8,22,57,9,27,15,72,75,70,80,0])]
noncomputable def stop_G8x8:=[([w29,w1,w4,w0,w7,w3,w8],[71,3,22,251,34,259,24,6,8,25,4,5,75,7,21,1,10,19,78,83,0]),([w21,w1,w4,w0,w2,w3,w113],[71,3,5,7,2,150,128,20,24,1,9,26,10,59,6,16,74,81,77,87,73,79,0]),([w15,w1,w0,w7,w3,w8],[231,8,11,235,93,6,9,1,20,75,4,39,2,21,3,33,37,10,17,19,70,0]),([w40,w1,w4,w0,w2,w7,w3,w8],[70,3,6,11,34,8,136,22,109,71,9,4,83,1,10,73,76,0]),([w1,w4,w103,w0,w2,w3,w8],[71,75,12,25,34,24,242,35,11,1,2,9,78,49,30,40,16,86,85,79]),([w1,w4,w72,w2,w3,w8],[234,45,11,86,8,71,2,75,236,3,1,24,25,18,5,50,41,16,85,0]),([w1,w4,w0,w2,w3,w51],[131,48,16,22,78,15,133,2,25,12,5,9,1,7,77,6,87,0]),([w14,w1,w4,w0,w2,w3,w10],[70,3,2,9,217,216,14,7,1,5,26,10,54,6,19,17,15,71,118,74,0])]
noncomputable def stop_D8:=(BN (BN (BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BL stop_G8x2)) (BN (BL stop_G8x3) (BN (BL stop_G8x4) (BL stop_G8x5)))) (BN (BL stop_G8x6) (BN (BL stop_G8x7) (BL stop_G8x8))))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x2 : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x3 : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x4 : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x5 : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x6 : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x7 : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x8 : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LL stop_B stop_W stop_I7 stop_C8x1)) (LL stop_B stop_W stop_I7 stop_C8x2)) (LN (LL stop_B stop_W stop_I7 stop_C8x3) (LN (LL stop_B stop_W stop_I7 stop_C8x4) (LL stop_B stop_W stop_I7 stop_C8x5)))) (LN (LL stop_B stop_W stop_I7 stop_C8x6) (LN (LL stop_B stop_W stop_I7 stop_C8x7) (LL stop_B stop_W stop_I7 stop_C8x8))))
noncomputable def stop_G9x0:=[([w15,w1,w4,w0,w2,w3,w8],[75,3,9,15,22,79,143,145,119,1,29,20,6,2,10,16,0]),([w21,w1,w4,w0,w2,w3,w8],[3,5,7,11,71,297,288,316,79,32,30,20,24,9,6,2,47,22,39,1,10,16,75,0]),([w1,w4,w0,w7,w3,w8],[1,21,17,13,4,165,164,8,179,5,11,6,79,18,30,10,23,39,19,0]),([w1,w4,w0,w2,w7,w3,w8],[1,24,25,13,79,165,179,164,12,15,9,8,4,34,6,22,11,75,16,0]),([w1,w4,w0,w2,w3,w13,w8],[1,13,25,7,12,296,292,79,290,30,6,22,60,29,70,9,47,2,75,0]),([w1,w4,w0,w2,w3,w10],[3,2,13,7,1,29,219,218,30,14,16,26,91,25,9,6,22,87,10,5,0]),([w29,w1,w4,w0,w2,w3,w8],[75,3,2,22,9,195,238,130,29,1,6,30,8,24,25,71,7,15,10,5,40,16,79,117,0]),([w14,w1,w4,w0,w2,w3,w8],[3,2,9,11,70,47,7,233,249,105,1,39,5,6,80,25,22,75,30,10,40,26,117,0]),([w15,w1,w4,w0,w3,w8],[3,9,15,22,143,145,119,1,79,51,6,56,20,39,75,2,10,5,19,0]),([w1,w4,w0,w9,w2,w3,w8],[75,46,9,2,118,204,205,45,25,12,6,7,83,5,24,1,4,20,30,15,27,17,16,79,70,105,0]),([w1,w4,w0,w2,w3,w31,w8],[3,2,5,11,117,189,129,45,6,52,71,20,4,22,75,47,9,1,10,25,27,30,7,79,70,105,0])]
noncomputable def stop_D9:=(BL stop_G9x0)
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_C9x0)
noncomputable def stop_G10x0:=[([w1,w4,w0,w2,w3,w8],[3,2,13,7,24,25,258,85,87,15,1,39,22,5,9,6,30,79,10,16,0])]
noncomputable def stop_D10:=(BL stop_G10x0)
theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (18070974988303331071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 333350650771638006283843176830914391807
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem neg_graphF : neg graphF = graph := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using neg_graphF
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨0, by omega⟩ ⟨8, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨8, by omega⟩ ⟨10, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨10, by omega⟩ ⟨26, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨8, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨10, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨26, by omega⟩ graphF = false := by decide +kernel
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList, List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graphF = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]
  rfl
theorem countP_part {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega
theorem goal_eq (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  rw [nrm_graphF] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes (low : LowN true [0,1,2,3,4,5] stop_T 11) :
    ∀ k, k < 11 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 13 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes stop_L k (by omega) run
end LB


namespace Main
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [6, 10]⟩, ⟨.not, [12]⟩, ⟨.not, [11]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127497__k13

theorem PEqualNP.Outside.V_meta_127497__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18070974988303331071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18070974988303331071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127497__k13.Main.upper, PEqualNP.Outside.V_meta_127497__k13.LB.lower⟩
