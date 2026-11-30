import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114659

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
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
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
      simpa [eqv]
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
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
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
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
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
theorem reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h => Bool.noConfusion h.1))
  induction h using Reach.ind with
  | start => exact Reach.start
  | two op h ha hb ih => exact Reach.two op ih (up ha) (up hb)
theorem lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha => h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h => Bool.noConfusion h.1)))
  · exact h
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
theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega
theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega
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
def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]
theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]
theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (!u) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  simp
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))
theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h
theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he
theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he
def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))
theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv)
    rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by
      funext r
      simp [inv,restrictRows]
    rwa [e] at h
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
    rw [nbeq h0,nbeq h1,nbeq h2,if_neg h0,if_neg h1,if_neg h2]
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
theorem W_zero : W 0 = zero := rfl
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
    rw [cost,if_pos c]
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
theorem rf_nb (f : Row → Row) (o a b : Nat) : RF f (nb o a b) = comb o (RF f a) (RF f b) := by
  unfold RF
  rw [W_nb,obs_bin,restrict_comb]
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
        rw [cond_true] at hv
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
  · rw [kept,if_pos rfl,mass_cons]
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
    simp only [same,cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,cond_true,beq_iff_eq] using hx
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
      · rw [if_pos h] at e2 ⊢
        exact e2
      · rw [if_neg h] at e1 ⊢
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
  · rw [hc,cond_false] at h3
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
  · rw [hc,cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
abbrev StD := List Nat × List (List Nat)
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
    · simp only [cond_false,List.mem_cons,ih]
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
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKF u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem levelLeafChunks {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (cs : List (List StP))
    (h : ∀ c ∈ cs, levelOKP u T t k next c = true) :
    LevelNT u T (k+1) (.leaf cs.flatten) := by
  intro _ p hp
  obtain ⟨c, hc, hp⟩ := List.mem_flatten.mp hp
  exact stStep hB ht hI (stOKF_sound (List.all_eq_true.mp (h c hc) p hp))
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


abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w1:=0xcccccccccccccccccccccccccccccccc
def w2:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w3:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w4:=0xffff0000ffff0000ffff0000ffff0000
def w5:=0xffffffff00000000ffffffff00000000
def w6:=0x30303030303030303030303030303030
def w7:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w8:=0xffffffffccccccccffffffffcccccccc
def w9:=0xaaaaaaaa00000000aaaaaaaa
def w10:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w11:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w12:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w13:=0x33330000333300003333000033330000
def w14:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w15:=0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w16:=0xffffccccffffccccffffccccffffcccc
def w17:=0xeeeecccceeeecccceeeecccceeeecccc
def w18:=0xaaaa0000aaaa0000aaaa0000aaaa
def w19:=0xaaaaaaaa88888888aaaaaaaa88888888
def w20:=0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
def w21:=0x33333333000000003333333300000000
def w22:=0xaaaaaaaa00000000aaaaaaaa00000000
def w23:=0xaaaa8888aaaa8888aaaa8888aaaa8888
def w24:=0xecececececececececececececececec
def w25:=0xf0f0f0f050505050f0f0f0f050505050
def w26:=0xf0f0f0f000000000f0f0f0f0
def w27:=0xf0f00000f0f00000f0f00000f0f0000
def w28:=0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c
def w29:=0x5f005f005f005f005f005f005f005f00
def w30:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w31:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w32:=0xf0f00000f0f00000f0f00000f0f00000
def w33:=0xfffffffff0f00000fffffffff0f00000
def w34:=0xfffffffff0f0f0f0fffffffff0f0f0f0
def w35:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w36:=0xf000f000f000f000f000f000f000f0
def w37:=0x70707070707070707070707070707070
def w38:=0xf0f0f0f0fafafafaf0f0f0f0fafafafa
def w39:=0x22222222222222222222222222222222
def w40:=0x8888aaaa8888aaaa8888aaaa8888aaaa
def w41:=0xcccccccceeeeeeeecccccccceeeeeeee
def w42:=0x88888888888888888888888888888888
def w43:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w44:=0xeeeeeeeecccccccceeeeeeeecccccccc
def w45:=0xffffffffff00ff00ffffffffff00ff00
def w46:=0x50505050505050505050505050505050
def w47:=0x5050f0f05050f0f05050f0f05050f0f0
def w48:=0x88888888aaaaaaaa88888888aaaaaaaa
def w49:=0xc0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0
def w50:=0xcccceeeecccceeeecccceeeecccceeee
def w51:=0xf3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0
def w52:=0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0
def w53:=0xff000000ff000000ff000000ff0000
def w54:=0x20202020202020202020202020202020
def w55:=0x44444444444444444444444444444444
def w56:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w57:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w58:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w59:=0xfcfcccccfcfcccccfcfcccccfcfccccc
def w60:=0x55005500550055005500550055005500
def w61:=0x77007700770077007700770077007700
def w62:=0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w63:=0xa0a0a0a080808080a0a0a0a080808080
def w64:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w65:=0xf000f000f000f000f000f000f000f000
def w66:=0xf0f0f0f0f000f000f0f0f0f0f000f00
def w67:=0x30303030101010103030303010101010
def w68:=0x30303030323232323030303032323232
def w69:=0x50505050707070705050505070707070
def w70:=0xe0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0
def w71:=0xf0f0f0f0f000f000f0f0f0f0f000f000
def w72:=0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0
def w73:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w74:=0xfafafafaf8f8f8f8fafafafaf8f8f8f8
def w75:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w76:=0xc0c0c0c0e0e0e0e0c0c0c0c0e0e0e0e
def w77:=0x10103030101030301010303010103030
def w78:=0x30f030f030f030f030f030f030f030f0
def w79:=0x32323030323230303232303032323030
def w80:=0x33333333303030303333333330303030
def w81:=0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
def w82:=0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
def w83:=0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0
def w84:=0xc0c0c0c0e0e0e0e0c0c0c0c0e0e0e0e0
def w85:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w86:=0xcfcfcccccfcfcccccfcfcccccfcfcccc
def w87:=0xececccccececccccececccccececcccc
def w88:=0xf030f030f030f030f030f030f030f030
def w89:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w90:=0xfafafafafafafafafafafafafafafafa
def w91:=0xcc00cc00ee00ee00cc00cc00ee00ee
def w92:=0xa0a0a0a080808080a0a0a0a08080808
def w93:=0xa0a0a0a2a2a2a2a0a0a0a0a2a2a2a2a
def w94:=0xa0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa
def w95:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w96:=0xf000f000f000f000f000f000f000f00
def w97:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w98:=0x33003300330033003300330033003300
def w99:=0x70705050707050507070505070705050
def w100:=0x8080a0a08080a0a08080a0a08080a0a0
def w101:=0xa0a0a0a0a2a2a2a2a0a0a0a0a2a2a2a2
def w102:=0xa2a2a0a0a2a2a0a0a2a2a0a0a2a2a0a0
def w103:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w104:=0xcececececececececececececececece
def w105:=0xe0e0e0e0c0c0c0c0e0e0e0e0c0c0c0c0
def w106:=0xf000f0f0f000f0f0f000f0f0f000f0f0
def w107:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w108:=0xfcfcfcfcdcdcdcdcfcfcfcfcdcdcdcdc
def w109:=0xff20ff20ff20ff20ff20ff20ff20ff20
def w110:=0xffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8
def w111:=0xffaaffaaff88ff88ffaaffaaff88ff88
def w112:=0xffccffccffccffccffccffccffccffcc
def w113:=0x303030300000000030303030
def w114:=0xa0a0a0a000000000a0a0a0a0
def w115:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w116:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w117:=0xce00ce00ce00ce00ce00ce00ce00ce
def w118:=0xee00cc00ee00cc00ee00cc00ee00cc
def w119:=0xee00ee00ee00ee00ee00ee00ee00ee
def w120:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w121:=0x80808080a0a0a0a080808080a0a0a0a
def w122:=0xe0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c
def w123:=0x30300000303000003030000030300000
def w124:=0x30303030babababa30303030babababa
def w125:=0x32323232303030303232323230303030
def w126:=0x32323232323232323232323232323232
def w127:=0x33223322332233223322332233223322
def w128:=0x33333333303000003333333330300000
def w129:=0x50507070505070705050707050507070
def w130:=0x50f050f050f050f050f050f050f050f0
def w131:=0x5f5f00005f5f00005f5f00005f5f0000
def w132:=0x5f5f5f5f4c4c4c4c5f5f5f5f4c4c4c4c
def w133:=0x70707070505050507070707050505050
def w134:=0xa0a00000a0a00000a0a00000a0a00000
def w135:=0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa
def w136:=0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def w137:=0xaaaaaaaaa0a00000aaaaaaaaa0a00000
def w138:=0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
def w139:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w140:=0xb3b3a0a0b3b3a0a0b3b3a0a0b3b3a0a0
def w141:=0xbaba3030baba3030baba3030baba3030
def w142:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w143:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w144:=0xcc88cc88cc88cc88cc88cc88cc88cc88
def w145:=0xcfcf0000cfcf0000cfcf0000cfcf0000
def w146:=0xf300f300f300f300f300f300f300f300
def w147:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w148:=0xf5f5f5f5c4c4c4c4f5f5f5f5c4c4c4c4
def w149:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w150:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w151:=0xfafaf8f8fafaf8f8fafaf8f8fafaf8f8
def w152:=0xfcfcfcfc54545454fcfcfcfc54545454
def w153:=0xfcfcfcfcfefefefefcfcfcfcfefefefe
def w154:=0xfefefcfcfefefcfcfefefcfcfefefcfc
def w155:=0xfefefefefcfcfcfcfefefefefcfcfcfc
def w156:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w157:=0xff88ff88ff88ff88ff88ff88ff88ff88
def w158:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w159:=0xffffffff30300000ffffffff30300000
def w160:=0xffffffff30303030ffffffff30303030
def w161:=0xffffffffa0a00000ffffffffa0a00000
def w162:=0xffffffffa0a0a0a0ffffffffa0a0a0a0
def w163:=0x222222220000000022222222
def w164:=0x707070700000000070707070
def w165:=0xcccccccc00000000cccccccc
def w166:=0xe0e0e0e000000000e0e0e0e0
def w167:=0xeeeeeeee00000000eeeeeeee
def w168:=0xfafaf8f800000000fafaf8f8
def w169:=0xfafafafa00000000fafafafa
def w170:=0xff00ff0000000000ff00ff00
def w171:=0xffaaffaa00000000ffaaffaa
def w172:=0x300030003000300030003000300030
def w173:=0x5a005a005a005a005a005a005a005a
def w174:=0xa000a000a000a000a000a000a000a0
def w175:=0xf0f0f000f0f0f000f0f0f000f0f0f0
def w176:=0xf800f800fa00fa00f800f800fa00fa
def w177:=0xfa00f800fa00f800fa00f800fa00f8
def w178:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w179:=0x2020202020202020202020202020202
def w180:=0x2022222020222220202222202022222
def w181:=0x8080a0a08080a0a08080a0a08080a0a
def w182:=0xa0a08080a0a08080a0a08080a0a0808
def w183:=0xa0a0a0a0aaa0aaa0a0a0a0a0aaa0aaa
def w184:=0xc0c0e0e0c0c0e0e0c0c0e0e0c0c0e0e
def w185:=0xe0e0e0e0c0c0c0c0e0e0e0e0c0c0c0c
def w186:=0xe0eeeee0e0eeeee0e0eeeee0e0eeeee
def w187:=0xf0f0c0c3f3f0c0c0f0f0c0c3f3f0c0c
def w188:=0xf0f0c0cafaf8c8c0f0f0c0cafaf8c8c
def w189:=0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a
def w190:=0xff00ff00ff00ff00ff00ff00ff00ff0
def w191:=0x10101010303030301010101030303030
def w192:=0x1f1f00001f1f00001f1f00001f1f0000
def w193:=0x1f1f00003f3f00001f1f00003f3f0000
def w194:=0x1f1f3f3f0c0c0c0c1f1f3f3f0c0c0c0c
def w195:=0x20202222202022222020222220202222
def w196:=0x22220000222200002222000022220000
def w197:=0x22222222202000002222222220200000
def w198:=0x22222222202020202222222220202020
def w199:=0x30003030300030303000303030003030
def w200:=0x30301010303010103030101030301010
def w201:=0x30303030300030003030303030003000
def w202:=0x30303232303032323030323230303232
def w203:=0x3030f0f03030f0f03030f0f03030f0f0
def w204:=0x30333030303330303033303030333030
def w205:=0x30ff303030ff303030ff303030ff3030
def w206:=0x33303330333033303330333033303330
def w207:=0x33333333330033003333333333003300
def w208:=0x33f033f033f033f033f033f033f033f0
def w209:=0x33ff000033ff000033ff000033ff0000
def w210:=0x3f3f00003f3f00003f3f00003f3f0000
def w211:=0x44cc44cc44cc44cc44cc44cc44cc44cc
def w212:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w213:=0x4f4f44444f4f44444f4f44444f4f4444
def w214:=0x5050505050f050f05050505050f050f0
def w215:=0x50505050fafaf0f050505050fafaf0f0
def w216:=0x50f0505050f0505050f0505050f05050
def w217:=0x51515050f3f3f0f051515050f3f3f0f0
def w218:=0x550055005f005f00550055005f005f00
def w219:=0x550055005f00ff00550055005f00ff00
def w220:=0x55550000555500005555000055550000
def w221:=0x5f0055005f0055005f0055005f005500
def w222:=0x5f5f5f5f5f005f005f5f5f5f5f005f00
def w223:=0x70700000707000007070000070700000
def w224:=0x77770000777700007777000077770000
def w225:=0x77777777707000007777777770700000
def w226:=0x77777777707070707777777770707070
def w227:=0x80808080a0a0a0a080808080a0a0a0a0
def w228:=0x888888888a8a8a8a888888888a8a8a8a
def w229:=0x888888888a8aaaaa888888888a8aaaaa
def w230:=0x88888888a8a8a8a888888888a8a8a8a8
def w231:=0x8a8a88888a8a88888a8a88888a8a8888
def w232:=0x8f8f00008f8f00008f8f00008f8f0000
def w233:=0x8f8f0000afaf00008f8f0000afaf0000
def w234:=0x8f8f88888f8f88888f8f88888f8f8888
def w235:=0xa000a0a0a000a0a0a000a0a0a000a0a0
def w236:=0xa0a08080a0a08080a0a08080a0a08080
def w237:=0xa0a0a0a0a000a000a0a0a0a0a000a000
def w238:=0xa0a0a0a0a0aaa0aaa0a0a0a0a0aaa0aa
def w239:=0xa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0
def w240:=0xa0aaa0a0a0aaa0a0a0aaa0a0a0aaa0a0
def w241:=0xa0ffa0a0a0ffa0a0a0ffa0a0a0ffa0a0
def w242:=0xa8a88888a8a88888a8a88888a8a88888
def w243:=0xaa00aaaaaa00aaaaaa00aaaaaa00aaaa
def w244:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w245:=0xaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0a
def w246:=0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00
def w247:=0xaaf0aaf0aaf0aaf0aaf0aaf0aaf0aaf0
def w248:=0xaaff0000aaff0000aaff0000aaff0000
def w249:=0xafaf0000afaf0000afaf0000afaf0000
def w250:=0xb8b8b8b8b8b8b8b8b8b8b8b8b8b8b8b8
def w251:=0xbbbb0000bbbb0000bbbb0000bbbb0000
def w252:=0xbbbbbbbbb0b00000bbbbbbbbb0b00000
def w253:=0xbbbbbbbbb0b0b0b0bbbbbbbbb0b0b0b0
def w254:=0xc0c0c0c0c0f0c0f0c0c0c0c0c0f0c0f0
def w255:=0xc0c0c0c0f3f3f0f0c0c0c0c0f3f3f0f0
def w256:=0xc0c0e0e0c0c0e0e0c0c0e0e0c0c0e0e0
def w257:=0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
def w258:=0xc0f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0
def w259:=0xc8c8c0c0fafaf0f0c8c8c0c0fafaf0f0
def w260:=0xcc00cc00cf00cf00cc00cc00cf00cf00
def w261:=0xcc00cc00cf00ff00cc00cc00cf00ff00
def w262:=0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c
def w263:=0xcccc0000cccc0000cccc0000cccc0000
def w264:=0xccccccccfcfcfcfcccccccccfcfcfcfc
def w265:=0xccffccccccffccccccffccccccffcccc
def w266:=0xceceeeeececeeeeececeeeeececeeeee
def w267:=0xcf00cc00cf00cc00cf00cc00cf00cc00
def w268:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w269:=0xcfcfcfcfcf00cf00cfcfcfcfcf00cf00
def w270:=0xcfcfcfcfcfcccfcccfcfcfcfcfcccfcc
def w271:=0xe0e00000e0e00000e0e00000e0e00000
def w272:=0xe0e0eeeee0e0eeeee0e0eeeee0e0eeee
def w273:=0xececeeeeececeeeeececeeeeececeeee
def w274:=0xeecceecceecceecceecceecceecceecc
def w275:=0xeeee0000eeee0000eeee0000eeee0000
def w276:=0xeeeeeeeececececeeeeeeeeecececece
def w277:=0xeeeeeeeee0e00000eeeeeeeee0e00000
def w278:=0xeeeeeeeee0e0e0e0eeeeeeeee0e0e0e0
def w279:=0xeeeeeeeeececcccceeeeeeeeececcccc
def w280:=0xeeeeeeeeececececeeeeeeeeecececec
def w281:=0xf000f000f300f300f000f000f300f300
def w282:=0xf000f000fa00fa00f000f000fa00fa00
def w283:=0xf0f0f0f000f000f0f0f0f0f000f000f0
def w284:=0xf0f0f0f030303030f0f0f0f030303030
def w285:=0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
def w286:=0xf0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfc
def w287:=0xf0f0f0f0fff0fff0f0f0f0f0fff0fff0
def w288:=0xf0f0fafa5050fafaf0f0fafa5050fafa
def w289:=0xf0f0fafac0c0eaeaf0f0fafac0c0eaea
def w290:=0xf3f30000f3f30000f3f30000f3f30000
def w291:=0xf4f44444f4f44444f4f44444f4f44444
def w292:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w293:=0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0
def w294:=0xf5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0
def w295:=0xf5f5f5f5f500f500f5f5f5f5f500f500
def w296:=0xf8f88888f8f88888f8f88888f8f88888
def w297:=0xf8f8f8f8fafafafaf8f8f8f8fafafafa
def w298:=0xf8f8fafaf8f8fafaf8f8fafaf8f8fafa
def w299:=0xfafa0000fafa0000fafa0000fafa0000
def w300:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w301:=0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w302:=0xfcfcfcfcfc00fc00fcfcfcfcfc00fc00
def w303:=0xfcfcfcfcfcccfcccfcfcfcfcfcccfccc
def w304:=0xfcfcfefefcfcfefefcfcfefefcfcfefe
def w305:=0xff000000ff000000ff000000ff000000
def w306:=0xff00ff00ff30ff30ff00ff00ff30ff30
def w307:=0xff00ff00ffa0ffa0ff00ff00ffa0ffa0
def w308:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w309:=0xff0cff0eff0cff0eff0cff0eff0cff0e
def w310:=0xff0eff0eff0cff0cff0eff0eff0cff0c
def w311:=0xff10ff10ff30ff30ff10ff10ff30ff30
def w312:=0xff30ff00ff30ff00ff30ff00ff30ff00
def w313:=0xff30ff10ff30ff10ff30ff10ff30ff10
def w314:=0xff330000ff330000ff330000ff330000
def w315:=0xff3cff3cff3cff3cff3cff3cff3cff3c
def w316:=0xff80ff80ffa0ffa0ff80ff80ffa0ffa0
def w317:=0xff88ffaaff88ffaaff88ffaaff88ffaa
def w318:=0xffa0ff00ffa0ff00ffa0ff00ffa0ff00
def w319:=0xffa0ff80ffa0ff80ffa0ff80ffa0ff80
def w320:=0xffaa0000ffaa0000ffaa0000ffaa0000
def w321:=0xffb0ffb0ffb0ffb0ffb0ffb0ffb0ffb0
def w322:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w323:=0xffff000033330000ffff000033330000
def w324:=0xffff0000aaaa0000ffff0000aaaa0000
def w325:=0xfffff0f0ffff5050fffff0f0ffff5050
def w326:=0xfffff0f0ffffc0c0fffff0f0ffffc0c0
def w327:=0xffffffff00cc00ccffffffff00cc00cc
def w328:=0xffffffff0c0c0c0cffffffff0c0c0c0c
def w329:=0xffffffff0c0c0e0effffffff0c0c0e0e
def w330:=0xffffffff0f000f00ffffffff0f000f00
def w331:=0xffffffff30301010ffffffff30301010
def w332:=0xffffffff44444444ffffffff44444444
def w333:=0xffffffff50505050ffffffff50505050
def w334:=0xffffffff55005500ffffffff55005500
def w335:=0xffffffff55550000ffffffff55550000
def w336:=0xffffffff70700000ffffffff70700000
def w337:=0xffffffff70707070ffffffff70707070
def w338:=0xffffffff88888888ffffffff88888888
def w339:=0xffffffffa0a08080ffffffffa0a08080
def w340:=0xffffffffaaaaaaaaffffffffaaaaaaaa
def w341:=0xffffffffc0c0c0c0ffffffffc0c0c0c0
def w342:=0xffffffffcc00cc00ffffffffcc00cc00
def w343:=0xffffffffcccc0000ffffffffcccc0000
def w344:=0xffffffffe0e00000ffffffffe0e00000
def w345:=0xffffffffe0e0e0e0ffffffffe0e0e0e0
def w346:=0xffffffffff000000ffffffffff000000
def w347:=0xffffffffffffffff0000000000000000
def s1_T : Nat := 0xeaa8eaa8eaa8eaa8eaa8eaa8eaa8eaa8
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,22,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RN (RN (RL (3,1)) (RL (9,0))) (RL (9,8))) (RN (RN (RL (9,1)) (RL (7,6))) (RL (7,1)))) (RN (RN (RN (RL (5,1)) (RL (13,12))) (RL (13,1))) (RN (RL (3,2)) (RL (3,6))))) (RN (RN (RN (RN (RL (14,12)) (RL (5,0))) (RL (5,6))) (RN (RN (RL (14,6)) (RL (11,10))) (RL (3,10)))) (RN (RN (RN (RL (5,4)) (RL (3,0))) (RL (11,1))) (RN (RL (14,10)) (RL (9,10)))))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D2 : BTree StP := BL []
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := levelEmpty
noncomputable def s1_G3x0:=[([w0,w1,w2,w15],[2,1,7,8,9,15,5,3]),([w0,w24,w2,w3],[2,1,7,5,6,10]),([w0,w1,w2,w14],[4,7,1,2,5,6]),([w0,w85,w2,w3],[2,1,4,9,5,6])]
noncomputable def s1_G3x1:=[([w37,w0,w1,w3],[7,1,2,3,6,5,4]),([w0,w1,w73,w3],[4,2,9,3,5,6,10,1]),([w120,w0,w1,w2],[9,2,1,4,5,6]),([w212,w0,w2,w3],[4,1,2,9,3,6,5]),([w0,w43,w10,w3],[4,5,6,9,10,2,13])]
noncomputable def s1_G3x2:=[([w0,w1,w2,w157],[4,2,9,3,8,10,5,1]),([w211,w0,w2,w3],[4,1,2,9,3,6,5]),([w0,w56,w2,w112],[4,3,8,7,16,2,12]),([w0,w274,w2,w3],[4,16,1,2,3,8]),([w0,w144,w2,w3],[4,1,2,9,3,8]),([w0,w1,w2,w146],[4,1,2,9,3,6,5]),([w0,w257,w2,w3],[4,1,2,9,3,6,5]),([w95,w0,w1,w3],[4,2,1,3,5,6,7]),([w0,w1,w150,w3],[4,6,7,1,2,14,3,5])]
noncomputable def s1_G3x3:=[([w0,w1,w147,w3],[4,1,2,3,9,7,6,5]),([w0,w1,w31,w3],[7,1,3,8,9,6,5]),([w126,w0,w2,w3],[2,1,4,5,6,7]),([w130,w0,w1,w3],[7,1,2,3,6,5,4]),([w127,w0,w2,w3],[2,1,7,3,8,9]),([w0,w268,w2,w3],[4,9,1,2,3,8]),([w0,w1,w2,w149],[4,5,6,7,1,2])]
noncomputable def s1_G3x4:=[([w0,w1,w2,w156],[4,7,3,8,2,5,1]),([w0,w1,w107,w3],[4,3,2,9,5,6,7,1]),([w0,w143,w2,w3],[4,1,2,9,3,6,5]),([w0,w1,w88,w3],[4,1,2,9,3,8])]
noncomputable def s1_G3x5:=[([w0,w1,w89,w3],[2,1,7,3,8,9]),([w0,w1,w65,w35],[4,1,2,7,19,11]),([w0,w142,w1,w3],[7,1,8,3,9,6,5]),([w61,w0,w1,w2],[4,1,2,9,3,6,5]),([w29,w0,w1,w2],[4,1,2,9,3,6,5]),([w97,w0,w1,w3],[4,3,1,2,5,6,7]),([w0,w1,w30,w2],[4,1,9,6,8,3,7,2]),([w0,w262,w2,w3],[4,1,2,9,3,8]),([w0,w1,w57,w2],[4,5,6,7,1,8,3]),([w119,w0,w1,w2],[9,2,1,5,6,3,8])]
noncomputable def s1_D3:=(BN (BL s1_G3x0) (BN (BN (BL s1_G3x1) (BN (BL s1_G3x2) (BL s1_G3x3))) (BN (BL s1_G3x4) (BL s1_G3x5))))
set_option maxHeartbeats 0 in theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C3x1 : K true s1_T s1_t 2 s1_D2 s1_G3x1 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C3x2 : K true s1_T s1_t 2 s1_D2 s1_G3x2 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C3x3 : K true s1_T s1_t 2 s1_D2 s1_G3x3 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C3x4 : K true s1_T s1_t 2 s1_D2 s1_G3x4 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C3x5 : K true s1_T s1_t 2 s1_D2 s1_G3x5 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LN (LL s1_B s1_W s1_I2 s1_C3x0) (LN (LN (LL s1_B s1_W s1_I2 s1_C3x1) (LN (LL s1_B s1_W s1_I2 s1_C3x2) (LL s1_B s1_W s1_I2 s1_C3x3))) (LN (LL s1_B s1_W s1_I2 s1_C3x4) (LL s1_B s1_W s1_I2 s1_C3x5))))
noncomputable def s1_G4x0:=[([w0,w1,w2,w3,w35],[4,1,2,7,9,8,6,3,5,0]),([w0,w1,w2,w10,w3],[4,5,6,7,9,2,8,1,3,0]),([w7,w0,w1,w2,w3],[2,5,1,6,4,3,7,15,8,0]),([w12,w0,w1,w2,w3],[2,1,6,5,7,3,8,4,18]),([w6,w0,w1,w2,w3],[7,5,4,6,2,3,1,8,13,0]),([w36,w0,w1,w2,w3],[7,2,4,1,9,3,6,5,8,11,0])]
noncomputable def s1_G4x1:=[([w42,w0,w1,w2,w3],[3,5,8,6,7,1,10,2,4,0]),([w0,w1,w58,w2,w3],[3,5,8,6,10,7,1,4,2,0]),([w39,w0,w1,w2,w3],[8,3,6,5,4,1,2,7,20]),([w55,w0,w1,w2,w3],[3,8,5,6,7,2,4,1,20]),([w0,w1,w65,w2,w3],[4,1,2,19,7,8,6,5,3,0]),([w103,w0,w1,w2,w3],[2,3,1,8,9,5,7,14,6,0]),([w115,w0,w1,w2,w3],[2,1,8,3,4,5,6,9,17]),([w0,w56,w1,w2,w3],[4,22,3,8,2,6,5,1,0]),([w116,w0,w1,w2,w3],[4,3,7,8,9,1,6,2,5,12,0])]
noncomputable def s1_G4x2:=[([w98,w0,w1,w2,w3],[4,3,9,8,7,2,5,1,6,12,0]),([w60,w0,w1,w2,w3],[1,2,3,8,9,6,4,5,17]),([w0,w1,w2,w90,w3],[1,5,2,6,4,15,3,7,8,0]),([w96,w0,w1,w2,w3],[4,2,9,1,8,5,3,6,11,0])]
noncomputable def s1_G4x3:=[([w0,w43,w1,w2,w3],[4,5,6,21,7,2,8,3,1,0]),([w46,w0,w1,w2,w3],[1,2,5,6,4,8,7,3,18]),([w75,w0,w1,w2,w3],[4,5,7,6,1,8,3,2,13,0]),([w0,w1,w2,w3,w112],[4,3,8,7,9,2,6,1,5,0]),([w0,w1,w2,w3,w158],[2,3,1,8,9,14,5,4,6,0])]
noncomputable def s1_D4:=(BN (BL s1_G4x0) (BN (BN (BL []) (BN (BL s1_G4x1) (BL s1_G4x2))) (BL s1_G4x3)))
set_option maxHeartbeats 0 in theorem s1_C4x0 : K true s1_T s1_t 3 s1_D3 s1_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C4x1 : K true s1_T s1_t 3 s1_D3 s1_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C4x2 : K true s1_T s1_t 3 s1_D3 s1_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C4x3 : K true s1_T s1_t 3 s1_D3 s1_G4x3 = true := rfl
theorem s1_I4 : LevelNT true s1_T 4 s1_D4 := (LN (LL s1_B s1_W s1_I3 s1_C4x0) (LN (LN levelEmpty (LN (LL s1_B s1_W s1_I3 s1_C4x1) (LL s1_B s1_W s1_I3 s1_C4x2))) (LL s1_B s1_W s1_I3 s1_C4x3)))
noncomputable def s1_G5x0:=[([w0,w1,w2,w3],[4,2,1,8,3,6,5,7,9,0])]
noncomputable def s1_D5:=(BL s1_G5x0)
theorem s1_C5x0 : K true s1_T s1_t 4 s1_D4 s1_G5x0 = true := rfl
theorem s1_I5 : LevelNT true s1_T 5 s1_D5 := (LL s1_B s1_W s1_I4 s1_C5x0)
theorem s1_L : LowN true s1_R s1_T 6 := lowSearchT s1_B s1_I5 5 (rfl)
def s2_T : Nat := 0xeaaaeaa8eaaaeaa8eaaaeaa8eaaaeaa8
def s2_R : List Nat := [0,1,2,3,4]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,6,[0,1,2,3])]
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s2_B s1_B s1_L rfl,by simp⟩
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s2_t : Tabs := (1,0,s2_C.map (mkCut true s2_Z),RE,RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D5 : BTree StP := BL []
theorem s2_I5 : LevelNT true s2_T 5 s2_D5 := levelEmpty
noncomputable def s2_G6x0:=[([w0,w1,w2,w3,w4],[1])]
noncomputable def s2_D6:=(BL s2_G6x0)
theorem s2_C6x0 : K true s2_T s2_t 5 s2_D5 s2_G6x0 = true := rfl
theorem s2_I6 : LevelNT true s2_T 6 s2_D6 := (LL s2_B s2_W s2_I5 s2_C6x0)
theorem s2_L : LowN true s2_R s2_T 7 := lowSearchT s2_B s2_I6 48 (rfl)
def s3_T : Nat := 0xeaa8c888eaa8c888eaa8c888eaa8c888
def s3_R : List Nat := [0,1,2,3,4]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,5,21)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,6,[0,1,2,3])]
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s3_B s1_B s1_L rfl,by simp⟩
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s3_t : Tabs := (1,0,s3_C.map (mkCut true s3_Z),RE,RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D5 : BTree StP := BL []
theorem s3_I5 : LevelNT true s3_T 5 s3_D5 := levelEmpty
noncomputable def s3_G6x0:=[([w0,w1,w2,w3,w4],[1])]
noncomputable def s3_D6:=(BL s3_G6x0)
theorem s3_C6x0 : K true s3_T s3_t 5 s3_D5 s3_G6x0 = true := rfl
theorem s3_I6 : LevelNT true s3_T 6 s3_D6 := (LL s3_B s3_W s3_I5 s3_C6x0)
theorem s3_L : LowN true s3_R s3_T 7 := lowSearchT s3_B s3_I6 48 (rfl)
def s4_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  intro s hs; cases hs
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s4_t : Tabs := (0,6,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RL (5,4)) (RL (6,2))) (RL (3,2))) (RN (RN (RL (6,4)) (RL (5,1))) (RL (3,1)))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D2 : BTree StP := BL []
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := levelEmpty
noncomputable def s4_G3x0:=[([w0,w1,w2],[1,3,2,4,5,6])]
noncomputable def s4_D3:=(BL s4_G3x0)
theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
theorem s4_L : LowN true s4_R s4_T 4 := lowSearchT s4_B s4_I3 63 (rfl)
def s5_T : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s5_B s4_B s4_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s5_t : Tabs := (1,0,s5_C.map (mkCut true s5_Z),RE,RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D3 : BTree StP := BL []
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := levelEmpty
noncomputable def s5_G4x0:=[([w0,w1,w2,w3],[1])]
noncomputable def s5_D4:=(BL s5_G4x0)
theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LL s5_B s5_W s5_I3 s5_C4x0)
theorem s5_L : LowN true s5_R s5_T 5 := lowSearchT s5_B s5_I4 5 (rfl)
def s6_T : Nat := 0xa880a880a880a880a880a880a880a880
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s6_B s4_B s4_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s6_t : Tabs := (1,0,s6_C.map (mkCut true s6_Z),RE,RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D3 : BTree StP := BL []
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := levelEmpty
noncomputable def s6_G4x0:=[([w0,w1,w2,w3],[1])]
noncomputable def s6_D4:=(BL s6_G4x0)
theorem s6_C4x0 : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := rfl
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LL s6_B s6_W s6_I3 s6_C4x0)
theorem s6_L : LowN true s6_R s6_T 5 := lowSearchT s6_B s6_I4 5 (rfl)
def s7_T : Nat := 0xeac8eac8eac8eac8eac8eac8eac8eac8
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  intro s hs; cases hs
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s7_t : Tabs := (0,9,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RL (3,2)) (RL (9,5))) (RL (9,8))) (RN (RL (9,12)) (RL (6,12)))) (RN (RN (RL (3,1)) (RL (6,4))) (RN (RL (6,2)) (RL (9,1))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D2 : BTree StP := BL []
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := levelEmpty
noncomputable def s7_G3x0:=[([w0,w1,w2,w3],[1,2,4,5,8,3,6,7,9])]
noncomputable def s7_D3:=(BL s7_G3x0)
theorem s7_C3x0 : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := rfl
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_C3x0)
theorem s7_L : LowN true s7_R s7_T 4 := lowSearchT s7_B s7_I3 5 (rfl)
def s8_T : Nat := 0xe8a8e8a8e8a8e8a8e8a8e8a8e8a8e8a8
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s8_B s4_B s4_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s8_t : Tabs := (1,0,s8_C.map (mkCut true s8_Z),RE,RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D3 : BTree StP := BL []
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := levelEmpty
noncomputable def s8_G4x0:=[([w0,w1,w2,w3],[1])]
noncomputable def s8_D4:=(BL s8_G4x0)
theorem s8_C4x0 : K true s8_T s8_t 3 s8_D3 s8_G4x0 = true := rfl
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := (LL s8_B s8_W s8_I3 s8_C4x0)
theorem s8_L : LowN true s8_R s8_T 5 := lowSearchT s8_B s8_I4 5 (rfl)
def s9_T : Nat := 0xeaaae8a8eaaae8a8eaaae8a8eaaae8a8
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14),(4,1,17)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[0,1,2,3])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s9_B s8_B s8_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s9_t : Tabs := (1,0,s9_C.map (mkCut true s9_Z),RE,RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D4 : BTree StP := BL []
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := levelEmpty
noncomputable def s9_G5x0:=[([w0,w1,w2,w3,w4],[1])]
noncomputable def s9_D5:=(BL s9_G5x0)
theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LL s9_B s9_W s9_I4 s9_C5x0)
theorem s9_L : LowN true s9_R s9_T 6 := lowSearchT s9_B s9_I5 48 (rfl)
def s10_T : Nat := 0xfeeafeeafeeafeeafeeafeeafeeafeea
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s10_B s4_B s4_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s10_t : Tabs := (1,0,s10_C.map (mkCut true s10_Z),RE,RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D3 : BTree StP := BL []
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := levelEmpty
noncomputable def s10_G4x0:=[([w0,w1,w2,w3],[1])]
noncomputable def s10_D4:=(BL s10_G4x0)
theorem s10_C4x0 : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := rfl
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LL s10_B s10_W s10_I3 s10_C4x0)
theorem s10_L : LowN true s10_R s10_T 5 := lowSearchT s10_B s10_I4 5 (rfl)
def s11_T : Nat := 0xeaaae8a8eaa8c888eaaae8a8eaa8c888
def s11_R : List Nat := [0,1,2,3,4,5]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,5,21),(5,5,37)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,7,[0,1,2,3,5]),(0xffff000000000000ffff0000,6,[0,1,2,3]),(0xffffffff00000000ffffffff,7,[0,1,2,3,4]),(0xff00ff0000000000ff00ff0000000000,5,[0,1,2,4]),(0x22222222222222222222222222222222,5,[4,2,5,3]),(0x330033003300330033003300330033,5,[0,2,4,5]),(0xf0f00000f0f00000f0f00000f0f0,4,[0,1,3,5]),(0xf0f0f0f000000000f0f0f0f0,4,[0,1,3,4]),(0xffffffff00000000ffffffff00000000,6,[0,1,2,3,4]),(0xff000000ff000000ff000000ff00,5,[1,0,2,5]),(0xffff000000000000ffff00000000,5,[0,1,2,3]),(0xaa00aa00aa00aa00aa00aa00aa00aa,5,[1,2,4,5]),(0x220022002200220022002200220022,4,[2,4,5]),(0xff00000000000000ff0000000000,4,[0,1,2])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s11_B s2_B s2_L rfl,mkSlice (w:=16) s11_B s1_B s1_L rfl,mkSlice (w:=0) s11_B s3_B s3_L rfl,mkSlice (w:=40) s11_B s5_B s5_L rfl,mkSlice (w:=1) s11_B s5_B s5_L rfl,mkSlice (w:=0) s11_B s6_B s6_L rfl,mkSlice (w:=4) s11_B s7_B s7_L rfl,mkSlice (w:=4) s11_B s7_B s7_L rfl,mkSlice (w:=32) s11_B s9_B s9_L rfl,mkSlice (w:=8) s11_B s8_B s8_L rfl,mkSlice (w:=32) s11_B s8_B s8_L rfl,mkSlice (w:=1) s11_B s10_B s10_L rfl,mkSlice (w:=1) s11_B s4_B s4_L rfl,mkSlice (w:=40) s11_B s4_B s4_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (1,[(0,0,2),(1,4,3)]))) (RN (RL (0,[(0,0,2),(1,5,3)])) (RL (0,[(1,0,1),(2,5,2)])))) (RN (RN (RL (2,[(3,1,2)])) (RL (1,[(1,0,2),(2,4,3)]))) (RL (2,[(3,1,3)])))) (RN (RN (RN (RL (4,[])) (RL (0,[(0,1,3)]))) (RN (RL (0,[(1,0,2)])) (RL (2,[(0,0,1),(1,5,3)])))) (RN (RN (RL (0,[(2,0,2)])) (RL (0,[(1,0,2),(0,5,3)]))) (RL (0,[(2,0,4),(1,5,2)]))))) (RN (RN (RN (RN (RL (7,[])) (RL (1,[(0,0,1),(3,4,2)]))) (RN (RL (1,[(2,0,2)])) (RL (0,[(0,0,1)])))) (RN (RN (RL (1,[(0,0,1)])) (RL (2,[(3,0,1)]))) (RL (2,[(0,0,1)])))) (RN (RN (RN (RL (8,[])) (RL (2,[(3,1,3),(3,5,2)]))) (RL (2,[(1,0,1),(0,5,2)]))) (RN (RN (RL (2,[(3,1,2),(3,5,3)])) (RL (2,[(0,0,3),(3,5,2)]))) (RL (1,[(0,2,3)])))))) (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(3,2,3),(1,5,1)]))) (RN (RL (0,[(3,1,2),(3,5,3)])) (RL (0,[(1,0,1),(0,5,2)])))) (RN (RN (RL (1,[(0,1,2)])) (RL (0,[(0,0,2),(1,5,4)]))) (RL (0,[(2,2,3)])))) (RN (RN (RN (RL (2,[])) (RL (0,[(1,1,4),(0,5,0),(1,3,6)]))) (RL (2,[(0,0,1),(3,5,2)]))) (RN (RN (RL (1,[(3,1,2),(1,4,3)])) (RL (1,[(1,0,1),(0,4,3)]))) (RL (0,[(0,0,2),(3,5,1)]))))) (RN (RN (RN (RN (RL (11,[])) (RL (1,[(3,1,2),(3,4,3)]))) (RN (RL (0,[(3,0,2)])) (RL (1,[(0,0,2),(3,4,3)])))) (RN (RN (RL (1,[(2,1,2)])) (RL (2,[(2,0,1)]))) (RL (0,[(2,0,4),(1,5,1),(3,2,6)])))) (RN (RN (RN (RL (2,[(0,0,2)])) (RL (1,[(0,0,1),(3,4,3)]))) (RL (2,[(0,0,3)]))) (RN (RN (RL (2,[(3,0,2)])) (RL (0,[(3,0,3)]))) (RL (2,[(0,2,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (10,[])) (RL (1,[(3,2,3),(1,4,1)]))) (RN (RL (2,[(0,0,2),(1,5,3)])) (RL (1,[(1,0,1),(0,4,2)])))) (RN (RN (RL (0,[(0,0,2)])) (RL (0,[(0,0,3)]))) (RL (0,[(1,2,3)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(0,2,3)]))) (RL (0,[(0,0,2),(3,5,3)]))) (RN (RN (RL (2,[(0,0,2),(3,5,3)])) (RL (0,[(1,0,1)]))) (RL (1,[(1,0,2)]))))) (RN (RN (RN (RN (RL (12,[])) (RL (0,[(0,0,1),(3,5,2)]))) (RN (RL (0,[(3,1,2),(1,5,3)])) (RL (1,[(2,1,2),(1,4,3)])))) (RN (RN (RL (1,[(1,0,1)])) (RL (1,[(2,0,1)]))) (RL (2,[(2,2,3)])))) (RN (RN (RN (RL (13,[])) (RL (0,[(3,1,3)]))) (RL (2,[(0,1,3)]))) (RN (RN (RL (1,[(3,0,2)])) (RL (0,[(2,0,4),(1,5,1),(3,3,6)]))) (RL (0,[(1,0,2),(2,5,1)])))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(2,1,2),(3,5,3)]))) (RN (RL (1,[(0,0,2),(1,4,1)])) (RL (1,[(0,1,2),(1,1,2)])))) (RN (RN (RL (0,[(3,1,2)])) (RL (1,[(3,0,1)]))) (RL (3,[(0,0,3),(1,4,1)])))) (RN (RN (RN (RL (0,[])) (RL (0,[(3,1,3),(3,5,2)]))) (RL (2,[(1,0,1)]))) (RN (RN (RL (0,[(1,1,2)])) (RL (0,[(0,0,3),(3,5,2)]))) (RL (0,[(1,1,4),(0,5,0),(1,2,6)]))))) (RN (RN (RN (RN (RL (9,[])) (RL (0,[(3,2,3)]))) (RN (RL (1,[(1,1,2)])) (RL (2,[(0,0,1),(3,5,3)])))) (RN (RN (RL (1,[(0,0,2)])) (RL (0,[(1,0,2),(0,5,1)]))) (RL (1,[(1,0,2),(2,4,1)])))) (RN (RN (RN (RL (1,[(3,1,2)])) (RL (0,[(0,0,1),(1,5,2)]))) (RL (2,[(3,0,3)]))) (RN (RN (RL (0,[(0,0,2),(1,5,1)])) (RL (2,[(1,0,1),(0,5,3)]))) (RL (1,[(3,2,3)]))))))))
def s11_t : Tabs := (105,71,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RN (RN (RN (RL (14,10)) (RL (11,1))) (RL (19,18))) (RN (RL (49,33)) (RL (14,20)))) (RN (RN (RL (14,12)) (RL (30,22))) (RN (RL (46,44)) (RL (23,22))))) (RN (RN (RN (RN (RL (3,2)) (RL (30,10))) (RL (21,1))) (RN (RL (7,5)) (RL (14,36)))) (RN (RN (RL (3,1)) (RL (3,9))) (RN (RL (25,13)) (RL (35,6)))))) (RN (RN (RN (RN (RN (RL (49,17)) (RL (7,2))) (RL (46,60))) (RN (RL (37,33)) (RL (37,44)))) (RN (RN (RL (37,36)) (RL (45,13))) (RN (RL (30,26)) (RL (14,26))))) (RN (RN (RN (RN (RL (19,17)) (RL (35,5))) (RL (3,5))) (RN (RL (21,13)) (RL (15,13)))) (RN (RN (RL (21,5)) (RL (29,28))) (RN (RL (7,6)) (RL (30,60))))))) (RN (RN (RN (RN (RN (RN (RL (25,9)) (RL (11,2))) (RL (37,1))) (RN (RL (21,17)) (RL (3,0)))) (RN (RN (RL (21,20)) (RL (21,28))) (RN (RL (46,42)) (RL (53,52))))) (RN (RN (RN (RN (RL (14,6)) (RL (19,6))) (RL (3,6))) (RN (RL (46,38)) (RL (45,41)))) (RN (RN (RL (37,13)) (RL (25,10))) (RN (RL (14,13)) (RL (7,17)))))) (RN (RN (RN (RN (RN (RL (25,17)) (RL (46,10))) (RL (37,41))) (RN (RL (35,34)) (RL (11,10)))) (RN (RN (RL (25,24)) (RL (11,9))) (RN (RL (49,48)) (RL (7,1))))) (RN (RN (RN (RL (35,33)) (RL (14,42))) (RN (RL (30,28)) (RL (30,18)))) (RN (RN (RL (37,5)) (RL (29,13))) (RN (RL (25,41)) (RL (23,33)))))))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D3 : BTree StP := BL []
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := levelEmpty
noncomputable def s11_G4x0:=[([w194,w0,w17,w2,w3],[31,7,4,8,9,5,6,1,72,79]),([w125,w11,w19,w2,w3],[10,11,12,30,7,6,1,14,36,77])]
noncomputable def s11_D4:=(BL s11_G4x0)
theorem s11_C4x0 : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LL s11_B s11_W s11_I3 s11_C4x0)
noncomputable def s11_G5x0:=[([w0,w1,w31,w3,w4,w344],[5,13,1,6,2,4,12,20,8,38,7,29,14,32,15,84,72,78]),([w0,w1,w31,w3,w4,w33],[5,13,1,6,4,12,20,7,8,32,15,81,38,14,72,78]),([w197,w0,w1,w2,w3,w4],[1,6,2,4,9,7,3,5,10,8,38,12,29,82,74,73]),([w92,w11,w19,w1,w2,w3],[17,8,30,6,10,4,11,5,19,46,1,34,14,77,85]),([w0,w1,w50,w2,w313,w5],[5,3,10,1,6,19,2,13,20,9,8,23,14,80,75,74]),([w9,w68,w0,w2,w3,w16],[7,1,6,8,18,4,2,24,10,11,20,76]),([w0,w1,w279,w2,w3,w4],[12,1,5,6,4,8,3,19,107,9,72]),([w229,w0,w1,w2,w3,w4],[1,13,4,6,2,9,3,10,5,19,11,7,29,72]),([w0,w1,w30,w2,w4,w159],[10,13,1,4,5,14,19,7,27,12,72,8,32,23,74]),([w0,w1,w277,w2,w3,w4],[9,5,1,3,7,6,2,4,38,12,8,29,74,82,73]),([w79,w0,w17,w2,w3,w5],[5,7,4,11,13,1,3,6,48,8,14,72,73]),([w68,w0,w41,w2,w3,w4],[5,13,1,4,2,8,6,17,30,76,38,33,14,15,84])]
noncomputable def s11_G5x1:=[([w37,w0,w1,w3,w4,w336],[5,13,1,6,10,2,16,4,9,29,7,8,14,32,83]),([w225,w0,w1,w2,w3,w4],[5,1,3,13,6,10,4,2,9,7,29,74,82,73]),([w0,w252,w1,w2,w3,w4],[9,10,1,3,7,6,5,4,2,29,74,82,73]),([w23,w0,w87,w2,w3,w5],[9,1,6,4,19,2,11,25,22,5,73,107,72,80])]
noncomputable def s11_G5x2:=[([w37,w0,w1,w3,w4,w33],[5,13,1,6,10,4,7,8,32,15,81,9,14,75]),([w63,w0,w1,w2,w111,w4],[9,15,10,52,1,4,6,51,36,16,8,24,32,77,176,79,146]),([w29,w0,w1,w2,w4,w161],[13,1,4,5,14,12,3,9,7,27,72,38,10,8,74]),([w23,w0,w1,w2,w319,w5],[9,1,6,19,23,11,25,22,5,2,30,74,80,136,79,75]),([w0,w17,w2,w154,w3,w8],[11,4,7,5,6,1,46,29,8,23,53,72,19,93,77,123,76])]
noncomputable def s11_G5x3:=[([w28,w0,w24,w3,w4,w8],[17,5,12,8,2,6,4,1,39,76,15,77]),([w7,w23,w1,w151,w3,w5],[9,6,3,38,11,1,16,7,30,19,51,5,23,25,26,14,77,72]),([w0,w70,w17,w10,w3,w5],[5,4,3,7,6,2,1,11,39,46,18,40,71,14,72,80]),([w91,w67,w0,w1,w2,w4],[12,4,6,11,13,1,18,7,16,5,9,36,79,165]),([w176,w48,w0,w1,w2,w4],[6,9,7,1,18,2,11,28,14,32,79,81,76]),([w0,w70,w17,w2,w3,w8],[5,4,7,6,31,8,19,2,11,46,1,29,76,73,72,0]),([w177,w23,w0,w1,w2,w5],[4,22,9,1,16,7,18,3,10,11,25,152]),([w0,w1,w50,w2,w3,w331],[5,1,6,10,4,19,2,13,8,7,29,14,84,77]),([w219,w137,w0,w1,w2,w4],[13,36,2,1,9,4,85,8,3,12,7,29]),([w128,w0,w261,w1,w2,w4],[5,1,2,36,10,4,85,3,12,7,29]),([w79,w23,w0,w2,w3,w5],[7,25,3,6,1,18,4,16,10,11,14,127]),([w68,w48,w0,w2,w3,w4],[13,1,18,4,6,2,9,17,11,28,76])]
noncomputable def s11_G5x4:=[([w69,w11,w19,w1,w2,w3],[10,30,8,6,12,4,5,1,32,46,19,34,52,72]),([w61,w0,w1,w2,w4,w33],[10,13,1,6,5,2,16,9,3,12,36,7,8,29,74,81]),([w29,w0,w1,w2,w4,w33],[13,1,6,10,5,2,14,9,3,36,7,8,59,74,81]),([w0,w1,w30,w2,w4,w33],[10,13,1,6,5,2,19,8,12,74,7,59,32,23,81]),([w28,w6,w0,w3,w16,w8],[10,8,6,5,2,18,4,85,19,1,7,11,75]),([w23,w0,w1,w2,w3,w339],[9,1,6,4,19,2,11,25,95,29,30,14,73,77]),([w0,w30,w2,w59,w4,w5],[10,1,4,13,14,11,3,12,27,72,75,8,73]),([w40,w102,w1,w2,w3,w5],[9,5,16,10,8,4,3,72,52,21,14,80,79,73]),([w0,w31,w87,w3,w4,w5],[5,3,6,2,1,4,13,12,16,38,20,29,8,14,80]),([w0,w31,w59,w3,w4,w5],[5,3,6,24,4,13,12,16,72,38,20,8,14,80]),([w29,w0,w87,w2,w4,w5],[9,1,4,5,14,12,8,3,11,27,72,75,73])]
noncomputable def s11_G5x5:=[([w0,w1,w44,w2,w310,w4],[10,5,6,18,1,8,173,14,79,80]),([w0,w57,w2,w59,w4,w5],[4,5,13,1,2,16,6,11,3,10,29,8,75,73]),([w0,w1,w57,w2,w4,w33],[5,4,10,6,13,1,2,19,8,7,29,32,15,74]),([w0,w1,w50,w2,w309,w5],[5,3,10,1,18,6,4,16,20,9,13,8,14]),([w101,w19,w1,w2,w3,w4],[10,9,5,6,17,4,15,8,30,80,14,24,76])]
noncomputable def s11_G5x6:=[([w9,w188,w0,w1,w2,w3],[9,7,4,6,3,16,20,11,5,84,76]),([w168,w23,w0,w1,w2,w3],[9,16,6,7,26,18,4,25,14,10,17,11,76,81]),([w6,w0,w2,w14,w16,w8],[5,23,10,8,14,7,77,11]),([w63,w0,w1,w74,w3,w4],[9,6,4,10,16,1,3,38,24,11,34,36,131,76]),([w69,w0,w1,w2,w111,w4],[9,15,12,4,6,8,32,10,1,52,24]),([w121,w133,w0,w1,w3,w4],[13,4,6,2,9,1,11,28,34,5,27,7,76])]
noncomputable def s11_G5x7:=[([w64,w11,w1,w2,w110,w5],[23,9,3,14,1,12,4,6,77,30,46,25]),([w202,w40,w0,w2,w3,w5],[13,1,16,9,6,3,12,7,48,10,28,36,14,72]),([w125,w19,w0,w2,w3,w4],[8,24,6,1,2,13,10,12,15,5,14,7,36,72,0]),([w6,w0,w73,w14,w4,w5],[10,23,14,1,38,7,9,6,36,39,49,53,61,8,4,22,32]),([w7,w23,w24,w2,w3,w5],[15,16,12,3,6,77,30,9,1,14]),([w13,w217,w0,w1,w2,w3],[5,6,10,4,17,13,9,76,24,79,81,75]),([w0,w24,w2,w15,w16,w5],[12,1,23,7,14,3,20,17,77,30]),([w81,w0,w2,w315,w4,w5],[23,5,39,14,3,9,6,4,10,2,77,11])]
noncomputable def s11_G5x8:=[([w9,w0,w1,w2,w288,w3],[9,7,4,6,18,3,11,12,72,61,81,78,84]),([w76,w67,w0,w1,w3,w4],[5,6,2,4,1,3,16,13,34,9,36,30,33,7,76,126]),([w7,w23,w1,w2,w15,w5],[5,9,3,23,14,77,30,1,6,25]),([w215,w11,w0,w1,w2,w3],[9,6,18,13,17,5,31,4,76,10,7,79,81,78]),([w77,w0,w17,w2,w3,w8],[5,7,4,11,6,8,1,2,19,72,46,37,76,77,123]),([w93,w19,w1,w2,w3,w4],[10,9,1,11,6,4,3,8,15,51,24,2,73]),([w0,w24,w2,w15,w4,w8],[12,1,5,8,23,3,14,6,4,2,77]),([w0,w1,w105,w155,w3,w4],[10,6,4,1,5,39,12,171,38,13,34,32,76])]
noncomputable def s11_G5x9:=[([w0,w1,w44,w2,w311,w4],[10,5,1,6,8,3,98,19,34,79,80]),([w81,w0,w2,w14,w4,w5],[9,23,5,3,14,10,4,2,77,11,72]),([w0,w1,w50,w2,w3,w329],[5,6,10,4,16,13,21,17,9,76,1,14,81]),([w0,w41,w2,w108,w3,w4],[9,3,5,1,4,6,2,7,38,30,33,15,80,73]),([w193,w0,w1,w44,w2,w3],[5,1,18,12,2,6,4,81,9]),([w13,w0,w255,w1,w2,w3],[5,6,10,4,17,13,9,76,24,79,81,75]),([w118,w0,w17,w2,w10,w5],[11,14,3,5,1,4,22,2,9,46,77]),([w11,w19,w1,w2,w74,w3],[17,30,6,4,10,8,12,11,46,38,19,5,14,1,80,0]),([w122,w0,w17,w2,w3,w8],[11,4,7,5,6,72,8,1,46,19,37,23,53,76]),([w6,w0,w20,w3,w16,w8],[5,6,18,8,4,11,2,10,85,1,64,72]),([w187,w0,w1,w2,w3,w8],[11,18,4,6,5,3,25,10,81,64,9,72,80,84])]
noncomputable def s11_G5x10:=[([w11,w0,w259,w1,w2,w3],[9,6,7,4,17,5,11,81,10,76,73,78,80,79]),([w0,w105,w44,w10,w3,w4],[10,6,4,2,3,39,1,5,12,19,27,76,80]),([w0,w1,w20,w74,w3,w4],[10,39,2,4,6,25,11,3,12,13,35,1,131,72,73]),([w173,w82,w1,w2,w4,w5],[13,38,23,3,14,9,12,4,22,2,30,7,8,78]),([w0,w1,w2,w289,w3,w8],[10,4,6,8,3,16,25,11,12,81,13,73,80]),([w129,w7,w23,w1,w3,w5],[16,18,9,6,3,7,11,1,5,30,51,12,25,14,72,77]),([w63,w11,w19,w1,w2,w3],[10,30,4,8,5,1,12,19,32,46,38,52,6,92,77,85,72]),([w48,w233,w0,w1,w2,w3],[9,7,1,18,2,4,6,81,5])]
noncomputable def s11_G5x11:=[([w82,w1,w2,w15,w4,w5],[9,12,38,23,3,4,14,7,2,77,30,8,72]),([w76,w0,w1,w25,w3,w4],[5,13,4,6,2,9,76,1,33,7,126,72]),([w48,w0,w1,w2,w316,w4],[9,7,1,23,6,3,11,19,5,34,28,2,79,80,81]),([w91,w0,w84,w1,w2,w4],[12,31,4,6,13,15,32,21,1,7]),([w0,w24,w20,w3,w4,w8],[12,8,15,6,4,5,1,3,39,25,2,27,16,80])]
noncomputable def s11_D5:=(BN (BN (BN (BN (BL s11_G5x0) (BL s11_G5x1)) (BL s11_G5x2)) (BN (BL s11_G5x3) (BN (BL s11_G5x4) (BL s11_G5x5)))) (BN (BN (BN (BL s11_G5x6) (BL s11_G5x7)) (BL s11_G5x8)) (BN (BL s11_G5x9) (BN (BL s11_G5x10) (BL s11_G5x11)))))
set_option maxHeartbeats 0 in theorem s11_C5x0 : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x1 : K true s11_T s11_t 4 s11_D4 s11_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x2 : K true s11_T s11_t 4 s11_D4 s11_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x3 : K true s11_T s11_t 4 s11_D4 s11_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x4 : K true s11_T s11_t 4 s11_D4 s11_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x5 : K true s11_T s11_t 4 s11_D4 s11_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x6 : K true s11_T s11_t 4 s11_D4 s11_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x7 : K true s11_T s11_t 4 s11_D4 s11_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x8 : K true s11_T s11_t 4 s11_D4 s11_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x9 : K true s11_T s11_t 4 s11_D4 s11_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x10 : K true s11_T s11_t 4 s11_D4 s11_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C5x11 : K true s11_T s11_t 4 s11_D4 s11_G5x11 = true := rfl
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LN (LN (LN (LN (LL s11_B s11_W s11_I4 s11_C5x0) (LL s11_B s11_W s11_I4 s11_C5x1)) (LL s11_B s11_W s11_I4 s11_C5x2)) (LN (LL s11_B s11_W s11_I4 s11_C5x3) (LN (LL s11_B s11_W s11_I4 s11_C5x4) (LL s11_B s11_W s11_I4 s11_C5x5)))) (LN (LN (LN (LL s11_B s11_W s11_I4 s11_C5x6) (LL s11_B s11_W s11_I4 s11_C5x7)) (LL s11_B s11_W s11_I4 s11_C5x8)) (LN (LL s11_B s11_W s11_I4 s11_C5x9) (LN (LL s11_B s11_W s11_I4 s11_C5x10) (LL s11_B s11_W s11_I4 s11_C5x11)))))
noncomputable def s11_G6x0:=[([w241,w0,w1,w2,w3,w4,w5],[7,5,3,9,18,1,15,6,12,72,20,8,23,14,83,75,82,84]),([w11,w0,w1,w70,w2,w3,w5],[7,4,3,6,2,11,19,31,72,12,29,5,8,1,14,80,81,73]),([w11,w0,w141,w1,w2,w3,w5],[7,1,3,18,4,6,8,11,5,10,2,72,14,81,73]),([w99,w40,w0,w1,w2,w3,w5],[9,8,3,6,12,10,4,16,2,1,19,29,17,28,14,72,73,92]),([w69,w19,w0,w1,w2,w3,w4],[9,15,8,6,4,17,12,10,3,1,5,19,34,24,72,0]),([w137,w0,w1,w2,w3,w4],[9,1,6,17,8,19,4,3,12,31,73,95,74,0]),([w18,w0,w1,w2,w15,w5],[77,1,6,2,3,14,13,9,36,17,42,28,23,8,79,104,73]),([w22,w0,w1,w2,w15,w4],[77,1,3,14,8,2,9,42,5,105,23,7,27,74,73,81]),([w94,w46,w1,w2,w3,w4,w5],[3,9,7,4,2,5,19,10,72,12,20,1,8,29,14,79,73]),([w21,w0,w1,w2,w14,w4],[77,98,11,3,14,9,5,85,73,76]),([w0,w85,w2,w3,w16,w5],[77,85,10,1,3,16,54,12,11,2,15,79]),([w40,w0,w1,w2,w317,w5],[77,1,85,13,6,9,2,36,3,14,48,12,4,10])]
noncomputable def s11_G6x1:=[([w0,w1,w271,w31,w3,w4,w5],[5,13,3,6,57,4,16,1,7,41,30,20,8,15,29,2,14,80,72,83,116,0]),([w0,w1,w31,w32,w3,w4,w5],[5,13,3,1,6,57,4,16,7,41,83,30,20,8,15,14,72,80,116,0]),([w28,w0,w1,w2,w3,w16,w8],[10,4,5,17,6,18,35,85,76,3,11,24,75,81,0]),([w13,w99,w0,w1,w2,w3,w5],[10,4,3,20,2,9,8,19,72,7,29,1,12,14,73,80,79,75,81]),([w223,w37,w0,w1,w3,w4,w5],[5,24,8,41,3,10,6,16,1,15,36,29,2,12,11,14,83,114,0]),([w164,w37,w0,w1,w3,w4,w5],[5,9,6,2,8,4,10,15,3,16,19,34,11,7,22,17,82]),([w186,w0,w1,w2,w3,w4,w5],[13,5,4,3,1,24,2,10,6,16,78,20,8,29,14,73,83,74,82]),([w13,w22,w0,w1,w2,w51,w3],[4,3,10,5,8,9,85,18,24,2,23,73,72,81,77,0]),([w28,w0,w1,w10,w3,w4,w8],[5,12,17,4,6,1,18,2,25,76,75,3,8,35,84])]
noncomputable def s11_G6x2:=[([w21,w11,w0,w1,w2,w52,w3],[4,3,7,5,11,9,85,18,13,10,2,23,73,72,81,77,0]),([w123,w0,w1,w30,w2,w4,w5],[5,14,10,6,13,1,2,19,18,23,12,11,7,8,27,32,109,100,79,73,0]),([w113,w0,w1,w30,w2,w4,w5],[5,2,13,1,19,23,10,12,11,8,17,21,98,18,14,74,7,76]),([w205,w0,w1,w2,w3,w4,w5],[5,13,6,18,3,1,15,10,7,72,12,11,44,8,23,14,83,78,73,82]),([w6,w0,w73,w3,w4,w5],[12,11,6,2,3,9,1,15,16,4,7,39,22,80,24,25,8,17,75,0]),([w42,w0,w1,w2,w3,w4,w33],[1,6,2,19,9,10,12,24,4,5,13,74,30,11,29,14,32,15,72,75,81,0]),([w0,w1,w58,w2,w3,w4,w33],[1,4,2,19,5,13,6,20,8,30,10,33,78,9,7,29,14,32,15,72,74,81,0]),([w39,w0,w1,w2,w3,w4,w33],[1,6,2,19,4,9,5,24,20,10,13,50,33,29,14,32,15,74,72,81,80,75,0]),([w55,w0,w1,w2,w3,w4,w33],[19,4,2,1,6,10,13,12,8,5,9,75,50,11,7,29,14,32,15,72,74,81,0]),([w23,w0,w1,w2,w151,w3,w5],[9,6,3,7,4,11,16,18,129,29,2,25,1,77,14,72,0]),([w48,w0,w1,w2,w297,w3,w4],[9,6,2,4,7,28,11,17,18,76,34,3,1,77,0]),([w128,w0,w1,w2,w3,w4],[5,1,6,17,10,19,4,3,9,13,73,87,74,0])]
noncomputable def s11_G6x3:=[([w166,w0,w1,w31,w3,w4,w5],[5,21,6,2,4,8,31,15,3,12,16,20,7,34,22,17,82,84]),([w26,w0,w1,w31,w3,w4,w5],[5,21,6,2,4,3,7,31,15,12,84,82,16,20,8,22,17]),([w0,w24,w2,w3,w16,w5],[77,2,1,3,16,12,6,15,20,103,4,26,22,31,30,17,81,73]),([w0,w24,w2,w3,w4,w8],[77,2,1,3,16,12,31,15,6,4,27,17,73,81,0]),([w0,w140,w1,w2,w3,w4,w5],[10,3,13,4,20,1,72,130,12,9,8,14,78,74,82]),([w0,w1,w70,w2,w3,w4,w5],[12,13,6,2,3,4,11,19,72,5,10,7,8,1,29,14,75,82,84]),([w0,w141,w1,w2,w3,w4,w5],[10,4,13,1,15,3,6,5,18,7,11,72,8,14,83,73,82]),([w0,w1,w2,w14,w16,w5],[77,85,1,5,11,2,3,14,7,36,23,17,49,109]),([w28,w6,w0,w1,w3,w4,w8],[10,17,6,5,4,1,18,2,8,19,3,76,75,74,73,0]),([w216,w0,w1,w2,w3,w4,w5],[9,5,3,7,4,2,19,72,12,1,20,8,29,14,78,74,82])]
noncomputable def s11_G6x4:=[([w61,w0,w1,w32,w2,w4,w5],[10,13,41,3,24,5,22,16,1,12,36,11,8,18,15,29,2,175,0]),([w0,w1,w2,w15,w16,w5],[77,1,2,3,14,12,24,17,51,36,7,79,35,23,5,104,81,73]),([w29,w0,w1,w32,w2,w4,w5],[13,41,5,14,24,10,3,1,2,79,36,11,8,18,23,59,73,97,0]),([w114,w29,w0,w1,w2,w4,w5],[21,2,1,5,19,9,23,12,11,8,17,105,10,18,14,7,74]),([w184,w0,w1,w50,w2,w3,w5],[10,6,3,20,4,13,21,16,2,1,9,8,18,29,14,77,81,72,0]),([w185,w0,w1,w44,w2,w3,w4],[5,17,6,10,4,8,76,3,1,18,34,94,77,72,0]),([w0,w1,w30,w32,w2,w4,w5],[10,13,41,14,5,1,2,19,79,12,11,7,8,18,23,59,32,75,73,100,0]),([w6,w0,w2,w3,w16,w8],[5,6,8,7,1,10,15,16,4,75,87,80,11,2,85,0]),([w40,w0,w1,w2,w51,w3,w5],[9,6,13,18,12,73,2,10,76,29,79,23,77,92,0])]
noncomputable def s11_G6x5:=[([w37,w0,w1,w32,w3,w4,w5],[5,13,1,6,16,24,10,41,3,83,36,12,11,8,15,14,114,0]),([w0,w1,w2,w296,w3,w4,w5],[9,10,1,4,2,16,22,11,19,24,30,75,25,29,32,73,83,74,82]),([w21,w0,w1,w2,w15,w4],[77,1,3,14,5,2,51,9,7,105,23,12,27,74,73,81]),([w12,w28,w0,w1,w3,w4,w8],[4,2,6,1,8,18,10,17,25,11,84,5,3,35,76,77]),([w18,w0,w1,w2,w14,w5],[77,85,1,13,9,2,6,36,3,14,23,12,17,10,109]),([w22,w0,w1,w2,w14,w4],[77,98,9,3,14,5,10,8,85,73]),([w190,w0,w1,w2,w4,w5],[76,17,5,13,10,3,6,75,72,78,2,74,21,7])]
noncomputable def s11_G6x6:=[([w26,w37,w0,w1,w3,w4,w5],[5,9,6,2,8,4,10,15,11,22,17,84,82,16,7]),([w12,w7,w1,w2,w15,w4,w5],[9,3,14,2,7,23,4,78,21,72,8]),([w92,w0,w1,w2,w3,w4,w8],[2,4,6,10,8,25,1,18,17,11,5,19,3,35,75,74,76]),([w0,w1,w17,w2,w52,w3,w5],[11,6,5,7,18,73,2,79,72,29,23,77,76,93,0]),([w0,w1,w41,w2,w38,w3,w4],[31,2,13,16,18,17,74,20,77,30,57,39,7,34,3,76,73,0]),([w208,w0,w1,w2,w4,w5],[5,23,3,1,21,10,74,17,78,7,14,79,75]),([w0,w56,w1,w2,w72,w4,w5],[10,23,52,18,4,41,21,74,13,56,7,79,106]),([w101,w0,w1,w2,w3,w4,w8],[1,18,4,6,2,8,16,5,17,3,25,33,35,76,80,115,0])]
noncomputable def s11_G6x7:=[([w0,w1,w57,w32,w2,w4,w5],[5,4,13,3,10,6,16,1,7,41,11,19,8,18,15,29,2,75,73,167,0]),([w28,w0,w1,w281,w2,w4,w8],[5,17,10,6,4,8,2,18,76,74,3,35]),([w11,w22,w0,w1,w2,w52,w3],[7,4,3,9,18,5,85,8,31,10,2,23,73,72,81,78,0]),([w9,w18,w0,w1,w2,w38,w3],[13,4,9,2,18,17,28,58,85,8,10,3,73,76,78]),([w99,w0,w1,w2,w3,w4,w5],[9,5,3,7,4,2,19,72,12,1,20,8,29,14,78,74,82]),([w69,w0,w1,w2,w3,w4,w5],[9,10,3,7,4,22,20,2,15,1,8,19,34,17,84,78])]
noncomputable def s11_G6x8:=[([w13,w0,w140,w1,w2,w3,w5],[10,1,3,18,6,20,13,15,2,23,12,9,8,14,72,130,75,79,81,73]),([w9,w0,w1,w282,w2,w38,w4],[13,2,4,6,9,11,28,17,18,8,85,3,7,76]),([w0,w43,w2,w59,w3,w4,w5],[10,4,2,3,6,13,19,31,12,24,72,11,1,29,8,14,73,75]),([w28,w19,w0,w1,w2,w3,w4],[8,24,17,6,10,16,2,18,74,3,77,34,12,73,0]),([w132,w0,w1,w2,w3,w4,w8],[5,1,18,12,2,4,6,17,8,3,35,21,76,75]),([w28,w7,w0,w1,w3,w4,w8],[17,6,8,12,5,2,18,4,1,19,3,74,35,77,76,73,0]),([w83,w0,w1,w2,w4,w5,w45],[9,5,15,11,22,1,7,2,14,4,75,10,8,26,56,32,97]),([w60,w0,w1,w2,w72,w4,w5],[13,23,9,18,4,41,5,74,10,56,7,79,113]),([w0,w1,w70,w17,w2,w3,w5],[11,4,3,5,6,7,16,31,19,2,72,1,29,17,14,73,93,0]),([w118,w0,w1,w17,w2,w5],[77,1,85,5,6,11,2,36,14,3,4,7,48,0]),([w78,w0,w1,w2,w4,w5,w45],[5,7,15,11,1,8,2,14,4,75,10,76,26,56,32,74,100]),([w13,w21,w0,w1,w2,w51,w3],[10,4,3,5,18,9,13,85,24,2,23,11,73,72,81,75,0])]
noncomputable def s11_G6x9:=[([w26,w61,w0,w1,w2,w4,w5],[5,9,2,4,8,10,15,3,19,76,1,16,12,11,7,34,17,84]),([w26,w29,w0,w1,w2,w4,w5],[5,9,2,4,8,10,23,3,19,76,1,14,11,7,34,17,84]),([w29,w134,w0,w1,w2,w4,w5],[13,14,1,6,5,12,3,9,11,7,27,104,36,10,18,23,8,73,75,97,0]),([w0,w1,w17,w2,w154,w3,w5],[11,4,3,5,6,1,48,7,16,29,2,23,19,14,72,77,93,79,73,0]),([w0,w1,w41,w2,w153,w3,w4],[5,4,2,28,1,6,18,17,16,13,9,7,34,3,14,19,77,74,0]),([w9,w6,w0,w1,w38,w3,w4],[4,2,13,20,16,11,6,18,8,17,3,19,28,7,1,76,74,73,77])]
noncomputable def s11_G6x10:=[([w7,w0,w1,w2,w307,w4,w5],[9,23,3,4,43,7,2,5,21,1,12,11,19,38,78,20,8,72]),([w82,w1,w2,w3,w4,w5],[72,3,7,4,2,80,15,76,78,21,16,9,8,14,74,0]),([w13,w7,w0,w1,w51,w3,w5],[3,6,12,20,18,21,8,15,1,72,24,2,23,9,19,26,14,73,79,77]),([w7,w0,w1,w72,w3,w4,w5],[9,6,3,2,5,8,15,18,1,12,72,21,19,20,7,26,14,74,78]),([w237,w0,w1,w2,w3,w4,w5],[55,3,4,15,5,7,10,6,17,11,19,20,8,1,40,14,75,82,73,83]),([w7,w0,w1,w71,w3,w4,w5],[9,1,3,22,17,4,18,5,7,39,74,12,61,8,27,32,78,76,73]),([w12,w0,w1,w71,w3,w4,w5],[13,4,22,2,9,10,11,18,1,8,17,5,19,7,27,74,78,76]),([w46,w0,w1,w2,w3,w4,w33],[13,4,2,3,6,9,5,19,72,95,12,20,7,8,29,14]),([w9,w68,w0,w1,w2,w3,w4],[1,18,4,6,2,16,20,11,17,8,3,28,76,84,0]),([w81,w0,w2,w3,w4,w5],[72,12,3,4,11,9,15,75,2,16,80,76,14,0]),([w240,w0,w1,w2,w3,w4,w5],[7,3,9,18,1,15,5,12,72,74,20,8,23,14,75,76,83]),([w183,w0,w1,w2,w3,w4,w5],[13,1,4,2,3,18,6,9,11,47,10,7,8,40,14,17,73,83,82])]
noncomputable def s11_G6x11:=[([w0,w1,w2,w291,w3,w4,w5],[10,13,1,6,2,16,24,4,11,3,12,8,29,14,83,73,75,82]),([w66,w60,w0,w1,w2,w4,w5],[8,23,9,10,20,41,4,18,74,79,56,7,97]),([w0,w17,w2,w10,w3,w5],[77,9,72,3,5,6,1,11,7,16,25,22,46,39,73,26,80,79,0]),([w0,w44,w2,w10,w3,w4],[77,9,2,76,12,5,1,8,4,24,6,17,39,27,81,0]),([w102,w0,w1,w2,w3,w4,w5],[9,4,15,3,6,1,18,5,8,72,7,33,20,24,14,75,74,83,82]),([w101,w0,w1,w2,w3,w4,w5],[9,4,2,16,6,1,5,8,17,76,13,33,20,24,34,14,75,78,74]),([w238,w0,w1,w2,w3,w4,w5],[13,1,6,15,18,9,12,20,8,22,72,78,7,34,23,32,82,74,83]),([w7,w0,w1,w52,w3,w4,w5],[9,6,15,3,5,8,18,1,4,72,21,19,70,20,7,2,26,14,79,73,78]),([w7,w0,w1,w38,w3,w4,w5],[9,4,2,1,38,18,28,22,8,17,72,39,19,74,7,78]),([w26,w0,w1,w30,w2,w4,w5],[5,21,2,4,10,8,23,3,19,76,1,14,12,11,7,34,17,84])]
noncomputable def s11_G6x12:=[([w7,w0,w1,w51,w3,w4,w5],[9,6,3,5,12,18,1,8,24,4,72,21,19,20,2,26,14,79,73,78,76]),([w69,w0,w1,w2,w3,w4,w8],[10,2,4,6,5,8,3,25,15,1,35,9,19,34,17,84,80]),([w0,w84,w1,w41,w2,w3,w4],[5,4,2,6,13,11,15,21,3,31,33,1,8,7,34,19,17,72,0]),([w9,w0,w84,w1,w2,w3,w4],[8,4,6,17,3,11,21,15,20,5,34,19,28,1,7,80,76]),([w6,w0,w2,w10,w14,w4,w5],[10,23,14,3,5,2,4,75,12,11,72]),([w66,w0,w56,w1,w2,w4,w5],[10,23,52,8,41,4,18,74,7,79,56,39,100]),([w236,w23,w0,w1,w2,w3,w5],[9,6,3,7,4,1,16,11,18,5,29,2,19,25,14,96,77,95,0]),([w181,w40,w0,w1,w2,w3,w5],[13,6,16,9,1,48,12,3,10,2,19,29,23,28,8,4,14,72,79,77,73,92,0]),([w92,w19,w0,w1,w2,w3,w4],[8,24,17,6,15,4,1,16,10,3,19,11,34,14,12,77,74,0]),([w227,w48,w0,w1,w2,w3,w4],[21,6,2,4,9,1,15,19,3,76,18,34,17,11,28,7,77,0])]
noncomputable def s11_G6x13:=[([w26,w0,w1,w57,w2,w4,w5],[5,21,2,4,6,10,8,15,3,1,16,11,7,19,34,17,84]),([w132,w0,w1,w2,w3,w4,w5],[10,16,8,1,2,4,20,6,21,17,35,15,34,14,84,82,78]),([w28,w7,w0,w1,w3,w4,w5],[17,9,6,16,5,1,21,18,12,8,19,76,20,24,23,14,74,72,78,80]),([w0,w247,w1,w2,w4,w5],[9,5,6,23,3,10,17,14,7,75,74,78,79,21]),([w6,w11,w0,w1,w52,w3,w5],[3,4,5,11,15,7,8,18,6,1,72,19,10,2,26,14,73,79,77]),([w79,w11,w0,w1,w2,w3,w5],[1,3,18,4,6,15,5,11,8,72,2,10,13,14,73,81,0]),([w0,w84,w1,w2,w3,w4,w5],[5,13,6,2,3,4,11,21,15,12,1,7,8,19,34,22,17,76,75,84]),([w124,w0,w1,w2,w3,w4,w5],[10,13,4,20,6,16,1,18,17,8,2,7,34,14,82,78]),([w0,w43,w1,w2,w3,w4,w33],[10,4,2,3,6,31,19,13,72,87,5,7,8,29,14]),([w13,w102,w0,w1,w2,w3,w5],[1,3,18,4,6,15,21,9,5,72,2,24,20,8,14,73,81,0]),([w0,w258,w1,w2,w3,w4,w5],[5,13,6,2,3,4,10,19,72,11,1,7,8,29,14,75,73,82])]
noncomputable def s11_G6x14:=[([w222,w0,w1,w2,w3,w4,w5],[9,5,16,7,18,1,12,15,22,20,8,34,23,43,32,75,82,72,83]),([w66,w7,w0,w1,w3,w4,w5],[2,9,16,1,5,18,12,8,15,19,78,39,74,20,7,14,32,76]),([w0,w1,w2,w295,w3,w4,w5],[9,10,4,22,1,2,8,11,3,5,7,76,40,73,17,83])]
noncomputable def s11_G6x15:=[([w9,w124,w0,w1,w2,w3,w4],[8,1,18,4,6,2,7,17,11,20,3,10,28]),([w0,w1,w2,w302,w3,w4,w5],[9,10,4,22,1,2,3,7,11,5,25,76,40,73,17,83]),([w6,w0,w1,w51,w3,w4,w5],[5,6,15,3,10,13,1,18,4,72,19,11,62,8,2,26,14,79,73,75]),([w200,w0,w1,w50,w2,w3,w5],[5,6,3,10,4,1,19,2,18,20,7,13,8,29,16,14,99,77,81,0]),([w191,w0,w1,w44,w2,w3,w4],[5,6,10,2,4,15,8,1,3,76,18,19,34,17,77,87,0]),([w180,w0,w1,w2,w3,w4,w5],[4,3,6,19,2,1,10,20,9,12,13,24,25,29,14,16,73,83,82]),([w64,w11,w1,w2,w3,w5],[77,72,3,12,21,25,6,16,1,22,76,46,17,26,73,81,79,0]),([w0,w1,w71,w10,w3,w4,w5],[10,4,22,2,3,9,1,11,18,39,12,13,24,25,19,27,17,73,75]),([w242,w0,w1,w2,w3,w4,w5],[1,9,4,2,16,22,12,11,19,75,10,73,18,30,24,25,29,32,74,82]),([w230,w0,w1,w2,w3,w4,w5],[1,9,2,6,12,11,21,19,17,25,22,76,18,74,24,75,73,83]),([w0,w1,w2,w303,w3,w4,w5],[10,18,4,3,1,6,5,17,9,11,13,24,25,40,14,32,73,83,82])]
noncomputable def s11_G6x16:=[([w7,w11,w0,w1,w52,w3,w5],[21,4,3,18,5,6,8,1,72,7,9,19,70,2,20,26,14,73,79,78]),([w9,w7,w0,w1,w38,w3,w4],[9,6,2,4,18,1,7,17,20,76,3,39,19,28,74,78,73,80]),([w9,w12,w0,w1,w38,w3,w4],[9,6,2,4,1,7,18,17,11,84,3,20,58,76,78,80]),([w18,w28,w0,w1,w2,w3,w8],[4,17,10,33,6,8,25,2,18,85,3,9,76,77]),([w9,w0,w1,w2,w38,w3,w16],[4,7,2,11,24,20,17,18,85,10,3,73,77,76,0]),([w6,w0,w1,w2,w306,w4,w5],[5,23,3,10,4,43,2,13,1,9,19,75,11,60,7,8,76,72]),([w6,w13,w0,w1,w51,w3,w5],[5,4,3,10,6,18,1,72,13,19,62,2,11,8,26,14,73,79,75]),([w6,w0,w1,w72,w3,w4,w5],[5,6,2,11,13,1,18,15,12,7,8,26,22,19,74,44,32,72,75]),([w201,w0,w1,w2,w3,w4,w5],[10,6,3,17,13,1,11,18,4,9,19,5,7,8,40,14,32,78,82,73,83]),([w0,w1,w269,w2,w3,w4,w5],[10,13,1,22,16,18,15,12,44,5,11,7,8,34,23,43,32,78,82,72,83]),([w6,w0,w1,w71,w3,w4,w5],[5,1,4,17,11,22,18,13,8,2,75,10,74,7,27,76,73]),([w204,w0,w1,w2,w3,w4,w5],[5,6,18,3,1,10,13,72,138,12,11,44,8,14,74,78,82])]
noncomputable def s11_G6x17:=[([w0,w58,w2,w59,w3,w4,w5],[1,4,2,3,13,5,24,6,16,10,38,30,33,20,73,29,8,14,75,0]),([w55,w0,w2,w59,w3,w4,w5],[19,4,22,2,1,16,12,13,24,11,5,9,10,29,8,32,73,75]),([w7,w23,w1,w2,w3,w5],[77,5,3,16,6,9,1,11,4,76,7,17,25,26,22,81,30,51,0]),([w0,w1,w266,w2,w3,w4,w5],[5,4,3,1,2,10,6,13,19,20,9,7,8,18,78,29,14,16,74,73,82]),([w0,w1,w276,w2,w3,w4,w5],[10,4,3,20,1,2,22,13,19,76,7,8,18,17,74,75,73,83]),([w0,w1,w270,w2,w3,w4,w5],[10,6,18,1,5,8,137,11,72,22,12,44,75,34,32,74,76])]
noncomputable def s11_G6x18:=[([w9,w0,w1,w2,w153,w3,w4],[6,2,4,9,7,1,18,17,11,28,3,8,19,76,78,74]),([w9,w0,w1,w38,w10,w3,w4],[6,2,4,1,9,18,39,17,28,11,76,3,13,24,77,84]),([w66,w6,w0,w1,w3,w4,w5],[2,5,6,1,11,13,18,12,8,15,22,19,72,74,44,7,32,75]),([w6,w0,w1,w52,w3,w4,w5],[5,6,3,10,13,1,18,4,7,72,19,11,8,2,26,14,79,73,75,76]),([w79,w0,w1,w2,w3,w4,w5],[5,4,1,3,6,10,13,72,133,11,8,14,75,74,82]),([w6,w0,w1,w38,w3,w4,w5],[38,6,17,1,11,7,18,8,4,22,72,10,19,74,80,76,75]),([w68,w0,w1,w2,w3,w4,w5],[5,4,22,1,17,11,8,76,10,34,72,74,127,75]),([w28,w6,w0,w1,w3,w4,w5],[5,17,6,11,1,8,18,4,76,22,19,75,10,74,62,72])]
noncomputable def s11_G6x19:=[([w94,w7,w1,w2,w3,w4,w5],[5,3,21,4,10,1,12,7,72,27,20,9,19,8,14,73,79]),([w6,w64,w0,w2,w3,w4,w5],[6,2,3,9,1,7,12,77,8,28,72,24,25,45,14,76]),([w6,w13,w0,w1,w2,w14,w5],[5,3,10,14,23,4,2,8,1,77,9,7,11,13,72]),([w6,w21,w0,w1,w2,w14,w4],[5,23,11,3,14,6,4,2,7,77,10,9,8,1,13]),([w218,w138,w0,w1,w2,w4,w5],[13,36,23,1,4,85,12,9,8,2,7,74,78]),([w80,w0,w260,w1,w2,w4,w5],[5,36,23,1,7,85,10,2,12,74,75,76]),([w37,w232,w0,w1,w3,w4,w5],[5,13,6,16,4,3,10,7,9,12,1,15,37,2,11,8,14,83]),([w47,w11,w22,w0,w1,w2,w3],[9,4,7,3,18,5,85,31,72,12,8,73,76,78]),([w0,w1,w105,w44,w2,w3,w4],[10,6,4,2,5,8,18,31,3,90,1,17,15,76,0]),([w6,w0,w2,w10,w3,w16,w5],[5,6,16,2,3,11,4,72,12,75,49,14]),([w40,w0,w1,w2,w298,w3,w5],[9,6,16,8,3,12,10,4,48,37,19,2,23,28,1,14,72,80,0]),([w19,w0,w1,w2,w74,w3,w4],[9,6,17,4,8,12,2,10,19,16,11,3,14,24,1,15,80,0])]
noncomputable def s11_G6x20:=[([w122,w0,w1,w17,w2,w3,w5],[5,3,4,11,6,16,7,72,2,1,19,37,23,48,14,0]),([w76,w0,w1,w41,w2,w3,w4],[11,2,4,33,6,13,15,21,16,3,1,9,7,19,14,17,0]),([w0,w1,w2,w108,w3,w4,w5],[5,1,4,22,3,18,12,17,9,11,13,24,25,40,32,73,83,82]),([w28,w0,w1,w20,w2,w3,w4],[5,8,2,6,11,4,3,76,73,10,35,74,94]),([w221,w135,w0,w1,w2,w4,w5],[13,36,3,23,1,9,85,4,14,12,7,37,78]),([w27,w0,w1,w57,w2,w4,w5],[10,7,4,16,6,3,33,8,11,1,18,2,19,15,37,73]),([w7,w136,w1,w2,w3,w4,w5],[21,5,3,15,22,16,7,2,78,9,12,8,1,6,74]),([w6,w47,w11,w0,w1,w3,w5],[3,4,1,18,7,6,5,11,72,12,8,14,73,79,76]),([w9,w18,w0,w1,w25,w2,w3],[13,9,4,2,18,28,58,85,15,12,73,72,81,78,0]),([w13,w21,w0,w49,w1,w2,w3],[10,4,3,18,11,9,13,85,2,7,72,5,73,76,75]),([w0,w1,w2,w74,w3,w4,w8],[10,2,4,6,8,19,17,12,11,25,76,35,1,88,80,0])]
noncomputable def s11_G6x21:=[([w27,w61,w0,w1,w2,w4,w5],[4,10,7,16,9,3,12,11,72,18,2,14,8,1,15,37]),([w13,w7,w0,w1,w2,w15,w5],[14,23,21,4,3,8,5,2,12,1,77,7,42,20,72]),([w21,w7,w0,w1,w2,w15,w4],[2,3,21,14,7,5,23,6,4,28,8,42,77,1]),([w27,w29,w0,w1,w2,w4,w5],[4,10,7,14,9,3,12,11,79,18,2,8,1,23,37,73]),([w29,w0,w1,w2,w4,w5,w162],[13,1,4,5,23,19,11,8,2,12,14,74,9,7,17,3]),([w9,w0,w1,w25,w2,w3,w16],[4,7,2,24,11,20,18,85,15,5,73,72,81,77,0]),([w6,w0,w1,w88,w14,w4,w5],[5,23,3,10,14,17,13,77,9,61,1,45,7,8]),([w27,w0,w1,w30,w2,w4,w5],[10,7,4,14,3,12,8,5,1,72,18,2,11,19,23,37,73]),([w6,w0,w1,w2,w3,w4,w33],[5,6,10,3,2,4,16,13,1,72,19,7,8,59,14,74,81,0]),([w6,w0,w49,w1,w3,w4,w5],[5,6,1,2,3,11,4,18,13,72,10,7,8,14,73,79,76]),([w6,w0,w1,w20,w3,w4,w5],[5,6,1,17,11,18,13,4,8,22,2,75,10,74,7,27,76,73]),([w0,w1,w267,w86,w2,w4,w5],[10,36,14,23,1,5,4,85,7,3,12,37,75])]
noncomputable def s11_G6x22:=[([w37,w0,w1,w3,w4,w5,w34],[5,13,4,22,2,11,9,17,8,10,81,1,7,3,84,72]),([w54,w62,w1,w2,w3,w4,w5],[6,3,15,5,16,9,2,7,4,80,30,10,42,8,14]),([w7,w0,w1,w25,w3,w4,w5],[9,1,3,6,17,18,5,7,4,76,39,12,20,8,27,22,32,74,73,78]),([w12,w0,w1,w25,w3,w4,w5],[13,4,22,2,9,11,27,18,8,17,76,5,19,58,7,74,78,72]),([w12,w29,w7,w1,w2,w4,w5],[3,9,23,2,14,7,4,22,21,78,42,8]),([w7,w0,w24,w2,w3,w16,w5],[6,2,3,15,16,12,1,20,77,31,49,14,0]),([w7,w0,w1,w2,w15,w4,w8],[2,8,3,14,12,5,1,23,6,4,77,42,35,9,0]),([w9,w0,w1,w25,w10,w3,w4],[6,4,17,9,39,18,28,11,2,1,13,24,19,27,73,76]),([w6,w0,w1,w2,w14,w4,w8],[5,10,23,3,14,6,4,2,8,77,53,1,13,0])]
noncomputable def s11_G6x23:=[([w39,w6,w62,w2,w3,w4,w5],[13,6,2,3,10,15,16,4,77,9,11,14])]
noncomputable def s11_G6x24:=[([w0,w139,w1,w2,w321,w4,w5],[5,13,23,11,3,14,2,6,4,75,10,9,1,7,8]),([w7,w11,w0,w1,w2,w15,w5],[21,3,23,14,7,4,2,5,1,77,51,9,12,20,8,72]),([w18,w7,w0,w1,w2,w15,w5],[13,3,2,9,14,6,23,12,21,78,5,17,42,1,28,8]),([w7,w22,w0,w1,w2,w15,w4],[21,2,3,14,8,5,23,12,1,6,4,42,77,20,7]),([w9,w7,w0,w1,w2,w15,w4],[13,2,14,3,9,6,4,23,21,20,5,51,78,1,28,7]),([w7,w0,w1,w89,w15,w4,w5],[21,23,3,14,7,5,17,12,77,42,1,61,8]),([w7,w0,w1,w2,w3,w4,w33],[9,6,3,2,7,16,4,5,21,1,72,19,12,20,8,59,14,74,81,0]),([w6,w11,w0,w1,w2,w14,w5],[3,23,5,11,14,7,2,4,1,8,77,9,10,72]),([w18,w6,w0,w2,w10,w3,w5],[16,4,15,12,2,3,10,77,9,72,28,14]),([w18,w0,w1,w20,w2,w3,w8],[4,6,2,10,8,25,57,15,73,12,13,18,81,72,0]),([w6,w22,w0,w1,w2,w14,w4],[23,3,5,10,14,8,2,6,4,7,77,9,11,1]),([w9,w67,w0,w1,w2,w3,w4],[6,17,4,8,1,18,11,20,7,2,16,5,9,19,28,78,74,81,73]),([w9,w6,w0,w2,w10,w3,w4],[4,2,6,16,3,28,11,9,76,77,24]),([w214,w0,w1,w2,w3,w4,w5],[9,5,3,7,4,6,10,2,15,1,20,8,19,34,14,17,84,78])]
noncomputable def s11_G6x25:=[([w39,w6,w0,w2,w14,w4,w5],[23,14,13,5,3,1,6,4,9,77,2,7,8,33,20,75]),([w47,w0,w1,w17,w2,w3,w5],[5,3,4,11,7,2,72,17,79,73]),([w13,w22,w0,w49,w1,w2,w3],[4,10,3,8,9,2,18,31,85,7,72,5,73,76,77]),([w7,w0,w24,w2,w3,w4,w8],[6,2,3,4,16,15,12,5,1,77,31,0]),([w0,w1,w2,w148,w3,w4,w5],[10,13,1,4,22,2,25,11,3,12,7,76,40,73,17,83]),([w0,w1,w2,w152,w3,w4,w5],[9,1,12,11,7,3,4,22,2,76,25,40,73,17,83])]
noncomputable def s11_G6x26:=[([w0,w17,w2,w3,w8],[77,85,11,1,19,7,16,5,8,6,46,76,79,0]),([w6,w0,w1,w25,w3,w4,w5],[5,1,6,17,11,18,13,4,8,22,2,74,12,7,27,80,76,73]),([w0,w1,w30,w2,w4,w5,w160],[10,13,1,4,23,19,5,8,2,11,17,74,12,7,3,76]),([w0,w1,w31,w3,w4,w5,w345],[5,13,6,15,4,16,19,20,21,2,12,11,7,8,40,14,17,3,82]),([w0,w1,w31,w3,w4,w5,w34],[5,13,6,17,4,16,19,20,21,2,12,7,8,1,14,3,81,72]),([w7,w0,w1,w2,w15,w16,w5],[3,7,2,14,35,12,23,6,77,42,1,20,9,17,0]),([w6,w47,w0,w1,w3,w4,w5],[1,5,6,2,3,11,4,18,13,72,12,7,8,14,73,79,76]),([w6,w0,w1,w2,w14,w16,w5],[5,11,3,14,23,17,6,7,77,49,1,13,0]),([w0,w1,w20,w2,w3,w16,w8],[10,4,6,2,5,18,11,35,85,15,7,81,80,72,0])]
noncomputable def s11_G6x27:=[([w37,w0,w1,w3,w4,w5,w337],[5,13,4,2,6,11,9,15,16,10,40,19,7,8,14,17,3,82]),([w62,w7,w1,w2,w3,w4,w5],[12,3,9,6,15,16,2,7,77,30,42,8,1,14]),([w0,w256,w1,w50,w2,w3,w5],[10,3,6,4,20,16,13,21,31,1,7,8,37,18,2,14,72]),([w6,w0,w2,w10,w3,w4,w8],[5,6,2,3,15,10,4,72,12,75,53]),([w129,w23,w0,w1,w2,w3,w5],[9,6,16,7,4,3,11,18,101,1,2,37,25,14,72,0]),([w133,w48,w0,w1,w2,w3,w4],[9,7,6,4,2,28,11,3,18,1,17,15,76,81,0]),([w0,w254,w1,w2,w3,w4,w5],[5,13,6,2,3,4,10,21,15,11,1,7,8,19,34,14,17,75,84])]
noncomputable def s11_G6x28:=[([w13,w100,w0,w1,w2,w3,w5],[4,3,10,1,18,20,9,72,8,15,7,19,12,14,75,81,79,73]),([w7,w0,w49,w1,w3,w4,w5],[1,9,6,3,2,21,18,12,20,72,7,4,8,14,79,73,76]),([w63,w0,w1,w2,w3,w4,w8],[2,4,6,10,5,8,1,18,17,11,19,16,35,9,75,81,74,73]),([w7,w0,w1,w20,w3,w4,w5],[13,1,3,6,17,18,12,20,4,80,39,7,8,27,22,32,74,76,73]),([w12,w0,w1,w20,w3,w4,w5],[13,4,22,2,25,10,11,18,1,17,5,19,7,27,74,80,76]),([w18,w6,w0,w1,w2,w14,w5],[3,2,12,6,14,13,23,10,77,5,7,17,9,33,28,1,8]),([w9,w6,w0,w1,w2,w14,w4],[23,14,20,11,3,13,2,6,4,10,8,77,9,28,1,7]),([w0,w1,w20,w10,w3,w4,w8],[10,4,6,2,5,1,18,25,3,12,8,35,19,27,15,17,80,76,84]),([w93,w0,w1,w2,w3,w4,w8],[1,18,4,6,2,8,3,25,11,10,57,35,9,17,73,81,72,0])]
noncomputable def s11_G6x29:=[([w27,w37,w0,w1,w3,w4,w5],[10,7,4,16,9,6,3,12,11,18,2,8,14,72,83]),([w0,w1,w57,w2,w4,w5,w34],[5,4,13,2,11,6,21,15,16,10,7,8,40,19,1,17,3,74]),([w6,w0,w1,w2,w15,w4,w5],[5,23,3,42,6,14,4,2,7,8,77,9,20,1]),([w7,w0,w1,w2,w14,w4,w5],[55,23,3,4,14,5,2,9,1,77,12,10,20,49,53,72]),([w12,w0,w1,w2,w14,w4,w5],[13,2,14,6,4,9,3,23,11,10,5,1,49,53,77]),([w0,w1,w41,w25,w2,w3,w4],[11,2,4,33,13,3,18,74,73,39,7,77,72,93,0]),([w6,w81,w0,w2,w3,w4,w5],[5,6,15,16,2,3,10,12,75,45,11,4,14,0]),([w0,w24,w2,w3,w4,w5,w8],[5,1,15,22,4,17,12,21,20,26,76,80,74,39]),([w29,w131,w0,w1,w2,w4,w5],[4,9,12,1,14,7,11,3,23,73,18,2,8,37,72,78]),([w7,w0,w87,w2,w3,w4,w5],[9,6,3,4,16,5,8,103,1,72,19,20,14,80,79,0]),([w47,w7,w11,w0,w1,w3,w5],[13,3,4,1,18,6,5,72,7,21,12,9,20,8,14,73,76,79]),([w9,w0,w1,w2,w152,w3,w4],[9,7,1,18,6,4,17,11,28,2,76,81,73])]
noncomputable def s11_G6x30:=[([w0,w1,w24,w2,w15,w4,w5],[5,1,6,23,3,4,12,14,21,2,77,20,9,0]),([w0,w1,w2,w148,w3,w4,w8],[10,1,18,2,4,6,11,8,25,17,35,76,81,73]),([w83,w0,w1,w2,w35,w4,w5],[23,9,5,11,14,3,17,7,75,6,10,8]),([w77,w0,w1,w17,w2,w3,w5],[5,3,4,11,16,6,7,1,2,72,19,18,37,17,14,77,79,0]),([w67,w0,w1,w41,w2,w3,w4],[5,4,2,11,6,1,18,3,19,33,8,13,7,17,72,77,74,73,93,0]),([w78,w0,w1,w2,w35,w4,w5],[5,23,11,13,14,3,17,75,10,1,45,7,8,72]),([w19,w0,w1,w2,w111,w4],[77,1,85,17,24,15,8,36,6,14,12,4,10,0])]
noncomputable def s11_G6x31:=[([w7,w1,w2,w90,w15,w4,w5],[9,2,3,14,4,23,12,7,20,77,30,8,1,72,0]),([w9,w7,w0,w1,w25,w3,w4],[9,6,17,4,18,7,1,2,20,74,5,11,39,28,27,72,73,78]),([w9,w12,w0,w1,w25,w3,w4],[13,4,6,17,9,3,1,18,11,32,20,19,58,7,27,76,73,78]),([w6,w0,w2,w59,w3,w4,w5],[5,6,13,3,10,4,24,1,72,11,27,19,8,14,75,73,0]),([w6,w13,w0,w49,w1,w3,w5],[5,4,3,18,6,11,1,2,72,13,10,7,8,14,73,79,76]),([w6,w0,w1,w106,w3,w4,w5],[5,1,6,2,3,11,4,18,13,72,10,7,8,14,74,76])]
noncomputable def s11_G6x32:=[([w61,w0,w1,w2,w4,w5,w34],[10,13,4,2,9,12,15,16,11,19,74,36,7,8,40,1,17,3]),([w12,w7,w1,w2,w3,w16,w5],[3,6,2,35,16,7,31,77,12,1,72,42,11,14]),([w0,w1,w2,w10,w15,w4,w5],[12,6,23,14,4,20,3,2,9,1,77,13,24,25]),([w29,w0,w1,w2,w4,w5,w34],[13,4,5,2,11,9,23,14,19,72,10,7,8,40,1,17,3,74]),([w47,w7,w0,w1,w3,w4,w5],[13,1,2,3,6,5,18,4,72,12,21,20,7,8,14,73,76,79]),([w117,w0,w1,w104,w2,w4,w5],[10,1,2,14,5,3,7,4,22,23,8,77,11,9]),([w91,w0,w1,w41,w2,w4],[77,1,85,33,2,11,6,36,4,7,14,17,15,21,0]),([w0,w1,w30,w2,w4,w5,w34],[10,13,4,2,5,23,14,21,19,74,12,11,7,8,40,1,17,3,72]),([w9,w76,w0,w1,w2,w3,w4],[9,7,6,4,2,19,17,20,28,76,1,84,80,0])]
noncomputable def s11_G6x33:=[([w18,w12,w7,w1,w2,w3,w5],[2,13,16,6,3,9,78,72,21,12,42,8,1,14]),([w9,w12,w7,w1,w2,w3,w4],[3,13,4,2,6,21,15,72,78,9,51,7]),([w100,w0,w1,w2,w3,w4,w5],[3,13,4,10,20,1,18,72,7,83,19,12,9,8,14,75,74,82]),([w7,w0,w1,w20,w3,w4,w8],[6,2,4,18,12,8,5,1,17,74,10,35,13,27,80,73,72,0]),([w63,w0,w1,w2,w3,w4,w5],[9,3,4,15,22,10,20,7,17,11,75,19,8,1,40,82,74,73,83]),([w12,w0,w1,w20,w3,w4,w8],[6,4,2,25,8,10,11,18,17,5,19,73,1,35,27,76]),([w53,w83,w0,w1,w2,w4,w5],[5,7,3,10,14,9,6,1,4,27,113,56,75,11,8]),([w11,w19,w1,w2,w3],[77,85,12,8,5,1,19,10,30,46,84,72,0]),([w0,w1,w50,w2,w304,w3,w5],[5,3,6,4,10,16,13,12,1,20,9,19,8,37,18,14,91,72]),([w0,w1,w44,w2,w155,w3,w4],[10,6,4,2,5,1,12,76,8,18,88,111,72,0]),([w0,w1,w20,w10,w3,w4,w5],[10,6,2,3,4,1,39,11,25,18,12,13,35,19,27,22,17,80,76,84]),([w53,w78,w0,w1,w2,w4,w5],[5,7,3,10,14,4,1,8,27,75,72,106,56,11]),([w93,w0,w1,w2,w3,w4,w5],[13,1,4,22,2,3,18,9,11,57,10,7,8,40,17,73,83,82])]
noncomputable def s11_G6x34:=[([w7,w0,w1,w2,w109,w4,w5],[55,23,3,4,14,7,5,2,12,77,31,1,20,8,72]),([w54,w0,w1,w2,w15,w4,w5],[23,3,9,14,5,7,2,6,4,42,21,77,1,12,20,8]),([w0,w1,w25,w2,w38,w3,w4],[9,20,2,8,6,4,3,76,73,28,7,74,128])]
noncomputable def s11_G6x35:=[([w42,w0,w86,w2,w3,w4,w5],[1,3,6,15,9,10,7,12,16,11,5,13,75,36,37,23,14,72,79,73]),([w80,w42,w0,w2,w3,w4,w5],[1,6,15,16,9,10,13,19,2,12,11,8,25,5,7,14,17,74,75,72]),([w39,w0,w86,w2,w3,w4,w5],[9,1,4,15,3,6,7,5,16,10,73,38,33,20,75,37,14,78,72]),([w213,w0,w1,w2,w3,w4,w5],[10,13,1,6,15,19,3,33,4,7,16,11,8,37,14,78,73,74]),([w77,w11,w0,w1,w2,w3,w5],[4,3,7,1,18,11,5,6,8,72,15,19,12,14,78,79,81,73]),([w77,w0,w1,w2,w3,w4,w5],[12,6,3,11,13,4,1,18,72,7,19,5,8,14,83,74,78,82]),([w67,w0,w1,w2,w3,w4,w5],[5,6,3,17,11,4,13,1,18,9,19,12,7,8,40,22,32,78,82,74,73,83]),([w0,w1,w25,w10,w3,w4,w5],[5,4,22,2,3,9,12,1,11,18,13,39,24,25,19,27,17,73,80]),([w199,w0,w1,w2,w3,w4,w5],[10,6,3,13,4,11,1,18,72,7,19,83,5,8,14,78,82,84])]
noncomputable def s11_G6x36:=[([w6,w0,w250,w2,w3,w4,w5],[12,11,15,16,2,3,6,75,55,45,1,14]),([w234,w0,w1,w2,w3,w4,w5],[10,9,1,6,15,16,7,12,3,11,75,25,36,37,23,14,73,83,74]),([w226,w0,w1,w2,w3,w4,w5],[5,13,4,2,25,19,16,6,10,15,11,7,40,14,17,75,84,82]),([w7,w0,w1,w2,w3,w4,w161],[9,6,3,4,5,1,21,154,72,8,19,20,14,74,82,0]),([w82,w7,w1,w2,w3,w4,w5],[9,3,6,15,16,2,21,7,78,12,8,4,14,0]),([w13,w7,w0,w49,w1,w3,w5],[4,3,18,12,72,13,20,7,21,9,8,14,73,76,79]),([w6,w0,w1,w2,w109,w4,w5],[5,23,3,42,6,14,4,2,7,8,77,9,20,1]),([w54,w0,w1,w2,w14,w4,w5],[23,3,9,14,5,13,2,6,4,10,55,77,1,12,20,49,53]),([w62,w0,w1,w2,w14,w4,w5],[13,2,14,1,6,4,9,3,23,11,10,5,77,49,53]),([w6,w0,w85,w2,w3,w4,w5],[5,15,3,22,2,16,77,10,12,11,1,6,74,72]),([w0,w1,w30,w145,w2,w4,w5],[10,7,1,4,14,8,3,5,12,72,11,19,18,2,23,37,75,73])]
noncomputable def s11_G6x37:=[([w12,w7,w1,w2,w3,w4,w8],[6,2,4,8,3,76,31,10,80,42,35,72]),([w9,w0,w1,w2,w108,w3,w4],[18,1,4,6,17,9,3,20,28,5,32,13,24,73,72,81,0]),([w9,w0,w1,w25,w2,w3,w325],[13,9,4,6,11,20,85,5,18,32,23,128,76]),([w6,w0,w1,w2,w312,w4,w5],[5,6,23,3,10,16,4,2,13,72,19,11,7,8,14,75]),([w182,w23,w0,w1,w2,w3,w5],[7,25,4,3,6,16,1,11,2,18,10,37,19,14,89,72,108]),([w100,w40,w0,w1,w2,w3,w5],[21,3,6,9,16,1,10,2,12,8,72,19,37,17,28,4,14,77,79]),([w63,w19,w0,w1,w2,w3,w4],[9,6,17,8,1,4,3,10,15,19,5,12,24,77,92,72,74,73,0]),([w121,w48,w0,w1,w2,w3,w4],[13,4,6,2,9,1,17,19,3,76,18,11,28,7,86,0])]
noncomputable def s11_G6x38:=[([w54,w0,w24,w2,w3,w4,w5],[6,15,16,2,3,5,4,9,13,30,80,55,21,1,12,20,14]),([w39,w80,w0,w2,w3,w4,w5],[9,1,4,2,16,19,6,13,5,15,78,10,7,25,33,20,14,17,84]),([w0,w253,w1,w2,w3,w4,w5],[10,13,1,6,15,19,5,8,2,11,4,22,17,78,74,7]),([w117,w12,w0,w1,w2,w4,w5],[6,13,2,14,4,9,3,23,10,11,5,1,49,53,77]),([w0,w1,w2,w10,w14,w4,w5],[5,23,14,4,10,3,9,2,77,12,11,1,13,49,53,72]),([w40,w0,w49,w1,w2,w3,w5],[13,6,3,9,2,10,4,72,17,12,73]),([w19,w0,w1,w20,w2,w3,w4],[8,2,25,4,3,10,18,73,12,74,35,77,76,92,0])]
noncomputable def s11_G6x39:=[([w192,w0,w1,w31,w3,w4,w5],[5,7,4,16,6,3,12,8,1,2,38,20,15,37,14,83,72]),([w27,w0,w1,w31,w3,w4,w5],[5,7,4,16,6,3,12,8,1,18,2,38,20,14,83,72]),([w7,w0,w1,w2,w318,w4,w5],[9,6,23,3,7,16,4,2,5,21,72,19,12,20,8,14,78]),([w9,w6,w0,w1,w25,w3,w4],[6,17,4,18,8,20,11,1,7,2,74,5,9,28,27,72,73,80]),([w6,w0,w1,w2,w3,w4,w159],[5,6,10,3,4,13,1,87,72,19,8,14,74,0]),([w6,w0,w1,w20,w3,w4,w8],[5,6,2,4,10,18,1,8,17,74,25,13,27,80,73,72,0]),([w21,w47,w11,w0,w1,w2,w3],[4,3,9,7,5,11,85,18,72,12,73,76,77]),([w0,w1,w2,w10,w110,w4,w5],[12,6,23,14,4,51,3,9,2,30,1,45,24,25,77]),([w6,w0,w30,w2,w10,w4,w5],[5,2,3,23,14,22,10,12,77,9,11,80,76])]
noncomputable def s11_G6x40:=[([w6,w42,w0,w2,w14,w4,w5],[23,14,10,1,6,3,13,12,2,4,11,55,5,45,7,8,75,0]),([w0,w1,w272,w2,w3,w4,w5],[5,13,1,3,6,4,15,12,16,7,19,20,8,37,14,78,73,83]),([w0,w1,w278,w2,w3,w4,w5],[5,13,19,16,6,4,15,20,8,2,26,12,7,40,14,17,78,84,82]),([w54,w0,w1,w2,w109,w4,w5],[23,3,9,14,5,7,2,6,4,42,55,36,38,1,12,20,8,75]),([w12,w0,w1,w2,w15,w4,w5],[13,2,14,4,9,3,23,51,77,42,5,1,7,8,72]),([w6,w0,w24,w2,w3,w4,w5],[5,15,16,6,2,3,77,12,1,30,55,20,4,14]),([w7,w0,w1,w2,w15,w4,w5],[21,23,3,14,7,5,2,12,1,4,77,42,20,8,72]),([w6,w0,w1,w2,w14,w4,w5],[5,23,3,10,14,7,2,4,1,8,77,9,11,72]),([w64,w0,w1,w2,w110,w4,w5],[21,23,3,1,14,12,6,24,4,2,77,52,28,25,0])]
noncomputable def s11_G6x41:=[([w195,w0,w1,w2,w3,w4,w5],[1,3,6,15,9,5,7,16,12,10,13,38,20,25,36,37,23,14,80,83,75,74,73]),([w198,w0,w1,w2,w3,w4,w5],[1,16,6,15,19,9,5,2,12,7,10,8,20,25,14,17,74,80,75]),([w235,w0,w1,w2,w3,w4,w5],[21,3,4,5,7,1,12,18,72,9,19,83,20,8,14,75,82,84]),([w7,w0,w1,w106,w3,w4,w5],[9,1,6,3,2,21,18,12,20,72,7,4,8,14,74,76]),([w75,w6,w0,w2,w14,w4,w5],[5,23,14,10,3,4,2,13,75,1,45,7,8,11,72,0]),([w0,w1,w20,w2,w3,w326,w8],[10,4,6,5,8,25,85,11,13,18,23,32,94,76]),([w0,w1,w273,w2,w3,w4,w5],[5,1,3,6,4,15,12,19,16,13,20,9,103,8,14,72,78]),([w231,w0,w1,w2,w3,w4,w5],[9,1,4,22,15,3,7,16,10,11,5,19,25,37,75,72]),([w0,w1,w280,w2,w3,w4,w5],[5,1,16,6,4,17,12,19,2,8,107,20,9,14,78,72,84]),([w228,w0,w1,w2,w3,w4,w5],[9,1,4,22,15,7,10,19,11,2,25,17,5,75,84,72])]
noncomputable def s11_D6:=(BN (BN (BN (BN (BN (BL s11_G6x0) (BL s11_G6x1)) (BN (BL s11_G6x2) (BL s11_G6x3))) (BN (BN (BL s11_G6x4) (BN (BL s11_G6x5) (BL s11_G6x6))) (BN (BL s11_G6x7) (BL s11_G6x8)))) (BN (BN (BN (BN (BL s11_G6x9) (BL s11_G6x10)) (BL s11_G6x11)) (BN (BL s11_G6x12) (BN (BL s11_G6x13) (BL s11_G6x14)))) (BN (BL s11_G6x15) (BN (BN (BL s11_G6x16) (BL s11_G6x17)) (BL s11_G6x18))))) (BN (BN (BN (BN (BL s11_G6x19) (BL s11_G6x20)) (BN (BL s11_G6x21) (BL s11_G6x22))) (BN (BN (BN (BL s11_G6x23) (BL s11_G6x24)) (BL s11_G6x25)) (BN (BL s11_G6x26) (BN (BL s11_G6x27) (BL s11_G6x28))))) (BN (BN (BN (BL s11_G6x29) (BN (BL s11_G6x30) (BL s11_G6x31))) (BN (BL s11_G6x32) (BN (BL s11_G6x33) (BL s11_G6x34)))) (BN (BN (BN (BL s11_G6x35) (BL s11_G6x36)) (BN (BL s11_G6x37) (BL s11_G6x38))) (BN (BL s11_G6x39) (BN (BL s11_G6x40) (BL s11_G6x41)))))))
set_option maxHeartbeats 0 in theorem s11_C6x0 : K true s11_T s11_t 5 s11_D5 s11_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x1 : K true s11_T s11_t 5 s11_D5 s11_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x2 : K true s11_T s11_t 5 s11_D5 s11_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x3 : K true s11_T s11_t 5 s11_D5 s11_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x4 : K true s11_T s11_t 5 s11_D5 s11_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x5 : K true s11_T s11_t 5 s11_D5 s11_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x6 : K true s11_T s11_t 5 s11_D5 s11_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x7 : K true s11_T s11_t 5 s11_D5 s11_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x8 : K true s11_T s11_t 5 s11_D5 s11_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x9 : K true s11_T s11_t 5 s11_D5 s11_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x10 : K true s11_T s11_t 5 s11_D5 s11_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x11 : K true s11_T s11_t 5 s11_D5 s11_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x12 : K true s11_T s11_t 5 s11_D5 s11_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x13 : K true s11_T s11_t 5 s11_D5 s11_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x14 : K true s11_T s11_t 5 s11_D5 s11_G6x14 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x15 : K true s11_T s11_t 5 s11_D5 s11_G6x15 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x16 : K true s11_T s11_t 5 s11_D5 s11_G6x16 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x17 : K true s11_T s11_t 5 s11_D5 s11_G6x17 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x18 : K true s11_T s11_t 5 s11_D5 s11_G6x18 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x19 : K true s11_T s11_t 5 s11_D5 s11_G6x19 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x20 : K true s11_T s11_t 5 s11_D5 s11_G6x20 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x21 : K true s11_T s11_t 5 s11_D5 s11_G6x21 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x22 : K true s11_T s11_t 5 s11_D5 s11_G6x22 = true := rfl
theorem s11_C6x23 : K true s11_T s11_t 5 s11_D5 s11_G6x23 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x24 : K true s11_T s11_t 5 s11_D5 s11_G6x24 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x25 : K true s11_T s11_t 5 s11_D5 s11_G6x25 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x26 : K true s11_T s11_t 5 s11_D5 s11_G6x26 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x27 : K true s11_T s11_t 5 s11_D5 s11_G6x27 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x28 : K true s11_T s11_t 5 s11_D5 s11_G6x28 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x29 : K true s11_T s11_t 5 s11_D5 s11_G6x29 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x30 : K true s11_T s11_t 5 s11_D5 s11_G6x30 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x31 : K true s11_T s11_t 5 s11_D5 s11_G6x31 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x32 : K true s11_T s11_t 5 s11_D5 s11_G6x32 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x33 : K true s11_T s11_t 5 s11_D5 s11_G6x33 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x34 : K true s11_T s11_t 5 s11_D5 s11_G6x34 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x35 : K true s11_T s11_t 5 s11_D5 s11_G6x35 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x36 : K true s11_T s11_t 5 s11_D5 s11_G6x36 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x37 : K true s11_T s11_t 5 s11_D5 s11_G6x37 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x38 : K true s11_T s11_t 5 s11_D5 s11_G6x38 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x39 : K true s11_T s11_t 5 s11_D5 s11_G6x39 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x40 : K true s11_T s11_t 5 s11_D5 s11_G6x40 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C6x41 : K true s11_T s11_t 5 s11_D5 s11_G6x41 = true := rfl
theorem s11_I6 : LevelNT true s11_T 6 s11_D6 := (LN (LN (LN (LN (LN (LL s11_B s11_W s11_I5 s11_C6x0) (LL s11_B s11_W s11_I5 s11_C6x1)) (LN (LL s11_B s11_W s11_I5 s11_C6x2) (LL s11_B s11_W s11_I5 s11_C6x3))) (LN (LN (LL s11_B s11_W s11_I5 s11_C6x4) (LN (LL s11_B s11_W s11_I5 s11_C6x5) (LL s11_B s11_W s11_I5 s11_C6x6))) (LN (LL s11_B s11_W s11_I5 s11_C6x7) (LL s11_B s11_W s11_I5 s11_C6x8)))) (LN (LN (LN (LN (LL s11_B s11_W s11_I5 s11_C6x9) (LL s11_B s11_W s11_I5 s11_C6x10)) (LL s11_B s11_W s11_I5 s11_C6x11)) (LN (LL s11_B s11_W s11_I5 s11_C6x12) (LN (LL s11_B s11_W s11_I5 s11_C6x13) (LL s11_B s11_W s11_I5 s11_C6x14)))) (LN (LL s11_B s11_W s11_I5 s11_C6x15) (LN (LN (LL s11_B s11_W s11_I5 s11_C6x16) (LL s11_B s11_W s11_I5 s11_C6x17)) (LL s11_B s11_W s11_I5 s11_C6x18))))) (LN (LN (LN (LN (LL s11_B s11_W s11_I5 s11_C6x19) (LL s11_B s11_W s11_I5 s11_C6x20)) (LN (LL s11_B s11_W s11_I5 s11_C6x21) (LL s11_B s11_W s11_I5 s11_C6x22))) (LN (LN (LN (LL s11_B s11_W s11_I5 s11_C6x23) (LL s11_B s11_W s11_I5 s11_C6x24)) (LL s11_B s11_W s11_I5 s11_C6x25)) (LN (LL s11_B s11_W s11_I5 s11_C6x26) (LN (LL s11_B s11_W s11_I5 s11_C6x27) (LL s11_B s11_W s11_I5 s11_C6x28))))) (LN (LN (LN (LL s11_B s11_W s11_I5 s11_C6x29) (LN (LL s11_B s11_W s11_I5 s11_C6x30) (LL s11_B s11_W s11_I5 s11_C6x31))) (LN (LL s11_B s11_W s11_I5 s11_C6x32) (LN (LL s11_B s11_W s11_I5 s11_C6x33) (LL s11_B s11_W s11_I5 s11_C6x34)))) (LN (LN (LN (LL s11_B s11_W s11_I5 s11_C6x35) (LL s11_B s11_W s11_I5 s11_C6x36)) (LN (LL s11_B s11_W s11_I5 s11_C6x37) (LL s11_B s11_W s11_I5 s11_C6x38))) (LN (LL s11_B s11_W s11_I5 s11_C6x39) (LN (LL s11_B s11_W s11_I5 s11_C6x40) (LL s11_B s11_W s11_I5 s11_C6x41)))))))
noncomputable def s11_G7x0:=[([w0,w1,w2,w150,w3,w4,w5],[72,75,5,2,7,3,6,54,76,78,9,42,10,11,8,14,74,73,83]),([w0,w1,w2,w52,w3,w4,w5],[72,5,13,4,15,73,9,18,6,10,79,112,76,78,75,82,0]),([w189,w0,w1,w2,w3,w4,w5],[72,78,74,7,10,2,1,80,76,5,9,82,73]),([w0,w1,w2,w38,w3,w4,w5],[72,74,10,13,2,18,4,129,9,31,6,8,73,38,78,75,0]),([w95,w0,w1,w2,w3,w4,w5],[72,78,7,4,3,5,2,76,6,10,80,11,8,14]),([w6,w0,w1,w30,w2,w4,w5],[77,2,5,3,14,1,10,23,6,7,8,11,22,26,17,106,21,80,100,74,0]),([w19,w0,w1,w2,w3,w4,w8],[77,1,73,4,8,25,17,15,19,12,10,18,74,35,9,0])]
noncomputable def s11_G7x1:=[([w0,w1,w2,w10,w3,w16,w5],[75,5,2,3,1,6,16,11,4,80,99,12,35,24,26,22,76,7,17,81,73,72,0]),([w0,w1,w2,w10,w3,w4,w8],[75,5,2,3,12,1,6,4,15,80,72,63,25,27,17,73,81,10,8,76,0]),([w0,w1,w2,w300,w3,w4,w5],[72,75,12,7,3,2,76,9,78,11,8,1,14,74]),([w0,w1,w2,w301,w3,w4,w5],[72,75,5,2,3,13,73,24,80,79,10,76]),([w28,w0,w1,w2,w3,w4,w5],[72,74,5,8,2,4,9,94,10,18,6,73,78,75,0]),([w0,w1,w2,w286,w3,w4,w5],[72,75,12,74,2,1,24,80,6,30,13,76,84,82]),([w12,w46,w1,w2,w3,w4,w5],[72,78,3,7,4,10,2,76,6,80,9,1,11,8,14,0]),([w18,w36,w0,w1,w2,w3,w5],[77,85,21,1,15,10,16,3,2,9,122,13,6,12,79]),([w0,w1,w2,w72,w3,w4,w5],[72,74,5,13,2,18,10,6,76,9,143,78,73,75,82,0]),([w0,w1,w71,w2,w3,w4,w5],[132,11,9,22,13,74,5,2,18,4,73,78,75,0]),([w66,w0,w1,w2,w3,w4,w5],[72,74,12,8,2,135,5,18,9,6,73,78,75,0]),([w0,w1,w2,w287,w3,w4,w5],[72,75,74,5,7,2,1,78,10,73,76,83,82])]
noncomputable def s11_G7x2:=[([w0,w139,w1,w2,w3,w4,w5],[78,2,21,3,1,5,16,7,6,10,15,4,80,11,8,27,26,22,17,73,83,82,74,0])]
noncomputable def s11_G7x3:=[([w0,w1,w31,w2,w3,w4,w5],[80,6,2,3,5,4,16,21,15,7,78,31,12,20,8,22,17,73,170,116,0]),([w26,w46,w0,w1,w2,w3,w4,w5],[13,4,2,6,9,3,5,76,73,18,26,12,20,7,8,19,34,22,17,72,81]),([w130,w0,w1,w2,w3,w4,w5],[78,9,2,3,5,16,7,6,15,10,4,54,75,11,8,22,17,73,163,164]),([w83,w0,w1,w2,w3,w4,w5],[78,9,2,3,1,5,16,4,15,10,7,75,21,11,8,27,26,17,73,12,14,83,82,72,0]),([w11,w0,w1,w2,w52,w3,w5],[72,7,3,5,4,73,9,6,18,79,11,13,10,15,2,78,81,112,80,0]),([w9,w0,w1,w2,w38,w3,w4],[74,13,2,11,18,20,4,73,9,8,6,17,80,76,16,3,28,7,82,78,0]),([w6,w0,w1,w2,w3,w16,w5],[87,80,6,11,2,3,5,75,16,15,1,24,13,4,14,0]),([w6,w0,w1,w2,w3,w4,w8],[80,6,2,3,1,5,15,16,10,4,75,87,8,17,73,25,74,81,0]),([w78,w0,w1,w2,w3,w4,w5],[78,2,21,3,1,5,16,7,4,10,15,75,11,8,27,26,17,73,12,45,14,83,82,74,0]),([w0,w1,w2,w147,w3,w4,w5],[72,75,5,2,7,3,76,78,12,9,11,8,54,14,74,73,83]),([w0,w1,w2,w51,w3,w4,w5],[72,94,5,13,3,79,10,18,9,6,4,73,78,75,0]),([w0,w1,w2,w3,w4,w33],[74,5,13,81,19,10,6,9,1,4,73,72,78,75,79,0]),([w175,w0,w1,w2,w3,w4,w5],[72,78,7,3,5,2,73,75,79,15,10]),([w0,w1,w2,w3,w4,w346],[75,73,1,78,9,81,5,79,10,13,3,72])]
noncomputable def s11_G7x4:=[([w42,w0,w1,w32,w2,w3,w4,w5],[6,3,1,2,9,10,12,24,19,41,11,73,5,13,30,4,25,18,15,29,14,16,81,75,72,79,124,0]),([w0,w1,w58,w32,w2,w3,w4,w5],[4,3,5,13,1,2,41,57,19,73,30,10,6,20,9,7,8,18,15,29,14,16,81,78,75,72,79,115,0]),([w39,w0,w1,w32,w2,w3,w4,w5],[6,3,4,1,2,19,9,5,57,24,41,73,10,13,50,20,25,18,15,29,14,16,81,80,158,0]),([w55,w0,w1,w32,w2,w3,w4,w5],[4,3,6,19,2,1,10,13,11,41,73,5,9,50,7,8,18,15,29,14,16,75,81,156,0]),([w0,w1,w2,w293,w3,w4,w5],[72,75,5,2,7,3,76,80,6,10,11,8,1,14,74]),([w0,w1,w2,w294,w3,w4,w5],[72,80,3,7,79,5,73,2,10,78,76]),([w36,w22,w0,w1,w2,w3,w4],[77,85,21,2,10,16,3,15,8,5,125,7,76])]
noncomputable def s11_G7x5:=[([w7,w0,w1,w2,w3,w4,w8],[77,2,1,6,3,16,8,15,4,12,5,63,27,17,73,10,9,81,74,86,0]),([w12,w0,w1,w2,w3,w4,w8],[77,2,1,4,3,6,8,63,15,10,11,72,27,17,73,5,76,81,0]),([w7,w0,w1,w2,w3,w16,w5],[77,2,1,6,3,16,7,15,12,35,89,20,26,22,10,9,4,17,81,73,0]),([w12,w0,w1,w2,w3,w16,w5],[77,2,1,4,3,16,22,7,35,96,11,10,26,76,5,17,81,73,72,0]),([w0,w43,w2,w10,w3,w4,w5],[72,75,12,3,4,24,2,76,80,30,11,1,6,25,14,0]),([w6,w0,w1,w2,w3,w4,w5,w160],[5,6,15,11,2,13,1,16,4,8,26,22,10,19,60,7,17,3,76,74,88,0]),([w60,w0,w1,w2,w35,w4,w5],[78,9,74,1,7,23,5,41,3,17,10,14,75,79,0]),([w39,w6,w0,w2,w3,w4,w5],[77,9,1,2,6,3,16,13,5,15,4,7,8,24,25,33,20,27,26,22,17,31,72,75,0]),([w26,w0,w43,w1,w2,w3,w4,w5],[5,4,2,6,3,10,13,76,31,73,18,11,26,7,8,19,34,22,17,72,81])]
noncomputable def s11_G7x6:=[([w0,w1,w65,w2,w35,w4,w5],[72,75,5,3,7,2,6,74,78,17,9,42,10,23,76,0]),([w7,w0,w1,w2,w3,w4,w5,w162],[9,6,15,8,2,5,1,16,20,26,22,21,12,19,38,7,4,17,3,76,74,86,0]),([w13,w0,w1,w2,w51,w3,w5],[72,3,5,13,4,73,9,6,10,18,79,15,24,2,80,81,94,75,0]),([w36,w21,w0,w1,w2,w3,w4],[77,85,10,2,16,21,3,15,5,7,125,11,76]),([w0,w56,w1,w2,w35,w4,w5],[75,52,74,1,23,10,13,41,3,17,14,78,79,5,21,7,0]),([w0,w1,w2,w73,w3,w4,w5],[72,75,12,3,4,24,2,76,80,30,11,13,6,25,14,0]),([w37,w0,w1,w2,w3,w4,w5],[80,6,2,3,5,4,16,9,15,7,10,75,11,8,22,17,141,114,72,84,0]),([w131,w7,w0,w1,w2,w3,w4,w5],[7,4,3,9,16,12,27,20,1,72,21,2,19,15,8,14,89,79,0]),([w0,w1,w2,w3,w35,w16,w5],[77,85,5,1,7,2,11,3,54,17,79,72,4,121])]
noncomputable def s11_G7x7:=[([w36,w103,w0,w1,w2,w4,w5],[78,74,15,9,1,4,10,7,6,79,75,2,16,45,54,5,3,72,0]),([w6,w0,w1,w145,w2,w3,w4,w5],[5,6,3,4,10,16,13,1,91,12,72,19,11,8,2,14,79,0])]
noncomputable def s11_G7x8:=[([w26,w42,w0,w1,w2,w3,w4,w5],[6,2,12,9,4,3,19,10,25,15,11,76,74,1,16,5,13,30,26,24,34,22,17,81,73,0]),([w26,w0,w1,w58,w2,w3,w4,w5],[6,2,5,21,4,3,19,7,31,15,76,74,1,16,30,10,33,20,9,8,34,22,17,73,81,0]),([w26,w39,w0,w1,w2,w3,w4,w5],[6,2,4,3,26,5,9,19,25,15,31,73,76,1,16,10,13,50,33,20,24,34,22,17,81]),([w26,w55,w0,w1,w2,w3,w4,w5],[6,2,4,3,19,12,21,26,15,7,10,11,73,76,1,16,5,9,50,8,34,22,17,81]),([w12,w0,w1,w2,w3,w4,w5],[72,78,7,3,10,2,76,80,9,1,5,6,11,8,14,74]),([w7,w0,w1,w2,w3,w4,w5],[80,6,2,3,1,21,15,16,5,78,7,12,20,8,4,27,26,22,17,72,74,83,82,0]),([w11,w0,w1,w17,w2,w3,w5],[77,1,73,4,5,3,11,16,19,7,18,79,33,72,0]),([w0,w1,w285,w2,w3,w4,w5],[80,74,15,5,13,2,3,6,1,25,16,73,78,76,12,7]),([w9,w0,w1,w41,w2,w3,w4],[77,1,73,4,28,2,20,19,17,18,7,74,5,11,21,15,0]),([w13,w0,w1,w2,w10,w3,w5],[72,80,3,12,2,6,1,75,9,11,25,22,24,76,17,30,13,26,79,81,73]),([w21,w0,w1,w2,w10,w3,w4],[76,80,1,6,3,4,11,2,9,12,75,24,72,25,14,30,13,27,73,81]),([w0,w142,w1,w2,w3,w4,w5],[78,2,21,3,5,16,7,6,10,4,15,54,75,11,8,22,17,73,147,148]),([w136,w0,w1,w2,w3,w4,w5],[77,74,13,2,15,10,1,79,9,16,3,7,0])]
noncomputable def s11_G7x9:=[([w0,w1,w2,w15,w4,w5],[74,5,13,1,23,42,79,77,9,6,2,3,7,14,80,83,0]),([w29,w7,w0,w1,w2,w4,w5],[77,2,9,1,3,14,12,23,20,4,22,7,21,8,26,17,113,10,97,74,0]),([w12,w13,w0,w1,w2,w3,w5],[77,72,13,2,10,1,6,3,9,11,8,22,76,5,7,17,26,73,80,79,81]),([w12,w21,w0,w1,w2,w3,w4],[77,76,13,4,3,2,11,1,6,10,7,72,5,8,14,9,27,81,73]),([w53,w60,w0,w1,w2,w4,w5],[78,9,1,74,7,18,10,3,48,5,14,75,2,41,4,79,81,72,0]),([w18,w6,w0,w1,w2,w3,w5],[77,2,1,16,6,3,12,15,13,10,91,28,8,4,26,22,5,17,9,33,81,73,0]),([w9,w6,w0,w1,w2,w3,w4],[77,2,1,3,16,4,6,20,15,13,11,8,17,28,7,27,73,10,9,81,88,74,0]),([w6,w0,w1,w2,w3,w4,w5,w34],[5,6,2,11,4,13,8,17,26,22,90,72,10,74,7,40,1,3,76,0]),([w6,w0,w1,w2,w3,w4,w5,w45],[5,15,11,22,43,2,13,1,44,75,12,74,7,8,26,32,76,81,0]),([w244,w0,w1,w2,w3,w4,w5],[77,74,21,2,5,1,79,7,3,16,17,15,9,33,72]),([w94,w0,w1,w2,w3,w4,w5],[108,79,13,19,9,6,4,73,1,10,57,2,75,78,96,0]),([w245,w0,w1,w2,w3,w4,w5],[76,74,13,2,10,1,31,19,4,6,108,9,73,75,0]),([w243,w0,w1,w2,w3,w4,w5],[77,1,73,7,33,3,16,9,19,74,13,18,72,48,2,79,0])]
noncomputable def s11_G7x10:=[([w27,w7,w0,w1,w2,w3,w4,w5],[7,4,3,72,12,20,21,110,27,2,9,8,1,69,14,76,79,73,0]),([w97,w0,w1,w2,w3,w4,w5],[72,78,74,7,12,2,80,3,76,9,10,79]),([w18,w0,w1,w2,w3,w35,w5],[77,85,13,1,33,2,9,3,54,17,79,121,72,4]),([w239,w0,w1,w2,w3,w4,w5],[72,78,7,12,3,2,73,5,80,15,79]),([w22,w0,w1,w2,w3,w35,w4],[77,76,8,85,3,5,2,10,17,1,7,4,72]),([w53,w0,w1,w65,w2,w4,w5],[72,78,7,3,10,74,18,75,9,47,41,5,81,79]),([w0,w1,w2,w3,w322,w4,w5],[72,75,5,3,7,17,73,78,79,10,23,76]),([w13,w7,w0,w1,w2,w3,w5],[77,2,1,4,3,16,21,15,22,5,8,12,17,20,26,72,7,73,81,89,79,0]),([w21,w7,w0,w1,w2,w3,w4],[77,2,1,3,16,6,21,15,28,5,7,4,86,27,8,14,76,73,81,0]),([w6,w11,w0,w1,w2,w3,w5],[77,2,1,6,3,16,5,15,11,7,4,8,17,26,22,72,10,73,81,79,91,0]),([w6,w22,w0,w1,w2,w3,w4],[77,2,1,3,16,6,5,10,15,8,88,4,7,27,76,11,14,73,81,0]),([w53,w0,w56,w1,w2,w4,w5],[75,52,1,74,10,18,7,3,48,14,21,78,2,41,4,79,81,72,0])]
noncomputable def s11_G7x11:=[([w0,w1,w2,w292,w3,w4,w5],[72,75,12,7,3,2,76,9,78,1,11,8,14,74]),([w0,w1,w2,w10,w3,w4,w5,w45],[5,2,9,1,12,15,77,21,76,26,17,74,11,13,24,25,82,0]),([w36,w98,w0,w1,w2,w4,w5],[75,74,10,15,1,5,4,21,3,2,16,78,7,79,12,54,72,0]),([w0,w1,w89,w2,w3,w4,w5],[80,74,15,5,13,2,47,3,16,79,9,78,7]),([w36,w96,w0,w1,w2,w4,w5],[72,74,12,15,7,6,4,75,78,2,22,45,9,3,0])]
noncomputable def s11_G7x12:=[([w54,w0,w1,w2,w3,w4,w5],[77,2,1,6,3,16,9,15,5,7,12,20,8,4,27,26,22,17,73,10,21,31,83,82,74,0]),([w179,w0,w1,w2,w3,w4,w5],[77,72,10,1,24,2,6,3,76,12,13,30,11,25,14,80,74]),([w64,w0,w1,w2,w3,w4,w5],[77,2,1,21,3,16,6,15,12,24,28,72,25,4,27,26,22,17,74,83,82,0]),([w62,w0,w1,w2,w3,w4,w5],[77,2,1,13,16,3,4,22,15,10,9,11,7,8,27,26,17,73,5,83,82,0]),([w0,w1,w88,w2,w3,w4,w5],[75,74,5,15,10,13,2,3,9,16,79,80,7]),([w40,w0,w1,w2,w3,w4,w5],[77,1,73,24,13,3,16,12,19,10,79,18,172,72,0]),([w19,w0,w1,w2,w3,w4,w5],[77,1,73,24,8,2,12,19,17,10,74,15,124,72,0]),([w0,w1,w85,w2,w3,w4,w5],[77,74,5,15,1,21,2,12,3,16,79,10,0]),([w6,w13,w0,w1,w2,w3,w5],[80,6,2,3,1,15,5,16,10,75,4,17,11,8,13,26,22,72,81,7,73,79,91,0]),([w6,w21,w0,w1,w2,w3,w4],[80,6,3,2,1,16,5,15,10,75,88,7,13,4,27,76,11,8,14,73,81,0]),([w27,w6,w0,w1,w2,w3,w4,w5],[12,4,3,11,7,72,90,27,2,5,6,8,1,69,14,79,73,76,0]),([w0,w1,w284,w2,w3,w4,w5],[75,73,5,10,7,2,6,1,3,80,15,16,74,76])]
noncomputable def s11_G7x13:=[([w46,w0,w1,w32,w2,w3,w4,w5],[13,4,3,24,6,5,2,72,41,81,1,12,20,8,18,29,19,14,73,78,76,102,0]),([w0,w1,w2,w107,w3,w4,w5],[72,75,12,74,2,44,80,6,24,3,76,79]),([w0,w1,w2,w10,w3,w4,w5],[72,75,12,3,24,2,76,80,1,30,11,13,6,25,14,74]),([w28,w0,w1,w2,w3,w4,w8],[74,10,8,17,5,18,25,6,4,2,73,80,76,3,16,35,82,75,0]),([w21,w0,w1,w2,w3,w35,w4],[77,76,85,7,3,5,2,11,17,1,10,4,72]),([w206,w0,w1,w2,w3,w4,w5],[77,74,5,2,10,1,13,79,3,16,17,15,7,72])]
noncomputable def s11_G7x14:=[([w6,w42,w0,w2,w3,w4,w5],[80,6,2,3,9,1,15,16,13,12,11,4,75,24,25,7,8,27,26,22,17,21,5,45,72,0]),([w11,w0,w1,w2,w10,w3,w5],[77,72,1,2,9,11,6,3,5,25,22,10,76,17,13,26,80,79,81,73,0]),([w18,w0,w1,w2,w10,w3,w5],[77,2,1,16,4,3,22,12,21,25,99,10,28,26,76,17,13,81,73,72,0]),([w22,w0,w1,w2,w10,w3,w4],[77,76,12,4,3,5,2,1,9,6,24,72,11,14,13,27,73,81,0]),([w9,w0,w1,w2,w10,w3,w4],[77,2,1,3,4,6,20,15,28,21,24,72,17,27,73,76,13,81,0]),([w6,w0,w1,w2,w3,w4,w5],[80,6,2,3,1,5,15,16,10,75,7,8,11,4,27,26,22,17,72,74,83,82,0]),([w36,w0,w1,w2,w3,w16,w5],[77,85,10,1,15,7,16,3,2,5,11,122,6,24,79,0]),([w13,w40,w0,w1,w2,w3,w5],[77,1,73,4,13,9,3,16,19,12,18,10,24,79,72,0])]
noncomputable def s11_G7x15:=[([w75,w6,w0,w2,w3,w4,w5],[72,5,3,4,24,15,13,11,75,80,2,25,8,16,76,1,45,7,10,6,14,0]),([w203,w0,w1,w2,w3,w4,w5],[72,80,3,7,79,5,73,15,2,10,75]),([w0,w1,w2,w59,w3,w4,w5],[111,79,10,19,6,5,4,73,1,12,24,2,78,99,75,0]),([w0,w1,w264,w2,w3,w4,w5],[76,74,5,2,12,1,21,19,4,6,111,9,73,78,0]),([w0,w1,w265,w2,w3,w4,w5],[77,1,73,12,5,7,16,3,19,74,18,72,48,2,79,0])]
noncomputable def s11_G7x16:=[([w7,w1,w2,w90,w3,w4,w5],[72,3,7,4,10,15,12,20,80,2,76,78,21,16,9,42,8,1,14,0]),([w7,w11,w0,w1,w2,w3,w5],[80,6,2,3,1,15,21,16,78,7,5,4,17,20,8,26,22,72,81,9,12,73,79,89,0]),([w18,w7,w0,w1,w2,w3,w5],[78,9,2,16,1,3,6,8,15,80,89,21,12,28,26,22,5,17,10,4,81,73,0]),([w7,w22,w0,w1,w2,w3,w4],[80,6,3,2,1,16,21,15,78,8,86,5,12,7,4,27,76,20,14,73,81,0]),([w9,w7,w0,w1,w2,w3,w4],[78,9,2,3,1,16,4,7,6,15,80,17,21,20,28,27,73,81,5,11,86,74,0]),([w7,w0,w1,w2,w3,w4,w5,w34],[9,6,2,5,16,7,4,76,21,19,12,20,8,40,26,1,14,17,3,74,72,81,102,0]),([w7,w0,w1,w2,w3,w4,w5,w45],[21,15,1,5,9,2,43,12,77,74,20,7,8,26,32,76,81,0]),([w12,w11,w0,w1,w2,w3,w5],[72,78,7,3,2,11,1,6,31,80,8,22,5,10,76,17,26,73,79,81]),([w18,w12,w0,w1,w2,w3,w5],[80,6,2,16,1,13,3,9,4,78,96,10,58,8,26,22,76,17,12,73,81,72,0]),([w12,w22,w0,w1,w2,w3,w4],[76,78,2,8,3,4,10,1,6,31,7,80,72,5,11,14,27,81,73]),([w9,w12,w0,w1,w2,w3,w4],[80,6,4,3,17,13,15,9,1,78,72,11,58,7,27,73,81,20,76,0]),([w12,w0,w1,w2,w3,w4,w5,w45],[13,2,9,1,10,15,11,76,78,47,8,26,17,74,5,7,81,0])]
noncomputable def s11_G7x17:=[([w0,w1,w24,w2,w3,w4,w5],[77,1,2,5,3,16,6,12,15,21,4,20,26,22,17,103,73,31,9,82,0]),([w0,w1,w104,w2,w3,w4,w5],[77,1,2,10,16,3,6,5,15,13,4,11,7,8,27,26,22,17,72,74,83,82,0]),([w0,w1,w17,w2,w3,w4,w5],[77,1,73,33,7,16,3,11,19,79,18,72,161,0]),([w0,w1,w41,w2,w3,w4,w5],[77,1,73,33,2,7,11,74,19,17,15,21,115,72,0]),([w0,w43,w1,w32,w2,w3,w4,w5],[10,4,22,31,13,2,19,90,11,72,8,41,5,1,32,73,75,76,0]),([w0,w1,w2,w14,w4,w5],[74,5,13,1,23,10,79,77,9,6,2,3,49,14,80,83,0])]
noncomputable def s11_G7x18:=[([w224,w0,w1,w2,w3,w5],[79,80,73,10,13,3,15,2,9,5,16,19,75,83]),([w6,w7,w0,w1,w2,w3,w4,w5],[6,2,3,5,15,16,13,77,12,1,20,7,8,14,72,80,0]),([w13,w7,w0,w1,w2,w3,w4,w5],[4,3,12,1,20,72,8,21,89,9,14,80,73,79,75,81,0]),([w0,w1,w89,w3,w4,w5],[80,74,79,7,5,15,47,3,9,2,16,78]),([w47,w11,w0,w1,w2,w3,w5],[72,7,4,3,5,73,9,6,18,79,11,12,2,80,110,76,0]),([w6,w11,w0,w1,w2,w3,w4,w5],[4,3,6,5,11,7,1,72,91,8,14,80,73,78,79,81,0]),([w7,w0,w1,w2,w3,w35,w4,w5],[21,15,3,5,7,17,12,72,9,78,74,2,20,8,1,4,14,76])]
noncomputable def s11_G7x19:=[([w61,w0,w1,w2,w4,w5],[75,1,80,2,13,12,3,16,6,11,150,15,9,8,19,17,4,7,84,0]),([w29,w0,w1,w2,w4,w5],[75,1,78,2,9,12,3,14,11,174,8,23,19,17,73,7,74,80,82,0]),([w97,w0,w1,w3,w4,w5],[78,74,9,79,10,7,80,2,12,3,83,76,82,72]),([w0,w1,w30,w2,w4,w5],[75,1,78,2,12,3,14,11,6,21,142,8,23,19,17,5,7,80,84,0]),([w12,w7,w1,w2,w3,w4,w5],[72,3,7,4,47,15,31,2,43,76,6,78,12,21,1,9,5,8,80,0]),([w64,w0,w1,w2,w10,w3,w4,w5],[6,15,16,4,21,3,2,12,1,24,77,72,28,25,14,0]),([w0,w1,w20,w2,w3,w4,w5],[90,11,74,5,25,6,2,4,13,18,73,78,75,0])]
noncomputable def s11_G7x20:=[([w54,w7,w0,w1,w2,w3,w4,w5],[6,2,3,9,15,16,7,5,77,1,12,21,31,20,8,14,0]),([w12,w6,w0,w1,w2,w3,w4,w5],[4,2,3,6,13,16,31,15,10,80,1,5,11,7,8,14,72,78,0]),([w9,w6,w0,w1,w2,w3,w4,w5],[4,17,22,13,1,15,20,8,11,26,74,88,80,28,7,76,78,0]),([w0,w1,w2,w3,w4,w8],[75,73,80,1,3,16,5,10,81,25,8,74,79]),([w0,w1,w57,w2,w4,w5],[75,1,78,2,5,6,3,16,21,162,11,8,4,15,19,17,10,7,84,0]),([w119,w0,w1,w2,w4,w5],[74,80,1,5,15,13,79,3,9,2,78,31,12,49,16]),([w0,w1,w2,w3,w320,w5],[80,74,1,5,15,13,73,9,2,3,78,7,72,83,79]),([w0,w1,w2,w3,w324,w5],[80,74,1,5,15,13,73,9,2,78,81,7,72]),([w0,w1,w2,w3,w4,w341],[75,73,80,7,2,5,10,25,3,74,15,82,79]),([w0,w1,w2,w3,w4,w342],[75,73,78,1,2,25,10,7,3,16,15,74,5,82]),([w0,w1,w2,w3,w4,w343],[75,73,1,80,9,5,81,13,79,10,3,72])]
noncomputable def s11_G7x21:=[([w7,w0,w1,w24,w2,w3,w4,w5],[6,2,3,4,16,12,15,20,1,21,77,31,9,14,0]),([w12,w0,w1,w104,w2,w3,w4,w5],[4,2,3,6,10,1,16,13,15,31,80,5,11,7,8,14,72,78,0]),([w6,w0,w1,w2,w10,w3,w4,w5],[5,6,15,16,4,10,3,2,12,75,11,14,72,76,0]),([w11,w0,w1,w2,w3,w8],[85,77,2,11,8,5,3,16,15,25,81,79,0]),([w18,w0,w1,w2,w3,w8],[77,1,81,10,6,4,2,33,18,16,8,15,3,73,25,0]),([w9,w0,w1,w2,w3,w16],[77,1,81,7,24,16,4,6,2,3,18,11,15,73,20,0]),([w178,w0,w1,w2,w10,w3,w4,w5],[12,15,16,11,21,2,3,24,1,75,43,44,25,72])]
noncomputable def s11_G7x22:=[([w27,w0,w43,w1,w2,w3,w4,w5],[12,4,3,31,6,7,72,91,18,2,11,8,19,37,14,76,73]),([w12,w7,w0,w1,w2,w3,w4,w5],[13,4,2,3,6,16,21,15,9,78,7,8,14,72,76,0]),([w174,w7,w0,w1,w2,w3,w4,w5],[21,2,3,9,15,16,22,5,1,77,12,47,20,7,8,6,74,0]),([w7,w11,w0,w1,w2,w3,w4,w5],[21,4,3,6,7,1,72,5,89,9,78,20,8,14,73,79,81,0]),([w9,w7,w0,w1,w2,w3,w4,w5],[13,4,17,22,15,9,1,20,86,21,8,26,78,74,28,7,76,0]),([w9,w12,w0,w1,w2,w3,w4,w5],[13,4,22,2,9,1,17,76,11,8,26,84,82,80,20,58,7,0]),([w0,w1,w25,w2,w3,w4,w5],[101,74,13,11,9,2,6,4,5,18,73,75,78,0]),([w0,w1,w2,w290,w3,w5],[75,73,1,80,9,15,5,10,13,3,79,83,72,74]),([w54,w6,w0,w1,w2,w3,w4,w5],[6,2,3,12,15,16,20,7,77,1,8,10,9,14,80,0]),([w0,w49,w1,w2,w3,w4,w5],[72,4,90,5,79,13,73,10,9,6,18,2,32,78,0])]
noncomputable def s11_G7x23:=[([w134,w7,w0,w1,w2,w3,w4,w5],[9,6,3,4,16,5,8,89,1,21,72,15,19,20,14,80,78,86,79,0]),([w114,w7,w0,w1,w2,w3,w4,w5],[21,6,2,3,9,15,1,5,12,7,76,16,19,38,20,8,4,40,22,17,74,78,86,0]),([w7,w0,w1,w2,w10,w3,w4,w5],[6,15,16,4,21,3,2,12,20,24,1,77,13,25,14,72,0]),([w169,w0,w1,w2,w3,w4],[78,73,9,80,10,2,16,7,20,74,15,82,79]),([w171,w0,w1,w2,w3,w4],[80,79,84,7,1,15,12,2,9,3,11,78,72]),([w9,w0,w1,w2,w10,w3,w4,w5],[4,22,2,21,1,28,25,76,17,26,84,80,11,13,24,82,0]),([w6,w62,w0,w1,w2,w3,w4,w5],[6,2,3,4,16,13,15,10,1,77,11,9,5,7,8,14,72,0]),([w123,w6,w0,w1,w2,w3,w4,w5],[10,6,3,5,4,16,13,1,91,72,15,19,11,8,14,75,88,79,0]),([w113,w6,w0,w1,w2,w3,w4,w5],[5,6,2,10,3,15,4,13,1,76,16,19,11,60,7,8,40,22,17,74,75,88,0])]
noncomputable def s11_G7x24:=[([w42,w0,w1,w2,w3,w4,w5,w34],[6,15,19,16,4,9,10,12,2,11,72,5,13,30,26,24,25,40,1,14,17,3,74,81,75,0]),([w167,w0,w1,w2,w3,w4],[80,74,1,13,15,5,73,3,11,2,78,33,25,7,72,79]),([w0,w1,w58,w2,w3,w4,w5,w34],[4,2,5,13,19,16,6,20,8,15,26,72,30,10,33,9,7,40,1,14,17,3,74,81,78,0]),([w39,w0,w1,w2,w3,w4,w5,w34],[6,2,4,16,26,19,9,5,20,15,10,13,72,50,33,24,25,40,1,14,17,3,81,80,74,0]),([w55,w0,w1,w2,w3,w4,w5,w34],[4,15,6,16,19,26,10,13,8,2,11,12,5,9,72,50,7,40,1,14,17,3,81,74,75,0]),([w47,w0,w1,w2,w3,w4,w5],[72,12,4,13,101,73,9,5,6,18,79,2,75,110,0])]
noncomputable def s11_G7x25:=[([w0,w1,w2,w3,w4,w332],[75,73,12,7,25,2,78,1,3,16,15,10,74,79]),([w0,w143,w2,w3,w4,w5],[75,78,2,9,12,19,18,11,6,3,72,4,17,13,15,22,76,83,84,159]),([w172,w6,w0,w1,w2,w3,w4,w5],[5,2,3,10,15,16,6,4,13,75,9,11,1,7,8,22,74,0]),([w6,w13,w0,w1,w2,w3,w4,w5],[5,4,3,10,6,1,72,91,8,75,11,13,14,73,79,81,0]),([w0,w1,w88,w3,w4,w5],[75,74,5,79,7,10,80,15,9,2,3,16]),([w0,w1,w2,w299,w3,w5],[80,79,73,10,7,3,9,15,5,78,1,83,72,74]),([w0,w1,w2,w3,w4,w333],[80,74,73,7,5,15,9,3,11,2,78,12,82,79]),([w0,w1,w2,w3,w4,w334],[75,73,78,9,2,10,7,3,16,5,74,15,82]),([w0,w1,w2,w3,w4,w335],[80,74,1,81,13,5,3,9,78,79,72]),([w0,w1,w107,w3,w4,w5],[75,79,74,1,12,39,80,2,24,44,3,72,83,76])]
noncomputable def s11_G7x26:=[([w0,w1,w275,w2,w3,w5],[80,73,1,78,9,2,5,7,15,3,79,72,83]),([w0,w249,w1,w2,w3,w5],[73,78,9,1,2,80,5,7,3,79,83,72]),([w0,w1,w2,w156,w4,w5],[75,74,5,1,79,80,24,15,10,2,45,3,78,72]),([w6,w0,w1,w2,w3,w35,w4,w5],[5,15,3,10,6,17,13,72,75,2,12,11,44,7,8,1,4,14,74,76]),([w0,w1,w2,w3,w314,w5],[75,73,1,80,2,9,5,10,13,15,3,79,83,72]),([w13,w0,w1,w2,w3,w8],[85,80,10,15,3,2,5,8,16,25,75,81,79]),([w0,w1,w2,w3,w323,w5],[75,73,80,9,2,5,10,13,74,81,15]),([w0,w251,w1,w2,w3,w5],[73,78,9,1,2,10,75,79,15,3,5,13,83,72]),([w27,w46,w0,w1,w2,w3,w4,w5],[7,4,3,9,6,12,72,89,18,2,20,8,19,37,14,76,73]),([w209,w0,w1,w2,w3,w5],[73,78,9,1,2,10,75,15,79,3,5,13,83,72])]
noncomputable def s11_G7x27:=[([w0,w1,w73,w3,w4,w5],[80,1,6,75,2,38,3,16,9,76,12,18,11,24,25,4,19,22,17,72,151,0]),([w196,w0,w1,w2,w3,w5],[77,73,1,9,2,13,5,15,79,3,10,7,72]),([w163,w0,w1,w2,w3,w4],[77,73,33,24,8,2,16,3,1,15,74,10,13,11,79]),([w26,w6,w0,w1,w2,w3,w4,w5],[5,4,2,10,6,3,13,76,74,1,19,11,7,8,26,68,22,17,72,81,73,0]),([w53,w6,w0,w1,w2,w3,w4,w5],[10,3,5,6,2,7,1,72,75,4,12,11,44,8,27,14,74,81,0]),([w23,w0,w1,w2,w3,w5],[77,1,81,25,7,2,4,6,3,16,15,18,11,14,0]),([w40,w0,w1,w2,w3,w5],[77,1,13,2,9,19,6,3,16,12,73,15,10,92,28,8,4,14,0]),([w19,w0,w1,w2,w3,w4],[77,1,8,2,24,3,16,6,12,4,15,73,19,17,92,10,79,0]),([w48,w0,w1,w2,w3,w4],[77,1,81,13,9,6,16,4,3,18,17,11,15,28,0]),([w0,w1,w65,w2,w4,w5,w45],[74,5,13,15,47,18,75,9,79,78,134,7,2,76,81])]
noncomputable def s11_G7x28:=[([w6,w0,w1,w2,w3,w4,w5,w8],[5,6,2,10,4,1,87,8,17,11,26,22,75,74,76,73,0]),([w0,w56,w1,w2,w4,w5,w45],[75,52,1,74,15,10,18,21,79,78,7,6,2,117,4,76,81,0]),([w13,w21,w0,w1,w2,w3],[80,1,6,81,75,5,2,16,3,10,15,18,4,73,11,9,13,79,0])]
noncomputable def s11_G7x29:=[([w37,w0,w1,w3,w4,w5],[80,1,6,75,2,5,3,16,9,140,15,11,8,19,22,17,10,4,7,0]),([w11,w22,w0,w1,w2,w3],[80,1,6,81,78,9,2,16,3,7,15,18,4,73,8,5,31,79,0]),([w9,w11,w0,w1,w2,w3],[85,80,7,16,15,2,9,3,20,11,78,81,79]),([w9,w18,w0,w1,w2,w3],[80,1,6,81,78,9,16,13,2,3,4,18,15,73,28,58,0]),([w6,w0,w1,w32,w2,w3,w4,w5],[5,6,3,10,13,4,2,72,41,81,19,11,7,8,27,59,1,14,79,73,75,76,88,0]),([w0,w1,w2,w3,w4,w338],[75,73,1,12,24,2,80,8,15,3,10,74,72,79]),([w120,w0,w1,w2,w4,w5],[74,80,1,79,7,15,12,3,9,2,78,72,75]),([w0,w1,w17,w2,w3,w5],[77,1,11,2,5,6,19,16,3,7,73,4,93,14,76,0]),([w0,w1,w50,w2,w3,w5],[77,1,81,20,12,6,4,18,16,3,8,2,10,21,14,76,0]),([w0,w1,w44,w2,w3,w4],[77,1,81,5,6,4,10,18,2,8,3,17,15,72,0]),([w0,w1,w41,w2,w3,w4],[77,1,5,2,6,3,13,11,4,19,17,15,73,93,33,21,7,72,79,0]),([w36,w6,w0,w1,w2,w3,w4,w5],[5,2,3,10,15,13,16,4,75,1,12,11,45,7,8,43,72,74,0])]
noncomputable def s11_G7x30:=[([w210,w0,w1,w2,w3,w5],[73,80,1,75,2,9,10,13,3,79,83,5,72]),([w0,w1,w2,w3,w16,w8],[75,1,80,81,6,5,2,18,10,4,16,15,3,73,11,35,0]),([w60,w0,w1,w2,w4,w5,w45],[74,13,15,18,1,5,75,10,9,79,119,6,7,2,4,78,76,81,0]),([w6,w0,w2,w10,w3,w4,w5],[72,3,12,4,24,11,15,2,43,21,76,80,6,1,44,75,0]),([w0,w1,w2,w10,w3,w4,w5,w8],[5,6,2,4,12,1,17,76,11,25,26,22,75,8,35,74,82,0]),([w13,w0,w1,w2,w3,w5],[73,80,79,10,13,15,2,9,5,81,75,84])]
noncomputable def s11_G7x31:=[([w0,w1,w31,w3,w4,w5],[80,1,6,78,2,5,3,16,13,169,15,12,20,8,22,17,31,21,7,4,84,0]),([w126,w0,w2,w3,w4,w5],[80,6,1,78,2,9,3,16,5,76,18,10,11,4,19,22,17,13,72,83,84,133]),([w12,w0,w1,w2,w3,w308,w4,w5],[13,2,3,9,15,10,43,1,47,78,11,21,16,12,7,8,72]),([w127,w0,w2,w3,w4,w5],[80,74,1,13,15,5,79,3,9,2,78,31,12,16,83]),([w0,w248,w1,w2,w3,w5],[73,75,1,78,9,2,10,79,7,15,3,5,72]),([w21,w11,w0,w1,w2,w3],[77,1,81,7,9,2,3,11,16,15,4,6,18,73,5,79,0]),([w13,w22,w0,w1,w2,w3],[77,1,81,5,4,6,10,3,18,16,2,15,8,73,9,79,0]),([w0,w1,w86,w2,w3,w4,w5],[87,79,10,19,5,6,73,7,1,4,78,15,72,91,75,0]),([w80,w0,w1,w2,w3,w4,w5],[87,74,5,19,10,15,6,13,1,2,4,73,78,72,75,0]),([w207,w0,w1,w2,w3,w4,w5],[77,1,73,10,2,7,12,19,15,74,5,21,120,72,0])]
noncomputable def s11_G7x32:=[([w36,w0,w1,w2,w10,w3,w4,w5],[5,15,16,21,2,3,10,24,12,75,1,43,11,13,25,72,74]),([w0,w1,w106,w2,w3,w4,w5],[72,74,10,13,2,4,5,18,132,9,6,73,78,75,0]),([w0,w1,w283,w2,w3,w4,w5],[75,73,5,10,4,7,15,25,3,16,2,78,74])]
noncomputable def s11_G7x33:=[([w27,w42,w0,w1,w2,w3,w4,w5],[4,16,6,10,9,3,1,15,12,11,73,18,2,5,13,30,19,24,25,37,14,75,81,72,79,0]),([w27,w0,w1,w58,w2,w3,w4,w5],[4,16,6,5,7,3,1,8,33,15,19,73,18,2,30,10,20,9,37,14,81,78,72,79,0]),([w27,w39,w0,w1,w2,w3,w4,w5],[4,16,6,5,9,3,1,15,19,33,73,18,2,10,13,50,20,24,25,37,14,80,81,0]),([w27,w55,w0,w1,w2,w3,w4,w5],[4,16,6,10,7,3,19,8,1,15,12,11,73,18,2,5,9,50,37,14,81,75,0]),([w36,w7,w0,w1,w2,w3,w4,w5],[21,2,3,5,15,9,16,77,1,12,43,20,7,8,74,72,0]),([w0,w1,w2,w149,w4,w5],[75,78,2,9,19,18,5,6,3,72,7,10,17,11,8,15,74,76,160,80,84]),([w36,w12,w0,w1,w2,w3,w4,w5],[21,15,16,47,2,3,7,11,9,78,1,43,5,8,72,74]),([w46,w0,w1,w2,w3,w4,w5,w34],[13,4,2,6,9,16,5,76,26,12,20,7,8,19,14,17,3,102,72,74,81,86]),([w0,w1,w20,w2,w3,w4,w8],[74,10,15,8,18,25,5,6,4,73,11,80,2,3,35,13,81,90,72,0]),([w7,w0,w1,w2,w3,w15,w4,w5],[21,15,3,43,5,1,12,7,2,77,9,17,47,20,8,6,74])]
noncomputable def s11_G7x34:=[([w0,w144,w2,w3,w4,w5],[75,79,78,1,74,9,12,15,2,10,13,3,16,83]),([w9,w13,w0,w1,w2,w3],[85,77,13,2,28,16,3,9,15,11,81,79]),([w0,w1,w2,w146,w4,w5],[75,78,2,9,12,19,18,11,6,3,7,72,17,8,15,74,76,139,84]),([w0,w1,w2,w3,w4,w328],[75,73,80,24,2,10,8,16,5,74,15,82,79]),([w6,w0,w1,w2,w3,w14,w4,w5],[5,15,3,10,43,13,2,1,44,77,12,17,9,11,7,8,6,74]),([w0,w1,w2,w3,w4,w327],[75,73,1,80,24,2,10,8,15,3,79,5,72]),([w0,w1,w2,w157,w4,w5],[75,79,74,1,12,80,24,2,45,15,10,13,3,16]),([w26,w7,w0,w1,w2,w3,w4,w5],[13,4,2,5,76,3,22,21,12,74,1,19,20,7,8,26,68,17,72,81,73,0]),([w53,w7,w0,w1,w2,w3,w4,w5],[7,3,9,33,1,2,6,72,21,78,4,12,20,8,27,14,74,81,0]),([w9,w0,w1,w25,w2,w3,w4],[74,13,15,11,18,9,28,4,6,73,20,80,5,3,2,7,81,102,72,0]),([w0,w43,w1,w2,w3,w4,w5,w34],[10,4,22,2,5,13,8,17,19,90,31,11,72,26,3,74,88]),([w0,w1,w2,w3,w4,w330],[75,73,78,9,32,10,15,7,5,74,82,79])]
noncomputable def s11_G7x35:=[([w95,w0,w1,w3,w4,w5],[78,9,2,80,10,3,6,72,7,5,4,17,73,11,8,22,76,83,82,168]),([w7,w0,w1,w2,w15,w4,w5],[9,2,3,6,14,12,1,20,7,23,77,17,21,8,104,26,22,42,38,79,105,74,80,0]),([w7,w0,w1,w32,w2,w3,w4,w5],[9,6,3,5,2,8,4,72,24,21,41,81,19,12,20,27,59,1,14,79,73,78,76,86,0]),([w11,w0,w1,w2,w3,w5],[73,80,1,78,2,9,5,7,15,79,81,84,72]),([w9,w0,w1,w2,w3,w4],[80,74,81,13,16,1,20,3,9,78,11,73,79]),([w6,w0,w1,w2,w14,w4,w5],[5,2,3,10,6,14,13,1,23,77,17,98,11,44,8,26,22,9,60,7,79,74,80,0]),([w7,w0,w1,w2,w3,w4,w5,w8],[6,15,8,12,1,20,17,4,77,26,74,86,35,22,76,0]),([w12,w0,w1,w2,w3,w4,w5,w8],[6,2,4,8,10,1,11,76,17,26,22,5,80,74,25,35,81,0]),([w13,w0,w49,w1,w2,w3,w5],[72,4,3,10,13,73,9,18,6,5,79,2,7,90,80,76,0]),([w135,w0,w1,w2,w3,w4,w5],[95,79,13,19,9,3,6,1,33,16,4,12,73,75,72,78,0]),([w138,w0,w1,w2,w3,w4,w5],[95,8,74,19,9,15,6,5,1,2,4,12,73,75,72,78,0]),([w246,w0,w1,w2,w3,w4,w5],[77,1,73,7,2,10,9,19,15,74,8,5,118,72,0])]
noncomputable def s11_D7:=(BN (BN (BN (BN (BN (BL s11_G7x0) (BL s11_G7x1)) (BN (BN (BL s11_G7x2) (BL s11_G7x3)) (BL s11_G7x4))) (BN (BL s11_G7x5) (BL s11_G7x6))) (BN (BN (BN (BN (BL s11_G7x7) (BL s11_G7x8)) (BN (BL s11_G7x9) (BL []))) (BN (BL s11_G7x10) (BL s11_G7x11))) (BN (BN (BL s11_G7x12) (BL s11_G7x13)) (BN (BN (BL s11_G7x14) (BL s11_G7x15)) (BN (BL s11_G7x16) (BL s11_G7x17)))))) (BN (BN (BN (BN (BL s11_G7x18) (BL s11_G7x19)) (BN (BL s11_G7x20) (BL s11_G7x21))) (BN (BN (BL s11_G7x22) (BN (BL s11_G7x23) (BL s11_G7x24))) (BN (BL s11_G7x25) (BL s11_G7x26)))) (BN (BN (BN (BL []) (BN (BL s11_G7x27) (BL s11_G7x28))) (BN (BL s11_G7x29) (BL s11_G7x30))) (BN (BN (BN (BL s11_G7x31) (BL s11_G7x32)) (BL s11_G7x33)) (BN (BL s11_G7x34) (BL s11_G7x35))))))
set_option maxHeartbeats 0 in theorem s11_C7x0 : K true s11_T s11_t 6 s11_D6 s11_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x1 : K true s11_T s11_t 6 s11_D6 s11_G7x1 = true := rfl
theorem s11_C7x2 : K true s11_T s11_t 6 s11_D6 s11_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x3 : K true s11_T s11_t 6 s11_D6 s11_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x4 : K true s11_T s11_t 6 s11_D6 s11_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x5 : K true s11_T s11_t 6 s11_D6 s11_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x6 : K true s11_T s11_t 6 s11_D6 s11_G7x6 = true := rfl
theorem s11_C7x7 : K true s11_T s11_t 6 s11_D6 s11_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x8 : K true s11_T s11_t 6 s11_D6 s11_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x9 : K true s11_T s11_t 6 s11_D6 s11_G7x9 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x10 : K true s11_T s11_t 6 s11_D6 s11_G7x10 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x11 : K true s11_T s11_t 6 s11_D6 s11_G7x11 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x12 : K true s11_T s11_t 6 s11_D6 s11_G7x12 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x13 : K true s11_T s11_t 6 s11_D6 s11_G7x13 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x14 : K true s11_T s11_t 6 s11_D6 s11_G7x14 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x15 : K true s11_T s11_t 6 s11_D6 s11_G7x15 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x16 : K true s11_T s11_t 6 s11_D6 s11_G7x16 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x17 : K true s11_T s11_t 6 s11_D6 s11_G7x17 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x18 : K true s11_T s11_t 6 s11_D6 s11_G7x18 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x19 : K true s11_T s11_t 6 s11_D6 s11_G7x19 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x20 : K true s11_T s11_t 6 s11_D6 s11_G7x20 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x21 : K true s11_T s11_t 6 s11_D6 s11_G7x21 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x22 : K true s11_T s11_t 6 s11_D6 s11_G7x22 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x23 : K true s11_T s11_t 6 s11_D6 s11_G7x23 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x24 : K true s11_T s11_t 6 s11_D6 s11_G7x24 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x25 : K true s11_T s11_t 6 s11_D6 s11_G7x25 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x26 : K true s11_T s11_t 6 s11_D6 s11_G7x26 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x27 : K true s11_T s11_t 6 s11_D6 s11_G7x27 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x28 : K true s11_T s11_t 6 s11_D6 s11_G7x28 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x29 : K true s11_T s11_t 6 s11_D6 s11_G7x29 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x30 : K true s11_T s11_t 6 s11_D6 s11_G7x30 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x31 : K true s11_T s11_t 6 s11_D6 s11_G7x31 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x32 : K true s11_T s11_t 6 s11_D6 s11_G7x32 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x33 : K true s11_T s11_t 6 s11_D6 s11_G7x33 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x34 : K true s11_T s11_t 6 s11_D6 s11_G7x34 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C7x35 : K true s11_T s11_t 6 s11_D6 s11_G7x35 = true := rfl
theorem s11_I7 : LevelNT true s11_T 7 s11_D7 := (LN (LN (LN (LN (LN (LL s11_B s11_W s11_I6 s11_C7x0) (LL s11_B s11_W s11_I6 s11_C7x1)) (LN (LN (LL s11_B s11_W s11_I6 s11_C7x2) (LL s11_B s11_W s11_I6 s11_C7x3)) (LL s11_B s11_W s11_I6 s11_C7x4))) (LN (LL s11_B s11_W s11_I6 s11_C7x5) (LL s11_B s11_W s11_I6 s11_C7x6))) (LN (LN (LN (LN (LL s11_B s11_W s11_I6 s11_C7x7) (LL s11_B s11_W s11_I6 s11_C7x8)) (LN (LL s11_B s11_W s11_I6 s11_C7x9) levelEmpty)) (LN (LL s11_B s11_W s11_I6 s11_C7x10) (LL s11_B s11_W s11_I6 s11_C7x11))) (LN (LN (LL s11_B s11_W s11_I6 s11_C7x12) (LL s11_B s11_W s11_I6 s11_C7x13)) (LN (LN (LL s11_B s11_W s11_I6 s11_C7x14) (LL s11_B s11_W s11_I6 s11_C7x15)) (LN (LL s11_B s11_W s11_I6 s11_C7x16) (LL s11_B s11_W s11_I6 s11_C7x17)))))) (LN (LN (LN (LN (LL s11_B s11_W s11_I6 s11_C7x18) (LL s11_B s11_W s11_I6 s11_C7x19)) (LN (LL s11_B s11_W s11_I6 s11_C7x20) (LL s11_B s11_W s11_I6 s11_C7x21))) (LN (LN (LL s11_B s11_W s11_I6 s11_C7x22) (LN (LL s11_B s11_W s11_I6 s11_C7x23) (LL s11_B s11_W s11_I6 s11_C7x24))) (LN (LL s11_B s11_W s11_I6 s11_C7x25) (LL s11_B s11_W s11_I6 s11_C7x26)))) (LN (LN (LN levelEmpty (LN (LL s11_B s11_W s11_I6 s11_C7x27) (LL s11_B s11_W s11_I6 s11_C7x28))) (LN (LL s11_B s11_W s11_I6 s11_C7x29) (LL s11_B s11_W s11_I6 s11_C7x30))) (LN (LN (LN (LL s11_B s11_W s11_I6 s11_C7x31) (LL s11_B s11_W s11_I6 s11_C7x32)) (LL s11_B s11_W s11_I6 s11_C7x33)) (LN (LL s11_B s11_W s11_I6 s11_C7x34) (LL s11_B s11_W s11_I6 s11_C7x35))))))
noncomputable def s11_G8x0:=[([w0,w1,w2,w3,w4,w5,w8],[74,81,10,8,18,5,1,6,2,4,25,80,73,0]),([w36,w0,w1,w2,w3,w4,w5],[74,10,21,15,79,16,5,1,77,4,7,9,2,6,56,3,0]),([w26,w0,w1,w2,w3,w4,w5],[74,81,10,9,19,15,13,5,6,4,26,73,76,16,78,75,0]),([w53,w0,w1,w2,w3,w4,w5],[79,81,10,7,18,3,9,5,1,6,77,73,72,0]),([w170,w0,w1,w2,w3,w4,w5],[74,81,78,9,1,75,2,12,10,73,13,79,0]),([w0,w1,w32,w2,w3,w4,w5],[73,10,24,41,79,13,1,19,81,5,4,72,15,83,78,75,0])]
noncomputable def s11_G8x1:=[([w0,w1,w2,w3,w35,w4,w5],[74,5,13,15,79,10,3,9,77,1,6,17,72,7,36,4,0]),([w6,w0,w1,w2,w3,w4,w5],[5,6,2,3,77,10,4,43,13,1,87,15,11,8,12,44,26,22,17,74,9,60,7,73,0]),([w13,w0,w1,w2,w3,w4,w5],[73,10,18,4,79,13,3,9,5,81,1,80,6,72,0]),([w7,w0,w1,w2,w3,w4,w5],[9,6,2,3,77,12,1,43,20,7,4,95,15,21,8,26,22,17,74,10,38,73,0]),([w12,w0,w1,w2,w3,w4,w5],[9,6,15,3,4,7,77,43,10,1,2,72,11,96,8,76,31,47,26,22,17,74,5,67,73,82,0]),([w11,w0,w1,w2,w3,w4,w5],[73,7,18,4,79,5,3,11,9,81,1,80,6,72,0]),([w9,w0,w1,w2,w3,w4,w5],[74,81,13,18,11,1,2,6,4,9,20,80,73,0]),([w0,w1,w2,w10,w3,w4,w5],[5,6,2,3,4,77,43,9,1,12,76,21,99,11,25,15,72,26,22,17,74,39,13,24,73,82,0])]
noncomputable def s11_G8x2:=[([w75,w0,w1,w2,w3,w4,w5],[75,5,80,2,6,19,18,9,3,72,10,4,17,11,24,25,15,22,94,13,1,60,73,83,82,76,0]),([w0,w1,w2,w3,w4,w8],[10,1,18,6,4,2,5,25,3,74,8,75,16,81,80,15,73,35,79,0]),([w165,w0,w1,w2,w3,w4,w5],[80,74,1,81,5,6,10,25,73,8,82,75,0]),([w0,w1,w2,w3,w112,w4,w5],[77,74,10,1,79,24,15,5,2,44,45,6,3,16,78,80]),([w0,w1,w2,w3,w158,w4,w5],[78,79,74,9,1,80,12,15,7,2,47,42,3,16,6,75,83,82,0]),([w0,w1,w2,w305,w3,w4,w5],[79,81,75,27,78,24,12,73,10,13,83,74,0])]
noncomputable def s11_G8x3:=[([w0,w43,w1,w2,w3,w4,w5],[75,31,80,6,2,19,18,13,3,16,90,12,11,8,4,15,22,17,9,1,39,7,73,83,82,0]),([w0,w263,w1,w2,w3,w4,w5],[73,80,27,41,33,75,81,10,79,13,83,72,0]),([w46,w0,w1,w2,w3,w4,w5],[78,9,80,6,2,19,18,5,3,16,101,8,20,4,15,22,17,10,1,67,12,7,73,83,82,0]),([w220,w0,w1,w2,w3,w4,w5],[73,80,27,41,24,78,81,79,5,13,83,72,0]),([w0,w1,w2,w3,w4,w5,w34],[74,81,5,13,19,10,6,2,9,4,26,73,72,3,78,75,0]),([w0,w1,w2,w3,w4,w5,w45],[74,81,5,13,18,1,15,9,10,22,77,73,0]),([w0,w1,w2,w3,w16,w5],[81,11,35,7,77,1,6,4,2,5,43,3,15,12,9,0])]
noncomputable def s11_G8x4:=[([w13,w0,w1,w2,w3,w5],[5,1,4,3,18,6,10,2,9,8,73,16,75,79,81,15,80,11,14,84,0]),([w21,w0,w1,w2,w3,w4],[81,11,9,1,6,77,13,4,16,5,3,12,2,8,14,15,79,0])]
noncomputable def s11_G8x5:=[([w98,w0,w1,w2,w3,w4,w5],[75,12,54,2,43,78,11,21,18,3,6,7,74,15,149,79,5,65,8,120,22,80,0]),([w60,w0,w1,w2,w3,w4,w5],[78,9,1,2,75,3,16,5,4,74,10,7,15,18,119,6,66,11,8,79,166,14,83,82,0]),([w0,w1,w2,w90,w3,w4,w5],[80,6,78,2,9,19,18,10,3,72,7,11,4,17,8,15,22,38,5,1,76,73,83,82,112,0]),([w0,w1,w2,w3,w4,w5,w340],[80,74,1,81,6,9,20,11,73,13,78,82,0]),([w96,w0,w1,w2,w3,w4,w5],[75,12,2,78,44,18,11,3,16,6,74,9,15,7,79,22,76,4,8,56,41,82,83,72,0]),([w27,w0,w1,w2,w3,w4,w5],[73,12,7,4,79,3,9,1,19,81,6,5,10,72,2,78,75,0])]
noncomputable def s11_G8x6:=[([w0,w56,w1,w2,w3,w4,w5],[75,52,1,2,78,3,16,21,4,74,10,7,15,18,117,11,6,45,8,79,144,14,83,82,0]),([w116,w0,w1,w2,w3,w4,w5],[75,74,5,1,79,80,24,15,10,2,6,44,65,3,16,78,83,82,0]),([w42,w0,w1,w2,w3,w4,w5],[80,1,6,75,2,9,3,16,92,11,12,15,25,19,22,17,5,13,30,24,4,73,83,82,0]),([w0,w1,w58,w2,w3,w4,w5],[80,1,6,78,2,5,3,16,93,8,15,20,21,19,22,17,30,31,33,9,7,4,73,75,83,82,0]),([w39,w0,w1,w2,w3,w4,w5],[77,1,6,4,2,9,5,3,16,157,15,20,25,19,22,17,50,31,33,24,73,75,78,83,82,0]),([w55,w0,w1,w2,w3,w4,w5],[80,1,6,78,2,12,3,16,11,21,155,8,15,19,22,17,5,9,50,7,4,73,83,82,0]),([w0,w1,w65,w2,w3,w4,w5],[75,47,48,43,9,78,3,18,74,5,7,4,2,79,145,11,8,6,36,134,0])]
noncomputable def s11_G8x7:=[([w11,w0,w1,w2,w3,w5],[9,1,4,3,7,18,6,2,11,73,5,16,78,79,81,15,80,8,14,84,0]),([w18,w0,w1,w2,w3,w5],[81,8,28,9,77,1,6,4,2,43,3,15,10,33,12,5,0]),([w22,w0,w1,w2,w3,w4],[81,8,5,1,6,77,9,4,16,10,3,12,2,11,14,15,79,0]),([w9,w0,w1,w2,w3,w4],[9,7,1,18,4,6,2,3,11,74,78,16,28,81,80,20,15,73,79,0]),([w103,w0,w1,w2,w3,w4,w5],[78,55,54,2,43,75,5,18,3,10,6,7,74,15,153,79,42,11,8,118,22,80,0]),([w115,w0,w1,w2,w3,w4,w5],[77,74,13,1,79,12,15,9,2,47,6,66,7,3,16,75,80])]
noncomputable def s11_D8:=(BN (BN (BL s11_G8x0) (BL s11_G8x1)) (BN (BN (BL s11_G8x2) (BL s11_G8x3)) (BN (BL s11_G8x4) (BN (BL s11_G8x5) (BN (BL s11_G8x6) (BL s11_G8x7))))))
set_option maxHeartbeats 0 in theorem s11_C8x0 : K true s11_T s11_t 7 s11_D7 s11_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C8x1 : K true s11_T s11_t 7 s11_D7 s11_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C8x2 : K true s11_T s11_t 7 s11_D7 s11_G8x2 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C8x3 : K true s11_T s11_t 7 s11_D7 s11_G8x3 = true := rfl
theorem s11_C8x4 : K true s11_T s11_t 7 s11_D7 s11_G8x4 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C8x5 : K true s11_T s11_t 7 s11_D7 s11_G8x5 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C8x6 : K true s11_T s11_t 7 s11_D7 s11_G8x6 = true := rfl
set_option maxHeartbeats 0 in theorem s11_C8x7 : K true s11_T s11_t 7 s11_D7 s11_G8x7 = true := rfl
theorem s11_I8 : LevelNT true s11_T 8 s11_D8 := (LN (LN (LL s11_B s11_W s11_I7 s11_C8x0) (LL s11_B s11_W s11_I7 s11_C8x1)) (LN (LN (LL s11_B s11_W s11_I7 s11_C8x2) (LL s11_B s11_W s11_I7 s11_C8x3)) (LN (LL s11_B s11_W s11_I7 s11_C8x4) (LN (LL s11_B s11_W s11_I7 s11_C8x5) (LN (LL s11_B s11_W s11_I7 s11_C8x6) (LL s11_B s11_W s11_I7 s11_C8x7))))))
noncomputable def s11_G9x0:=[([w0,w1,w2,w3,w4,w5],[10,9,1,6,2,3,18,4,7,43,5,81,15,11,8,12,19,22,17,0])]
noncomputable def s11_D9:=(BL s11_G9x0)
theorem s11_C9x0 : K true s11_T s11_t 8 s11_D8 s11_G9x0 = true := rfl
theorem s11_I9 : LevelNT true s11_T 9 s11_D9 := (LL s11_B s11_W s11_I8 s11_C9x0)
theorem s11_L : LowN true s11_R s11_T 10 := lowSearchT s11_B s11_I9 47 (rfl)
def stop_T : Nat := 0xeaaae8a8eaa8c888eaaae8a8ea88c888
def stop_R : List Nat := [0,1,2,3,4,5,6]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,9,25),(5,5,37),(6,21,85)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xffffffffffffffff0000000000000000,10,[0,1,2,3,4,5])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=64) stop_B s11_B s11_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def stop_t : Tabs := (1,0,stop_C.map (mkCut true stop_Z),RE,RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D8 : BTree StP := BL []
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := levelEmpty
noncomputable def stop_G9x0:=[([w0,w1,w2,w3,w4,w5,w347],[1])]
noncomputable def stop_D9:=(BL stop_G9x0)
theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_C9x0)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 53 (rfl)


def target (x : Fin 7 → Bool) : Bool := Nat.testBit 311926760381604123375141463258844153992 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W stop_T
theorem graph_eq_T : stop_T = 311926760381604123375141463258844153992 := rfl
theorem graph_0 : bit ⟨0, by omega⟩ graph = false := by decide +kernel
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
def sample (r : Row) (i : Fin 7) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 7 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList,List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graph = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl

theorem countP_part {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega

theorem goal_eq (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graph := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)

theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  have ng : nrm true graph = graph := by
    change (if true && bit ⟨0, by omega⟩ graph then neg graph else graph) = graph
    rw [graph_0]
    rfl
  rw [ng] at out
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

theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] stop_T L) :
    ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega

open PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [14, 10]⟩, ⟨.or, [1, 15]⟩, ⟨.and, [16, 13]⟩], 17⟩

theorem witnessMono : Monotone2 tableWitness := by
  simp [Monotone2, tableWitness]

set_option maxHeartbeats 0 in
theorem witnessEval : ∀ x : Fin 7 → Bool, tableWitness.eval (List.ofFn x) = target x := by
  decide +kernel

theorem mainProof (s : ℕ) (h : HasCircuitSize 7 target s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = target x := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  by_cases h0 : C.gates.countP isNot = 0
  · refine ⟨C, ?_, hs, correct⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := legal g hg
    refine ⟨?_, hlen⟩
    have hng : isNot g = false := by
      cases h' : isNot g
      · rfl
      · have : 0 < C.gates.countP isNot := List.countP_pos_iff.mpr ⟨g, hg, h'⟩
        omega
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    rcases hop with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · simp [isNot, h3] at hng
  · have hpart := countP_part isNot C.gates
    obtain ⟨k, hk, run⟩ := physical_true C legal correct
    have hge : 10 ≤ k := by
      by_contra hlt
      exact excludes (u:=true) (L:=10) stop_L k (by omega) run
    have hsz : tableWitness.size ≤ s := by
      have hlen : tableWitness.size = 11 := rfl
      have hcsz : C.size = C.gates.length := rfl
      omega
    exact ⟨tableWitness, witnessMono, hsz, witnessEval⟩

end PEqualNP.Outside.L_meta_114659

theorem PEqualNP.Outside.L_meta_114659 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 311926760381604123375141463258844153992 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 311926760381604123375141463258844153992 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) :=
  PEqualNP.Outside.L_meta_114659.mainProof
