import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129228__k12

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
def w0:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w1:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w2:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w3:=0xcccccccccccccccccccccccccccccccc
def w4:=0xffff0000ffff0000ffff0000ffff0000
def w5:=0xffffffff00000000ffffffff00000000
def w6:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w7:=0x55550000555500005555000055550000
def w8:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w9:=0xaaaa0000aaaa0000aaaa0000aaaa
def w10:=0x33332222333322223333222233332222
def w11:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w12:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
def w13:=0xff00aa00ff00aa00ff00aa00ff00aa
def w14:=0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0
def w15:=0xffff000000000000ffff000000000000
def w16:=0xffffaaaa00000000ffffaaaa
def w17:=0xaaaaaaaa00000000aaaaaaaa
def w18:=0xfffffffff0f0f0f0fffffffff0f0f0f0
def w19:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w20:=0xf0f00000f0f00000f0f00000f0f0000
def w21:=0x5555aaaa5555aaaa5555aaaa5555aaaa
def w22:=0xffffaaaa00000000ffffaaaa00000000
def w23:=0xffffccccccccccccffffcccccccccccc
def w24:=0xff000000ff000000ff000000ff0000
def w25:=0xaaaaaaaa00000000aaaaaaaa00000000
def w26:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
def w27:=0xf5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f0
def w28:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w29:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w30:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w31:=0xddddddddccccccccddddddddcccccccc
def w32:=0xffffffffaaaaaaaaffffffffaaaaaaaa
def w33:=0xffff000000000000ffff0000
def w34:=0x55555555505050505555555550505050
def w35:=0xfafafafafafafafafafafafafafafafa
def w36:=0xff000000ff000000ff000000ff000000
def w37:=0xfffff0f000000000fffff0f000000000
def w38:=0xffff000000000000ffff00000000
def w39:=0x23232222232322222323222223232222
def w40:=0x55555555000000005555555500000000
def w41:=0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
def w42:=0xafafaaaaafafaaaaafafaaaaafafaaaa
def w43:=0xeeeecccceeeecccceeeecccceeeecccc
def w44:=0xffff000055550000ffff000055550000
def w45:=0xfffff0f000000000fffff0f0
def w46:=0xaaaaaaaaaaaa0000aaaaaaaaaaaa
def w47:=0xf0f0f0f000000000f0f0f0f00000000
def w48:=0xaaaa0000aaaaaaaaaaaa0000aaaaaaaa
def w49:=0xcceecceecceecceecceecceecceeccee
def w50:=0xffff0000f0f00000ffff0000f0f00000
def w51:=0xffff0000ffffaaaaffff0000ffffaaaa
def w52:=0xffffff00ffffff00ffffff00ffffff00
def w53:=0x22222222333322222222222233332222
def w54:=0x55005500550055005500550055005500
def w55:=0x88888888888888888888888888888888
def w56:=0xaaaaaaaaffffaaaaaaaaaaaaffffaaaa
def w57:=0xdddddddddcdcdcdcdddddddddcdcdcdc
def w58:=0xf0f0fffff0f0f0f0f0f0fffff0f0f0f0
def w59:=0xffff0a0affff0a0affff0a0affff0a0a
def w60:=0xafafaaaa00000000afafaaaa
def w61:=0x55555050555550505555505055555050
def w62:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w63:=0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa
def w64:=0xaaaa0000ffff0000aaaa0000ffff0000
def w65:=0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
def w66:=0xf0f0fafaf0f0fafaf0f0fafaf0f0fafa
def w67:=0xf0fff0faf0fff0faf0fff0faf0fff0fa
def w68:=0xfafa0000fafa0000fafa0000fafa0000
def w69:=0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0
def w70:=0xfffffff0fff0fff0fffffff0fff0fff0
def w71:=0xffffffffffff0000ffffffffffff0000
def w72:=0xfafa0000fafa0000fafa0000fafa
def w73:=0xaf00aa00af00aa00af00aa00af00aa
def w74:=0xa0a0a0a0f0f0a0a0a0a0a0a0f0f0a0a
def w75:=0xf0f0f000f000f000f0f0f000f000f00
def w76:=0x30333032303330323033303230333032
def w77:=0x33333300333333003333330033333300
def w78:=0x50505050505050505050505050505050
def w79:=0x55550000ffff000055550000ffff0000
def w80:=0x55555050505050505555505050505050
def w81:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w82:=0xaaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0
def w83:=0xccffccccccffccccccffccccccffcccc
def w84:=0xcfcfcfcccfcccfcccfcfcfcccfcccfcc
def w85:=0xecececececececececececececececec
def w86:=0xf5f50000f5f50000f5f50000f5f50000
def w87:=0xff55ff55ff00ff00ff55ff55ff00ff00
def w88:=0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w89:=0xffaa0000ffaa0000ffaa0000ffaa0000
def w90:=0xffff0000aaaa0000ffff0000aaaa0000
def w91:=0xffffa0a0f0f0a0a0ffffa0a0f0f0a0a0
def w92:=0xffffaaaaaaaaaaaaffffaaaaaaaaaaaa
def w93:=0xffffff00ff00ff00ffffff00ff00ff00
def w94:=0xffffffccffccffccffffffccffccffcc
def w95:=0x333322220000000033332222
def w96:=0xa0a00000a0a00000a0a00000a0a
def w97:=0x2222222222220000222222222222
def w98:=0x2222333322220000222233332222
def w99:=0xaaaaffffaaaa0000aaaaffffaaaa
def w100:=0xffff0000aaaa0000ffff0000aaaa
def w101:=0xffff0000f0f00000ffff0000f0f0
def w102:=0x330022003300220033002200330022
def w103:=0xaa00aa00ff00aa00aa00aa00ff00aa
def w104:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w105:=0xa0a00000a0a00000a0a00000a0a0000
def w106:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w107:=0x5555ffff555500005555ffff55550000
def w108:=0x5f5f00005f5f00005f5f00005f5f0000
def w109:=0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000
def w110:=0xaaaaffffaaaaaaaaaaaaffffaaaaaaaa
def w111:=0xafafaaaa00000000afafaaaa00000000
def w112:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w113:=0xdddddcdcdcdcdcdcdddddcdcdcdcdcdc
def w114:=0xf0f0aaaaf0f0aaaaf0f0aaaaf0f0aaaa
def w115:=0xf0f0f000f0f0f000f0f0f000f0f0f000
def w116:=0xf5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0
def w117:=0xfafafafaf0f0f0f0fafafafaf0f0f0f0
def w118:=0xff00aa00ff00aa00ff00aa00ff00aa00
def w119:=0xff550000ff550000ff550000ff550000
def w120:=0xff55ff00ff55ff00ff55ff00ff55ff00
def w121:=0xff55ff55ff50ff50ff55ff55ff50ff50
def w122:=0xffaaff00ffaaff00ffaaff00ffaaff00
def w123:=0xfff5fff5fff0fff0fff5fff5fff0fff0
def w124:=0xffff5555ffff0000ffff5555ffff0000
def w125:=0xffffaaaaf0f0a0a0ffffaaaaf0f0a0a0
def w126:=0xffffaaaaffff0000ffffaaaaffff0000
def w127:=0xaa000000aa000000aa000000aa
def w128:=0xa0a0f0f0a0a00000a0a0f0f0a0a
def w129:=0xaaaa0a0aaaaa0000aaaa0a0aaaaa
def w130:=0xdddd0000cccc0000dddd0000cccc
def w131:=0xf0f00000f0f00000f0f00000f0f0
def w132:=0xf5f50000f0f00000f5f50000f0f0
def w133:=0xffaa0000ffaa0000ffaa0000ffaa
def w134:=0xffffffff00000000ffffffff0000
def w135:=0xf000a000f000a000f000a000f000a
def w136:=0x220022003300220022002200330022
def w137:=0x230022002300220023002200230022
def w138:=0x550000005500000055000000550000
def w139:=0xaa000000aa000000aa000000aa0000
def w140:=0x3030202030302020303020203030202
def w141:=0x5050000050500000505000005050000
def w142:=0xa0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa
def w143:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w144:=0xf050f050f000f000f050f050f000f00
def w145:=0x11110000111100001111000011110000
def w146:=0x22220000333300002222000033330000
def w147:=0x30303030303030303030303030303030
def w148:=0x33223322332233223322332233223322
def w149:=0x33332222000000003333222200000000
def w150:=0x33333232333332323333323233333232
def w151:=0x44444444444444444444444444444444
def w152:=0x50505555505050505050555550505050
def w153:=0x5500ff005500ff005500ff005500ff00
def w154:=0x55550000ffffaaaa55550000ffffaaaa
def w155:=0x55550a0a55550a0a55550a0a55550a0a
def w156:=0x55555500555555005555550055555500
def w157:=0x55555555555500005555555555550000
def w158:=0x55555555aaaaaaaa55555555aaaaaaaa
def w159:=0x5555ffff000000005555ffff00000000
def w160:=0x5555ffff0000aaaa5555ffff0000aaaa
def w161:=0x5555ffff5050f0f05555ffff5050f0f0
def w162:=0x55aa55aa55aa55aa55aa55aa55aa55aa
def w163:=0x55ff000055ff000055ff000055ff0000
def w164:=0x88cc88cc88cc88cc88cc88cc88cc88cc
def w165:=0xa0a0aaaaa0a0a0a0a0a0aaaaa0a0a0a0
def w166:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w167:=0xaa00aaaaaa00aaaaaa00aaaaaa00aaaa
def w168:=0xaa00ff00aa00ff00aa00ff00aa00ff00
def w169:=0xaaaa0000aaaa0a0aaaaa0000aaaa0a0a
def w170:=0xaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a
def w171:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w172:=0xaaaaaaaa0000aaaaaaaaaaaa0000aaaa
def w173:=0xaaaaaaaabbbbaaaaaaaaaaaabbbbaaaa
def w174:=0xaaaaf0f0aaaaf0f0aaaaf0f0aaaaf0f0
def w175:=0xaaaafafaaaaafafaaaaafafaaaaafafa
def w176:=0xaaaaffff00000000aaaaffff00000000
def w177:=0xaaaaffffa0a0f0f0aaaaffffa0a0f0f0
def w178:=0xaaaaffffaaaa0000aaaaffffaaaa0000
def w179:=0xaaaaffffaaaaeeeeaaaaffffaaaaeeee
def w180:=0xaaaaffffaaaafafaaaaaffffaaaafafa
def w181:=0xaaff0000aaff0000aaff0000aaff0000
def w182:=0xaaffaaaaaaffaaaaaaffaaaaaaffaaaa
def w183:=0xafaf0000afaf0000afaf0000afaf0000
def w184:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w185:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w186:=0xcc88cc88cc88cc88cc88cc88cc88cc88
def w187:=0xccccfcfcccccfcfcccccfcfcccccfcfc
def w188:=0xcfcdcfcdcfcccfcccfcdcfcdcfcccfcc
def w189:=0xdcdcdddddcdcdcdcdcdcdddddcdcdcdc
def w190:=0xdddd0000cccc0000dddd0000cccc0000
def w191:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w192:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w193:=0xf0f00000f0f00000f0f00000f0f00000
def w194:=0xf0f3f0f2f0f3f0f2f0f3f0f2f0f3f0f2
def w195:=0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0
def w196:=0xf5f50000f0f00000f5f50000f0f00000
def w197:=0xf5f5a0a0f0f0a0a0f5f5a0a0f0f0a0a0
def w198:=0xf5f5aaaaf5f5aaaaf5f5aaaaf5f5aaaa
def w199:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w200:=0xfafaaaaafafaaaaafafaaaaafafaaaaa
def w201:=0xff00ffaaff00ffaaff00ffaaff00ffaa
def w202:=0xff00fff0ff00fff0ff00fff0ff00fff0
def w203:=0xffccffccffccffccffccffccffccffcc
def w204:=0xffddffddffccffccffddffddffccffcc
def w205:=0xffddffddffdcffdcffddffddffdcffdc
def w206:=0xffff00aaffff00aaffff00aaffff00aa
def w207:=0xffff5050ffff5050ffff5050ffff5050
def w208:=0xffff555500000000ffff555500000000
def w209:=0xffff5555aaaa0000ffff5555aaaa0000
def w210:=0xffff5555f0f05050ffff5555f0f05050
def w211:=0xffffa0a0ffffa0a0ffffa0a0ffffa0a0
def w212:=0xffffaaaa0000aaaaffffaaaa0000aaaa
def w213:=0xffffaaaa55550000ffffaaaa55550000
def w214:=0xffffaaaafafaaaaaffffaaaafafaaaaa
def w215:=0xffffddddccccccccffffddddcccccccc
def w216:=0xffffddddffffccccffffddddffffcccc
def w217:=0xffffeeeeeeeeeeeeffffeeeeeeeeeeee
def w218:=0xfffff5f5f0f0f0f0fffff5f5f0f0f0f0
def w219:=0xfffffafafffffafafffffafafffffafa
def w220:=0xffffffaaffffffaaffffffaaffffffaa
def w221:=0xffffffff0000aaaaffffffff0000aaaa
def w222:=0xffffffff55550000ffffffff55550000
def w223:=0xffffffffaaaa0000ffffffffaaaa0000
def s1_T : Nat := 0x6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,5,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RL (2,0))) (RN (RL (6,7)) (RL (5,7)))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D0 : BTree StP := BL []
theorem s1_I0 : LevelNT true s1_T 0 s1_D0 := levelEmpty
noncomputable def s1_G1x0:=[([w0,w185],[1,2]),([w166,w3],[1,2])]
noncomputable def s1_D1:=(BL s1_G1x0)
theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := rfl
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0:=[([w143,w0,w3],[1,2,5,3,0]),([w0,w112,w3],[1,2,4]),([w62,w0,w3],[3,4,2]),([w19,w0,w3],[3,4,1,5,0])]
noncomputable def s1_D2:=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
noncomputable def s1_G3x0:=[([w0,w3,w1],[1,2,3,4,5,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,8,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RN (RL (3,5)) (RL (1,2)))) (RN (RN (RL (4,6)) (RL (3,7))) (RN (RL (4,0)) (RL (3,2))))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w191,w1],[1,2]),([w0,w184],[1,3,2])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w0,w112,w1],[1,2,3,4,6,0]),([w147,w0,w1],[1,5,3]),([w0,w192,w1],[3,4,1]),([w151,w0,w1],[3,4,7,2,0])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w0,w3,w1],[1,2,4,6,8,5,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x78a078a078a078a078a078a078a078a
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,3,1]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3])]
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s3_B s1_B s1_L rfl,mkSlice (w:=2) s3_B s2_B s2_L rfl,by simp⟩
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (1,[])) (RL (0,[(0,0,2)]))) (RL (0,[])))
def s3_t : Tabs := (3,18,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RN (RN (RL (9,11)) (RL (3,5))) (RL (3,2))) (RN (RL (1,0)) (RL (7,6)))) (RN (RN (RL (3,11)) (RL (7,11))) (RN (RL (8,0)) (RL (9,0))))) (RN (RN (RN (RN (RL (1,5)) (RL (9,13))) (RL (8,2))) (RN (RL (10,11)) (RL (7,14)))) (RN (RN (RL (7,5)) (RL (10,12))) (RN (RL (8,12)) (RL (3,4)))))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D1 : BTree StP := BL []
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := levelEmpty
noncomputable def s3_G2x0:=[([w106,w55,w2],[5,1,4,3,11])]
noncomputable def s3_D2:=(BL s3_G2x0)
theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
noncomputable def s3_G3x0:=[([w55,w0,w199,w2],[11,10,2,16,1,19]),([w106,w0,w3,w2],[2,3,1,13,6,4,11,0]),([w0,w186,w1,w2],[1,5,2,8,3,10,17,19]),([w164,w0,w1,w2],[9,2,4,12,3,7,5,20]),([w55,w1,w2,w29],[2,1,4,9,11,3,5,10,0]),([w30,w55,w1,w2],[2,1,4,12,3])]
noncomputable def s3_D3:=(BL s3_G3x0)
set_option maxHeartbeats 0 in theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
noncomputable def s3_G4x0:=[([w55,w0,w1,w2],[2,10,3,12,1,4,5,21,9,19,0]),([w81,w0,w3,w1,w2],[4,18,1,2,5,13,6,3,14,7]),([w30,w0,w3,w1,w2],[1,2,8,4,6,5,3,7,15,0]),([w0,w3,w1,w2,w29],[1,2,8,4,6,14,3,5,7,19,20,0]),([w54,w0,w3,w1,w2],[1,8,2,4,5,6,7,9,3,15,19,0])]
noncomputable def s3_D4:=(BL s3_G4x0)
set_option maxHeartbeats 0 in theorem s3_C4x0 : K true s3_T s3_t 3 s3_D3 s3_G4x0 = true := rfl
theorem s3_I4 : LevelNT true s3_T 4 s3_D4 := (LL s3_B s3_W s3_I3 s3_C4x0)
noncomputable def s3_G5x0:=[([w0,w3,w1,w2],[5,19,2,7,8,20,3,1,6,4,0])]
noncomputable def s3_D5:=(BL s3_G5x0)
theorem s3_C5x0 : K true s3_T s3_t 4 s3_D4 s3_G5x0 = true := rfl
theorem s3_I5 : LevelNT true s3_T 5 s3_D5 := (LL s3_B s3_W s3_I4 s3_C5x0)
theorem s3_L : LowN true s3_R s3_T 6 := lowSearchT s3_B s3_I5 5 (rfl)
def s4_T : Nat := 0x1aa01aa01aa01aa01aa01aa01aa01aa
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,2,3])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s4_B s2_B s2_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s4_t : Tabs := (1,0,s4_C.map (mkCut true s4_Z),RE,RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D3 : BTree StP := BL []
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := levelEmpty
noncomputable def s4_G4x0:=[([w0,w3,w1,w2],[1])]
noncomputable def s4_D4:=(BL s4_G4x0)
theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LL s4_B s4_W s4_I3 s4_C4x0)
theorem s4_L : LowN true s4_R s4_T 5 := lowSearchT s4_B s4_I4 5 (rfl)
def s5_T : Nat := 0x1afa1afa1afa1afa1afa1afa1afa1afa
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,2,3])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s5_B s1_B s1_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s5_t : Tabs := (1,0,s5_C.map (mkCut true s5_Z),RE,RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D3 : BTree StP := BL []
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := levelEmpty
noncomputable def s5_G4x0:=[([w0,w3,w1,w2],[1])]
noncomputable def s5_D4:=(BL s5_G4x0)
theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LL s5_B s5_W s5_I3 s5_C4x0)
theorem s5_L : LowN true s5_R s5_T 5 := lowSearchT s5_B s5_I4 5 (rfl)
def s6_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  intro s hs; cases hs
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,4,s6_C.map (mkCut true s6_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D1 : BTree StP := BL []
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := levelEmpty
noncomputable def s6_G2x0:=[([w0,w3,w1],[1,2,4,3])]
noncomputable def s6_D2:=(BL s6_G2x0)
theorem s6_C2x0 : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := rfl
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_C2x0)
theorem s6_L : LowN true s6_R s6_T 3 := lowSearchT s6_B s6_I2 63 (rfl)
def s7_T : Nat := 0xac80ac80ac80ac80ac80ac80ac80ac8
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3,[1,3,2]),(0xcccccccccccccccccccccccccccccccc,3,[0,2,3])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s7_B s6_B s6_L rfl,mkSlice (w:=2) s7_B s6_B s6_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s7_t : Tabs := (2,11,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RL (9,8)) (RL (7,12))) (RL (9,1))) (RN (RN (RL (6,2)) (RL (6,14))) (RL (6,5)))) (RN (RN (RN (RL (3,2)) (RL (7,10))) (RL (9,13))) (RN (RL (3,1)) (RL (6,4))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D2 : BTree StP := BL []
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := levelEmpty
noncomputable def s7_G3x0:=[([w104,w0,w1,w2],[1,3,6,2,13]),([w19,w3,w1,w2],[7,5,4,2,1,9,10,3,12])]
noncomputable def s7_D3:=(BL s7_G3x0)
theorem s7_C3x0 : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := rfl
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_C3x0)
noncomputable def s7_G4x0:=[([w0,w3,w1,w2],[1,8,3,6,5,11,2,4,12,13,0])]
noncomputable def s7_D4:=(BL s7_G4x0)
theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
theorem s7_L : LowN true s7_R s7_T 5 := lowSearchT s7_B s7_I4 5 (rfl)
def s8_T : Nat := 0x28a028a028a028a028a028a028a028a
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  intro s hs; cases hs
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,8,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RL (1,0)) (RL (9,11))) (RN (RL (9,8)) (RL (9,5)))) (RN (RN (RL (7,6)) (RL (7,5))) (RN (RL (1,5)) (RL (3,11))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D2 : BTree StP := BL []
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := levelEmpty
noncomputable def s8_G3x0:=[([w0,w3,w1,w2],[1,4,5,6,2,3,7,8])]
noncomputable def s8_D3:=(BL s8_G3x0)
theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearchT s8_B s8_I3 5 (rfl)
def s9_T : Nat := 0x1aacf8a01aacf8a01aacf8a01aacf8a
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,5,21)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,4,2,3]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0,1,3,4]),(0xf0f00000f0f00000f0f00000f0f0000,4,[0,1,3]),(0x55555555555555555555555555555555,4,[3,1,2,4]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,3,[1,4,3]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,3,[0,3,4])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s9_B s3_B s3_L rfl,mkSlice (w:=16) s9_B s4_B s4_L rfl,mkSlice (w:=0) s9_B s5_B s5_L rfl,mkSlice (w:=4) s9_B s7_B s7_L rfl,mkSlice (w:=16) s9_B s2_B s2_L rfl,mkSlice (w:=0) s9_B s8_B s8_L rfl,mkSlice (w:=5) s9_B s6_B s6_L rfl,mkSlice (w:=6) s9_B s6_B s6_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(0,0,1)]))) (RL (4,[]))) (RN (RN (RL (3,[])) (RL (0,[(1,0,3)]))) (RL (4,[(3,1,2)])))) (RN (RN (RN (RL (1,[])) (RL (3,[(2,0,2)]))) (RL (0,[(2,1,3),(1,4,2)]))) (RN (RN (RL (0,[])) (RL (0,[(2,0,3)]))) (RL (0,[(0,1,3)]))))) (RN (RN (RN (RN (RL (6,[])) (RL (1,[(1,0,1)]))) (RL (0,[(3,0,3)]))) (RN (RN (RL (7,[])) (RL (0,[(0,0,3)]))) (RL (1,[(3,1,3)])))) (RN (RN (RN (RL (2,[])) (RL (0,[(1,0,3),(0,4,1)]))) (RL (0,[(2,1,3)]))) (RN (RL (2,[(0,2,3)])) (RL (0,[(3,0,1)]))))))
def s9_t : Tabs := (23,29,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (10,26))) (RN (RL (9,25)) (RL (15,13)))) (RN (RN (RL (1,5)) (RL (19,27))) (RN (RL (17,16)) (RL (17,18))))) (RN (RN (RN (RL (8,12)) (RL (19,26))) (RN (RL (21,5)) (RL (9,12)))) (RN (RN (RL (14,12)) (RL (9,0))) (RL (7,6))))) (RN (RN (RN (RN (RL (7,5)) (RL (11,26))) (RN (RL (8,0)) (RL (21,13)))) (RN (RN (RL (24,25)) (RL (21,12))) (RL (24,16)))) (RN (RN (RN (RL (24,26)) (RL (14,6))) (RN (RL (24,28)) (RL (17,2)))) (RN (RN (RL (17,25)) (RL (1,4))) (RL (15,27)))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D2 : BTree StP := BL []
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := levelEmpty
noncomputable def s9_G3x0:=[([w43,w1,w36,w29],[3,7,6,1,15,16,8,14])]
noncomputable def s9_D3:=(BL s9_G3x0)
theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := rfl
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_C3x0)
noncomputable def s9_G4x0:=[([w43,w1,w2,w29,w4],[3,6,18,2,1,15,5,16,8,28,30,0]),([w8,w3,w1,w36,w29],[7,3,6,22,4,1,15,13,8,14,31,0]),([w0,w83,w1,w36,w2],[1,7,3,6,4,2,5,9,21,35]),([w0,w43,w1,w36,w2],[1,3,7,10,4,2,12,5,18,8,30,0]),([w162,w3,w1,w2,w4],[7,15,3,9,23,19,4,5,16,36,33,32])]
noncomputable def s9_D4:=(BL s9_G4x0)
set_option maxHeartbeats 0 in theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LL s9_B s9_W s9_I3 s9_C4x0)
noncomputable def s9_G5x0:=[([w168,w0,w3,w1,w2,w4],[1,7,3,9,2,11,14,4,31,24,13,30,33]),([w30,w54,w3,w1,w2,w4],[7,5,9,3,2,11,4,6,18,30,31,0]),([w8,w0,w3,w1,w36,w2],[7,3,11,1,10,4,2,12,5,26,32,31,30,37,0]),([w0,w3,w1,w2,w119,w4],[1,3,7,10,6,4,12,14,2,5,30]),([w0,w3,w1,w2,w120,w4],[1,7,3,9,6,2,5,11,4,31]),([w148,w0,w1,w2,w4],[31,7,9,20,8,15,6,5,35,12,11,36,33,32]),([w54,w0,w3,w1,w36,w4],[2,4,5,12,10,1,13,8,6,32,9,30]),([w153,w0,w3,w1,w2,w4],[1,3,7,11,17,2,5,30,8,4,31])]
noncomputable def s9_G5x1:=[([w24,w0,w3,w1,w36,w2],[1,7,3,6,11,4,2,5,13,32,16,9,37,0]),([w0,w3,w1,w36,w29,w4],[7,3,6,4,10,12,20,2,5,1,22,8,14,9,32,30,0]),([w81,w3,w1,w2,w29,w4],[25,9,3,4,1,19,6,15,27,8,2,5,16,22,13,30,0]),([w24,w0,w83,w1,w2,w4],[1,3,13,7,10,9,42,5,6,16,36,35,0]),([w30,w7,w3,w1,w2,w4],[4,2,3,14,12,10,1,13,31,30,32]),([w0,w3,w1,w2,w89],[31,10,4,2,1,3,8,6,49,5,12,32,30])]
noncomputable def s9_G5x2:=[([w24,w0,w3,w195,w2,w4],[1,7,13,3,10,38,2,11,6,4,35,40]),([w0,w181,w3,w1,w2,w4],[1,7,3,10,8,13,4,2,12,31,24,35,36,33]),([w8,w3,w1,w2,w29,w4],[3,4,8,18,6,2,1,15,31,13,30,32,0]),([w163,w0,w3,w1,w2,w4],[4,2,10,1,3,14,9,5,30,19,16,32,33,34]),([w24,w54,w0,w3,w1,w4],[7,5,1,9,21,2,3,13,4,14,8,11,6,10,16,31,32]),([w0,w83,w1,w2,w4],[35,1,10,9,6,3,21,7,5,17,12,36,31,33,43,0]),([w0,w3,w1,w2,w89,w4],[1,7,3,10,6,4,12,8,2,24,31]),([w0,w3,w1,w2,w122,w4],[1,3,7,9,6,2,5,4,16,26,8,30,31,32]),([w0,w43,w1,w2,w4],[35,1,10,17,8,2,5,29,12,7,47,30,33,0]),([w24,w0,w3,w1,w29,w4],[7,3,21,9,6,10,4,20,8,11,2,5,1,18,16,30,31,32])]
noncomputable def s9_D5:=(BN (BN (BL s9_G5x0) (BL s9_G5x1)) (BL s9_G5x2))
set_option maxHeartbeats 0 in theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x1 : K true s9_T s9_t 4 s9_D4 s9_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x2 : K true s9_T s9_t 4 s9_D4 s9_G5x2 = true := rfl
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LN (LN (LL s9_B s9_W s9_I4 s9_C5x0) (LL s9_B s9_W s9_I4 s9_C5x1)) (LL s9_B s9_W s9_I4 s9_C5x2))
noncomputable def s9_G6x0:=[([w81,w0,w3,w1,w2,w4],[25,9,5,30,10,4,20,11,15,12,13,51,14,6,8,19,2,34,33,39,32,0]),([w30,w0,w3,w1,w2,w4],[2,4,11,5,12,9,6,10,30,52,14,31,1,23,33,32,48,0]),([w24,w0,w3,w1,w2,w4],[38,7,1,3,2,10,41,13,5,6,17,11,9,30,31,34,32,0]),([w0,w3,w1,w2,w29,w4],[31,4,5,2,8,6,9,50,12,11,19,1,18,30,32,33,34,0]),([w0,w3,w1,w36,w2,w4],[1,7,3,6,4,10,11,12,15,20,2,5,32,44,31,37,9,30,0]),([w7,w0,w3,w1,w2,w4],[31,4,14,3,2,9,1,32,45,5,11,33,34,30,0]),([w8,w0,w3,w1,w2,w4],[8,3,4,2,10,15,17,30,5,32,46,31,1,33,34,0]),([w54,w0,w3,w1,w2,w4],[31,17,4,3,2,5,11,1,8,39,6,23,13,12,30,32,0])]
noncomputable def s9_D6:=(BL s9_G6x0)
set_option maxHeartbeats 0 in theorem s9_C6x0 : K true s9_T s9_t 5 s9_D5 s9_G6x0 = true := rfl
theorem s9_I6 : LevelNT true s9_T 6 s9_D6 := (LL s9_B s9_W s9_I5 s9_C6x0)
noncomputable def s9_G7x0:=[([w0,w3,w1,w2,w4],[1,7,3,10,17,11,36,5,6,2,8,34,4,32,33,0])]
noncomputable def s9_D7:=(BL s9_G7x0)
theorem s9_C7x0 : K true s9_T s9_t 6 s9_D6 s9_G7x0 = true := rfl
theorem s9_I7 : LevelNT true s9_T 7 s9_D7 := (LL s9_B s9_W s9_I6 s9_C7x0)
theorem s9_L : LowN true s9_R s9_T 8 := lowSearchT s9_B s9_I7 48 (rfl)
def s10_T : Nat := 0x8fa08fa08fa08fa08fa08fa08fa08fa
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := []
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  intro s hs; cases hs
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s10_t : Tabs := (0,7,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (4,0)) (RL (6,14)))) (RN (RN (RL (11,14)) (RL (1,9))) (RL (11,10)))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D2 : BTree StP := BL []
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := levelEmpty
noncomputable def s10_G3x0:=[([w0,w3,w1,w2],[1,3,4,6,7,5,2])]
noncomputable def s10_D3:=(BL s10_G3x0)
theorem s10_C3x0 : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := rfl
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_C3x0)
theorem s10_L : LowN true s10_R s10_T 4 := lowSearchT s10_B s10_I3 5 (rfl)
def s11_T : Nat := 0x3aa03aa03aa03aa03aa03aa03aa03aa
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0x33333333333333333333333333333333,3,[0,3,2])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s11_B s6_B s6_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s11_t : Tabs := (1,0,s11_C.map (mkCut true s11_Z),RE,RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D2 : BTree StP := BL []
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := levelEmpty
noncomputable def s11_G3x0:=[([w0,w3,w1,w2],[1])]
noncomputable def s11_D3:=(BL s11_G3x0)
theorem s11_C3x0 : K true s11_T s11_t 2 s11_D2 s11_G3x0 = true := rfl
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := (LL s11_B s11_W s11_I2 s11_C3x0)
theorem s11_L : LowN true s11_R s11_T 4 := lowSearchT s11_B s11_I3 5 (rfl)
def s12_T : Nat := 0x1fa8aa001fa8aa001fa8aa001fa8aa
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,9,13),(3,1,9),(4,0,16)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0,1,3,4]),(0xf000f000f000f000f000f000f000f0,4,[0,1,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,4,3]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3,4]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,3,[0,4,3]),(0xcc00cc00cc00cc00cc00cc00cc00cc,3,[0,4,2])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s12_B s3_B s3_L rfl,mkSlice (w:=4) s12_B s4_B s4_L rfl,mkSlice (w:=4) s12_B s2_B s2_L rfl,mkSlice (w:=0) s12_B s10_B s10_L rfl,mkSlice (w:=2) s12_B s11_B s11_L rfl,mkSlice (w:=2) s12_B s6_B s6_L rfl,mkSlice (w:=2) s12_B s6_B s6_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(0,0,1)]))) (RN (RL (0,[(0,0,3)])) (RL (0,[(3,2,3)])))) (RN (RN (RL (4,[])) (RL (1,[(3,1,3)]))) (RL (0,[(2,0,2)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(1,0,3),(2,4,1)]))) (RL (0,[(2,0,3)]))) (RN (RN (RL (6,[])) (RL (2,[(3,1,2)]))) (RL (0,[(3,0,1)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (0,[(1,0,3),(0,4,1)]))) (RL (0,[(1,0,3)]))) (RN (RN (RL (5,[])) (RL (0,[(1,2,3)]))) (RL (2,[(1,0,1)])))) (RN (RN (RN (RL (0,[])) (RL (0,[(1,0,3),(0,4,2)]))) (RL (0,[(3,0,3)]))) (RN (RN (RL (0,[(1,0,3),(2,4,2)])) (RL (0,[(1,2,3),(0,4,1)]))) (RL (1,[(1,0,1)]))))))
def s12_t : Tabs := (25,36,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RN (RN (RL (11,9)) (RL (13,29))) (RL (19,27))) (RN (RL (20,21)) (RL (13,12)))) (RN (RN (RL (1,9)) (RL (17,21))) (RN (RL (20,24)) (RL (1,4))))) (RN (RN (RN (RN (RL (18,22)) (RL (1,8))) (RL (20,28))) (RN (RL (11,10)) (RL (18,26)))) (RN (RN (RL (16,0)) (RL (1,2))) (RN (RL (5,4)) (RL (1,25)))))) (RN (RN (RN (RN (RN (RL (20,22)) (RL (5,8))) (RL (17,0))) (RN (RL (1,0)) (RL (3,2)))) (RN (RN (RL (11,27)) (RL (18,2))) (RN (RL (20,4)) (RL (19,21))))) (RN (RN (RN (RN (RL (16,24)) (RL (11,2))) (RL (7,21))) (RN (RL (5,21)) (RL (15,26)))) (RN (RN (RL (13,9)) (RL (5,6))) (RN (RL (7,22)) (RL (16,25))))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D2 : BTree StP := BL []
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := levelEmpty
noncomputable def s12_G3x0:=[([w9,w24,w49,w1],[2,1,3,20,23,24,4,13])]
noncomputable def s12_D3:=(BL s12_G3x0)
theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_C3x0)
noncomputable def s12_G4x0:=[([w9,w13,w0,w3,w1],[4,2,1,3,8,5,11]),([w0,w3,w26,w118,w4],[10,2,8,3,5,4,6,7,23,42]),([w13,w10,w0,w1,w4],[2,1,5,3,8,4,11,9]),([w13,w0,w3,w26,w4],[4,3,8,2,1,5,11,9])]
noncomputable def s12_G4x1:=[([w24,w77,w0,w1,w4],[10,9,3,8,1,37,43]),([w9,w85,w1,w2,w4],[3,4,1,2,5,10,29,20,13,7,14]),([w9,w43,w1,w2,w4],[4,1,2,3,5,10,15,20,13,7,14]),([w9,w108,w3,w1,w2],[2,1,4,3,5,6,10,15,7,14,13]),([w13,w8,w0,w3,w1],[4,2,3,1,12,6,8,5,9]),([w12,w10,w0,w2,w4],[1,2,8,3,4,5,16,9,6]),([w13,w12,w0,w3,w4],[3,8,5,2,1,4,16,9,6]),([w49,w1,w2,w4,w6],[1,3,4,2,25,23,20,6,13,7]),([w21,w0,w3,w1,w2],[7,2,1,6,3,8,4,5,39]),([w9,w3,w1,w88,w4],[2,1,3,4,5,10,29,6,13,7,14])]
noncomputable def s12_G4x2:=[([w3,w1,w88,w4,w6],[1,3,4,2,10,8,5,26,34,15,7]),([w21,w3,w1,w2,w4],[4,11,1,2,3,8,5,6,7,37,40]),([w9,w30,w24,w3,w1],[2,9,1,5,3,11,12,4,13,37,0]),([w24,w0,w49,w1,w4],[23,3,8,1,2,17,4,7,6,0]),([w85,w1,w2,w4,w6],[1,3,4,2,10,20,24,13,28,5,11,7]),([w43,w1,w2,w4,w6],[1,3,4,2,10,20,11,13,28,15,5,7]),([w9,w49,w1,w2,w4],[2,1,3,4,23,7,24,11,20,13,14,0])]
noncomputable def s12_D4:=(BN (BN (BL s12_G4x0) (BL s12_G4x1)) (BL s12_G4x2))
set_option maxHeartbeats 0 in theorem s12_C4x0 : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x1 : K true s12_T s12_t 3 s12_D3 s12_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x2 : K true s12_T s12_t 3 s12_D3 s12_G4x2 = true := rfl
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LN (LN (LL s12_B s12_W s12_I3 s12_C4x0) (LL s12_B s12_W s12_I3 s12_C4x1)) (LL s12_B s12_W s12_I3 s12_C4x2))
noncomputable def s12_G5x0:=[([w0,w49,w1,w2,w4],[50,6,1,11,7,3,8,4,17,2,41,0]),([w170,w0,w3,w1,w2,w4],[5,7,2,1,3,4,6,38,15,13,14,39]),([w0,w3,w1,w2,w119,w4],[10,2,1,4,3,8,5,9,12,18,7,37]),([w9,w7,w0,w3,w1,w2],[2,1,3,8,4,5,10,9,0]),([w0,w3,w1,w2,w120,w4],[10,2,6,3,12,11,8,1,18,5,40,41,38,39]),([w30,w0,w3,w1,w29,w4],[2,3,6,1,7,17,37,5,11,4]),([w30,w0,w49,w1,w2,w4],[3,7,20,1,30,4,11,23,17,37,36,13,6,40]),([w0,w3,w1,w200,w2,w4],[2,8,5,7,6,1,4,42,9,19,12,40,39])]
noncomputable def s12_G5x1:=[([w0,w3,w26,w2,w4],[42,9,4,7,8,3,11,5,6,2,1]),([w0,w175,w3,w1,w2,w4],[2,1,5,6,3,8,4,7,38]),([w0,w3,w1,w202,w4],[42,15,4,7,5,2,1,6,9,37]),([w10,w0,w1,w2,w4],[1,2,3,8,26,4,22,9,5,12,11,6,19,41]),([w0,w187,w1,w2,w4],[43,10,21,5,7,9,2,1,4,57,6,3,38]),([w0,w3,w115,w2,w4],[42,9,5,7,8,3,4,6,2,1,10,37])]
noncomputable def s12_G5x2:=[([w12,w0,w3,w2,w4,w6],[2,4,1,3,8,5,16,9,6,15,14,38,55,37,0]),([w24,w0,w3,w1,w4,w52],[10,1,9,2,37,5,4,6,0]),([w78,w3,w1,w2,w4,w6],[1,4,2,10,6,19,9,8,11,3,16,28,5,7,39]),([w8,w0,w43,w1,w2,w4],[3,4,17,2,1,30,7,20,10,16,13,14,5,40,0]),([w7,w3,w1,w2,w4,w6],[1,8,5,2,3,4,10,11,16,15,18,40]),([w3,w1,w2,w29,w4,w6],[1,3,2,25,8,6,11,5,9,4,12,16,7,37]),([w13,w0,w3,w1,w4],[11,9,5,1,2,8,3,6,12,4,37,41,0]),([w77,w0,w1,w2,w4,w52],[10,3,9,8,1,2,11,59,6,40,42,0])]
noncomputable def s12_G5x3:=[([w0,w182,w3,w1,w2,w4],[2,3,5,6,1,8,9,10,32,16,37,7,12,44,41,38]),([w30,w3,w1,w2,w4,w6],[2,3,6,12,25,21,4,11,9,5,10,1,13,7,37,0]),([w8,w0,w3,w1,w2,w6],[2,3,4,1,12,6,8,7,5,9,10,22,14,0]),([w9,w0,w3,w1,w2,w6],[2,3,4,1,8,5,7,16,18,22,14,40,0]),([w10,w0,w1,w2,w4,w6],[3,4,8,2,1,5,16,9,6,26,22,40,42,43,0]),([w9,w62,w3,w1,w2,w4],[2,4,1,9,3,5,10,7,6,8,13,14,39,0]),([w9,w8,w3,w1,w2,w4],[2,4,3,1,5,9,10,15,16,21,17,18,13,7,14,40,0]),([w7,w8,w0,w3,w1,w2],[1,3,4,2,5,12,6,16,7,14,18,15,10,13,40]),([w0,w3,w26,w2,w4,w6],[2,4,1,3,8,5,16,9,6,10,7,54,42,39,0]),([w0,w3,w1,w2,w4,w220],[2,3,1,8,4,5,11,9,10,7,44,41,38,39]),([w0,w3,w1,w2,w4,w206],[2,1,3,8,4,11,9,12,31,7,37,44]),([w0,w3,w1,w118,w4,w6],[2,3,1,8,4,5,16,9,6,10,7,56,43,37,44,0])]
noncomputable def s12_G5x4:=[([w138,w0,w3,w1,w2,w4],[2,1,3,8,10,6,11,12,9,4,7,18]),([w156,w0,w3,w1,w2,w4],[4,6,2,1,3,8,5,11,7,10,18,37]),([w13,w0,w3,w1,w2,w4],[9,11,12,6,1,2,3,8,4]),([w108,w0,w3,w1,w2,w4],[10,2,1,4,3,5,12,9,38,15,13,39,0]),([w13,w0,w3,w1,w4,w6],[2,3,1,8,4,5,16,9,6,11,37,44,0])]
noncomputable def s12_G5x5:=[([w9,w3,w1,w2,w29,w4],[2,1,3,8,5,17,7,10,6,4,9,18]),([w0,w3,w1,w2,w201,w4],[2,1,3,8,11,9,6,7,4]),([w77,w0,w1,w2,w4],[42,9,4,8,3,11,22,6,1,2,17,43,0]),([w0,w3,w1,w2,w89,w4],[10,2,3,17,1,8,5,11,9,16,7,6,37,41,40,38]),([w30,w24,w0,w3,w1,w4],[2,1,5,11,4,6,37,31,32,44,0]),([w0,w3,w1,w2,w122,w4],[10,2,1,6,3,8,7,11,4])]
noncomputable def s12_G5x6:=[([w9,w78,w3,w1,w2,w4],[2,1,4,7,19,14,10,5,15,6,3,39]),([w24,w8,w0,w3,w1,w2],[2,3,1,6,8,10,7,33,11,37,16,4,9]),([w9,w7,w3,w1,w2,w4],[2,1,4,8,3,5,6,7,0]),([w0,w183,w3,w1,w2,w4],[10,2,4,8,5,1,14,9,15,16,38,19,39,41,40]),([w62,w3,w1,w2,w4,w6],[2,4,6,12,10,1,9,3,11,8,15,13,7,39,0]),([w8,w3,w1,w2,w4,w6],[2,3,17,5,8,10,9,1,11,21,6,15,7,0]),([w9,w24,w0,w3,w1,w2],[2,1,3,8,9,5,12,10,6,7,18,4,43,0])]
noncomputable def s12_G5x7:=[([w0,w85,w1,w2,w4],[10,3,4,7,1,2,20,5,24,52,11,27,6,38,0]),([w0,w43,w1,w2,w4],[10,2,1,3,8,4,7,6,11,5,15,20,19,41,0])]
noncomputable def s12_G5x8:=[([w0,w3,w1,w2,w4,w207],[10,2,1,8,3,4,5,9,38]),([w0,w3,w115,w2,w4,w52],[10,2,1,9,8,3,11,37,6,5,60,42])]
noncomputable def s12_G5x9:=[([w0,w3,w1,w88,w4],[10,2,1,8,3,5,7,6,27,11,38,0]),([w139,w0,w3,w1,w2,w4],[2,3,1,10,4,6,14,9,17,12,15,35,13,40,41,38,39]),([w142,w0,w3,w1,w2,w4],[5,6,2,1,8,3,4,7,38]),([w167,w0,w3,w1,w2,w4],[5,6,2,1,3,8,4,7,10]),([w133,w0,w3,w1,w2,w4],[9,11,5,1,2,3,4,6,13,7,14,37,38]),([w127,w0,w3,w1,w2,w4],[2,3,1,8,4,11,9,10,5,12,7,6,40,41,38,39]),([w8,w0,w3,w1,w2,w52],[2,3,10,11,6,1,33,7,4,9,12,15,22,13,14,5,37]),([w9,w0,w3,w1,w2,w52],[2,3,1,8,7,4,6,17,10,9,18,22,14,5,43]),([w171,w0,w3,w1,w2,w4],[17,7,2,1,3,6,4,11,10,15,13,14,38,39]),([w9,w30,w3,w1,w2,w4],[2,3,1,9,4,11,7,37,6,21,5,18,13,14,0]),([w0,w3,w1,w2,w4,w211],[10,2,1,3,4,9,5,12,38,13,39])]
noncomputable def s12_D5:=(BN (BN (BN (BN (BL s12_G5x0) (BL s12_G5x1)) (BL s12_G5x2)) (BN (BL s12_G5x3) (BL s12_G5x4))) (BN (BN (BL s12_G5x5) (BL s12_G5x6)) (BN (BL s12_G5x7) (BN (BL s12_G5x8) (BL s12_G5x9)))))
set_option maxHeartbeats 0 in theorem s12_C5x0 : K true s12_T s12_t 4 s12_D4 s12_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x1 : K true s12_T s12_t 4 s12_D4 s12_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x2 : K true s12_T s12_t 4 s12_D4 s12_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x3 : K true s12_T s12_t 4 s12_D4 s12_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x4 : K true s12_T s12_t 4 s12_D4 s12_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x5 : K true s12_T s12_t 4 s12_D4 s12_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x6 : K true s12_T s12_t 4 s12_D4 s12_G5x6 = true := rfl
theorem s12_C5x7 : K true s12_T s12_t 4 s12_D4 s12_G5x7 = true := rfl
theorem s12_C5x8 : K true s12_T s12_t 4 s12_D4 s12_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x9 : K true s12_T s12_t 4 s12_D4 s12_G5x9 = true := rfl
theorem s12_I5 : LevelNT true s12_T 5 s12_D5 := (LN (LN (LN (LN (LL s12_B s12_W s12_I4 s12_C5x0) (LL s12_B s12_W s12_I4 s12_C5x1)) (LL s12_B s12_W s12_I4 s12_C5x2)) (LN (LL s12_B s12_W s12_I4 s12_C5x3) (LL s12_B s12_W s12_I4 s12_C5x4))) (LN (LN (LL s12_B s12_W s12_I4 s12_C5x5) (LL s12_B s12_W s12_I4 s12_C5x6)) (LN (LL s12_B s12_W s12_I4 s12_C5x7) (LN (LL s12_B s12_W s12_I4 s12_C5x8) (LL s12_B s12_W s12_I4 s12_C5x9)))))
noncomputable def s12_G6x0:=[([w30,w0,w3,w1,w2,w4],[37,1,6,11,3,12,2,8,49,7,21,5,4,0]),([w24,w0,w3,w1,w2,w4],[37,1,11,9,2,8,3,6,61,4,5,0]),([w131,w0,w3,w1,w2,w4],[42,15,37,1,6,7,5,4,2,9,8,39,40,0]),([w0,w3,w1,w2,w29,w4],[37,1,6,2,7,3,8,25,11,17,5,4,40,41,0]),([w78,w0,w3,w1,w2,w4],[37,1,6,2,14,19,5,10,38,51,3,0]),([w7,w0,w3,w1,w2,w4],[1,2,8,3,5,27,10,6,12,11,15,19,46,37,7,18,41,38,45,0]),([w62,w0,w3,w1,w2,w4],[37,1,7,5,12,2,53,4,38,10,8,39,0]),([w8,w0,w3,w1,w2,w4],[2,3,4,1,8,17,7,10,21,11,5,45,15,19,14,37,9,6,16,38,47,48,0]),([w9,w0,w3,w1,w2,w4],[2,1,3,8,4,5,9,7,47,19,14,37,10,6,18,38,45,46,0]),([w0,w3,w193,w1,w2,w4],[42,9,19,37,1,2,10,5,7,6,3,0]),([w0,w3,w1,w2,w4,w52],[37,1,11,6,10,3,2,8,58,9,17,4,5,0]),([w0,w3,w1,w2,w4,w6],[2,3,4,1,8,9,6,12,5,46,19,37,16,10,7,38,48,47,0])]
noncomputable def s12_D6:=(BL s12_G6x0)
set_option maxHeartbeats 0 in theorem s12_C6x0 : K true s12_T s12_t 5 s12_D5 s12_G6x0 = true := rfl
theorem s12_I6 : LevelNT true s12_T 6 s12_D6 := (LL s12_B s12_W s12_I5 s12_C6x0)
noncomputable def s12_G7x0:=[([w0,w3,w1,w2,w4],[10,2,1,3,8,4,7,6,40,37,5,11,9,39,0])]
noncomputable def s12_D7:=(BL s12_G7x0)
theorem s12_C7x0 : K true s12_T s12_t 6 s12_D6 s12_G7x0 = true := rfl
theorem s12_I7 : LevelNT true s12_T 7 s12_D7 := (LL s12_B s12_W s12_I6 s12_C7x0)
theorem s12_L : LowN true s12_R s12_T 8 := lowSearchT s12_B s12_I7 48 (rfl)
def s13_T : Nat := 0x7888a0007888a0007888a0007888a
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,0,16)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0,1,3,4])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s13_B s3_B s3_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s13_t : Tabs := (1,0,s13_C.map (mkCut true s13_Z),RE,RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D5 : BTree StP := BL []
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := levelEmpty
noncomputable def s13_G6x0:=[([w0,w3,w1,w2,w4],[1])]
noncomputable def s13_D6:=(BL s13_G6x0)
theorem s13_C6x0 : K true s13_T s13_t 5 s13_D5 s13_G6x0 = true := rfl
theorem s13_I6 : LevelNT true s13_T 6 s13_D6 := (LL s13_B s13_W s13_I5 s13_C6x0)
theorem s13_L : LowN true s13_R s13_T 7 := lowSearchT s13_B s13_I6 48 (rfl)
def s14_T : Nat := 0x1aaaa0001aaaa0001aaaa0001aaaa
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,16,20),(3,16,24),(4,0,16)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,2,3,4])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s14_B s4_B s4_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s14_t : Tabs := (1,0,s14_C.map (mkCut true s14_Z),RE,RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D4 : BTree StP := BL []
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := levelEmpty
noncomputable def s14_G5x0:=[([w0,w3,w1,w2,w4],[1])]
noncomputable def s14_D5:=(BL s14_G5x0)
theorem s14_C5x0 : K true s14_T s14_t 4 s14_D4 s14_G5x0 = true := rfl
theorem s14_I5 : LevelNT true s14_T 5 s14_D5 := (LL s14_B s14_W s14_I4 s14_C5x0)
theorem s14_L : LowN true s14_R s14_T 6 := lowSearchT s14_B s14_I5 48 (rfl)
def s15_T : Nat := 0x8a808a808a808a808a808a808a808a8
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := []
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  intro s hs; cases hs
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s15_t : Tabs := (0,6,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RL (5,4)) (RL (11,9))) (RL (3,1))) (RN (RN (RL (11,10)) (RL (11,15))) (RL (5,1)))),RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D2 : BTree StP := BL []
theorem s15_I2 : LevelNT true s15_T 2 s15_D2 := levelEmpty
noncomputable def s15_G3x0:=[([w0,w3,w1,w2],[1,2,3,4,6,5])]
noncomputable def s15_D3:=(BL s15_G3x0)
theorem s15_C3x0 : K true s15_T s15_t 2 s15_D2 s15_G3x0 = true := rfl
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := (LL s15_B s15_W s15_I2 s15_C3x0)
theorem s15_L : LowN true s15_R s15_T 4 := lowSearchT s15_B s15_I3 5 (rfl)
def s16_T : Nat := 0x88af8c0088af8c0088af8c0088af8c
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,2,18)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[1,0,3,4])]
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s16_B s15_B s15_L rfl,mkSlice (w:=0) s16_B s10_B s10_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s16_t : Tabs := (2,15,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RN (RL (13,12)) (RL (15,25))) (RN (RL (2,18)) (RL (8,6)))) (RN (RN (RL (2,6)) (RL (2,1))) (RN (RL (2,0)) (RL (8,4))))) (RN (RN (RN (RL (19,18)) (RL (19,17))) (RN (RL (9,25)) (RL (19,27)))) (RN (RN (RL (8,0)) (RL (3,1))) (RL (19,25))))),RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D3 : BTree StP := BL []
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := levelEmpty
noncomputable def s16_G4x0:=[([w104,w0,w1,w2,w4],[1,2,5,3,6,7,8,15,4,9,16]),([w0,w1,w2,w203,w4],[1,3,5,2,12,8,11,13,9,4,6,10,16])]
noncomputable def s16_D4:=(BL s16_G4x0)
theorem s16_C4x0 : K true s16_T s16_t 3 s16_D3 s16_G4x0 = true := rfl
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := (LL s16_B s16_W s16_I3 s16_C4x0)
noncomputable def s16_G5x0:=[([w0,w3,w1,w2,w4],[1,2,7,3,4,5,6,14,16,10,17,0])]
noncomputable def s16_D5:=(BL s16_G5x0)
theorem s16_C5x0 : K true s16_T s16_t 4 s16_D4 s16_G5x0 = true := rfl
theorem s16_I5 : LevelNT true s16_T 5 s16_D5 := (LL s16_B s16_W s16_I4 s16_C5x0)
theorem s16_L : LowN true s16_R s16_T 6 := lowSearchT s16_B s16_I5 48 (rfl)
def s17_T : Nat := 0x28a0000028a0000028a0000028a
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11),(4,1,17)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,4,[0,1,2,3])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s17_B s8_B s8_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s17_t : Tabs := (1,0,s17_C.map (mkCut true s17_Z),RE,RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D3 : BTree StP := BL []
theorem s17_I3 : LevelNT true s17_T 3 s17_D3 := levelEmpty
noncomputable def s17_G4x0:=[([w0,w3,w1,w2,w4],[1])]
noncomputable def s17_D4:=(BL s17_G4x0)
theorem s17_C4x0 : K true s17_T s17_t 3 s17_D3 s17_G4x0 = true := rfl
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := (LL s17_B s17_W s17_I3 s17_C4x0)
theorem s17_L : LowN true s17_R s17_T 5 := lowSearchT s17_B s17_I4 48 (rfl)
def s18_T : Nat := 0xac8c8000ac8c8000ac8c8000ac8c8
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,17,25),(4,1,17)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0,1,2,4])]
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s18_B s7_B s7_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s18_t : Tabs := (1,0,s18_C.map (mkCut true s18_Z),RE,RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D4 : BTree StP := BL []
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := levelEmpty
noncomputable def s18_G5x0:=[([w0,w3,w1,w2,w4],[1])]
noncomputable def s18_D5:=(BL s18_G5x0)
theorem s18_C5x0 : K true s18_T s18_t 4 s18_D4 s18_G5x0 = true := rfl
theorem s18_I5 : LevelNT true s18_T 5 s18_D5 := (LL s18_B s18_W s18_I4 s18_C5x0)
theorem s18_L : LowN true s18_R s18_T 6 := lowSearchT s18_B s18_I5 48 (rfl)
def s19_T : Nat := 0x2ee02ee02ee02ee02ee02ee02ee02ee
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := []
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  intro s hs; cases hs
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s19_t : Tabs := (0,7,s19_C.map (mkCut true s19_Z),(RN (RN (RN (RL (1,0)) (RL (6,4))) (RN (RL (2,0)) (RL (5,13)))) (RN (RN (RL (9,10)) (RL (2,10))) (RL (5,4)))),RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D2 : BTree StP := BL []
theorem s19_I2 : LevelNT true s19_T 2 s19_D2 := levelEmpty
noncomputable def s19_G3x0:=[([w0,w3,w1,w2],[1,3,6,7,4,5,2])]
noncomputable def s19_D3:=(BL s19_G3x0)
theorem s19_C3x0 : K true s19_T s19_t 2 s19_D2 s19_G3x0 = true := rfl
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := (LL s19_B s19_W s19_I2 s19_C3x0)
theorem s19_L : LowN true s19_R s19_T 4 := lowSearchT s19_B s19_I3 5 (rfl)
def stop_T : Nat := 0x55550002707320225555000270732022
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,9,13),(3,1,9),(4,0,16),(5,5,37)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x33333333333333333333333333333333,8,[4,2,3,0,5]),(0xff00ff00ff00ff00ff00ff00ff00ff,8,[4,2,5,1,0]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,7,[4,5,1,3,0]),(0xffffffff00000000ffffffff00000000,6,[4,1,2,3,0]),(0xf0f0f0f000000000f0f0f0f00000000,5,[4,1,3,0]),(0xffffffff00000000ffffffff,6,[2,4,3,0,1]),(0xf000f000f000f000f000f000f000f,6,[4,5,1,0]),(0xffff0000ffff0000ffff0000ffff,5,[0,2,3,5,1]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[2,4,5,1,0]),(0xf000f000f000f000f000f000f000f0,4,[4,1,5,0]),(0xff000000ff000000ff000000ff000000,4,[2,5,1,0]),(0xf000f000f000f000f000f000f000f000,4,[4,1,5,0]),(0xf000f00000000000f000f000,3,[4,0,1]),(0x33000000330000003300000033000000,3,[2,5,0]),(0x3333000033330000333300003333,4,[0,2,3,5])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s9_B s9_L rfl,mkSlice (w:=0) stop_B s12_B s12_L rfl,mkSlice (w:=0) stop_B s13_B s13_L rfl,mkSlice (w:=32) stop_B s14_B s14_L rfl,mkSlice (w:=32) stop_B s4_B s4_L rfl,mkSlice (w:=0) stop_B s16_B s16_L rfl,mkSlice (w:=0) stop_B s3_B s3_L rfl,mkSlice (w:=0) stop_B s17_B s17_L rfl,mkSlice (w:=8) stop_B s18_B s18_L rfl,mkSlice (w:=4) stop_B s11_B s11_L rfl,mkSlice (w:=24) stop_B s19_B s19_L rfl,mkSlice (w:=12) stop_B s11_B s11_L rfl,mkSlice (w:=12) stop_B s6_B s6_L rfl,mkSlice (w:=24) stop_B s6_B s6_L rfl,mkSlice (w:=0) stop_B s8_B s8_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (10,[])) (RL (0,[(3,0,4)]))) (RN (RL (1,[(1,0,4),(2,5,3),(3,2,5)])) (RL (1,[(3,2,4),(2,2,4),(1,6,1)])))) (RN (RN (RL (0,[(3,0,3),(2,0,3)])) (RL (1,[(3,0,4)]))) (RL (1,[(2,0,1),(1,5,4),(3,2,6)])))) (RN (RN (RN (RL (6,[])) (RL (0,[(0,0,4),(1,5,2)]))) (RN (RL (3,[(1,0,1)])) (RL (0,[(0,3,4),(1,5,1)])))) (RN (RN (RL (0,[(2,0,3)])) (RL (0,[(1,0,3),(2,0,3)]))) (RL (0,[(1,0,1)]))))) (RN (RN (RN (RN (RL (11,[])) (RL (1,[(2,0,2),(1,5,4)]))) (RN (RL (1,[(3,0,4),(2,0,4)])) (RL (0,[(1,1,4),(0,3,4)])))) (RN (RN (RL (0,[(1,0,3),(0,0,4)])) (RL (1,[(0,0,4)]))) (RL (0,[(1,1,4),(2,5,3)])))) (RN (RN (RN (RL (0,[(0,0,3),(1,0,3)])) (RL (1,[(0,0,2),(1,5,4)]))) (RN (RL (0,[(0,3,4)])) (RL (0,[(2,0,3),(1,0,1)])))) (RN (RN (RL (0,[(1,0,3),(0,5,4)])) (RL (0,[(1,3,4),(1,5,0)]))) (RL (0,[(3,3,4),(1,5,2),(3,1,6)])))))) (RN (RN (RN (RN (RN (RL (13,[])) (RL (0,[(3,0,4),(1,5,3)]))) (RN (RL (0,[(3,3,4),(1,5,2)])) (RL (1,[(3,2,4),(1,5,0)])))) (RN (RN (RL (1,[(1,0,4),(2,5,1)])) (RL (1,[(0,0,4),(1,5,1),(1,0,4)]))) (RL (0,[(1,0,1),(0,5,4)])))) (RN (RN (RN (RL (7,[(2,0,4)])) (RL (1,[(0,0,2)]))) (RN (RL (0,[(1,1,3)])) (RL (1,[(2,0,4),(0,0,2)])))) (RN (RN (RL (0,[(3,0,3)])) (RL (1,[(1,0,4),(2,0,1)]))) (RL (1,[(2,2,4)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (1,[(1,1,2),(2,5,4)]))) (RN (RL (1,[(1,0,4),(3,2,5)])) (RL (0,[(1,3,4),(0,3,4)])))) (RN (RN (RL (1,[(0,0,4),(1,0,4)])) (RL (0,[(1,1,2),(0,0,3)]))) (RL (0,[(1,1,4),(0,5,3)])))) (RN (RN (RN (RL (1,[(0,0,4),(1,0,4),(2,6,3)])) (RL (0,[(3,1,3),(3,5,0)]))) (RL (1,[(1,2,4)]))) (RN (RN (RL (0,[(0,0,4),(1,5,1)])) (RL (0,[(3,1,3)]))) (RL (0,[(1,1,3),(2,5,0)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(3,0,4),(3,5,3)]))) (RN (RL (1,[(1,0,4),(0,0,2),(1,6,1)])) (RL (0,[(3,3,4),(2,3,4)])))) (RN (RN (RL (0,[(1,0,3)])) (RL (0,[(3,0,3),(1,5,1)]))) (RL (1,[(2,0,1),(1,5,4)])))) (RN (RN (RN (RL (0,[])) (RL (0,[(0,0,4),(1,5,1),(1,2,6)]))) (RN (RL (0,[(1,0,1),(2,5,3)])) (RL (0,[(2,0,3),(3,0,4)])))) (RN (RN (RL (0,[(0,0,3),(2,5,1)])) (RL (1,[(1,0,4),(2,0,4)]))) (RL (6,[(0,0,1),(1,4,2)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(1,0,4),(2,5,3)]))) (RN (RL (0,[(3,1,4)])) (RL (0,[(3,3,4),(3,0,3)])))) (RN (RN (RL (0,[(3,3,4),(0,5,0)])) (RL (0,[(2,0,3),(0,0,3)]))) (RL (0,[(2,0,1)])))) (RN (RN (RN (RL (2,[(0,0,1)])) (RL (0,[(0,0,4)]))) (RL (2,[(1,0,4),(2,5,2),(3,3,6)]))) (RN (RN (RL (1,[(1,0,4),(2,5,3),(3,1,5)])) (RL (0,[(1,1,2),(0,3,4)]))) (RL (0,[(1,1,3),(1,5,0)])))))) (RN (RN (RN (RN (RN (RL (9,[])) (RL (0,[(2,0,4),(3,5,3)]))) (RN (RL (0,[(3,3,4)])) (RL (0,[(2,3,4)])))) (RN (RN (RL (1,[(3,2,4),(3,5,0)])) (RL (1,[(1,0,4),(3,0,2)]))) (RL (1,[(2,0,1),(1,5,4),(0,2,6)])))) (RN (RN (RN (RL (0,[(1,0,3),(2,5,1)])) (RL (1,[(0,0,2),(3,5,4)]))) (RN (RL (0,[(1,1,2)])) (RL (1,[(2,0,4),(0,0,2),(3,6,4)])))) (RN (RN (RL (0,[(0,0,3)])) (RL (1,[(1,0,4)]))) (RL (1,[(2,2,4),(3,5,0)]))))) (RN (RN (RN (RN (RL (5,[(2,1,3)])) (RL (0,[(0,0,4),(1,5,2),(3,1,6)]))) (RN (RL (0,[(1,0,3),(2,5,4),(0,0,4)])) (RL (1,[(0,2,4),(1,5,0)])))) (RN (RN (RL (1,[(0,0,4),(1,0,4),(3,5,6)])) (RL (1,[(1,0,4),(0,5,3)]))) (RL (0,[(1,1,4),(1,0,1)])))) (RN (RN (RN (RL (2,[(1,0,4),(0,0,1)])) (RL (1,[(2,0,4)]))) (RL (1,[(1,0,4),(2,5,3)]))) (RN (RN (RL (2,[(2,1,4),(1,5,3)])) (RL (0,[(3,1,3),(1,5,0)]))) (RL (1,[(3,0,2)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (12,[])) (RL (1,[(3,0,2),(3,5,4)]))) (RN (RL (4,[(3,1,3)])) (RL (0,[(3,3,4),(1,5,1),(2,3,4)])))) (RN (RN (RL (2,[(2,0,4),(0,0,1)])) (RL (0,[(2,0,1),(3,1,3)]))) (RL (0,[(1,1,3),(0,5,0)])))) (RN (RN (RN (RL (2,[(1,0,4)])) (RL (3,[(3,2,4)]))) (RN (RL (1,[(1,0,4),(0,0,2)])) (RL (1,[(2,0,4),(3,0,2)])))) (RN (RN (RL (0,[(2,0,1),(1,5,3)])) (RL (1,[(2,0,4),(1,0,4),(2,6,3)]))) (RL (0,[(0,0,4),(1,5,1),(1,1,2)]))))) (RN (RN (RN (RN (RL (14,[])) (RL (0,[(2,0,4),(1,5,3),(3,1,6)]))) (RN (RL (1,[(1,0,4),(2,5,1),(3,2,5)])) (RL (0,[(1,1,2),(1,1,4),(0,3,4)])))) (RN (RN (RL (0,[(2,3,4),(3,5,0)])) (RL (1,[(0,0,2),(1,0,4),(2,6,2)]))) (RL (0,[(2,0,1),(3,5,3)])))) (RN (RN (RN (RL (1,[(0,0,4),(3,0,4)])) (RL (0,[(0,0,4),(1,5,3)]))) (RL (1,[(0,2,4)]))) (RN (RN (RL (1,[(0,0,2),(1,5,1)])) (RL (0,[(1,0,3),(0,3,4)]))) (RL (0,[(3,3,4),(1,5,1),(1,1,2)])))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(2,0,4)]))) (RN (RL (0,[(1,1,2),(1,1,4)])) (RL (0,[(2,3,4),(1,5,0)])))) (RN (RN (RL (2,[(1,0,4),(0,5,1)])) (RL (1,[(0,0,4),(1,5,1),(2,0,4)]))) (RL (0,[(2,0,1),(1,5,3),(0,4,6)])))) (RN (RN (RN (RL (2,[(3,0,4)])) (RL (0,[(0,0,4),(2,3,4)]))) (RN (RL (0,[(1,1,3),(3,1,3)])) (RL (1,[(2,0,4),(0,0,2),(1,6,3)])))) (RN (RN (RL (0,[(1,0,3),(2,5,4)])) (RL (0,[(1,0,3),(2,0,1)]))) (RL (0,[(1,1,2),(3,3,4)]))))) (RN (RN (RN (RN (RL (5,[(1,1,3)])) (RL (0,[(1,0,4)]))) (RN (RL (1,[(1,0,4),(0,0,2),(1,6,3)])) (RL (1,[(0,2,4),(3,5,0)])))) (RN (RN (RL (3,[(3,1,4)])) (RL (0,[(1,0,3),(3,0,3)]))) (RL (1,[(0,0,2),(1,5,3)])))) (RN (RN (RN (RL (8,[(2,1,4)])) (RL (0,[(1,1,2),(2,0,3)]))) (RL (0,[(2,0,4),(1,5,3)]))) (RN (RN (RL (1,[(2,0,1),(1,5,4),(3,3,6)])) (RL (1,[(3,2,4),(0,0,2),(1,6,1)]))) (RL (1,[(1,0,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (1,[(3,0,2),(1,5,4)]))) (RN (RL (2,[(0,0,1),(1,5,2)])) (RL (1,[(3,2,4)])))) (RN (RN (RL (1,[(2,0,4),(0,0,4)])) (RL (0,[(0,0,3),(3,0,3)]))) (RL (0,[(1,0,1),(2,5,4)])))) (RN (RN (RN (RL (2,[(0,0,4)])) (RL (1,[(1,1,4)]))) (RN (RL (0,[(1,1,4),(3,1,3)])) (RL (1,[(3,1,4),(1,5,0)])))) (RN (RN (RL (6,[(2,1,3),(1,4,2)])) (RL (0,[(1,0,3),(0,5,1)]))) (RL (0,[(0,0,4),(1,1,2)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (0,[(1,0,4),(0,5,3)]))) (RN (RL (0,[(1,0,3),(2,5,2),(1,1,6)])) (RL (0,[(0,3,4),(1,3,4),(3,5,6)])))) (RN (RN (RL (2,[(2,1,4),(1,5,2)])) (RL (0,[(3,0,3),(2,5,1)]))) (RL (0,[(1,1,4)])))) (RN (RN (RN (RL (1,[(2,2,4),(1,5,3)])) (RL (0,[(1,0,3),(0,0,4),(1,6,1)]))) (RL (0,[(1,3,4)]))) (RN (RN (RL (1,[(2,0,2),(1,5,4),(3,3,6)])) (RL (0,[(2,0,3),(2,5,1)]))) (RL (0,[(3,3,4),(1,5,1),(1,2,6)])))))) (RN (RN (RN (RN (RN (RL (3,[])) (RL (4,[(3,2,3)]))) (RN (RL (1,[(2,0,4),(0,0,2),(1,6,1)])) (RL (0,[(2,0,4),(0,3,4)])))) (RN (RN (RL (0,[(3,3,4),(1,5,1)])) (RL (0,[(0,0,3),(1,5,1)]))) (RL (0,[(2,0,1),(1,5,3),(3,4,6)])))) (RN (RN (RN (RL (2,[(1,0,4),(2,5,2)])) (RL (0,[(0,0,4),(3,5,3)]))) (RN (RL (0,[(0,0,3),(1,0,3),(3,5,6)])) (RL (0,[(2,0,3),(1,0,1),(0,6,4)])))) (RN (RN (RL (1,[(1,0,4),(0,5,2)])) (RL (1,[(1,0,4),(2,5,3),(0,2,5)]))) (RL (1,[(2,2,4),(1,5,0)]))))) (RN (RN (RN (RN (RL (2,[(2,0,4)])) (RL (2,[(0,0,1),(1,5,3)]))) (RN (RL (1,[(2,0,2)])) (RL (0,[(0,3,4),(1,5,1),(1,1,2)])))) (RN (RN (RL (0,[(1,0,3),(2,5,2)])) (RL (1,[(1,0,4),(3,0,4)]))) (RL (0,[(1,0,1),(0,5,3)])))) (RN (RN (RN (RL (2,[(1,0,4),(2,5,3)])) (RL (0,[(2,0,3),(1,5,1)]))) (RL (1,[(0,0,4),(1,5,1)]))) (RN (RN (RL (1,[(2,2,4),(1,5,1)])) (RL (0,[(0,0,4),(1,5,1),(2,3,4)]))) (RL (0,[(3,0,4),(1,5,1)])))))))))
def stop_t : Tabs := (217,74,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (16,18)) (RL (48,0))) (RL (56,40))) (RN (RL (50,34)) (RL (13,41)))) (RN (RN (RN (RL (22,23)) (RL (22,36))) (RL (29,24))) (RN (RL (33,32)) (RL (17,0))))) (RN (RN (RN (RN (RL (50,18)) (RL (30,15))) (RL (52,36))) (RN (RL (33,41)) (RL (22,19)))) (RN (RN (RL (1,0)) (RL (56,24))) (RN (RL (28,24)) (RL (56,42)))))) (RN (RN (RN (RN (RN (RL (22,18)) (RL (1,19))) (RL (21,53))) (RN (RL (52,53)) (RL (60,44)))) (RN (RN (RL (16,0)) (RL (29,53))) (RN (RL (17,19)) (RL (50,51))))) (RN (RN (RN (RN (RL (33,49)) (RL (21,49))) (RL (48,24))) (RN (RL (48,49)) (RL (1,4)))) (RN (RN (RL (17,49)) (RL (50,19))) (RN (RL (21,4)) (RL (22,26))))))) (RN (RN (RN (RN (RN (RN (RL (16,24)) (RL (30,31))) (RL (13,12))) (RN (RL (33,9)) (RL (50,35)))) (RN (RN (RN (RL (33,37)) (RL (1,7))) (RL (16,49))) (RN (RL (20,4)) (RL (28,14))))) (RN (RN (RN (RN (RL (13,9)) (RL (56,46))) (RL (30,14))) (RN (RL (5,4)) (RL (1,37)))) (RN (RN (RL (33,35)) (RL (5,0))) (RN (RL (22,6)) (RL (21,23)))))) (RN (RN (RN (RN (RN (RL (5,37)) (RL (13,45))) (RL (33,0))) (RN (RL (13,15)) (RL (16,4)))) (RN (RN (RL (1,3)) (RL (54,38))) (RN (RL (22,7)) (RL (1,2))))) (RN (RN (RN (RN (RL (1,9)) (RL (21,7))) (RL (52,37))) (RN (RL (29,25)) (RL (29,9)))) (RN (RN (RL (13,7)) (RL (1,32))) (RN (RL (17,25)) (RL (16,32)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D3 : BTree StP := BL []
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := levelEmpty
noncomputable def stop_G4x0:=[([w10,w0,w2,w91,w5],[1,2,3,9,4,6,19,16,8,18,10,77]),([w16,w76,w0,w1,w4],[1,4,10,3,12,7,28,76,79,82]),([w0,w84,w1,w6,w5],[1,3,4,10,5,11,12,17,13,81]),([w13,w0,w3,w91,w5],[2,1,3,9,4,6,19,8,16,14,10,77]),([w7,w0,w84,w1,w5],[1,10,3,5,4,60,13,78,79])]
noncomputable def stop_D4:=(BL stop_G4x0)
set_option maxHeartbeats 0 in theorem stop_C4x0 : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LL stop_B stop_W stop_I3 stop_C4x0)
noncomputable def stop_G5x0:=[([w10,w0,w2,w6,w14,w5],[2,3,4,1,6,14,30,8,16,11,9,19,38,18,44,10,95,0]),([w16,w12,w0,w3,w2,w15],[3,1,2,9,19,4,6,7,44,75,14,82]),([w7,w0,w3,w58,w11,w5],[1,10,2,4,5,16,13,22,81,77,75]),([w98,w0,w1,w2,w6,w5],[6,2,4,1,3,5,17,8,30,11,9,33,79,78,95]),([w21,w0,w3,w1,w11,w5],[11,1,5,4,16,29,2,6,8,75,27,3,81,77]),([w75,w7,w0,w3,w1,w5],[1,4,2,10,3,7,14,33,13,25,75,76,0]),([w13,w0,w3,w1,w44,w5],[2,1,3,34,4,6,5,12,78,16,82,76,75]),([w0,w3,w1,w198,w2,w5],[1,3,2,9,4,6,5,27,8,16,81,18,78,85,86,80,82]),([w10,w0,w1,w2,w44,w5],[1,6,2,19,5,3,4,8,78,16,9,18,75]),([w16,w0,w3,w2,w6,w14],[1,2,10,19,4,3,37,9,14,18,8,25,16,44,51,80,75,77])]
noncomputable def stop_G5x1:=[([w0,w3,w2,w50,w59,w5],[1,4,19,3,6,24,20,83,14,7,81,77,76]),([w12,w0,w3,w2,w44,w5],[6,1,22,8,4,3,5,12,2,16,18,75,76]),([w0,w3,w2,w91,w6,w5],[1,2,4,3,9,11,10,19,8,13,16,14,18,79,81,77,0]),([w17,w0,w3,w2,w6,w14],[1,2,3,6,12,8,11,30,9,16,89,76]),([w12,w0,w3,w114,w2,w5],[11,1,7,2,9,4,20,5,10,8,75,81]),([w0,w26,w2,w6,w23,w5],[2,1,4,3,9,5,6,11,70,79,13,12,76]),([w97,w0,w1,w4,w94,w5],[3,10,8,4,5,1,9,84,75]),([w12,w0,w2,w6,w23,w5],[2,1,4,3,6,5,26,8,12,44,11,22,79,76]),([w13,w0,w1,w6,w23,w5],[3,1,4,2,6,5,61,12,79,11,34,9,58,76]),([w75,w0,w3,w1,w6,w5],[1,4,2,3,10,11,7,14,30,33,13,9,19,75,0])]
noncomputable def stop_G5x2:=[([w16,w10,w0,w1,w2,w15],[19,10,1,4,17,75,9,3,44,82,79]),([w17,w0,w3,w4,w14,w70],[1,11,43,19,25,76,12,4,29,6,8,3,77]),([w17,w7,w0,w3,w2,w14],[12,2,3,6,1,8,13,16,88]),([w10,w0,w26,w2,w15,w5],[1,3,2,9,19,10,17,79,4,75,77,0]),([w128,w0,w3,w2,w6,w5],[1,2,4,3,10,9,26,19,17,8,22,16,14,18,79,77,83])]
noncomputable def stop_G5x3:=[([w16,w13,w0,w3,w1,w15],[2,1,10,9,19,3,7,4,75,14,61,51]),([w80,w3,w2,w6,w14,w5],[1,2,13,4,30,9,20,19,6,10,69,3,14,18,25,83]),([w13,w0,w3,w6,w14,w5],[1,3,4,2,6,9,38,19,51,16,18,34,14,10,78,81,0]),([w95,w102,w0,w1,w4,w5],[2,9,3,7,10,16,30,19,34,6,79,82]),([w17,w0,w3,w27,w123,w4],[1,11,15,76,12,7,4,29,6,2,3,77]),([w16,w0,w1,w2,w6,w23],[3,2,1,5,10,17,8,12,79,25,44,61,78,80,153]),([w13,w0,w3,w26,w15,w5],[8,1,3,9,19,10,7,75,14,70,77,0])]
noncomputable def stop_G5x4:=[([w137,w39,w0,w1,w4,w5],[10,3,4,5,9,7,2,16,28,84,79,87]),([w73,w39,w0,w1,w4,w5],[2,6,4,1,5,23,26,7,3,18,12,41,79,84]),([w0,w3,w11,w6,w14,w5],[1,2,29,4,9,11,16,30,7,21,13,19,14,77]),([w0,w57,w27,w2,w4,w5],[13,1,6,8,7,4,3,2,11,12,36,10,18,77,83]),([w10,w0,w27,w2,w4,w5],[1,3,2,9,7,4,6,12,8,15,28,19,18,83,77]),([w10,w0,w2,w4,w14,w5],[1,2,9,3,4,6,30,8,19,18,73,10,95,83,77]),([w76,w0,w1,w4,w5],[76,17,1,12,4,5,7,9,22,3,10]),([w179,w31,w1,w2,w4,w5],[13,7,4,1,3,6,5,2,60,8,11,18,79]),([w60,w73,w0,w3,w1,w4],[1,5,7,8,4,10,23,26,12,76,6]),([w0,w84,w1,w4,w5],[76,17,13,1,4,5,9,12,3,10,11,0])]
noncomputable def stop_G5x5:=[([w12,w39,w0,w2,w4,w5],[1,3,4,6,5,2,12,8,28,9,7,18,75]),([w0,w188,w1,w4,w5],[76,7,13,1,4,5,9,17,3,10,77,78]),([w136,w53,w0,w1,w4,w5],[10,3,4,5,9,7,2,16,28,84,79,87]),([w74,w53,w0,w2,w4,w5],[3,1,2,10,9,7,4,12,8,6,28,42,18,15,77,83]),([w103,w53,w0,w1,w4,w5],[2,3,4,6,12,9,7,15,79,18,28,42,84]),([w10,w0,w1,w67,w4,w5],[1,5,7,4,8,3,10,12,79,103,28,18]),([w0,w113,w2,w4,w14,w5],[13,8,4,1,6,3,37,2,9,11,25,18,10,83,77])]
noncomputable def stop_G5x6:=[([w155,w0,w3,w1,w2,w5],[1,3,22,4,20,24,5,75,81]),([w60,w12,w0,w3,w2,w4],[6,1,5,7,2,4,12,8,26,76,10,77]),([w0,w1,w6,w23,w94,w5],[3,4,5,11,10,17,9,84,2,8,1,76]),([w21,w0,w3,w26,w2,w5],[11,1,3,2,5,4,6,27,75,8,81,77]),([w10,w0,w1,w194,w4,w5],[9,16,5,4,7,23,2,8,10,74,75,28,103])]
noncomputable def stop_G5x7:=[([w0,w1,w11,w6,w23,w5],[1,4,5,11,16,9,29,2,17,6,8,13,3,76]),([w7,w0,w3,w11,w14,w5],[12,2,6,4,21,1,11,22,25,16,7,9,14,77]),([w7,w0,w3,w14,w70,w5],[12,4,6,2,21,1,11,37,13,16,9,22,25,14,3,39]),([w13,w21,w0,w3,w1,w5],[2,1,3,4,7,6,5,27,75,76,78]),([w16,w21,w0,w3,w1,w2],[5,7,1,3,24,2,4,27,75,8,80]),([w16,w0,w3,w1,w67,w4],[4,1,7,5,2,3,10,12,8,28,75,82,0]),([w10,w0,w11,w4,w5,w18],[1,2,10,9,7,30,19,29,6,77,15,81]),([w76,w0,w1,w4,w6,w5],[1,4,3,5,10,12,28,7,22,26,165,76,249,79,0]),([w0,w3,w11,w4,w125,w5],[13,1,2,7,6,4,19,16,10,11,14,77]),([w0,w3,w6,w14,w70,w5],[1,4,29,2,9,11,30,16,21,13,6,19,14,37,3,39])]
noncomputable def stop_G5x8:=[([w10,w173,w1,w2,w4,w5],[9,6,12,2,7,4,3,15,16,27,28,79,8,18,77]),([w10,w0,w1,w2,w50,w5],[1,23,6,8,7,30,9,10,4,2,18,83,79,82]),([w82,w3,w2,w6,w14,w5],[4,1,2,13,20,30,9,3,69,22,6,19,14,29,18,25,5,83]),([w46,w7,w3,w1,w11,w5],[1,5,4,16,13,22,11,76,9,3]),([w0,w57,w1,w205,w4,w5],[13,6,7,4,5,3,8,2,16,11,10,79,87]),([w60,w39,w0,w1,w2,w4],[5,10,2,1,23,26,7,8,6,84,18,76,41]),([w10,w21,w0,w1,w2,w5],[27,6,4,7,2,3,5,1,75,24,15,8]),([w10,w65,w1,w2,w4,w5],[13,3,2,10,9,7,4,21,5,1,28,29,79,83]),([w39,w0,w111,w1,w2,w4],[1,9,5,3,6,8,7,12,2,84,28,10,18,76]),([w0,w57,w1,w121,w4,w5],[13,6,8,7,4,1,14,2,11,10,46,36,24,18,79,81])]
noncomputable def stop_G5x9:=[([w12,w21,w0,w3,w2,w5],[3,7,1,2,5,6,4,27,75,8,76]),([w21,w0,w3,w1,w2,w22],[11,1,3,2,5,6,4,27,75,8,76,82]),([w10,w34,w1,w2,w4,w5],[9,13,6,7,2,4,19,10,1,3,28,24,8,18,15,83,79,77]),([w98,w0,w1,w2,w4,w5],[1,3,2,9,4,6,5,8,95,79]),([w0,w3,w197,w2,w4,w5],[13,1,8,7,4,3,19,14,2,11,16,18,78,85,93,86]),([w0,w113,w1,w2,w4,w5],[13,6,8,7,4,3,5,2,11,18,81,75,93,78]),([w0,w189,w1,w2,w4,w5],[13,6,8,7,4,3,5,2,11,18,81,75,93,78]),([w7,w0,w1,w11,w23,w5],[1,5,4,16,6,11,13,22,76,3,79])]
noncomputable def stop_D5:=(BN (BN (BL stop_G5x0) (BN (BN (BL stop_G5x1) (BL stop_G5x2)) (BL stop_G5x3))) (BN (BN (BN (BL stop_G5x4) (BL stop_G5x5)) (BL stop_G5x6)) (BN (BL stop_G5x7) (BN (BL stop_G5x8) (BL stop_G5x9)))))
set_option maxHeartbeats 0 in theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x1 : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x2 : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x3 : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x4 : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x5 : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x6 : K true stop_T stop_t 4 stop_D4 stop_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x7 : K true stop_T stop_t 4 stop_D4 stop_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x8 : K true stop_T stop_t 4 stop_D4 stop_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x9 : K true stop_T stop_t 4 stop_D4 stop_G5x9 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LL stop_B stop_W stop_I4 stop_C5x0) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x1) (LL stop_B stop_W stop_I4 stop_C5x2)) (LL stop_B stop_W stop_I4 stop_C5x3))) (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x4) (LL stop_B stop_W stop_I4 stop_C5x5)) (LL stop_B stop_W stop_I4 stop_C5x6)) (LN (LL stop_B stop_W stop_I4 stop_C5x7) (LN (LL stop_B stop_W stop_I4 stop_C5x8) (LL stop_B stop_W stop_I4 stop_C5x9)))))
noncomputable def stop_G6x0:=[([w105,w0,w3,w1,w2,w6,w5],[27,15,2,3,5,1,6,11,8,17,23,24,7,16,10,18,83,78,75,0]),([w13,w8,w0,w3,w1,w4,w5],[32,1,3,4,24,5,27,75,15,12,6,13,78,7,34]),([w16,w8,w0,w3,w1,w2,w4],[15,3,1,2,10,5,27,32,24,12,8,75,7,25,78]),([w17,w12,w0,w3,w2,w4,w5],[6,1,7,2,3,12,8,5,26,76,4,19,14,21,82,75,0]),([w63,w0,w3,w1,w2,w6,w5],[12,3,2,15,6,1,8,11,4,5,17,78,16,18,83]),([w46,w0,w3,w1,w2,w6,w5],[12,3,2,5,6,4,1,8,11,17,78,16,18,76]),([w9,w79,w0,w3,w1,w2,w5],[12,3,2,4,6,5,1,8,11,9,16,18,78,88]),([w45,w41,w0,w3,w1,w2,w4],[12,15,26,3,13,20,76,17,79,81,7,1,77]),([w33,w48,w0,w3,w1,w2,w4],[3,6,12,2,1,8,15,5,17,75,25,80,84]),([w12,w8,w0,w3,w2,w4,w5],[24,1,15,8,3,4,27,2,5,10,75,12,7,22,81]),([w8,w0,w3,w1,w2,w4,w22],[1,3,2,15,24,5,27,32,10,12,8,75,7,13,78]),([w0,w3,w1,w2,w44,w6,w5],[1,3,2,5,6,4,12,8,78,19,16,18,77,89,116,113,0])]
noncomputable def stop_G6x1:=[([w19,w20,w0,w3,w2,w6,w5],[1,2,4,3,7,8,12,5,26,23,10,6,11,16,30,18,90,83,77]),([w7,w8,w0,w3,w1,w11,w5],[12,5,4,6,2,32,1,29,7,16,75,27,24,15,3]),([w13,w20,w0,w3,w1,w6,w5],[1,4,2,10,9,23,20,5,38,51,75,7,33,34,91,106]),([w0,w3,w26,w2,w4,w22,w5],[1,6,13,8,11,19,14,10,21,7,3,2,75]),([w45,w8,w0,w3,w1,w2,w4],[12,10,8,3,1,2,13,75,22,27,78,7,76,77,81]),([w20,w10,w0,w1,w2,w6,w5],[4,2,1,9,23,20,5,30,79,7,17,26,10,38,44,95,98]),([w10,w0,w1,w2,w4,w22,w5],[1,3,2,7,9,10,14,21,30,19,6,79,76]),([w9,w21,w0,w3,w1,w2,w5],[12,6,2,4,3,5,11,8,1,75,27,24,15,78]),([w7,w0,w3,w2,w14,w5],[84,3,2,13,1,4,20,34,6,89,11,8,9,25,14,146,18,10,77,88,108,0]),([w46,w0,w3,w1,w2,w44,w5],[12,6,2,5,3,4,1,8,78,19,16,18,75]),([w134,w0,w3,w1,w2,w4],[84,5,9,3,2,6,75,12,13,4,1,8,77])]
noncomputable def stop_G6x2:=[([w47,w10,w0,w1,w2,w4,w5],[9,2,30,7,23,21,6,3,4,80,77,10,15,54,81,83]),([w33,w10,w0,w1,w2,w4,w5],[1,19,6,8,3,9,2,4,17,7,79,30,10,82,75]),([w16,w12,w0,w3,w1,w2,w4],[15,1,23,20,7,2,9,37,76,8,5,79,148]),([w0,w3,w1,w2,w4,w212,w5],[12,3,2,9,4,6,1,8,19,75,84,14,10]),([w7,w0,w1,w2,w23,w5],[84,3,5,2,13,1,20,6,4,21,34,11,25,10,288,9,17,7,88,76,0])]
noncomputable def stop_G6x3:=[([w9,w0,w3,w1,w86,w2,w5],[1,3,2,4,6,5,12,8,11,9,16,18,78,0]),([w19,w20,w7,w0,w3,w2,w5],[7,1,2,3,4,8,12,5,13,6,10,16,18,92]),([w21,w0,w3,w1,w2,w4,w5],[1,3,2,5,6,4,78,27,75,8,81,85,80,82]),([w160,w0,w3,w1,w2,w4,w5],[12,3,2,11,9,4,6,25,8,15,1,16,14,18,78,82]),([w154,w0,w3,w1,w2,w4,w5],[1,3,2,9,7,25,10,21,14,88,6,16,82]),([w12,w0,w3,w2,w15,w6,w5],[12,2,3,9,4,7,10,19,26,75,22,30,14,37,77,76,0]),([w7,w0,w3,w2,w28,w5,w18],[12,8,3,4,1,2,13,22,14,21,10,9,11,78,25,16,49,15,76,77]),([w25,w0,w3,w1,w2,w90,w4],[14,10,2,3,5,1,11,4,8,15,13,18,28,16,27,6,76,82])]
noncomputable def stop_G6x4:=[([w10,w8,w0,w1,w2,w4,w5],[27,6,4,2,3,5,1,32,24,15,75,95,7]),([w8,w0,w3,w27,w2,w4,w5],[1,3,8,4,6,14,15,2,27,13,9,7,28,11,36,16,18,81,77,83]),([w10,w25,w0,w1,w2,w4,w5],[14,3,2,10,1,21,17,7,5,19,4,47,9,6,30,76]),([w16,w10,w0,w1,w2,w4,w5],[19,10,21,3,7,1,2,9,79,30,12,28,82,75,0]),([w9,w0,w3,w27,w2,w4,w5],[1,3,2,4,6,14,8,15,9,13,7,11,31,19,16,18]),([w17,w7,w0,w3,w1,w2,w15],[12,3,2,6,5,1,8,7,13,15,16,39,88,0]),([w21,w8,w0,w3,w1,w2,w5],[1,3,2,4,24,27,32,15,5,75,16,18,78]),([w0,w3,w1,w66,w2,w6,w5],[1,5,2,23,11,9,20,4,8,6,17,83,22,10,75]),([w0,w3,w1,w2,w4,w210,w5],[13,1,6,8,4,26,9,20,11,2,62,10,19,14,18,17,80,85,86,87]),([w17,w64,w0,w3,w1,w2,w4],[12,6,3,8,1,2,15,25,5,17,40,16,78,80,82])]
noncomputable def stop_G6x5:=[([w0,w31,w1,w11,w4,w5],[76,7,13,1,4,5,9,12,126,17,3]),([w0,w3,w4,w14,w70,w5],[76,14,13,11,4,1,9,29,2,6,8,30,43,19,63,39,221,87,77,0]),([w135,w12,w0,w3,w4,w5],[76,79,7,5,1,6,12,8,2,15,29,26,87,81]),([w33,w13,w0,w3,w1,w4,w5],[2,34,1,6,3,14,9,4,79,76,19,10,78]),([w0,w3,w11,w4,w14,w5],[76,13,1,11,2,9,29,77,12,8,188,6,87,0]),([w19,w0,w3,w2,w50,w4,w5],[12,2,6,9,3,77,1,22,76,10,24,29,81,0]),([w16,w13,w0,w3,w1,w4,w5],[2,9,1,10,3,14,7,19,75,8,28,82,76,0]),([w38,w7,w0,w3,w1,w11,w5],[14,25,21,6,2,1,22,43,16,17,7,4,3,15,77,76,75,0]),([w7,w0,w3,w1,w2,w37,w28],[1,8,13,4,5,12,3,2,22,75,11,6,7,79,77,81]),([w10,w0,w1,w11,w4,w5],[79,5,17,23,9,1,4,6,2,7,30,29,21,12,81,3,98,77,0]),([w20,w0,w3,w1,w2,w22,w6],[1,2,9,23,15,20,26,10,7,6,75,11,13,5,30,78,112,76,77]),([w17,w9,w7,w3,w1,w2,w5],[12,3,2,6,5,1,8,7,9,4,40,36,11,19,16,14,10,21,75,78])]
noncomputable def stop_G6x6:=[([w0,w3,w2,w6,w28,w5,w18],[1,2,10,9,26,14,21,4,3,13,50,19,24,16,30,52,49,15,77,83,88]),([w0,w31,w1,w2,w4,w216,w5],[9,8,4,5,13,3,6,2,1,58,17,18,11,79,78]),([w16,w0,w3,w1,w2,w15,w6],[1,10,2,19,9,3,7,14,75,4,25,17,80,153,77,244,0]),([w7,w0,w3,w1,w58,w2,w5],[12,8,4,5,13,20,22,1,2,10,21,77,81,75,0]),([w9,w0,w3,w2,w4,w14,w5],[12,2,3,4,6,1,8,9,37,19,16,14,18,11,10,78,88,77]),([w0,w3,w27,w123,w4,w5],[76,7,14,13,4,1,9,15,29,2,6,11,8,198,19,87,0]),([w0,w3,w2,w6,w14,w5],[1,2,3,4,9,30,6,20,88,8,19,141,230,77,84,14,18,10,83,105,0]),([w46,w0,w3,w1,w11,w4,w5],[12,11,5,4,29,2,1,6,8,76,19,3,79,77,0]),([w82,w0,w3,w2,w4,w14,w5],[20,11,4,1,13,3,83,29,6,25,14,37,5,81,77,84,80,0])]
noncomputable def stop_G6x7:=[([w17,w13,w0,w3,w1,w4,w5],[8,1,3,7,6,12,2,5,33,76,4,19,14,10,75,82,0]),([w33,w12,w0,w3,w2,w4,w5],[3,22,1,8,14,2,9,4,79,78,19,76,82]),([w16,w0,w3,w1,w2,w4,w22],[9,1,10,21,3,14,2,7,19,75,28,80,82]),([w0,w110,w3,w1,w11,w4,w5],[12,11,4,5,29,2,1,6,8,7,76,3]),([w61,w0,w3,w1,w2,w4,w37],[1,4,3,6,5,12,75,13,81,11,83,89])]
noncomputable def stop_G6x8:=[([w21,w3,w1,w2,w4,w5],[75,4,14,10,9,27,24,32,15,78,3,20,5,121,93,85,82]),([w8,w0,w3,w1,w87,w4,w5],[1,3,32,15,24,4,14,13,75,27,6,7,36,78]),([w17,w0,w3,w1,w2,w15,w6],[1,3,2,6,5,12,8,7,11,30,9,15,16,39,17,89,76,0]),([w12,w10,w0,w1,w2,w4,w5],[9,30,4,1,2,7,23,5,79,8,81,133,75]),([w9,w7,w0,w3,w1,w11,w5],[12,4,5,6,2,8,1,29,16,13,3,75,0]),([w25,w0,w3,w1,w2,w50,w4],[14,6,8,35,13,9,5,76,1,10,45,2,84,77,83]),([w48,w0,w3,w1,w2,w51,w5],[12,6,2,5,3,15,11,1,8,10,17,75,25,78,76]),([w129,w0,w3,w1,w2,w4,w5],[12,3,2,4,6,5,1,8,9,78,16,18,75])]
noncomputable def stop_G6x9:=[([w8,w0,w3,w1,w2,w51,w5],[1,24,2,5,3,11,15,27,32,10,21,17,75,7,78]),([w16,w12,w0,w3,w2,w4,w5],[3,9,1,7,2,14,21,6,19,82,75,28,76,0]),([w169,w0,w3,w1,w2,w4,w5],[12,3,4,8,1,10,2,5,75,22,78,81,82]),([w82,w0,w3,w1,w2,w4,w5],[20,11,4,1,5,3,13,83,29,50,81,85,78]),([w10,w8,w1,w2,w4,w5],[95,27,24,5,2,75,4,9,3,23,22,14,10,103,7]),([w0,w3,w1,w2,w4,w209,w5],[13,1,3,8,4,19,15,6,14,2,27,16,18,81,82,80,85,86]),([w0,w3,w1,w2,w4,w213,w5],[13,1,3,8,7,5,6,2,19,12,89,16,14,10,21,82]),([w16,w20,w0,w3,w1,w2,w6],[1,2,15,6,9,23,20,37,10,7,75,5,17,25,44,51,78,76,77]),([w9,w65,w3,w1,w2,w4,w5],[1,9,3,4,2,10,5,21,12,84,7,16,29]),([w0,w3,w27,w11,w4,w5],[76,7,13,1,2,9,63,12,77,8,11,6,196,87])]
noncomputable def stop_G6x10:=[([w19,w10,w0,w1,w2,w4,w5],[12,2,17,4,5,8,7,1,3,15,29,23,6,9,41,30,18,83]),([w17,w10,w0,w1,w2,w4,w5],[12,3,2,7,6,8,1,5,30,9,4,19,42,10,21,82,75,76,0]),([w10,w0,w1,w2,w15,w6,w5],[3,2,1,9,4,7,6,19,30,75,11,14,10,38,17,95,0]),([w0,w3,w1,w2,w15,w51],[79,3,9,5,11,12,35,2,77,19,1,6,8,88,14,78,76,75]),([w12,w0,w3,w11,w4,w5],[79,76,7,5,1,4,12,2,6,8,26,85,87]),([w20,w12,w0,w3,w2,w6,w5],[1,4,9,20,5,23,26,75,7,10,22,30,37,83,85,0]),([w0,w3,w26,w2,w15,w6,w5],[12,2,3,9,4,7,19,11,10,75,13,14,17,76,77,0]),([w0,w3,w1,w58,w2,w6,w5],[12,5,2,23,11,9,20,30,4,79,10,13,7,83,77]),([w9,w34,w3,w1,w2,w4,w5],[1,6,2,4,9,20,15,24,8,19,22,7,3,14,10,18,84,75]),([w46,w7,w3,w1,w2,w5],[84,3,5,2,13,12,6,4,21,1,11,20,22,7,19,289,10,9,14,88,0]),([w0,w3,w196,w27,w2,w4,w5],[13,1,4,2,9,62,11,6,83,14,10,19,7,75,81,77,80]),([w109,w0,w3,w1,w2,w15,w4],[14,2,3,4,13,15,6,1,5,75,8,35,77])]
noncomputable def stop_G6x11:=[([w19,w0,w3,w68,w2,w4,w5],[1,2,4,3,12,8,5,6,24,22,9,29,15,13,16,7,18]),([w8,w0,w3,w1,w11,w6,w5],[1,4,6,2,5,27,11,7,29,8,16,17,26,24,15,13,3,75,0]),([w8,w0,w31,w1,w2,w4,w5],[27,3,2,15,24,4,32,1,11,5,9,7,13,28,6,8,18,78,75]),([w0,w1,w2,w6,w23,w5],[3,2,1,5,23,11,6,4,20,21,17,9,152,10,84,76,115,88,0]),([w9,w0,w31,w1,w2,w4,w5],[12,3,2,4,6,5,8,79,13,7,11,9,31,18]),([w7,w0,w3,w1,w2,w4,w37],[1,3,4,6,5,8,12,2,75,11,13]),([w161,w0,w3,w1,w2,w4,w5],[20,13,8,11,4,1,24,10,22,21,15,2,28,25,14,75,78]),([w107,w0,w3,w1,w2,w4,w5],[1,13,3,15,6,2,12,5,75,78,10,81]),([w9,w0,w1,w2,w4,w215,w5],[6,2,12,4,3,5,8,1,13,79,11,31,88]),([w9,w0,w1,w2,w4,w23,w5],[6,2,12,4,3,5,8,1,78,79,88]),([w7,w63,w0,w3,w1,w2,w5],[1,3,5,6,2,4,12,8,23,16,18,78,0])]
noncomputable def stop_G6x12:=[([w7,w0,w3,w1,w66,w2,w5],[12,5,8,4,1,6,2,11,22,20,81,55,13,10,18,75,78]),([w13,w0,w3,w1,w15,w6,w5],[1,3,2,4,9,7,6,19,38,75,11,34,58,14,10,33,0]),([w99,w0,w3,w1,w2,w6,w5],[1,3,2,4,19,7,33,6,9,17,75,14,37,10,78,88,0]),([w140,w10,w0,w1,w2,w4,w5],[9,17,4,2,23,7,15,3,79,5,30,8,85,103,81,83]),([w149,w10,w0,w1,w2,w4,w5],[9,3,2,10,17,19,21,7,1,5,79,30,82,76]),([w0,w3,w114,w1,w2,w6,w5],[12,6,5,2,23,7,9,11,4,20,17,79,1,10,33,78,0]),([w0,w1,w4,w23,w94,w5],[76,84,3,5,11,4,10,9,13,16,2,8,75,87,0])]
noncomputable def stop_G6x13:=[([w0,w3,w1,w11,w4,w22],[76,79,7,5,12,13,4,1,29,6,2,8,11,3]),([w46,w7,w0,w3,w1,w2,w5],[12,3,2,4,6,5,1,8,16,18,88,78]),([w95,w10,w0,w1,w2,w4,w5],[9,3,21,7,6,2,30,19,14,5,79,10,80,260,115,0]),([w8,w0,w3,w11,w4,w5,w18],[1,2,6,4,16,10,24,13,27,11,25,9,7,28,14,17,15,76,91,77]),([w9,w0,w3,w2,w4,w218,w5],[1,6,4,2,3,14,8,35,9,13,11,31,19,16,18,10,88]),([w9,w0,w3,w11,w4,w5,w18],[1,2,10,14,6,4,29,11,9,13,7,31,19,16,17,15,76,77]),([w0,w3,w1,w11,w4,w92,w5],[1,11,4,29,2,14,6,8,7,15,76,19,3,77]),([w0,w3,w2,w4,w59,w5,w18],[1,22,20,4,3,7,10,83,19,24,14,6,15,76,0]),([w146,w0,w31,w1,w2,w4,w5],[13,3,8,4,24,5,2,9,12,17,11,16,67,6,18,120,277,75,76]),([w0,w1,w11,w4,w23,w5],[76,17,13,1,4,5,9,12,189,11,3,0])]
noncomputable def stop_G6x14:=[([w102,w10,w0,w1,w4,w5],[79,10,4,3,5,17,9,7,8,16,19,30,2,21,165,87,122,0]),([w0,w3,w1,w2,w4,w125,w5],[13,1,8,4,20,19,10,11,21,7,2,14,52,49,85,80,0]),([w0,w3,w1,w67,w4,w5],[76,7,1,4,12,8,5,9,22,3,10,2,26,150,79,82,0]),([w7,w41,w0,w3,w1,w2,w5],[12,5,3,2,4,24,32,1,20,75,18]),([w7,w48,w0,w3,w1,w2,w5],[12,6,8,5,3,15,1,2,75,16,10,21]),([w0,w3,w58,w11,w4,w5],[79,76,12,13,11,1,29,2,10,77,6,0]),([w20,w41,w0,w3,w2,w4,w5],[15,20,1,24,3,13,5,75,4,81,11,78,76]),([w73,w0,w42,w3,w1,w4,w5],[1,6,4,26,7,2,23,5,83,12,10,29,81,76,79,0])]
noncomputable def stop_G6x15:=[([w65,w3,w1,w2,w4,w6,w5],[3,4,1,2,9,10,13,5,21,12,22,16,29,11,78,83,79,82,0]),([w13,w0,w3,w1,w4,w22],[79,76,7,3,5,1,4,12,8,2,6,38]),([w0,w3,w2,w4,w6,w14,w5],[12,2,3,4,6,1,8,9,35,84,19,16,14,18,11,10,81,77,83,80,0]),([w7,w0,w3,w11,w4,w5,w18],[12,2,10,6,4,1,29,13,7,16,9,11,31,25,14,43,15,76,77]),([w7,w0,w3,w1,w2,w37],[12,6,8,5,3,30,13,7,1,2,20,89,79,108,290,39,78])]
noncomputable def stop_G6x16:=[([w0,w3,w1,w2,w50,w6,w5],[1,6,8,4,23,7,11,9,20,10,2,72,14,18,26,78,79,83,88,82,0]),([w0,w3,w1,w6,w93,w5],[79,3,9,12,4,11,23,2,39,10,30,33,20,14,7,1,78,0]),([w130,w0,w31,w1,w2,w4,w5],[13,3,2,4,5,6,9,8,1,117,76,17,11,67,18,118,102,75,0]),([w0,w3,w1,w2,w4,w214,w5],[12,6,8,4,7,1,2,11,9,20,10,53,19,14,24,18,75,84,81,82]),([w75,w0,w3,w1,w4,w5],[76,14,13,4,11,39,8,1,9,2,3,10,217,86,0])]
noncomputable def stop_G6x17:=[([w8,w0,w3,w1,w2,w59,w5],[1,3,4,2,24,5,11,27,75,7,22,20,26,33,76,0]),([w8,w0,w3,w1,w2,w126,w5],[1,3,2,15,24,11,5,27,8,75,7,13,12,6,10,89,78]),([w12,w7,w0,w3,w2,w4,w5],[3,12,5,6,4,8,1,2,75,26,22]),([w0,w3,w11,w4,w6,w5,w18],[1,2,10,14,4,29,6,9,7,28,13,19,16,11,43,76,15,144,91,77,0]),([w41,w0,w3,w1,w2,w6,w5],[20,3,2,5,1,4,24,11,8,17,75,7,13,83,0]),([w48,w0,w3,w1,w2,w6,w5],[12,3,2,15,6,5,1,8,11,17,75,10,89,76]),([w9,w0,w3,w1,w2,w44,w5],[12,6,2,5,3,4,1,8,11,7,16,18,78,75]),([w17,w0,w3,w2,w4,w14],[12,6,3,2,11,35,19,1,8,76,25,266,77,16,78,101,264,0]),([w34,w0,w3,w27,w2,w4,w5],[1,11,2,13,6,77,26,12,83,7,10,114,81,80,0])]
noncomputable def stop_G6x18:=[([w10,w7,w0,w1,w2,w4,w5],[1,6,4,3,5,8,2,95,75,17]),([w10,w40,w0,w1,w2,w4,w5],[1,3,2,7,10,17,4,8,12,19,5,6,9,42,18,15,259,168,76,82,98,75,103,0]),([w12,w10,w0,w2,w4,w5],[79,3,9,30,5,7,23,2,4,1,10,14,8,133,81,75]),([w16,w13,w0,w3,w1,w4],[79,5,9,10,7,3,2,4,1,23,20,51,14,8,82,0]),([w74,w0,w3,w2,w4,w5],[76,7,1,3,22,12,77,9,17,81,86,93,78,83]),([w74,w0,w56,w3,w2,w4,w5],[1,2,7,4,3,6,9,77,12,8,28,76,26,16,15,212,81,0]),([w0,w178,w3,w1,w2,w4,w5],[13,1,3,15,2,10,14,75,5,78,81]),([w10,w0,w1,w2,w15,w4,w5],[1,3,2,9,10,19,79,95,4,7,76,82,98,103,0]),([w34,w3,w1,w2,w4,w6,w5],[9,6,20,2,4,13,7,1,19,10,3,14,24,8,83,18,11,15,79,78,82,0]),([w0,w177,w3,w1,w2,w4,w5],[13,1,8,7,4,5,20,29,10,11,21,22,2]),([w48,w0,w3,w1,w11,w4,w5],[12,11,5,43,29,2,1,6,8,75,7,25,3,17,76])]
noncomputable def stop_G6x19:=[([w8,w0,w3,w26,w2,w6,w5],[1,2,4,24,3,27,5,11,7,8,17,75,15,13,26,33,0]),([w12,w0,w3,w2,w4,w5,w32],[6,1,2,26,3,14,7,8,4,76,19,18,5,77]),([w0,w31,w1,w2,w4,w6,w5],[1,3,2,4,6,5,12,8,28,9,7,13,76,18,11,120,75,117,118,102]),([w7,w107,w0,w3,w1,w2,w5],[1,3,2,5,6,12,8,13,25,84,16,10,21,75]),([w0,w180,w3,w1,w2,w4,w5],[12,3,4,6,5,8,1,2,75,22,78])]
noncomputable def stop_G6x20:=[([w10,w0,w1,w2,w4,w22],[79,3,9,30,5,7,23,2,4,1,10,14,8,76,258]),([w60,w0,w42,w3,w1,w2,w4],[1,6,8,26,5,23,7,20,2,84,41,83,76,171,178,77,0]),([w16,w8,w0,w3,w1,w2,w6],[3,1,2,15,24,5,27,33,8,17,75,10,11,7,25,37,0]),([w7,w0,w3,w1,w2,w51,w5],[1,3,8,15,10,14,2,5,7,21,75,25,80,84]),([w45,w61,w0,w3,w1,w2,w4],[12,10,7,3,1,26,76,13,79,81,82]),([w13,w7,w0,w3,w1,w4,w5],[2,1,3,4,6,5,12,75,78,33,34]),([w0,w3,w26,w2,w4,w22],[79,13,3,4,12,10,2,5,11,19,1,21,7,20,14,112]),([w9,w7,w3,w1,w2,w5,w32],[1,3,2,6,14,8,15,4,19,11,40,13,16,18,5]),([w7,w0,w3,w1,w87,w4,w5],[1,6,2,39,3,4,14,75,13,78,11]),([w45,w7,w0,w3,w1,w2,w28],[1,8,13,12,3,2,22,15,75,17,10,76,77,78,89,79]),([w25,w0,w3,w11,w4,w18],[76,14,7,13,1,2,10,11,9,5,6,43,276,4,15,77]),([w17,w0,w3,w1,w2,w4,w92],[12,3,6,2,1,8,11,7,80,15,16,84])]
noncomputable def stop_G6x21:=[([w16,w7,w0,w3,w1,w2,w4],[5,12,3,6,4,8,1,2,75,17,25]),([w16,w10,w0,w1,w2,w4],[79,5,9,10,7,3,1,4,21,20,23,2,44,82,139,0]),([w99,w0,w3,w1,w2,w4,w5],[1,3,2,9,4,6,19,75,14,8,78,10,81,93,85,0]),([w100,w7,w0,w3,w1,w2,w5],[12,6,8,5,3,4,2,1,7,75,17,78]),([w7,w0,w3,w1,w2,w14,w5],[1,8,4,20,11,13,22,2,81,108,9,25,14,18,146,78,77,104,0]),([w17,w0,w3,w27,w2,w4],[12,6,3,2,11,15,19,1,8,76,36,4,268,7,16,77,267,0]),([w10,w0,w1,w2,w4,w5,w18],[1,23,8,7,30,9,21,10,2,4,83,49,3,15,82,75,0]),([w0,w190,w31,w1,w2,w4,w5],[13,8,4,5,9,6,3,2,12,17,16,58,11,18,75,76,102]),([w41,w0,w3,w1,w2,w4,w37],[20,11,4,1,5,3,13,83,75,81,77,89]),([w53,w0,w56,w1,w2,w4,w5],[6,2,7,4,1,3,17,8,140,15,16,9,5,93,134,0])]
noncomputable def stop_G6x22:=[([w21,w0,w3,w1,w2,w5],[27,17,24,32,15,31,3,5,20,2,28,121,4,1,57,40,14,10,21,162,81,80,78,0]),([w8,w0,w3,w1,w2,w4,w37],[1,3,4,8,5,6,27,2,75,12,13,77,81,89]),([w10,w7,w1,w2,w4,w5],[95,1,3,5,2,75,4,10,9,23,22,14,252,28]),([w0,w1,w2,w4,w6,w23,w5],[3,2,12,4,6,5,8,1,84,79,76,11,142,152,155,0]),([w7,w0,w31,w1,w2,w4,w5],[1,6,8,5,3,4,2,13,7,9,78,11,60,31,18,75]),([w45,w7,w0,w3,w1,w2,w4],[1,10,8,3,12,2,13,75,22,84,26,82,76]),([w101,w7,w0,w3,w1,w2,w5],[20,10,2,4,1,5,21,22,13,75,26,81,77]),([w158,w0,w3,w1,w2,w4],[1,5,6,3,2,11,48,12,8,76,17,47,7,278,77,16,78]),([w8,w0,w3,w1,w2,w22,w6],[1,3,2,15,24,5,27,11,38,8,75,7,13,10,17,0]),([w13,w12,w0,w3,w4,w5],[79,76,7,3,5,1,4,12,8,2,6,38]),([w80,w0,w3,w1,w2,w4,w5],[1,7,4,2,6,13,83,14,11,10,85,25,81,93,78,80,0])]
noncomputable def stop_G6x23:=[([w13,w0,w3,w1,w4,w5,w32],[8,1,3,33,10,14,2,38,7,76,6,19,5,82]),([w0,w3,w1,w67,w4,w6,w5],[12,4,3,2,10,5,1,8,28,7,22,9,18,26,76,106,79,150,0]),([w7,w21,w0,w3,w1,w2,w5],[1,3,2,5,24,15,27,32,75,16,10,18,78]),([w12,w0,w3,w2,w4,w22],[76,79,7,3,5,12,10,1,22,4,2,8,26]),([w7,w0,w3,w1,w11,w15,w5],[12,2,6,13,7,4,21,1,16,77,76,22,25,14,3,75,108,104,0]),([w41,w0,w3,w2,w4,w5,w18],[1,11,20,4,3,10,13,83,6,50,25,14,17,15,75,85,80]),([w79,w0,w3,w1,w11,w4,w5],[1,13,4,5,9,7,76,12,91,3]),([w144,w0,w3,w1,w4,w5],[76,7,14,2,13,4,1,39,3,10,11,195,19,77,78,86,0]),([w0,w3,w117,w11,w4,w5],[76,13,1,11,2,9,77,12,63,10,7,6,282]),([w132,w0,w3,w27,w2,w4,w5],[22,1,4,20,15,19,3,83,7,13,14,81,75,78])]
noncomputable def stop_G6x24:=[([w0,w3,w1,w2,w90,w6,w5],[1,3,2,4,7,28,11,24,19,38,8,16,27,14,10,18,17,75,78,82]),([w7,w0,w3,w27,w2,w4,w5],[12,3,8,4,10,1,2,13,7,9,11,31,36,16,14,18,15,77,80,75]),([w13,w10,w0,w1,w4,w5],[79,3,4,9,38,7,5,1,23,8,10,14,2,21,83,0]),([w7,w0,w3,w1,w93,w5],[84,3,2,39,4,1,13,20,6,7,11,33,22,25,14,10,75,83,104,0]),([w0,w3,w27,w2,w4,w6,w5],[1,3,2,4,6,14,8,15,9,28,7,13,19,16,18,11,77,114,81,83,80,0]),([w7,w0,w3,w1,w2,w124,w5],[1,6,8,5,3,4,12,2,13,75,11]),([w7,w0,w3,w1,w69,w2,w5],[1,5,8,4,20,11,13,22,2,24,32,9,81,18,78,240]),([w13,w0,w3,w26,w4,w5],[79,3,9,33,5,4,8,10,1,7,14,19,106,2,75,77,0]),([w64,w0,w3,w1,w11,w4,w5],[1,13,4,9,15,14,6,2,24,76,25,3,78])]
noncomputable def stop_G6x25:=[([w72,w7,w0,w3,w1,w2,w5],[12,6,2,4,3,5,8,1,22,75,26]),([w0,w3,w1,w11,w15,w6,w5],[12,29,2,9,4,7,11,19,30,16,21,6,13,14,3,17,79,105,77,0]),([w0,w3,w1,w2,w6,w14,w5],[1,8,4,23,11,20,30,9,7,2,50,14,71,18,78,105,141,83,75,77,0]),([w7,w0,w174,w3,w1,w2,w5],[1,3,2,5,4,20,24,32,13,22,18,75]),([w39,w0,w1,w2,w4,w5],[9,3,2,26,5,6,4,7,21,23,136,84,98,75,10,80,82,93,78,0]),([w103,w0,w56,w3,w1,w4,w5],[1,3,7,4,2,6,9,210,12,15,16,28,76,79,87,78,0]),([w21,w0,w3,w1,w2,w6,w5],[1,3,15,2,24,5,27,75,121,4,78,162,0]),([w7,w0,w3,w1,w2,w4,w22],[12,6,8,5,3,4,1,2,75,11,13])]
noncomputable def stop_G6x26:=[([w0,w3,w1,w68,w2,w6,w5],[1,6,8,4,9,7,11,5,20,17,53,28,2,13,27,24,10,32,26,15,33,18,81]),([w34,w25,w0,w3,w1,w2,w4],[1,11,6,5,14,76,7,10,13,45,26,82,81,83]),([w0,w31,w1,w204,w4,w5],[76,7,13,4,5,9,3,17,10,16,2,8,79,102,143]),([w34,w0,w3,w1,w121,w4,w5],[1,6,11,4,13,26,83,14,10,7,29,36,81,79,76,137,0]),([w97,w0,w1,w2,w4,w23,w5],[3,2,11,4,6,5,8,1,9,84,12,18,17,115,0]),([w80,w0,w3,w2,w4,w14,w5],[1,11,4,2,13,6,37,14,83,10,3,25,81,84,77,80,0]),([w10,w8,w0,w1,w2,w6,w5],[6,4,2,27,7,3,5,1,17,38,8,75,11,24,15,95,0]),([w12,w0,w42,w3,w2,w4,w5],[1,26,4,7,23,10,83,6,12,5,81,85,76,79,0]),([w0,w57,w1,w2,w4,w5],[126,66,26,7,4,2,5,13,3,6,21,59,82,75,10,93,78,80,0])]
noncomputable def stop_G6x27:=[([w20,w10,w0,w1,w2,w4,w5],[1,9,8,4,23,15,2,10,79,95,7,81,75,77]),([w10,w0,w26,w2,w4,w5],[79,3,9,17,5,4,1,10,20,23,2,21,7,98,77,0]),([w16,w12,w0,w3,w2,w4],[79,3,5,9,7,1,23,21,20,37,2,15,6,82,14,76,148,0]),([w39,w0,w42,w1,w2,w4,w5],[4,6,8,26,7,1,5,23,2,83,41,3,18,84,136,0]),([w20,w39,w0,w1,w2,w4,w5],[1,23,2,15,84,6,9,10,3,7,8,26,56,18,81,75,77]),([w34,w0,w57,w1,w2,w4,w5],[6,2,11,4,13,26,1,8,7,10,9,3,5,46,36,83,18,126,93,82,0]),([w0,w1,w2,w4,w23,w217,w5],[3,2,4,17,6,5,8,11,9,29,12,84,16,18,1,80,155])]
noncomputable def stop_G6x28:=[([w150,w0,w1,w2,w4,w5],[76,17,12,4,9,3,22,6,5,7,81,75,93]),([w96,w7,w0,w3,w1,w2,w5],[12,2,5,4,8,1,3,24,13,75,6,7,89,0]),([w19,w0,w42,w3,w2,w4,w5],[12,2,26,4,7,1,5,29,6,10,3,83,23,90,81,77]),([w0,w3,w1,w2,w6,w37],[79,3,9,5,11,12,23,2,4,30,6,20,88,1,8,13,17,89,105,83]),([w53,w0,w1,w2,w4,w5],[140,2,9,17,3,6,7,5,4,8,134,84,75,0]),([w165,w0,w3,w1,w2,w4,w5],[20,5,1,4,3,10,13,83,23,29,81,85,75]),([w152,w0,w3,w1,w2,w4,w5],[1,7,4,2,6,13,5,83,12,85,11,10,81,93,75,80,0])]
noncomputable def stop_G6x29:=[([w12,w8,w0,w3,w2,w6,w5],[1,2,4,24,3,27,5,26,7,8,38,75,11,15,22,37,0]),([w145,w10,w0,w1,w2,w4,w5],[3,8,4,45,6,2,12,9,29,7,19,13,16,27,5,28,99]),([w25,w0,w56,w3,w1,w2,w4],[14,10,2,7,3,1,45,8,4,5,82,18,15,28,9,16,6,76]),([w10,w0,w1,w35,w2,w4,w5],[1,2,4,5,7,12,8,6,17,16,53,9,23,3,10,24,18,81]),([w19,w34,w0,w3,w2,w4,w5],[12,2,11,7,3,1,77,6,29,76,10,26,81]),([w0,w3,w1,w69,w2,w6,w5],[1,8,4,9,11,5,20,24,7,17,53,2,83,18,75,78,239]),([w13,w8,w0,w3,w1,w6,w5],[1,3,4,2,24,27,5,33,38,7,75,11,15,34,78,0]),([w10,w0,w1,w2,w4,w5,w32],[1,3,2,17,10,12,8,4,30,7,6,47,19,9,18,5,76,82]),([w64,w0,w3,w1,w2,w6,w5],[1,3,15,2,7,6,9,33,40,8,17,14,11,16,10,18,78,76]),([w0,w111,w42,w3,w1,w2,w4],[1,26,6,5,23,7,76,12,177,83,3,176,82,0])]
noncomputable def stop_D6:=(BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BN (BL stop_G6x2) (BL stop_G6x3)) (BL stop_G6x4))) (BN (BL stop_G6x5) (BL stop_G6x6))) (BN (BN (BN (BN (BL stop_G6x7) (BL stop_G6x8)) (BL stop_G6x9)) (BN (BL stop_G6x10) (BL stop_G6x11))) (BN (BL stop_G6x12) (BL stop_G6x13)))) (BN (BN (BN (BN (BN (BL stop_G6x14) (BL stop_G6x15)) (BN (BL stop_G6x16) (BL stop_G6x17))) (BN (BL stop_G6x18) (BL stop_G6x19))) (BN (BL stop_G6x20) (BN (BL stop_G6x21) (BL stop_G6x22)))) (BN (BN (BL stop_G6x23) (BL stop_G6x24)) (BN (BN (BL stop_G6x25) (BL stop_G6x26)) (BN (BN (BL stop_G6x27) (BL stop_G6x28)) (BL stop_G6x29))))))
set_option maxHeartbeats 0 in theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x1 : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x2 : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x3 : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x4 : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x5 : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x6 : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x7 : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x8 : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x9 : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x10 : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x11 : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x12 : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x13 : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x14 : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x15 : K true stop_T stop_t 5 stop_D5 stop_G6x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x16 : K true stop_T stop_t 5 stop_D5 stop_G6x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x17 : K true stop_T stop_t 5 stop_D5 stop_G6x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x18 : K true stop_T stop_t 5 stop_D5 stop_G6x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x19 : K true stop_T stop_t 5 stop_D5 stop_G6x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x20 : K true stop_T stop_t 5 stop_D5 stop_G6x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x21 : K true stop_T stop_t 5 stop_D5 stop_G6x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x22 : K true stop_T stop_t 5 stop_D5 stop_G6x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x23 : K true stop_T stop_t 5 stop_D5 stop_G6x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x24 : K true stop_T stop_t 5 stop_D5 stop_G6x24 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x25 : K true stop_T stop_t 5 stop_D5 stop_G6x25 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x26 : K true stop_T stop_t 5 stop_D5 stop_G6x26 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x27 : K true stop_T stop_t 5 stop_D5 stop_G6x27 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x28 : K true stop_T stop_t 5 stop_D5 stop_G6x28 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x29 : K true stop_T stop_t 5 stop_D5 stop_G6x29 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x2) (LL stop_B stop_W stop_I5 stop_C6x3)) (LL stop_B stop_W stop_I5 stop_C6x4))) (LN (LL stop_B stop_W stop_I5 stop_C6x5) (LL stop_B stop_W stop_I5 stop_C6x6))) (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x7) (LL stop_B stop_W stop_I5 stop_C6x8)) (LL stop_B stop_W stop_I5 stop_C6x9)) (LN (LL stop_B stop_W stop_I5 stop_C6x10) (LL stop_B stop_W stop_I5 stop_C6x11))) (LN (LL stop_B stop_W stop_I5 stop_C6x12) (LL stop_B stop_W stop_I5 stop_C6x13)))) (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x14) (LL stop_B stop_W stop_I5 stop_C6x15)) (LN (LL stop_B stop_W stop_I5 stop_C6x16) (LL stop_B stop_W stop_I5 stop_C6x17))) (LN (LL stop_B stop_W stop_I5 stop_C6x18) (LL stop_B stop_W stop_I5 stop_C6x19))) (LN (LL stop_B stop_W stop_I5 stop_C6x20) (LN (LL stop_B stop_W stop_I5 stop_C6x21) (LL stop_B stop_W stop_I5 stop_C6x22)))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x23) (LL stop_B stop_W stop_I5 stop_C6x24)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x25) (LL stop_B stop_W stop_I5 stop_C6x26)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x27) (LL stop_B stop_W stop_I5 stop_C6x28)) (LL stop_B stop_W stop_I5 stop_C6x29))))))
noncomputable def stop_G7x0:=[([w0,w3,w1,w86,w2,w4,w5],[78,1,9,3,2,5,6,4,21,13,7,83,14,19,10,231,90,16,76,75,87,82,0]),([w0,w3,w1,w69,w2,w4,w5],[76,13,1,11,4,5,9,12,24,170,94,242,83,86,78,0]),([w16,w0,w3,w1,w2,w4,w6,w5],[1,10,21,3,14,2,19,7,9,75,28,25,17,88,128,77,151,0]),([w100,w0,w3,w1,w2,w4,w5],[79,77,12,2,6,1,8,4,3,5,11,31,80,78,75,0]),([w64,w0,w3,w1,w2,w4,w5],[84,3,9,2,15,1,14,6,25,80,193,8,17,4,76,16,18,82,75,85,0]),([w8,w0,w3,w1,w35,w2,w4,w5],[1,32,4,5,20,2,6,11,24,27,15,22,26,9,7,55,13,28,3,10,8,18,96]),([w9,w0,w3,w1,w35,w2,w4,w5],[1,8,4,5,20,2,6,11,24,9,26,22,7,53,23,31,3,10,18,94]),([w0,w3,w1,w2,w44,w5],[77,13,1,2,6,113,59,116,3,8,5,4,12,7,16,84,80,0])]
noncomputable def stop_G7x1:=[([w8,w3,w1,w2,w4,w6,w5],[75,14,10,4,9,23,2,13,3,78,20,5,34,25,7,119,11,99,0]),([w47,w0,w3,w1,w2,w4,w6,w5],[14,2,9,7,23,21,3,1,4,6,88,77,10,15,28,13,16,54,11,81,149,83,0]),([w33,w0,w3,w1,w2,w4,w6,w5],[1,3,2,10,14,9,4,84,75,19,17,77,88,154,80,0]),([w9,w0,w3,w1,w66,w2,w4,w5],[12,4,2,5,1,8,6,23,11,9,26,20,75,22,31,10,85,0]),([w0,w3,w1,w2,w4,w37],[101,9,175,2,4,1,8,80,6,11,3,75,13,12,5,16,81,83,86,0]),([w9,w7,w3,w1,w2,w4,w5],[75,84,3,5,14,2,22,4,25,1,9,23,10,8,7,11,20,147,0]),([w9,w20,w0,w3,w1,w2,w4,w5],[12,2,15,23,1,6,78,75,9,10,11,20,5,92,76,81,77]),([w33,w25,w0,w3,w1,w2,w4],[77,1,2,9,7,3,14,10,17,4,8,13,5,76,80,6,274,15,18,16,75,0]),([w61,w0,w3,w1,w2,w4,w28,w5],[1,4,8,5,12,2,3,26,13,75,90,81,6,94,0]),([w101,w0,w3,w1,w2,w4,w5],[79,77,22,20,1,10,2,4,8,3,11,5,87,86,0])]
noncomputable def stop_G7x2:=[([w0,w3,w1,w11,w15,w4,w5],[76,13,1,11,4,9,2,6,12,77,8,19,190,3,101,86,91,75,0]),([w45,w0,w3,w1,w2,w4,w28],[76,12,13,79,8,2,1,3,77,26,10,85,81,80,0]),([w72,w0,w3,w1,w35,w2,w4,w5],[1,4,2,5,12,8,6,9,22,83,11,55,23,3,10,85,78]),([w20,w0,w3,w1,w2,w6,w5],[1,2,4,9,6,23,5,20,30,21,7,10,256,255,92,78,11,14,77,75,88,96,83,0]),([w7,w0,w3,w1,w2,w4,w28,w5],[1,4,2,5,12,8,3,13,22,75,84,26,7,94,0]),([w47,w7,w0,w3,w1,w2,w4,w5],[14,2,1,21,3,6,4,13,7,25,89,77,10,15,9,11,31,16,54]),([w38,w7,w0,w3,w1,w2,w4,w5],[14,10,2,3,21,1,25,13,75,78,7,11,76,77,0])]
noncomputable def stop_G7x3:=[([w79,w0,w3,w1,w2,w4,w5],[84,3,9,5,2,1,6,4,12,80,280,13,8,7,76,16,18,82,75,85,0]),([w0,w3,w1,w68,w2,w4,w5],[78,9,27,24,32,15,13,5,20,10,11,83,2,172,21,19,94,1,14,17,75,87,82,76,0]),([w0,w3,w1,w2,w4,w22,w6,w5],[12,3,2,10,21,7,9,19,14,75,28,13,11,76,88,131,130,82,0]),([w0,w3,w1,w116,w2,w4,w5],[76,7,13,12,4,5,1,9,3,29,81,90,26,234,83,87,86,78,80,82]),([w7,w0,w176,w3,w1,w2,w4,w5],[1,3,2,10,14,21,5,13,7,25,78,9,11,31,16,6,82,89]),([w0,w3,w1,w2,w4,w124,w5],[79,13,4,12,6,2,5,1,3,8,80,17,76,78,82,75,194,85,0])]
noncomputable def stop_G7x4:=[([w0,w3,w1,w2,w90,w4,w5],[84,77,19,20,2,24,1,34,3,11,4,8,27,75,38,68,87,80,82,86,0]),([w8,w0,w3,w1,w2,w4,w5,w32],[1,24,2,3,11,4,27,32,15,17,25,19,7,40,48,13,16,14,6,8,18,5,0]),([w9,w0,w3,w1,w2,w4,w5,w32],[1,6,2,3,14,8,4,15,11,19,17,25,7,47,9,16,18,5,0]),([w0,w3,w1,w4,w93,w5],[219,9,3,86,11,4,39,80,13,14,6,1,2,83,8,218,84,75,0]),([w8,w0,w3,w1,w2,w4,w5,w223],[27,24,32,15,3,11,13,1,2,17,25,10,21,19,78,7,28,16,14,80]),([w40,w8,w0,w3,w1,w2,w4,w5],[1,3,2,17,4,13,11,6,27,32,25,5,9,7,28,36,16,14,10,8,18,76,77,125,94,100,0]),([w7,w25,w0,w3,w1,w2,w4,w5],[12,8,3,10,7,5,1,2,14,21,13,89,9,11,25,4,31,48,16,6,77,0]),([w0,w3,w1,w11,w4,w6,w5],[79,12,5,4,23,7,9,2,6,16,21,92,1,29,28,13,14,3,11,77,90,161,91,86,76,0]),([w7,w0,w3,w1,w2,w15,w5],[84,3,2,1,13,7,4,20,6,11,34,89,8,287,9,25,14,10,18,15,77,88,76,108,0])]
noncomputable def stop_G7x5:=[([w0,w3,w1,w2,w4,w51,w5],[79,77,12,2,10,3,25,1,8,9,14,5,15,80,78,75,87,86,0]),([w19,w7,w0,w3,w1,w2,w4,w5],[1,2,4,5,20,8,3,7,12,15,22,92,13,6,11,46,31,29,18,78,81,0]),([w12,w0,w3,w1,w2,w4,w6,w5],[1,4,2,20,5,9,7,23,79,92,28,22,111,8,26,76,97,0]),([w9,w7,w0,w3,w1,w2,w4,w5],[12,6,2,4,3,5,8,1,75,7,11,78,0]),([w9,w40,w0,w3,w1,w2,w4,w5],[1,2,3,10,14,8,4,11,17,9,13,7,19,5,6,31,42,16,18,79,77,76,96,100,0]),([w17,w7,w0,w3,w1,w2,w4,w5],[12,3,2,6,1,8,5,7,25,13,4,19,11,36,16,14,10,21,84,80,82,0])]
noncomputable def stop_G7x6:=[([w96,w0,w3,w1,w2,w4,w5],[76,12,4,11,22,5,1,3,24,75,246,13,6,7,81,87,86,94,82,80,0]),([w0,w3,w1,w2,w15,w6,w5],[88,14,10,23,2,30,7,4,9,20,3,156,115,8,77,1,6,78,18,17,79,105,76,0]),([w7,w0,w3,w1,w2,w4,w5,w222],[1,3,2,6,5,8,12,13,7,25,84,19,17,31,16,10,21,89]),([w41,w0,w3,w1,w2,w4,w5],[1,3,2,11,5,20,4,24,13,21,94,32,17,75,186,25,7,50,14,26,81,80,82,83,78,0]),([w172,w0,w3,w1,w2,w4,w5],[77,20,2,11,1,9,6,8,3,7,5,4,209,66,33,75,78,45,87]),([w48,w0,w3,w1,w2,w4,w5],[1,3,2,11,15,6,25,12,8,5,76,17,80,205,35,75,7,40,16,204,21,85,78,82,0]),([w0,w3,w1,w2,w50,w4,w5],[84,77,9,20,2,62,6,10,8,11,4,83,1,52,80,87,86,0])]
noncomputable def stop_G7x7:=[([w72,w0,w3,w1,w2,w4,w5],[75,12,22,4,10,3,2,5,21,23,11,199,1,96,14,17,78,81,82,80,0]),([w19,w0,w3,w1,w2,w4,w59,w5],[12,2,15,7,3,22,20,8,9,5,83,23,24,1,46,29,76,77,81,78]),([w12,w0,w3,w1,w2,w4,w5],[76,23,7,1,4,5,12,92,22,111,97,26,86,83,75,0]),([w9,w0,w3,w1,w2,w4,w208,w5],[12,6,2,4,3,8,1,11,19,9,17,75,13,31,14,10,88,82,79,96,100,0]),([w19,w0,w3,w1,w2,w4,w6,w5],[1,2,4,7,3,12,8,5,15,9,20,23,6,90,41,28,29,18,11,76,75,160,81,77,0]),([w8,w0,w3,w1,w2,w4,w6,w5],[27,24,32,15,78,3,5,1,2,75,7,10,100,125,94,0]),([w25,w0,w3,w1,w2,w4,w6,w5],[1,3,2,10,14,21,7,5,9,88,19,4,28,13,47,16,6,11,77,76,163,164,0]),([w17,w0,w3,w1,w2,w4,w6,w5],[1,3,2,6,5,12,8,7,19,9,4,40,25,42,16,14,10,21,11,77,75,116,113,80,0]),([w9,w0,w3,w1,w2,w15,w4,w5],[12,2,3,10,19,4,8,1,75,9,78,14,17,88,79,96,100,0]),([w0,w3,w1,w27,w2,w4,w5],[81,77,1,11,13,9,15,12,83,7,114,80,138,86,78,75,0]),([w0,w3,w1,w2,w4,w14,w5],[81,77,13,1,11,9,12,83,80,30,132,135,86,101,0])]
noncomputable def stop_G7x8:=[([w7,w0,w3,w1,w11,w4,w5],[12,4,5,6,2,21,1,29,13,7,16,232,22,90,75,25,11,31,14,3,91,76,77,104,94,110,0]),([w20,w7,w0,w3,w1,w2,w5],[84,5,2,1,6,20,22,7,25,10,21,90,15,34,45,76,57,3,9,14,81,104,89,92,77,0]),([w40,w0,w3,w1,w11,w4,w5],[76,17,12,13,4,6,1,2,7,77,9,8,192,5,3,15,86,91,75,0]),([w8,w0,w3,w1,w2,w4,w5,w18],[1,8,13,11,4,20,10,22,26,21,27,2,81,9,7,28,25,14,49,3,17,15,85,83,80,82,78,0]),([w8,w0,w3,w1,w2,w4,w5,w71],[27,24,32,13,15,12,10,8,5,75,3,6,78,7,1,11,0]),([w9,w0,w3,w1,w2,w4,w5,w18],[1,8,20,4,10,23,11,2,26,21,9,13,81,7,31,14,49,3,17,15,85,80,82,75,0]),([w0,w3,w1,w68,w35,w2,w4,w5],[1,4,2,5,6,22,12,8,9,83,27,11,55,13,10,77,81,75,76,0]),([w33,w38,w0,w3,w1,w2,w4],[75,84,9,3,14,2,4,25,15,77,5,18,1,6,8,80,0]),([w7,w0,w3,w1,w116,w2,w4,w5],[1,5,8,4,2,12,3,22,7,13,84,15,9,26,31,16,29,18,90]),([w0,w3,w1,w2,w15,w4,w71],[84,75,12,13,2,15,6,3,8,5,77,1,4,35,80,0])]
noncomputable def stop_G7x9:=[([w0,w3,w1,w2,w4,w59,w5],[75,22,4,12,3,5,2,24,7,23,20,1,265,92,8,14,56,76,286,78,97,86,82,0]),([w0,w3,w1,w2,w4,w126,w5],[79,13,12,6,2,5,1,35,3,8,80,7,76,82,78,75,281,85,0]),([w41,w0,w3,w1,w2,w4,w28,w5],[20,4,8,1,5,26,3,2,13,75,12,81,90,52,11,0]),([w20,w0,w3,w2,w4,w28,w5],[76,84,5,1,12,6,91,24,3,15,75,13,10,0]),([w12,w0,w3,w2,w4,w5],[97,3,5,111,4,6,22,2,26,1,21,23,7,14,76,75,16,92,82,0]),([w8,w0,w3,w1,w2,w6,w5],[1,24,32,4,3,17,7,50,5,26,20,2,28,119,27,15,99,10,21,75,78,14,33,88,0]),([w9,w0,w3,w1,w2,w6,w5],[75,12,4,10,23,3,8,9,5,17,26,7,248,2,28,1,31,20,14,33,250,99,88,107,0]),([w9,w8,w3,w1,w2,w4,w5],[75,4,14,10,9,23,8,3,78,20,22,5,2,25,100,28,31,238]),([w7,w8,w0,w3,w1,w2,w5],[1,3,2,15,24,5,20,32,7,17,13,26,110,27,10,245,22,25,4,21,78,28,31,14,99,107,89,0]),([w8,w0,w3,w1,w2,w4,w28,w5],[27,4,2,13,3,12,5,24,8,75,78,1,11,90,81,77,76,0])]
noncomputable def stop_G7x10:=[([w0,w3,w1,w2,w4,w219,w5],[76,7,1,4,2,22,5,12,9,3,6,30,157,81,11,75,197,97,87,86,80,82,0]),([w10,w0,w1,w2,w4,w6,w5],[79,3,5,9,7,2,4,10,1,20,23,8,14,28,169,17,93,98,0]),([w9,w0,w3,w1,w2,w4,w5,w221],[12,6,2,3,8,4,1,11,9,19,17,75,25,7,31,14,10,80]),([w0,w3,w27,w2,w4,w5],[114,3,138,80,6,7,9,13,2,4,14,8,1,15,81,11,19,16,18,77,0]),([w0,w3,w1,w58,w2,w4,w5],[81,77,13,1,11,9,12,83,80,10,202,87,86,0]),([w19,w0,w3,w35,w2,w4,w5],[81,1,14,2,11,15,21,7,5,22,9,6,3,160,4,19,85,10,24,16,220,0]),([w0,w3,w1,w35,w2,w4,w6,w5],[1,8,4,5,20,6,2,7,9,76,77,53,23,28,22,3,10,24,18,11,159,81,75,0]),([w20,w0,w3,w1,w2,w4,w6,w5],[1,2,15,20,23,6,78,9,10,75,7,96,5,76,124,81,77,0]),([w0,w3,w26,w2,w4,w6,w5],[79,12,4,10,9,2,3,7,5,23,21,1,20,28,13,14,92,11,77,90,254,97,91,0])]
noncomputable def stop_G7x11:=[([w8,w0,w3,w1,w11,w4,w5],[1,4,5,6,32,16,13,11,21,24,22,247,15,26,75,94,27,2,25,17,7,29,28,14,3,91,76,77,90,100,0]),([w0,w3,w1,w2,w4,w6,w5,w32],[1,3,2,10,14,8,4,7,19,77,6,40,25,47,9,16,18,11,15,80,5,166,167,75,0]),([w9,w0,w3,w1,w11,w4,w5],[79,12,6,4,5,2,21,1,23,9,11,16,29,96,13,7,31,14,3,17,94,77,76,0]),([w25,w0,w3,w1,w11,w4,w5],[76,14,7,13,5,6,1,2,9,77,8,11,261,4,3,86,91,75,0]),([w0,w3,w2,w4,w14,w5],[135,9,3,132,80,6,37,13,2,4,14,8,1,11,81,84,19,16,18,35,101,0]),([w0,w56,w3,w1,w2,w4,w5],[77,1,2,9,17,6,7,4,3,8,12,211,168,15,84,16,75,86,80,0]),([w0,w110,w3,w1,w2,w4,w5],[1,3,2,11,4,6,5,25,12,8,7,76,207,80,79,16,206,18,85,78,0])]
noncomputable def stop_G7x12:=[([w7,w0,w3,w1,w2,w4,w5,w32],[12,3,8,10,1,2,4,7,25,19,77,6,11,80,48,13,16,14,18,15,5,78,0]),([w45,w0,w3,w1,w2,w4],[77,22,26,1,2,79,10,12,8,3,174,4,7,5,16,24,83,81,0]),([w16,w0,w3,w1,w2,w4],[77,9,128,2,3,17,5,8,6,4,1,75,25,12,33,7,16,139,0]),([w16,w0,w3,w1,w2,w4,w6],[79,5,9,1,10,4,21,3,7,23,20,2,14,28,25,17,151,77,80,128,0]),([w19,w8,w0,w3,w1,w2,w4,w5],[1,2,4,11,15,27,3,8,22,20,5,81,85,13,6,9,7,46,28,29,26,18,78,83,0]),([w9,w19,w0,w3,w1,w2,w4,w5],[1,2,4,5,20,8,3,11,12,15,9,75,22,7,23,6,41,31,29,26,18,85,81,0]),([w9,w8,w0,w3,w1,w2,w4,w5],[12,6,2,4,3,5,8,27,24,32,15,1,75,99,107,78]),([w8,w25,w0,w3,w1,w2,w4,w5],[1,2,3,10,14,21,11,5,27,32,13,77,76,9,7,25,4,28,48,16,6,17,78,0]),([w17,w8,w0,w3,w1,w2,w4,w5],[1,3,2,6,5,12,8,11,27,24,32,25,82,80,13,4,19,7,40,36,16,14,10,21,17,78,0]),([w9,w25,w0,w3,w1,w2,w4,w5],[1,2,3,10,14,21,11,5,9,80,82,13,7,19,4,31,47,16,6,17,75,0]),([w17,w9,w0,w3,w1,w2,w4,w5],[12,3,2,6,1,8,5,11,19,82,80,9,4,25,7,42,16,14,10,21,17,79,0]),([w25,w0,w3,w1,w2,w4,w18],[76,14,7,13,2,1,10,11,35,9,5,77,8,275,4,15,80,83,0])]
noncomputable def stop_G7x13:=[([w7,w0,w3,w1,w35,w2,w4,w5],[12,8,4,5,1,2,6,7,22,20,9,85,81,11,55,13,31,3,10,24,18,78,0]),([w7,w0,w3,w1,w2,w28,w5],[12,2,5,3,13,21,24,4,1,7,30,22,20,79,291,25,90,11,14,78,77,104,89,94,0]),([w13,w0,w3,w1,w4,w6,w5],[79,1,4,10,9,3,7,5,8,23,20,2,21,28,34,14,33,76,87,122,106,0]),([w38,w7,w0,w3,w1,w2,w5],[89,14,10,21,25,3,11,1,2,5,20,35,7,75,285,22,17,6,76,284,78,0]),([w0,w3,w1,w2,w4,w22],[131,3,5,130,4,6,80,13,9,2,1,8,11,12,76,112,7,16,79,86,0]),([w0,w3,w1,w2,w4,w22,w6],[79,12,4,10,9,2,3,7,5,23,1,8,20,28,13,14,130,11,131,112,76,88,82,0]),([w61,w0,w3,w1,w2,w4,w5],[12,6,8,7,4,3,5,13,26,1,2,83,157,21,90,25,16,14,10,75,81,80,82,78])]
noncomputable def stop_G7x14:=[([w0,w3,w1,w2,w4,w6,w5,w18],[1,8,23,7,10,4,20,21,9,2,81,28,13,14,49,3,11,35,15,75,158,85,83,80,82,0]),([w38,w0,w3,w1,w11,w4,w5],[76,25,14,79,2,1,6,15,8,77,4,11,3,43,86,91,0]),([w7,w3,w1,w2,w4,w6,w5],[75,14,10,4,9,3,23,2,5,13,78,20,34,25,253,28,31,251,0]),([w0,w3,w1,w2,w15,w4,w6,w5],[12,3,2,19,10,9,75,84,14,76,156,7,11,77,79,92,0]),([w0,w3,w2,w4,w28,w5,w18],[76,13,12,2,77,1,9,26,3,8,10,24,30,52,80,91,185,78,0]),([w7,w40,w0,w3,w1,w2,w4,w5],[12,8,3,10,7,4,1,2,13,84,9,11,25,5,31,36,6,16,14,18,15,80,82,90,110,0]),([w19,w0,w3,w2,w4,w5,w18],[76,12,7,2,3,1,10,22,9,77,8,11,158,80,46,85,0]),([w13,w0,w3,w1,w4,w5],[122,3,5,86,4,10,23,34,1,7,76,14,8,2,33,106,75,82,0]),([w12,w0,w3,w2,w4,w6,w5],[79,3,9,1,4,7,10,2,5,23,20,8,111,28,22,14,26,92,97,76,0]),([w0,w3,w11,w4,w5,w18],[77,13,1,2,11,9,91,16,144,10,7,4,29,6,43,0])]
noncomputable def stop_G7x15:=[([w19,w0,w3,w1,w86,w2,w4,w5],[12,2,15,8,1,3,5,7,9,22,83,13,6,46,29,75,85,76]),([w8,w0,w3,w1,w69,w2,w4,w5],[27,15,8,24,13,11,5,1,32,22,20,26,4,9,78,2,28,18,85,170,0]),([w159,w8,w0,w3,w1,w2,w4,w5],[1,3,2,10,14,21,25,17,13,11,24,27,32,78,9,15,28,16,82,89]),([w10,w0,w1,w2,w4,w5],[169,6,1,17,5,4,3,2,9,21,79,7,30,19,98,10,109,81,82,78,86,0]),([w0,w3,w1,w2,w6,w28,w5],[79,12,3,9,2,7,5,26,23,4,20,21,92,1,24,13,50,30,14,6,77,90,83,88,0]),([w9,w47,w0,w3,w1,w2,w4,w5],[1,2,14,21,3,6,4,9,11,23,17,80,77,13,7,10,15,31,16,54]),([w0,w42,w3,w1,w2,w4,w5],[1,6,2,26,5,59,7,20,4,21,92,173,124,76,41,82,14,24,10,78,97,86,75,80,0]),([w20,w63,w0,w3,w1,w2,w4,w5],[1,2,15,23,12,6,26,83,5,78,3,11,92,10,56,81,77,76]),([w0,w1,w2,w4,w23,w5],[184,6,13,1,5,17,4,3,2,9,80,12,84,8,76,11,142,18,86,0])]
noncomputable def stop_G7x16:=[([w141,w0,w3,w1,w2,w4,w5],[76,1,7,4,13,5,12,9,6,78,262,10,23,3,11,26,81,83,124,86,87,90]),([w0,w3,w1,w66,w2,w4,w5],[76,1,11,4,5,9,12,6,22,96,81,237,10,83,87,86,79,0]),([w7,w0,w3,w1,w2,w4,w5,w18],[12,8,13,7,4,10,1,2,20,22,21,9,81,11,31,25,14,49,3,35,15,78,85,80,82,0]),([w7,w0,w3,w1,w2,w4,w5,w71],[1,3,2,6,15,12,8,5,13,75,78,17,10,89,0]),([w0,w3,w1,w117,w2,w4,w5],[81,77,1,11,13,9,12,83,80,7,10,283,87,86,78,75,0]),([w34,w0,w3,w1,w2,w4,w5],[77,26,20,2,13,6,1,4,7,8,179,215,15,46,24,80,78,75,86,0]),([w0,w3,w1,w2,w4,w92,w5],[1,3,2,11,4,6,59,14,8,7,76,15,80,228,84,227,16,18,85,75,82,0]),([w157,w0,w3,w1,w2,w4,w5],[77,12,8,7,3,1,2,6,17,4,5,13,75,213,33,16,87,78]),([w25,w0,w3,w1,w2,w4,w32],[77,1,2,11,10,14,3,68,48,7,8,15,47,279,76,6,5,80,16,0]),([w17,w0,w3,w1,w2,w15,w4],[77,12,8,19,6,3,5,11,1,2,25,45,4,80,224,76,15,16,75,0]),([w0,w31,w1,w2,w4,w5],[102,6,11,5,1,4,13,9,2,3,80,8,76,17,118,7,145,18,120,78,86,0]),([w0,w3,w1,w2,w4,w37,w28],[76,79,12,13,4,5,8,1,2,3,24,26,52,6,77,0])]
noncomputable def stop_G7x17:=[([w38,w0,w3,w1,w2,w6,w5],[79,14,10,21,88,23,7,3,11,9,30,15,20,40,2,4,1,13,5,35,82,89,241,76,0]),([w19,w20,w0,w3,w2,w4,w5],[76,12,15,2,1,8,6,22,9,3,5,26,4,236,85,56,41,97,75,83,0]),([w47,w8,w0,w3,w1,w2,w4,w5],[1,2,13,17,3,4,14,21,6,25,11,27,77,81,10,15,9,7,28,16,54,80,83]),([w38,w8,w0,w3,w1,w2,w4,w5],[14,10,2,3,21,27,25,13,75,78,17,32,1,76,77,89,0]),([w7,w0,w3,w1,w2,w4,w6,w5],[1,3,2,5,6,4,12,8,75,107,78,99,90,110,0]),([w40,w0,w3,w1,w2,w4,w6,w5],[1,3,2,7,4,6,9,14,8,15,76,77,19,5,28,13,42,16,18,11,75,97,92,119,117,102,0]),([w33,w9,w0,w3,w1,w2,w4,w5],[1,3,2,10,14,8,4,9,19,75,78,11,7,0]),([w0,w3,w1,w87,w4,w5],[143,3,86,9,11,4,39,80,13,14,6,1,2,83,7,137,79,82,78,0])]
noncomputable def stop_G7x18:=[([w9,w7,w0,w3,w1,w2,w5],[1,3,2,15,6,20,21,5,7,11,57,4,17,147,107,26,31,10,78,75,14,89,0]),([w0,w3,w1,w2,w51,w5],[77,9,272,271,6,2,5,25,21,1,14,10,3,7,80,15,16,79,0]),([w0,w3,w1,w2,w44,w4,w5],[84,77,2,20,19,1,3,5,34,6,8,4,113,75,80,0]),([w17,w40,w0,w3,w1,w2,w4],[77,12,8,17,6,7,3,5,36,45,2,1,4,80,76,15,42,269,16,0]),([w20,w0,w42,w3,w1,w2,w4,w5],[1,2,15,23,83,78,5,6,92,24,12,10,96,81,76,84,77,0]),([w105,w0,w3,w1,w2,w4,w5],[76,27,4,13,11,5,9,3,6,78,125,23,24,7,1,81,83,96,86,87,82,80,0]),([w63,w0,w3,w1,w2,w4,w5],[1,3,2,11,15,6,23,14,21,4,76,5,17,96,180,7,57,16,10,78,81,82,83,75,0]),([w65,w0,w3,w1,w2,w4,w5],[77,20,2,11,1,10,21,29,13,7,5,4,183,83,87,78,75,0]),([w46,w0,w3,w1,w2,w4,w5],[1,3,2,11,4,6,5,23,12,8,76,80,226,78,225,7,16,18,85,75,82,0]),([w109,w0,w3,w1,w2,w4,w5],[77,1,2,11,10,14,21,3,13,7,5,214,75,15,33,16,6,87,78,0])]
noncomputable def stop_D7:=(BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BL stop_G7x2) (BL stop_G7x3))) (BL stop_G7x4)) (BN (BN (BN (BL stop_G7x5) (BL stop_G7x6)) (BL stop_G7x7)) (BL stop_G7x8))) (BN (BN (BN (BL stop_G7x9) (BN (BL stop_G7x10) (BL stop_G7x11))) (BN (BL stop_G7x12) (BL stop_G7x13))) (BN (BL stop_G7x14) (BN (BN (BL stop_G7x15) (BL stop_G7x16)) (BN (BL stop_G7x17) (BL stop_G7x18))))))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x3 : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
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
set_option maxHeartbeats 0 in theorem stop_C7x15 : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x16 : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x17 : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x18 : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1)) (LN (LL stop_B stop_W stop_I6 stop_C7x2) (LL stop_B stop_W stop_I6 stop_C7x3))) (LL stop_B stop_W stop_I6 stop_C7x4)) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x5) (LL stop_B stop_W stop_I6 stop_C7x6)) (LL stop_B stop_W stop_I6 stop_C7x7)) (LL stop_B stop_W stop_I6 stop_C7x8))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x9) (LN (LL stop_B stop_W stop_I6 stop_C7x10) (LL stop_B stop_W stop_I6 stop_C7x11))) (LN (LL stop_B stop_W stop_I6 stop_C7x12) (LL stop_B stop_W stop_I6 stop_C7x13))) (LN (LL stop_B stop_W stop_I6 stop_C7x14) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x15) (LL stop_B stop_W stop_I6 stop_C7x16)) (LN (LL stop_B stop_W stop_I6 stop_C7x17) (LL stop_B stop_W stop_I6 stop_C7x18))))))
noncomputable def stop_G8x0:=[([w0,w3,w1,w11,w4,w5],[91,22,4,16,5,161,11,7,1,6,8,29,2,77,9,87,0]),([w19,w0,w3,w1,w2,w4,w5],[12,2,11,4,76,5,3,263,8,7,77,9,1,15,29,85,22,81,6,16,26,18,87,86,80,83,0]),([w8,w0,w3,w1,w2,w4,w5],[27,24,32,4,243,129,5,10,22,20,11,21,25,15,78,94,1,3,2,26,17,9,7,28,14,80,82,127,123,0]),([w9,w0,w3,w1,w2,w4,w5],[12,6,2,15,3,127,21,235,4,9,17,75,5,26,96,1,19,20,10,13,7,31,14,80,82,129,109,0]),([w25,w0,w3,w1,w2,w4,w5],[80,14,10,21,7,13,163,164,3,9,2,5,1,77,76,11,4,48,16,6,0]),([w17,w0,w3,w1,w2,w4,w5],[77,12,8,6,11,3,273,270,1,2,7,5,19,25,4,36,16,80,82,0]),([w47,w0,w3,w1,w2,w4,w5],[77,9,1,8,11,91,149,3,6,2,13,12,4,80,7,16,82,0]),([w33,w0,w3,w1,w2,w4,w5],[77,9,1,2,3,208,154,6,8,13,4,12,17,7,15,16,65,80,78,82,0]),([w38,w0,w3,w1,w2,w4,w5],[80,25,14,10,21,11,203,201,3,9,2,15,1,77,76,4,5,16,6,35,65,75,0]),([w0,w3,w1,w2,w4,w28,w5],[91,9,187,5,8,4,13,1,2,12,26,77,3,76,24,16,6,18,79,80,0])]
noncomputable def stop_G8x1:=[([w0,w3,w1,w2,w4,w6,w5],[1,3,2,5,109,257,4,10,9,7,21,20,23,92,75,6,28,13,14,11,80,82,123,85,127,0]),([w7,w0,w3,w1,w2,w4,w5],[1,3,2,4,6,5,20,233,123,21,22,7,90,78,25,10,9,11,31,14,80,82,109,129,0]),([w40,w0,w3,w1,w2,w4,w5],[80,17,145,191,3,6,9,13,2,4,8,14,15,77,76,1,7,5,36,16,18,85,0]),([w0,w3,w1,w35,w2,w4,w5],[1,2,11,5,76,4,6,159,8,7,77,20,222,22,24,9,10,85,3,18,80,0]),([w0,w3,w1,w2,w4,w5,w32],[77,1,2,11,6,19,3,166,167,12,8,4,25,7,15,48,16,5,80,0]),([w20,w0,w3,w1,w2,w4,w5],[91,20,4,22,5,181,23,2,1,8,26,77,6,76,10,3,18,78,80,0]),([w0,w3,w1,w2,w15,w4,w5],[80,19,14,10,223,229,3,13,2,1,8,11,4,77,76,6,16,18,15,64,84,85,101,0]),([w0,w3,w1,w2,w4,w5,w18],[91,82,20,13,11,8,1,9,182,10,2,4,7,26,35,80,0]),([w0,w3,w1,w2,w4,w5,w71],[77,13,12,8,6,3,216,200,9,2,5,1,17,7,15,16,64,4,79,80,82,0])]
noncomputable def stop_D8:=(BN (BL stop_G8x0) (BL stop_G8x1))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LL stop_B stop_W stop_I7 stop_C8x1))
noncomputable def stop_G9x0:=[([w0,w3,w1,w2,w4,w5],[13,1,3,8,11,5,93,87,4,19,10,20,2,7,85,26,21,6,14,0])]
noncomputable def stop_D9:=(BL stop_G9x0)
theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_C9x0)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (12297923196988743645 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 226856641852987329571285338669108223965
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem neg_graphF : neg graphF = graph := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using neg_graphF
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨0, by omega⟩ ⟨1, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨1, by omega⟩ ⟨9, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨9, by omega⟩ ⟨13, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨1, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨9, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨13, by omega⟩ graphF = false := by decide +kernel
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
theorem excludes (low : LowN true [0,1,2,3,4,5] stop_T 10) :
    ∀ k, k < 10 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 12 ≤ t := by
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

def tableWitness : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [12]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 12 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_129228__k12

theorem PEqualNP.Outside.V_meta_129228__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297923196988743645 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297923196988743645 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129228__k12.Main.upper, PEqualNP.Outside.V_meta_129228__k12.LB.lower⟩
