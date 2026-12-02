import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126050__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xffff00ffff000000ffff00ffff000000ffff00ffff000000ffff00ffff
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0x5f005fff5f005fff5f005fff5f005fff5f005fff5f005fff5f005fff5f005fff
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x3b3b3b3bffffffff3b3b3b3bffffffff3b3b3b3bffffffff3b3b3b3bffffffff
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xaff0aff5fff5fff0aff0aff5fff5fff0aff0aff5fff5fff0aff0aff5fff5fff
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x8888bbbb0000ffff8888bbbb0000ffff8888bbbb0000ffff8888bbbb0000ffff
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xaa00aaffff00ffffaa00aaffff00ffffaa00aaffff00ffffaa00aaffff00ffff
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0x33ff00ffff00000033ff00ffff00000033ff00ffff00000033ff00ffff
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xa3b0a3b5fff5fff0a3b0a3b5fff5fff0a3b0a3b5fff5fff0a3b0a3b5fff5fff
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x8083b3b0000ffff08083b3b0000ffff08083b3b0000ffff08083b3b0000ffff
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xaa88aabbff00ffffaa88aabbff00ffffaa88aabbff00ffffaa88aabbff00ffff
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xa000aff5f005fff0a000aff5f005fff0a000aff5f005fff0a000aff5f005fff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xa080a3b5f005fff0a080a3b5f005fff0a080a3b5f005fff0a080a3b5f005fff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_56
def pairsG : List (Nat × Nat) := [(16, 0), (40, 8), (16, 24), (56, 24), (40, 32), (48, 32)]
def r1sG : List Nat := [16, 40, 16, 56, 40, 48]
def r2sG : List Nat := [0, 8, 24, 24, 32, 32]
def mpG : Nat := 0x3f
def pool6G : List Nat := [61814108848128]
def xsM : List Nat := roots_56.map (· &&& dom_56)
def goalM : Nat := goal_56 &&& dom_56
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf1167d0ee0d5873aa94954bd90edfe5c6b68f5ef57235c53
  | 4, 0 => 0x6b68f5ef
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x808080c000400000000020202000202020001000100010001808000008080004040404000000020002000200020000010100000101
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x19e6ce3549a70d326883
  | 4, 0, 0 => 0x993
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 57 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x15afe5b7a692
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c03b13303b3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_56 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_56 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_56 goalM u ys) : RunD dom_56 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_56 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_56 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_56 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_56 roots_56 goal_56 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_56 goal_56 := by
    have h0 : isConstB dom_56 goal_56 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_56

theorem low_56 : Lower dom_56 roots_56 goal_56 5 := S_56.noCircuit

namespace S_29
def pairsG : List (Nat × Nat) := [(16, 0), (17, 1), (20, 4), (13, 5), (21, 5), (13, 9), (13, 12), (16, 24), (17, 25), (20, 28), (29, 25), (29, 28)]
def r1sG : List Nat := [16, 17, 20, 13, 21, 13, 13, 16, 17, 20, 29, 29]
def r2sG : List Nat := [0, 1, 4, 5, 5, 9, 12, 24, 25, 28, 25, 28]
def mpG : Nat := 0xfff
def pool6G : List Nat := [32010877796352]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 3 => 6
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xff070e78b58b133ba8c5084c7a0d8d7720aaff32125b248c
  | 4, 0 => 0xdc9a0b92a8c5084c931e10558658056664a36d5b5dceed5d57a08a914ea4f45b
  | 5, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cf33333008080808000033334c4c4c4f3330000cc00cc020002000
  | 0, 1 => 0xc000c0030303030888888883030303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x257361532153154321332103
  | 4, 0, 0 => 0x2a9740215361a9421a9421b94219541a94421984
  | 5, 0, 0 => 0x21a94
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x397fffc78068387f97c68c68
  | 0, 1 => 0xc68e7cd7a183
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ffe001807ffe7f80fe0000
  | 0, 1 => 0xa40a5c53a5a3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_29 == dom_29) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_29 goal_29 := by
    have h0 : isConstB dom_29 goal_29 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_29

theorem low_29 : Lower dom_29 roots_29 goal_29 6 := S_29.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(34, 2), (38, 6), (39, 7), (34, 32), (34, 35), (39, 35), (38, 36), (39, 37)]
def r1sG : List Nat := [34, 38, 39, 34, 34, 39, 38, 39]
def r2sG : List Nat := [2, 6, 7, 32, 35, 35, 36, 37]
def mpG : Nat := 0xff
def pool6G : List Nat := [43049111650818]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8caa6272
  | 4, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000cc000000ccf0000000f0cc00000000aa000000aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffe6ffa4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf837c630b4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_39 == dom_39) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 5 := S_39.noCircuit

namespace S_45
def pairsG : List (Nat × Nat) := [(13, 5), (40, 8), (13, 9), (13, 12), (44, 12), (40, 32), (44, 36), (45, 37), (40, 41), (45, 41)]
def r1sG : List Nat := [13, 40, 13, 13, 44, 40, 44, 45, 40, 45]
def r2sG : List Nat := [5, 8, 9, 12, 12, 32, 36, 37, 41, 41]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [49672052279304]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 3 => 3
  | 4 => 10
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf20de2c367eadd08289212cf
  | 4, 0 => 0xb012f50ba90ba0d6a69388dd90d2d75080b37b3d7fefc1c271248e4e6d6501a24800e4e83a35fac6
  | 5, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000000330000003300c0000000c0033000000000088000000880330000002200c0c00000c0c222200002222
  | 0, 1 => 0xcccc000088891110000111100cc000000cc0000000333380800000808030300000303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x450341332103
  | 4, 0, 0 => 0x76134d6104761c476104710b4610a476094760846410476504
  | 5, 0, 0 => 0x76104
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfcbffb77f2a37ffb768d
  | 0, 1 => 0xffd720000da3522
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf831e06300c130436785
  | 0, 1 => 0xf947a3841f20726
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 6 := S_45.noCircuit

namespace S_51
def pairsG : List (Nat × Nat) := [(16, 0), (17, 1), (18, 2), (34, 2), (19, 3), (19, 51), (34, 32), (48, 32), (49, 33), (34, 35), (49, 51), (50, 51)]
def r1sG : List Nat := [16, 17, 18, 34, 19, 19, 34, 48, 49, 34, 49, 50]
def r2sG : List Nat := [0, 1, 2, 2, 3, 51, 32, 32, 33, 35, 51, 51]
def mpG : Nat := 0xfff
def pool6G : List Nat := [20972644073472]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf6b7e47b
  | 4, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000c000c000c000cf0000000f0000c000c00000000a000a000a000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc8a7cdb7a48532
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe0e3cc20e20f32
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_51 == dom_51) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 5 := S_51.noCircuit

theorem low_57 : Lower dom_57 roots_57 goal_57 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x202020202020202, 40, 41)] (by decide +kernel) (by decide +kernel) low_56

theorem low_58 : Lower dom_58 roots_58 goal_58 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x404040404040404, 32, 34)] (by decide +kernel) (by decide +kernel) low_56

namespace S_47
def pairsG : List (Nat × Nat) := [(34, 2), (13, 5), (38, 6), (15, 7), (39, 7), (40, 8), (13, 9), (42, 10), (15, 11), (13, 12), (44, 12), (15, 14), (46, 14), (34, 32), (40, 32), (34, 35), (39, 35), (38, 36), (44, 36), (39, 37), (45, 37), (40, 41), (45, 41), (42, 43), (47, 43)]
def r1sG : List Nat := [34, 13, 38, 15, 39, 40, 13, 42, 15, 13, 44, 15, 46, 34, 40, 34, 39, 38, 44, 39, 45, 40, 45, 42, 47]
def r2sG : List Nat := [2, 5, 6, 7, 7, 8, 9, 10, 11, 12, 12, 14, 14, 32, 32, 35, 35, 36, 36, 37, 37, 41, 41, 43, 43]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [51879698629122]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 2
  | 4 => 9
  | 5 => 36
  | 6 => 18
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xefed937abaa4cf5a
  | 4, 0 => 0xf5cc0447d570c709c08340276798a6ca56f554b94e23aa3d3cfec668165140bd0630c3d8
  | 5, 0 => 0xfdcf4d87f4a9f5c1f3b8b91fdb4f37d6d4683e24bdf12f0bac629d58a835d8cba617fd35a3c02c39a3ae237098fa57c1823f9d0e7c1ba1ea7377b22672c6507c7167d63b6d7717976ce020e0683a5af2672a2927628879105cd3c5865507063354021b0a4cf6d8ee42dd373541de6b4440a7d96c3c2024112f9f757d246b0ba31888f99a16c30054137fdc2e0c0f34a5
  | 6, 0 => 0xe9475e4dddfd62dfdb303c9fd975ad84d0d157b6cec1e1d5bcaa8a549e01e506983672417f3856a278a4c1496bca2ef067219c702c66de4114f99a1c0bf0396e058fe46505616d1d
  | 7, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x330000ffffff000000ff000f0f00000f0ff0f00000f0f0aaaa0000aa00ffcc00000000f0f00000f000aaaa0000aaaa
  | 0, 1 => 0xcccc0000cccca0a00000a0a0ffff00000000ffcc0000ffccaa880000aa88ffff0000ff00f0c00000f0c0555500005555
  | 0, 2 => 0xfafa0000aaaacccc0000ffff00ff000000fffafa0000fafaf0f00000a0a000000000ffffffff0000f0f0f0f000000000
  | 0, 3 => 0x5f5f00005f5faaaa0000a0a0ffff0000aaaaf5f50000f5f5aaaa00000000f0a00000f0a00033000000330a0a00000a0a
  | 0, 4 => 0xfff00000fff0ffaa0000ffaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x840cc20403
  | 4, 0, 0 => 0x34c103408600e434c040408610b428210040862404086108418400740860054
  | 5, 0, 0 => 0x346100654d18f018528d304014d19710f534c189014d1813c0534c1842146116012534f00e55463c0392534650f394d1933c05342184014c184012544640f014d3060055
  | 5, 0, 1 => 0x74610f6d4d19c3c853463db394d10f215534668f014d18458051843c8494d18f205534610f0d443c055253021840140086100434f005554d30610b518f005494d18f3885
  | 5, 0, 2 => 0x3463c07d4d1843de534670f014d30600e5
  | 6, 0, 0 => 0x34610f00e600610f012534610f008600d18f00553611843c0600d18f00e53465043c0634610f012600d306100574d1843c063601843c063461103c0634610f01b634610f005600d1843c8544d1843c06
  | 6, 0, 1 => 0x28d1843c0600d10f0155
  | 7, 0, 0 => 0xd1843c05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5a57d17fa941c1435f1f5eac85ad7ffd2d6be3ebd590b5a
  | 0, 1 => 0xc5dcced642d6bffe96bffffffac85ad7fffffebe3ebca6f4a5
  | 0, 2 => 0xaf8faf62eef7c17402b5f1f5eaf8faf0002d2bffffff5f1414
  | 0, 3 => 0x537a52d642d6bffffffffffffac80085747d68000000000000
  | 0, 4 => 0x3febffdfd5ffa
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf3ffff807f83c3c3c21e1e1efcc0a078600003c3c01f9815a
  | 0, 1 => 0xc0ccce860006bffc001e19ffdf0c0ac7ffff80003c38067ea5
  | 0, 2 => 0xffc0ad6067ffc3fc03fff9f5e0f000d0007ffffffc3c1e0000
  | 0, 3 => 0xf3fff2fe6006bffc2b41e7ebffcc00006078683cc005e18140
  | 0, 4 => 0x3fc3ffdf99ffa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 34 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 34 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 34 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 34 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 5
  | 5 => 24
  | 6 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xa7677ba5a23a6c8273363e384fe3417d156c44e2
  | 5, 0 => 0xe14790c3de89143fda4f4c87d9a484cfcfe76057bc9aaea5bb9bf1d4b2bccb01ae3515a6a38149f79ac6edf47fec20777914af0578fd1a2072c14d2855c1b24a463cb7eb4617139e42c4c1123b576e791e8492181b4ab5af19fcdcbd0f49110e
  | 6, 0 => 0xec19ac9ce2354b11d37ae575cb56f506a7be4e76a2db35a48151f4be7bde9db2578aea253f42ac8c3c6da0a33c08d0233b576e7914de6d041016d69b058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc110140101021010a101000000e1010610100001c8101c4100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x21000
  | 5, 0 => 0x587622564395558557226543
  | 6, 0 => 0x2522552222222225
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 1 => checkCutEntry dom_45 roots_45 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 36 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 36 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 18 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 18 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 8 := S_47.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(16, 0), (17, 1), (18, 2), (34, 2), (19, 3), (20, 4), (21, 5), (22, 6), (38, 6), (23, 7), (39, 7), (19, 51), (34, 32), (48, 32), (49, 33), (34, 35), (39, 35), (38, 36), (52, 36), (39, 37), (53, 37), (49, 51), (50, 51), (55, 51)]
def r1sG : List Nat := [16, 17, 18, 34, 19, 20, 21, 22, 38, 23, 39, 19, 34, 48, 49, 34, 39, 38, 52, 39, 53, 49, 50, 55]
def r2sG : List Nat := [0, 1, 2, 2, 3, 4, 5, 6, 6, 7, 7, 51, 32, 32, 33, 35, 35, 36, 36, 37, 37, 51, 51, 51]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [60710285475840]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 2
  | 4 => 6
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfef26e7825d34a2f
  | 4, 0 => 0xfbc1de0fc74b7071a618fa09a269f2bc995b7c06553afb24
  | 5, 0 => 0xfebc5b5afc6186b540820797165cbfdc11927a61
  | 6, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa0000000055005500550055ff000000ff0000f500f500f500f5cc00cc00000000ff00cc00ff0000f000f000f000f088008800000000
  | 0, 1 => 0x33003300330033ff00ff00000000cc00cc00cc00ccaa00aa00aa00aa33003300ff00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x54332103
  | 4, 0, 0 => 0x5130421394b54a4519845137451364
  | 5, 0, 0 => 0x51394b51a65b51a7551a395b519c5
  | 6, 0, 0 => 0xb51a95
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xb9440046b1adf46af7dfb7edcb9508ffffff9f07e0890400
  | 0, 1 => 0x346063fff508cb9f9cb94e52346af7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf9c8000631ade008001e37ede18800e188001e07e0e18800
  | 0, 1 => 0x1e7063fff800e18f9cf9ce521e77ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 6
  | 5 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf0bcb547e9d6ca7ad3cb463c7c469fea7c2c6c450c3e8c3f
  | 5, 0 => 0xa5e2e6eb97e340d87af1d1cd236d2b7b2352f7d60f146716
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x100000c4101c4100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x4
  | 5, 0 => 0xaae
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 1 => checkCutEntry dom_39 roots_39 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 7 := S_55.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(16, 0), (17, 1), (18, 2), (34, 2), (19, 3), (40, 8), (42, 10), (16, 24), (17, 25), (18, 26), (19, 27), (19, 51), (56, 24), (58, 26), (34, 32), (40, 32), (48, 32), (49, 33), (34, 35), (40, 41), (42, 43), (49, 51), (49, 57), (50, 51), (56, 57), (58, 59)]
def r1sG : List Nat := [16, 17, 18, 34, 19, 40, 42, 16, 17, 18, 19, 19, 56, 58, 34, 40, 48, 49, 34, 40, 42, 49, 49, 50, 56, 58]
def r2sG : List Nat := [0, 1, 2, 2, 3, 8, 10, 24, 25, 26, 27, 51, 24, 26, 32, 32, 32, 33, 35, 41, 43, 51, 57, 51, 57, 59]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [64021755592704]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 18
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa467362a
  | 4, 0 => 0xf2eab958e598dbfe91a5142569110418015a3bb1
  | 5, 0 => 0xf0dd32ccde6796b5d930ae0fadf15047aa42a9eca828d88c9318a2b78ebe778c6a85b077670c46a444c40fa4428be1853e30e43e3a07005f34139614303b00960dba9dd00cbdbcef
  | 6, 0 => 0xebb17d13e4fac21bdf9b2bafd44a488b9113e5437967608678f12a1a7407ca1a6ecbae434638bc0310478680
  | 7, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x300030f0f0f0ff000f000f000f000000f0f00000f0ff0f0f0f0f000f00f0f00000f0f0000f0c0f0c00000000f000f0f0f000f0fa0a0a0a0a0a0a0a
  | 0, 1 => 0xc0c0c0c0c0c0c0c000000f0000000fc0c0c0c0f0f0f0f00000000f0f0f0f003000300030003f0f0f0c0f0f0000f0f0f0f00000000f0c0f0c0f0c0f0c
  | 0, 2 => 0xf0f0f000f0f0f00f0f0f0f0f0f0000f0f00000000000000f000f000f000fa0a0a0a0f0f0f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8203
  | 4, 0, 0 => 0x508c044a020419807411805420c404
  | 5, 0, 0 => 0xa19e062a466681528300ab3919e0500c460224267815231180a978225533c056291234014667c18a3408c051a0c062a4cf0394666818a91980b5
  | 5, 0, 1 => 0x6f0458a9199f05
  | 6, 0, 0 => 0x89199e06024cf01552333c056024683014091bc11502686781523919e064d06678180333c0c548ccf031a69199e06
  | 7, 0, 0 => 0x9199e05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x18c3e5f18b06007301a3fff068f8cfe5f9cf068c73c1a0620d12
  | 0, 1 => 0xa51b970044008a51bf7c000f9718c060ffffffffffc1a39cfe7c
  | 0, 2 => 0x3fbbff7fffffffe3300039d3e7c620f97
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfdfff5837e007f01ffffffe0f80fe03fc0800d7fdffffe0d12
  | 0, 1 => 0xad0b97007c01fad0fffc0037ff00f000ffc3f80fff2003fc3ffc
  | 0, 2 => 0x3f83fe0ffffe03e0080029f207ffe3fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 21 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 21 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 21 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 21 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 10
  | 5 => 33
  | 6 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfd7da283aa38d0ae9379e88d8cbbc4c379dd34425394880b20df2d8d152a27400ff5888203406350
  | 5, 0 => 0xfc923919fb78e50ff9d48034ec4a0bd3e1ae5990ddc13115d4ab8e61cded6a97c614ac58bb78fa15b71e5a6ca576a76f99fe81f094c62ddf730a829272c14cf16210d3615ffd09795bf39d3a57dd6d68565bcd14518fca974602f55d3eaf485739e345da31a80ded2f4793971eda701919fb94d10f0260ba072deb5c03f6909003876782
  | 6, 0 => 0xff8168a2ff13f26add329d31cf7e460ebc640ccdbc5f363ebb341e12b5f0be62a967b5099d544d899cc8eb909374a8b289a9dbc081e50c077d6da2187a230fa4771306256cb2dc48638b81de5bafac8c43cbfcf33d5622630f0260ba0d6ebd47
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x214408000e10200028400004110000028408000e1000001840000000000021440000061020000000400000021103880800c41010031040b4041200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2402300210
  | 5, 0 => 0x55fe6c5fe8d5c5dc48b59457ba968765
  | 5, 1 => 0xa
  | 6, 0 => 0x588888444488848455448488
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 1 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 2 => checkCutEntry dom_57 roots_57 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 11 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 8 := S_59.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(16, 0), (17, 1), (20, 4), (13, 5), (21, 5), (40, 8), (13, 9), (13, 12), (44, 12), (16, 24), (17, 25), (20, 28), (56, 24), (29, 25), (29, 28), (60, 28), (40, 32), (48, 32), (49, 33), (44, 36), (52, 36), (45, 37), (53, 37), (40, 41), (45, 41), (49, 57), (56, 57), (61, 57)]
def r1sG : List Nat := [16, 17, 20, 13, 21, 40, 13, 13, 44, 16, 17, 20, 56, 29, 29, 60, 40, 48, 49, 44, 52, 45, 53, 40, 45, 49, 56, 61]
def r2sG : List Nat := [0, 1, 4, 5, 5, 8, 9, 12, 12, 24, 25, 28, 24, 25, 28, 28, 32, 32, 33, 36, 36, 37, 37, 41, 41, 57, 57, 57]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [67333225709568]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 2
  | 4 => 20
  | 5 => 285
  | 6 => 164
  | 7 => 22
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd01be3c455796d8a
  | 4, 0 => 0xf60d1472f588b45ae182bde8dab38bd3c4b38e5db8dd751bb3aa99dfadaa334c9f326ab19ba457d19a1d85625ec2e5cc5dfb441953356b713f5583d7387bf70429d442cb29afb5a815ce4c590b23a51f
  | 5, 0 => 0x3145543430b8f6d930aca525300a6cc22f8cff892f66cfe62f5b2bd52d9dc9ab2d2ccf662d1810862ca0bc072b7c584b2b784ecb2a4db8d82a4c577b29d820e9299a4ab1296f817529019ba22771f82224469cbc243ca63923bbdd1521f98d97216d7a3821050bec1dfb0b3b1db690c51d48624f1ca8e4481b79e50818ba632d1435a1ab141e35241411248e12f23dd4123c07f6122c788211cdc7ca1193c97311209ddf0fc4770b0e47204e0dfba7f50de394420d9cf73d0d62f8e60d4ae5330ce946700ccd5cc40cb23f220c84876e0a1c8e860a105bd4098448750977acc508eb996608290f78046389c40359aec10180eac001604986015338f000c97627
  | 5, 1 => 0x6f228fcc68cda80b68a1ce32683f7c6f65cc264c64ff258f64a074d76466768063e2d0bb63d88dfa6357d786635594df6301d7e461639ef75ffc3f905fc7e6bc5dbb0fe659c738c858c2c6fd588834aa582a17ee57395e0956a0aefa569a3c5455b4f81054fcb24c549e01945464033d54299f0454103418539c23345287ce1752694ce152021f365193f0c0516006ec50ed53ee50e8bfce4fc573794ba6294046fa8b8546350c66459c5d57454ba35d44e4ee3144aaf3c8449b5bc64410057c43a8c5054399aff143221cf44152487a4118eb3540fdcd93405bb5494049b51a3fab61433ea21b4e3e4d87653b180c243a9e9c543a05ed4538b2bc8231ed082a
  | 5, 2 => 0xab225252ab0005c3aa6756b4a9df8752a9bebd22a6694127a5c8c6f0a3edf0dea281c3b0a2249b76a1eb4378a1c5eabea18bec67a16961e6a10ab12ea0d0b2d7a02d4c409f893f019d19367c9ced5ca39c847dab9c402ab29bb208479ba77ba39b3e4c529b1383169aa59d43988f7d0c97f6cdfd97e038c19695e3e490c1991b90065f8b8ef97ef78ece00c98dac6c488d13bd398c88cb6a8b3bd90f8b110fd38ae5cac58aa32a0089c6920d894a162a88be02cb88752d75881eb91185c236c584963f75842fb6627b2b89b17a55d19b79307ca278c6240977e9ba2677ac95e07713e6d176d077ef75bfc38275732eb17493cc3273388c6773044b27717d387f
  | 5, 3 => 0xd9b01984d95168ccd9176a75d838f8fdd67029e7d611792fd5d77ad8d4cca6dbd478dab1d3d4cd72d2c3a46ed254eeccd1e8535cd1bc72e2d10a0a73d0d20906d05e9904d045f5a7cf683ee1cf5f1187cf268209cbd1df80cb393071cae17255ca971fa9ca8a4f64c84d1729c6597ed7c6416b24c50d278cc42bcfb8c3198f3ac2cce36ec26e32b6c240d00fc234345fc1f7fab9c1e21f57c1a82100c15f4baac12b96e4c005b8d0bf5c9e44be9deb95be096af4bde03df0bd95a49bbd09913cbcb446a0ba393c6fb9d856aab6c4b8eab62c09dbb4295c75b169e113b0ddcdb4afe79031af8bb244af771822aea1600cad11b27aac429df5aba9eee6ab59ed75
  | 5, 4 => 0xfc98a59afaa50d48f90c0a31f8e140f5f87ff6d2f8735b22f8552d96f7e747c3f75ea2e8f58c9278f35b23eef2fc7336f2c274dfefc034a5ee23e51bea23eccee9a32b16e98b3dbfe47a5e80e4331ea2e3d740b5e3c7f611e38ff4a4e303e145e263fd54e1f82193e1d7e9f5db98293bd9f71e16
  | 6, 0 => 0x7445d9ac6c89b4396b3e973e6a7c8f2e68d651f7672b1cfe6711cf2a6685bbcb66096fec6504854a63d88dfa567a3ffc559928b0546d316051a88ae24f44f17f4e2ffb6d4c06e7864bcce92f48cb8ba947000220466987324637ada745ab9a48449839e44441741443e2c35c43bf601d43bc545e43a8c50542e5c3df42871327424d14d041a6179f3e681cf73b0295e33848117737bbfe18345536ba343d686b32de71b931f158043182c18430ead9672efcc05d2e6acffc2c9b71eb2c02c2dc27a6b25f274801a7270e0350207b33cc1deeb98717a2a6b61643b004144895ee12940511120fc6a20fc4edaa0abea6d00944114b05cb228a04c36f20018aaa50
  | 6, 1 => 0xda6a29ebd8677c85d7f91da1d7bf1f4ad614e71ed5b63666d57c380fd1fd28edd0d00c1ccf47888bcc7a8dbbca77e055c7a5af52c6f4cbfec6cbd1a8c6597ed7c4b1e4c3c3198f3ac25a2d39c164af82b87b44d3b5810d73b2b79cd3af7648c1aeea3562aea1600cabd57362ab5134f3aaf972f6aad4dba4a36e1e3d994ab40098ec034898b204f19852f4fe9816f00697a96b1697a00faa9360afdc90b5a53b8ece00c98e72be008e12c7398b84ec7a8aec3d6b894840bd8946a85788e9900588af91ae87e7b1a5857113ac827b89de81357f027df505407d0dd7437b80e0d17a809ad77a55d19b79e7ebc87944351477f4537677e53e6276c5ee2776ade485
  | 6, 2 => 0xfed5ddd5fbf13dc3fbdcfa7dfb7e49c5fb444b6efb439ac1faa50d48fa8cf995f9419e08f908b37af71871dff6b9c127f68c5e80f67fc2d0f62dadc8f5f3af71f4a6a8c5ee1b43fdea79f822e8865fd0e869efc8e7aeb8d4e7146636e68852d7e5b56f84e5295c25e4f948cde1c2782ee0048941dff5a6efdff51e1cdf5c6f0ddf4b9434deb2e525db02d8fada7a5398
  | 7, 0 => 0xe8865fd0e3c1d732e335c3d3cc9e836fcbf4f987c7ac3e4dc50133acc2be4c71b9bca21d85f41953788d0285782e51cd77f4537675f1a6106888f6dc672a002a653667d8390efd9130ead9672f8f29321944d73e145017b2
  | 8, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc02200223322002233cccccccc0000000303330003033300088cc88cc88cc88cf333330000330000c0c0c0c0c0c0c0c2200220022002200
  | 0, 1 => 0xcc00cccc000000cf33333003333330080cc80cc80cc80cf30033000000000000cc000000cc000222222222222222200cc00cc00cc00ce233220022332200
  | 0, 2 => 0x8080808080808080000000033003300cccccccc00cc00cf033303330333033c000c0ccc000c0cf000300030003000cccc0000cccc0003300330022002200
  | 0, 3 => 0xc0c0c0c0c0ccc0cf333332222222222ccccccc000000003030303031313131cccccc00000000011111100111111000c000c000c000c02222222233223322
  | 0, 4 => 0xcc88cc888888888b030303330303033000000cc000000ce2222200222222000000cccc0000cccd1111111111111110c0c0c0c0c0c0c0c000000033333333
  | 0, 5 => 0xccc0ccc303130313031303144444444440044033333333223322330c0c0c000c0c0c02223222322232223888888888c8c8c8f322332200000000
  | 0, 6 => 0x888888cc888888ce23300002233000000000000cccccc000000000111111118888888888008803333000000330000cc008800cc008803333333322222222
  | 0, 7 => 0xc0c0c0c0c000c002222222222222200cccccccccc88cc88000000011001100cccccc00cccc8803333332200000000cccccc0088888803300330033000000
  | 0, 8 => 0xcc00cc00cc00880203020302030203000cc00cc44cc44cf333333333003300cc00cc00cc00c001100110011001100c0cc0000c0cc0003030303030303000
  | 0, 9 => 0xcccccccc0044004733033300000000000000000cc88cc8b3330300333303008888888888cc88cf030300030303000cccc4400cccc4403130313031303130
  | 0, 10 => 0xcccccc00ccccc000011001111111111cccccccc000c000f333333300000033cccc0000cccccc033003000330030004400440000000003030313130303131
  | 0, 11 => 0xcccccc88cccccc8b330333033303330cccccccccccc0003333333333332222cc88cc88cc88cc8b333222233332222cccccccccccccc00303030303000300
  | 0, 12 => 0xccccccc0ccccccc3333303033333030cccc00cccccc00cc000111100001111000000000c0c0c0c000000000330033000c000c000c000c000000000003333
  | 0, 13 => 0xccccccccccccc0c0011001100110011cc00cc00c000c000000030300000303ccccccccccc0ccc3333333330303030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x284066080803
  | 4, 0, 0 => 0x221cc1742a3808040a38a0341c0401642a38a0a40a1c98a4184850b422400834041c08a41e1c08a40a3850d4180400b40a1c20a4040450940a1c08840a1c0864
  | 4, 0, 1 => 0xa4818b40a1050940a044094200450b4
  | 5, 0, 0 => 0xa1d30a4aa148834225460114245a95221c08350a380a412a1c0a24681438a428d028e0e0512051c1c52140a148873e294f0e0e04529d1c1c08a50a4439c14a6c887020142910e04d2910e305195
  | 5, 0, 1 => 0xa4438154a38d870201428e0e04d2850e0402550a4438152a1438a328d4887146502851c1c519522a008a12a54894142542910e9852850e5052354e1c08a46a443941481428e0e50528e4e1c08a5
  | 5, 0, 2 => 0xe3008046a5488100254707180402910e0452f50a443ae14a14894062542910e056a910e051165221c5212ca147074c294d9102284a8114245a05584408a12a1488714ad429214245a9b221c0a45
  | 5, 0, 3 => 0xe0452368a38d81142547070229a285220598950a045094aa1470714ad42b202284a910e300a452a4438144ac089414254a910e290a85145c48b51c6c38148a446310229428702912ab0221c0835
  | 5, 0, 4 => 0xa3808a12a4461214255d0e0e0452b9221c08a50a4438342a1c601142d47071805228522e008050a443816ea443814881428702dd2a851cc408a50e0402340a38381008142816c284a910e045355
  | 5, 0, 5 => 0xa383816ea1c08a168156110e04528e0e0522050a45f8a12a6c3811495428724285a851c1c0be57a4480114a3008a128d470c02284a910e0453c50a44a2212a3838114d542bb0e045295221ca0a5
  | 5, 0, 6 => 0x2a4438100a148818425540702291a85221ca0351ca038114a045094681470114250285290450950a383c014a1490a128d4892142502851c4850952a0450916a39c870229488c145c4a910e040165
  | 5, 0, 7 => 0x22045092ca148838c25428106245ab0221ce0a50e3008a4aa14517128d488a2e2502851c28b895221c08a8aa1438114954887026052c4224008a5364439214ac088728294291860452850e28b8b5
  | 5, 0, 8 => 0xa1c5174aa4480114255611020c4a95220450950a4439444a55901142542910f2212850e059a350a3838166a1c08a4a81471b0e485285225000950a1c90a4aa148c702294d910e28bab0022848b5
  | 5, 0, 9 => 0x221c60184a1660714654291020c4a9502284a352a3808a12a14887032d438c24291a95224850950a1ca4114a3838c2429429194284a85028848b50a2908916a54381142d42c90e06128e361c5175
  | 5, 0, 10 => 0xa5050916a14892062542910e0e32850e0418b50a3a50a12a1c90a46814887022a6a8e0e4852050e3051746a5488a2e2547071828ba850efc52350a383bf14aec3900229428106d84a9118041895
  | 5, 0, 11 => 0x36443ca14ac008a128d580e02284a85221e80a50a4439400b3c8870229580702285a851ce008a5233808a12a14083128d429170485291020c4a050a3808312a14381848d4887030902851c1c0c25
  | 5, 0, 12 => 0xa1e50a4aa4439c14d1428100245a87022919651c1c08a2ca443921459488c02884a91182908950a4450d12a148832e2556110e041a95221c08a52ac838114a1c51746814707145d02b0761c08a5
  | 5, 0, 13 => 0xa0510946a440a21281428a42251a851c0510952a1c08a46a445211281428e14844a951c1c08a50b0408a12a4438c94294a910e485291194808a5221c0c2a2a38d879429428702885a850e2908b5
  | 5, 0, 14 => 0xa81c08a4aa6c8871485428ea4045295221c5175a61c08a2ca1c801148d4707200452850e041b65601c08a4aa1488a3225488c28284a8522505095229c08a12a4438c020d4887145cb285221c0835
  | 5, 0, 15 => 0xa5050946a44a0a1281428e28284a95220418950a1c08346a443810681428e0e041a910e0455650a1ca0a16a14887240d4707192852d5221c08a5881470100b50887022948879429029b221c0a25
  | 5, 1, 0 => 0xa4438ab0a14381002d670702291a9102284b451d3838114b50707022942910e286a85221c19751c1e50a40a38d870289471b0e290a850e051255223008012a1438a429542d70e0452b0231c08a5
  | 5, 1, 1 => 0x110e30a0a50a4439414a1c601448d4a9102884a8718290a351c1c60144a5488a4225470718290a8522052095604408312a14080128d4881002502851c040095
  | 6, 0, 0 => 0x14381008d40110e040205001470702016eb0221c08a6004438114d1428e221c0806004438c02016c851c1c08a6b8c088702299eb0221c08a6236d40702298005022848b50a4438a2e2582910e4008a60b688811425ac85221c08a6
  | 6, 0, 1 => 0xa3ad870229800522485095001470702916d110e3008a6ba148870289ae85221c5216237a7070229828e22045096004460114254a910e045096236c38c02298005220450950a388870291a230221c08a66014381148d98051c1c08a6
  | 6, 0, 2 => 0xa440831425ad110e0452060a3ad07022982910ee008a60a44381158982910e04189688148870289a205221c52160a443811585800502284a35004408a128142910e0456060b7c887022980051c0450950b6c381148d88db0e045206
  | 6, 0, 3 => 0xa443d2022998110e4008a60a4438114d187110e3008a6ba148870201828e0e0452560a44381442582910e2908960a44381158d800e361c08a50014381149542df1c1c08a61c6c887022982910e045256001488a2e2558110e045096
  | 6, 0, 4 => 0x14707242940110e305175ba14881142582910e0418a60b94881142582910e5050960a44381159187110e045206001c601148d401522045095003838c0229428e221c90a60014707022940110e3090a588148870201829128045096
  | 6, 0, 5 => 0x4438a2e8140051c1c5175d014881142582e7221c08a600c0881142542910e0400968814881142582e622045096001488106254291bc04509600148870309400702291a050038381148140050e4852350a38887145d80110e485205
  | 6, 0, 6 => 0x237838c02298005221c08350a1c08a122d828e221e50a60044390022942e5221c08a6d2148870229800522051095001488a42254015221c08a5b81488702299e85221c08a60a44394022982e71c1c08a60044381145940050e28ba35
  | 6, 0, 7 => 0x88147070229a205221c90a6cc443811481828ecc1c08a60b78381148d88de0e0452060a3af07022998110e04534600147079429580e221c08a6ba147070229ae85221c90a62a148811425b3110e3008a6881488702cd800522505095
  | 6, 0, 8 => 0x8814887145da205221df8a60a388870289828e221c5216004438c028940110e3052156014881142582910e0456a60014881002542910ec408a6d014381148db4051c1c08a600c0381148d40301c1c08a58814381148dae85221c5176
  | 6, 0, 9 => 0xa3838114258291b60450960014887282940114e1c08a50a443921425b685221c08a60014381448d40110e051205001438a428d40051c1c0a25004438a428140051c1c52150a4438115b182910fac08a6221c601142582910e045096
  | 6, 0, 10 => 0x1488714654a85221c08a60a1c08a128d888702284a06
  | 7, 0, 0 => 0xb9888702298291bc1c08a6ba1488702298005221c51750014381148d40110e045205001470702294005221c90a50a38887022980110e3008a50014887022942da221c08a6001488114254291b61c08a6601488702298005221c0805
  | 7, 0, 1 => 0xa4438114258005221c0a25001488714857405221c08a600c088702296205221c08a6
  | 8, 0, 0 => 0x5221c08a5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xda9f1e892060c8fff9120b7eefdfb766edffff9f37978e9dc92060c8
  | 0, 1 => 0xda99120fffffffb766edfda991202560e17b6464da2560e17b766edf
  | 0, 2 => 0x96060d800060c8fff9f37b7eefdf928e1c8928e1c8e56fe17da9f1e8
  | 0, 3 => 0x978efdfffff5fafff9120978ebddfff912049b9b254811020b6464da
  | 0, 4 => 0xfedf5fa978e9dc0000000b6464da1a901e849b9b2568716230006edf
  | 0, 5 => 0x68dc97aebdd49b9120fffffff6871623b6666dbb6466dbfed9120
  | 0, 6 => 0xb6464daa566e170006edf0000a05b6460c8e569e17d20f0c8ffff5fa
  | 0, 7 => 0x978e1c8b6464daffff5fa0000000ffffffffff9120ffff5fada9f120
  | 0, 8 => 0xda9f1e897068dc2560e17ffff1e8da9f1e84899120a56ee17978e9dc
  | 0, 9 => 0xfff9b25df9912000064daed7fe37b646edf978e9dcedfff37df9f9fc
  | 0, 10 => 0xfffffff0120a05fff9723fff9120e56fedfd28f1c848991209f9e9fc
  | 0, 11 => 0xfffffffdf9f9fcfffff37ffffffffedf5faf76fedffffffff6871020
  | 0, 12 => 0xffffffff7effdfe56fe17089012000006030000e17206060300000c8
  | 0, 13 => 0xfffffff0120a05da9f1e80810020ffff9fcffff9fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80ffe0fff245ffff0000000c980fff245ff800000078c99cf802440
  | 0, 1 => 0xfff001ff80ffe007f001ff8000000000000fe4245a07f001ff802440
  | 0, 2 => 0x600018000ffe0fff001f07fc99f07fc99f000c980e00fe00f802440
  | 0, 3 => 0x78c99ffe4245aff80000078dbbdf800000000dba0f803660fe4fffa
  | 0, 4 => 0xfe4245a07fc99f07f001ff8024401ff01ff01bdba5f873663000ffff
  | 0, 5 => 0xfffc07bc99d01bdba0fff245ff803660fe7245bfe4367bfe40000
  | 0, 6 => 0xfff245fe002400000ffe0000dba5fe42440e000000f80fe40fff245a
  | 0, 7 => 0x78c980fe42440ffffffa000dba0f80fe40fe40000f802440f80fe00
  | 0, 8 => 0xf80fe40078001c07fdbbffffffe0f80ff80000dba0000c800078c980
  | 0, 9 => 0xfff0005ff80000000fffaf80fe60fe4245f000c980e00ffa0078dbbc
  | 0, 10 => 0xf80ff8001bdba5fff0003fff001fe00ffe0e00ff80000000007bc9bd
  | 0, 11 => 0xfe4fffaff8fffcffffe00ffffe5afe4fffafe4fe5afffffe0f873660
  | 0, 12 => 0xff8fffce78ff9ce7ffe1f01b01a50003663000001f007000300001ff
  | 0, 13 => 0xfffff9c01b0005f80c9801870063ffffffcfffc99c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 110 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 110 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 110 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 110 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 7
  | 5 => 389
  | 6 => 368
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf670e938f5d83a29f4bac042dbb14813aecec01a96f25511565c4ea0
  | 5, 0 => 0x270e035026feee3c2594ed48255aeae324d0b22d24c23bd42312171622bf8e6e21b9ce2920f93e131dfaa2761ddc5a801dd19c921d5047211c06affa1bc0a5f81ba860871b61f5401b4aab101b27f6e91a098082199b7a79190e2cc317d6235a177772a2173d744b1634da7015a8c711147a7c80145017b213b87aed127fd0d91268c0be1123e391107f9fde0eee23ac0e40e8740db01a610c54ff130c1223340c043cb70b4837cd0aea80a90abea6d00a5da39d08fa2b9308dfb5ba086a0b4b07d3b0170774ff5f0743171b073b0108067320ff0653fc8e064b4e4405ec9d8c05b29f3504192ac503c451b903762add027d5d9600c23abc005e0546000945af
  | 5, 1 => 0x44afdd2a4441741444172e1b43ef412443e2c35c4362163742f70c72426b12b741a6179f40fdbce53f360f1a3f0a35413eac6b023e681cf73e538c033db80dde3d595d263d1f5ecf3c9d8fd83c9323513c656f913c60f78c3b1ae6b83a852dbf3a63ed503a053c9839cb3e4138e83da238a1b82a3861f09738033fdf37c94188378e9dcb3756a90f3706b42d3701617f36bdfa00367aa0ce35b5602535133482347a857334529239333705e9331cd08432e4419e32de71b932c201b132be1fcc328421753206cabd30ead967306431562f349eed2ed5ee352ea9f7bf2ea458b02e9befde2d75a4bc2d4848ec2c550b832900eaf528a8f59c279d6687273a49cf
  | 5, 2 => 0x75f1a61075182e5b7517cdda7511396b750176d074b91d22747f1ecb743791197436b1e972a01e4f715a0d7b70fddbb0704d8eb86fc17b596d801e426d2bd0586cfe4af36b055cb56a9bb9f1689b67316802b8226794f4ad672a002a66ad73996621603a65946f84653667d86504854a63b4cb7f63a6ba466207902e5f25ce725e25ce055e03e53c5dd7038e5d4af02f5d3e547f5cb241205c53d9a1568739e254f392c754b99470542f9d135365b75c51a88ae2504427884f5b7b764f235b2f4f08a7674ee095ee4ea041a94e6a9b004df625ac4d9774f44d7309434d5d769d4c67e2d4486463da4805b32247cbb4cb4700071a46c31af046494fac45816c3d
  | 5, 3 => 0x9bd1c6319b3917229b07e07a9a6f316b98b204f197e650a697a96b16974da1979743d59d973bb4199515326194a121dd947c835294430bff9379d5ed929300649279d5ec9268c308919868fe91581409908fbf909003ac318e65440e8e12c7398dcc94ff8d74ee898b4dc1478aec3d6b8ac13ddc89d0a8c588af91ae867160cd85f41953852951698513acae8485e9ff845875ba840320aa83bbc74e83a46ff2836a719b82bd0fd6825e5f1e822460c781be97b47fe9bbf67d614d2f7d5789437cbeda347b674cfd7b0ea9617ad04bbb7a9e2d347a4b533c79f9b34f79e7ebc879d46dd979485a7a791868ef788d0285788c5590782e51cd77f45376766b0c76
  | 5, 4 => 0xd033fa3cced4c182cd37041acd086961cbf4f987cb387fc4cb148ce2ca512183c9620e3ec936830bc864cc76c6fd700ec11e0010c03186f9c00e9ca1bea92526bd7690edbcba5779bc6778f2bc5ba6c1bc21a86abbfaae96ba55235cb98823fbb87b44d3b8671c91b64945dbb638308bb4e9ced8b39c8c71b2a785d3b20ed6c4b0c5b12eb05f40aab00c295eaf7648c1aeea3562ae95cdc0adef8dafab57551eab4e99f0ab447149aa62ae59a9a98d54a9a6a96fa963bccca864a94ea6596376a60c7687a5a60e5aa5475da2a526aea6a5121db2a50d5f4ba3975207a36e1e3da27c492fa0dbcf389f50eb269ece05719e9d4b659db7f1b39c7a28e19bee1582
  | 5, 5 => 0xfe0638befd3c96d1fd0db40cfb48fe7ffb3eb58ffb19ee34faa60680fa8cf995f8dd4277f67fc2d0f670adbcf615e4c0f5f3af71f5772555f4e84be9f287e9aff15e3fc4f0bfc779f09bc323f006d26cefce870cefb47ff1ef6e235deea0b1cdedfb8c94ed9cdbdced710b64ed62dd85ed57c3e7ec24d236ebf7740eeb7aa766eb32258dea51e7adea159c91e812ef2be3e339b9e3c1d732e335c3d3e31a4e8be255572ee185b838e183980ce0fd5f72e09cb756e0048941deb2e525dc988a39da74eb84d9ab05cdd938f64ed86beb13d81e6830d7dfd7b4d7b95473d793fc0fd5323613d41e7cdad4063ec3d32a780fd2efea65d2573b56d1c21e45d0d00c1c
  | 5, 6 => 0xffbdf3afffaad520ff7096a0ff501295fed5ddd5
  | 6, 0 => 0x335d151e332976b233054d3b327c7d04327939dc32624a7831bc29e331a0703c3159427d2f9ed8a72f8f29322ec86fcd2e2278742d89c9652d3836de2d299f7e2c3cc1332bbfc55b2baa31592a6173312a001576297cde202962e93a2839a410270d52a326460bbe25a9ce352515ed73250b55ea241d2fd824000e6223b7f5d721bc99d521232dd11fc635d71f28ee071bde04401b386f901acbddc71a81b71a195f74301944d73e1886e889183b55c517df674a163e719b15e1bb4f15d43e8b145db8a3145017b2121598db120450360ef334200ce92d6f0ca0ed460b8b0e640afefb0509e2638508f8b390086a0b4b047f88ad03b5e5e901fcf0900182928b
  | 6, 1 => 0x6455fb3363fc740c63938dbb61c1332d5f542ded5f3e9b105cb8b8815b9ff6d759e07bb959ccaf0c58b4109956506d5d55fcae2f5544cc8453fa00c9524699ac51b16e51504cdaad4ecd458b4c65983e4b29f2c94a9ddf6a4a8068e14a751f1f49f4558249d06f9e49ca3bc9499f19ae494068f649066a9f47134071456c2c50445f2c8b44460e5c44099ede438ca306437d8b7f433ec29143008fa742a3d95b41fba8d241be9d264149bbcb40bda86c40a3b386404a676a3f0a35413c194ee43b801f053a9f8aff3a70a4053a0288b9399ca66b393df5b3390efd913903f75c38cf9132383c175336487f01358d480d3537f899350dc92d34e41ba734d6177a
  | 6, 2 => 0x938a298192bc0a07928b0726924f73ad9132a113909f68128ef3375c8e58c91a8d049d6d8cff9f0a8c7e9ded8b14505d89df5766887b2b8487b145cd85f41953856ec4e78538e25f848fb5f981be97b4818a6f76817645f381340b78812471ca802e4f707dffc10e7d1812c87c198fe07bdf91897bb833497b411bd77b0ea9617aa3c06379dce42379bff56a7985f713788d0285782e51cd77e3282075f1a6107497df5e747577fd744bcd4e741ae38671d7fc4b70ac85fd704f405f70235e056f6675296ed843656e66862c6cb46a0c6b153e3d6a00ee9669393e0e6921a5eb68bba3c76888f6dc67fc7d5967f91058672a002a66c80b75653667d864c593d5
  | 6, 3 => 0xc72d62cfc57e2f84c5351c19c50133acc3e18351c2be4c71c2a4578bc1ca31ebc13e1e8cc0e48d2fc0ca2c5ebf994fb8be12207ebd4d74f1bbb03a6fb9bca21db79a6cebb750cc4db70e598cb67a6c83b61bbbcbb5e1bd74b4e69fc1b479dde1b3df100eb2546301b1bafcbeb0b46aecae1a988cadbd5085ad8e852dac092051a9fd5440a9f02eb6a963bccca9550c6ba8c1066ea7305970a6e0c42ea6821376a648151fa5e25b97a5176a28a4d17b18a3491945a323d1d6a2f356d8a294aa3b9ff788ff9fcd8f409fbd8aa89f9677639f6683e59f50eb269ed5c8239dbadd429d0710b099574d2198c15e1497d046989744333996d99fb1964dbae1957dc1d3
  | 6, 4 => 0xe63be0ffe5bee527e5537acfe46d508ee3c1d732e37bfdece3620906e335c3d3e256c2c4e2484714e23bf65ce2065f60e054aec2df966d64df94332edf8fffbadea8d90cdda09adcdd59c1a7dcb037bfdaa4f1e7daa42842d8d4ca31d8b6a7a5d857ce59d83c1b22d6cd5221d6396dbcd5fe33e3d5faf238d5cb093bd5bc71e4d5a5aaa8d5624329d55fbb98d5378f5cd5012384d3b21256d3798aa9d35f95c3d234bf31d210ff83d1df93b0d1191397d024a320d01a9b85cfe0379ace921bc1cd869d24cd133ccaccee59c2ccb48c12cc9e836fcc3269eecc003137cbf4f987cb842584c9e58da1c99fd69fc979af31c85e8718c7d0788ec7ac3e4dc737c97f
  | 6, 5 => 0xfffcab18ff343c92fe5e4c57fdf10938fdca179bfd612177fcca172efb738a5afb534a36fb48fe7ffa48bb30f66afed4f47d156af46fc3d1f3be30b9f3ab496ff3682546f34c98b7f3129a60f2f4b397f258726bf2500e80f21735f1f1fa7d4df1c21f5ef0bb3d21f09884d1f05e867aee94612fee5bd914ee343dd0ed5c34eaed448ad2ecb2ab02eb0c2bfdeaf3f0adeadda77ce828ad6be822043fe7e81ae2e7ad1545e72101e6e708ad03e702f0b4e6a9fc4be6804f56e66ffdf4e66f4d47
  | 7, 0 => 0xe054aec2dda09adcd3b21256c57e2f84c2a4578bb479dde1a323d1d6938a29818cff9f0a6921a5eb66c80b75433ec29136487f0126460bbe1acbddc7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x38400006488000006100000142060003840c000108000040100001002000003840400420808000a1010018820600200404002008080000003001002040002840800208810000610300000004003204040042080000851030000c2044003880192201003208020100004204400288021060900b2084201
  | 1 => 0xc1103000802060000840c000308080008100001822020000840400000008000a100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x61440c2040
  | 5, 0 => 0x3572cb58334b54f0d44d24501ce3cd3c31ce34c2ca243207
  | 5, 1 => 0x34f51e2dd4093cc6994dc45b2da3c82cd40738d0c3597658
  | 5, 2 => 0x3463cf14f80734b3c752060e34981f6da3942034133c14dd
  | 5, 3 => 0x1d434f81841b31542138d41b6882cf2cc0cb1ce34b68738d
  | 5, 4 => 0x6031c734d0e438d0c330c34d0e32d71ce80d2c738d843822
  | 5, 5 => 0x4031cb3ce34f4133cb65c8cb86055b20f2a294b41d3e18cd
  | 5, 6 => 0x41b2cb2db35a20738d7cd2de7612da4480dd8a53e13d685f
  | 5, 7 => 0x1cd1cd21b0c835278b74f28f24b3e065c1cb3530dd84b204
  | 5, 8 => 0x34b2433122cf5cc48b3cb0c34c738d2cd39f6177cb30c38e
  | 5, 9 => 0xd050e7cf2c82cf6545c360380734e3590d43c33df40379d
  | 5, 10 => 0x5082805994182cb4cf80334f38e3e286551028c50f1cd348
  | 5, 11 => 0x74a0e11d635f54d3cc2213da3037c77c234b1ce0cd4c32c3
  | 5, 12 => 0x1c40d490
  | 6, 0 => 0x40b2d041f42099f6d22d09cb7cb99f50b2e294b4102df321
  | 6, 1 => 0x2e164c7214102e12cb6c87d07cb2d02cb7d32d04102df60b
  | 6, 2 => 0x8cb64b7214274102d070b8527cb2cb6da848a1341064b414
  | 6, 3 => 0x2d15cb7cc42584b51f85055f2cb7e12d02e12df2db6882df
  | 6, 4 => 0x85568885f8505c340b2d040b2c342129f2e14e14217d0421
  | 6, 5 => 0x41f84b80b2a0a2131044b2d059041fa1f2c881041684b28b
  | 6, 6 => 0x8d72d42e16da20b3e640b4d058b85f0df855a262cb2d02d3
  | 6, 7 => 0x41f2502d07e296140b40b7e12df2c738d2df2dd41a2d12c3
  | 6, 8 => 0x3dd9d82cb40941041f4278dfa212df4102cb8e77d02de7dd
  | 6, 9 => 0x61098b2d06107cf85f41f2902e140b2df7a185d7c941e2d0
  | 6, 10 => 0x2ce35049084c7cb5a17d52d02cb2cb40b84b8a51e238c34b
  | 6, 11 => 0x7e144b3527d0521a212cb8c7
  | 7, 0 => 0xb84b7df7cb421850850410
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 1 => checkCutEntry dom_45 roots_45 6 s ws hint
  | 2 => checkCutEntry dom_56 roots_56 5 s ws hint
  | 3 => checkCutEntry dom_57 roots_57 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 20 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 20 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 285 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 272 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 285 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)) (range_split (range_split z5_208 z5_224) (range_split z5_240 (range_split z5_256 z5_272)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 164 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 164 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 22 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 22 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 9 := S_61.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(16, 0), (17, 1), (18, 2), (34, 2), (19, 3), (20, 4), (13, 5), (21, 5), (22, 6), (38, 6), (15, 7), (23, 7), (39, 7), (40, 8), (13, 9), (42, 10), (15, 11), (13, 12), (44, 12), (15, 14), (46, 14), (16, 24), (17, 25), (18, 26), (19, 27), (19, 51), (20, 28), (22, 30), (56, 24), (29, 25), (58, 26), (31, 27), (29, 28), (60, 28), (31, 30), (62, 30), (34, 32), (40, 32), (48, 32), (49, 33), (34, 35), (39, 35), (38, 36), (44, 36), (52, 36), (39, 37), (45, 37), (53, 37), (40, 41), (45, 41), (42, 43), (47, 43), (49, 51), (49, 57), (50, 51), (55, 51), (56, 57), (61, 57), (58, 59), (63, 59)]
def r1sG : List Nat := [16, 17, 18, 34, 19, 20, 13, 21, 22, 38, 15, 23, 39, 40, 13, 42, 15, 13, 44, 15, 46, 16, 17, 18, 19, 19, 20, 22, 56, 29, 58, 31, 29, 60, 31, 62, 34, 40, 48, 49, 34, 39, 38, 44, 52, 39, 45, 53, 40, 45, 42, 47, 49, 49, 50, 55, 56, 61, 58, 63]
def r2sG : List Nat := [0, 1, 2, 2, 3, 4, 5, 5, 6, 6, 7, 7, 7, 8, 9, 10, 11, 12, 12, 14, 14, 24, 25, 26, 27, 51, 28, 30, 24, 25, 26, 27, 28, 28, 30, 30, 32, 32, 32, 33, 35, 35, 36, 36, 36, 37, 37, 37, 41, 41, 43, 43, 51, 57, 51, 51, 57, 57, 59, 59]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [69540872454144]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 4
  | 5 => 465
  | 6 => 1586
  | 7 => 1317
  | 8 => 297
  | 9 => 24
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb11b5b91a48f8c9a8cc8b982148baa68
  | 5, 0 => 0x1f29e43e1dbeebf71d4c942e1d2e24891cded7cd1cd79af01ca44fc41c1443901ae33c011a1cef5019f5b3e5190065941834a022182a3ad018251faa1816a08b1772f33a176f41191714b4cf15b96476157b9ef115798bf6156b8d1f150b42f514fbdc1114b4edcd14af380b131cf5251295d3151265d230124f6a3610fa6e0b109b5fc7105f318e101bcf1b0f1153330de1451e0d6b7f090d6635f70c89b3c00b866c420b36454c0a43443b09232c7909039dd308cf33fe07f63bdf0773ad3006eef08b061f6e1505ff4b9c056f6f1e054998d504fd7bb604f590d7044054ac022d79a401d14d9f01c93d83016a4a3500f7f26c00df2f2600956f100079ba77
  | 5, 1 => 0x4608cfdb45a18545455b3fde4544b94c4429808044206d9843fe1f024180c6984135ea0440fbc3504099173c3feb52973ebdbad93e3654ed3ddd95ce3dc880473d8ac4b53d3cb6b83b19e4683a33b65539935a1f38faa2a338dd56b9383a5c173772666a371c42f63709f2dc365198d5346341c5345e269f32d6314d32cfe9c1327105a1315b6fd0314a6379300a397e2f76b8e72f366e882f2d494c2eb0a67f2e49a25d2de7f7242db50af92d59931f2cfe52752ca89ac32c357e992ad3b79d2a7785b42930eb6a28a3c72a2890367828623add27efe31426d1541926430642258ab9cf24e8111f24e25c6124de996622de9f4522b66305222b197b2041da98
  | 5, 2 => 0x6944238c692fdb29682936c067e940df66759ce966348e5765df1bc664ab4afa64a0cd20645dd4a76430c45e64037f3d621dda56621b1bff61bf10766005e6665ffdfcb35ea275e55e8507195e84a3e65d8ec3835d44fb825d3fe05c5c24598c5c23fb475ad1876f5a01873c59c3cbaa577aaa3c57091c7f565ab4af55e4a56153ebb42652d4017e522aa063518d6734511b0f6b502713245025659f4fa783384f719f324f6c840c4f6269094edecb554ebc236a4e76eff44e4b51c34dea55244dde472e4ddbc1d24cc6d8474ad0be594acea4644ac9893e49929a14498ac919492ea90248dca42e48c3686647e8d88847be799b4749b389470cbe9246a0c480
  | 5, 3 => 0x8ef611028ea589cb8dd59df58d6ae1d68d2f45698bd858a98b4fa11b8b10a9078a7216788a0cc94a88f5a3d988f088b388d4cb96888f78dc887c4bae87cf700b874e8aa385786b12847a222283e0891f83a68fb5835598c283313b398317dd3082aa967e81e16be981a817527ee529ad7e1b55657c6ec06b7c0d621b7b2aa9eb7ab9eeab7aad56be77c7c31476d36bbe766113f575881bd67543426b750fe4a974a86d9374486d67742d2ff57424cfdf7353685972f0e4fd72d97ff7718b24cc714523807118cd03702f2e496fd59d7c6f8231a86f0d08736e2187c76e0c62d36dc66e296d5416606cabb8f26c05367e6a9ff3856a51a0206a4be25069f5db4a
  | 5, 4 => 0xb889e2a4b81c0fc7b77130f6b684f66db56bd3a9b4e835f5b48effdfb1e06400b0390bbbaf0b08abaec1503cae1ad020add06895ad78dfadacf02a87accf8038ac9556c3abe9b9bfabb9a846ab48da87aaff1f5eaacd992da90502d5a8098e25a7b28efda6a3d810a68a7473a6503635a5a5b8a9a4cc7b8ea480fd5ca3ea240da3a5d966a2bfa0dea1ff870ea191e475a05ecaec9fb5090c9f1fe61c9efd7bbd9ecc92459e6e6ec29d066d2d9c75142b9bbfd2e39a4b59019932ccb49904beb798c6e8b09894d66f9743870c9705498c96a827e6968430d59532af4a943839f493bcee1e9381cc0e930c72b3929a1aea91c122cb9075af1d900e7cfe8fa80a1b
  | 5, 5 => 0xd45d4077d41a8663d3d746a3d3b397e4d332b5f9d2fbdfd9d25972a0d0c806d4d07a3116d04d43fad036a050cff8e4becff69362cfc1303ecfa0716fcf9b5649ce59d725ce54bbffce023473cd8fdcaacd6fc753cbe1476ecbd73648cb9c29d2cb740b49cb539894ca0ae2d3c8461345c7d4e935c7aba059c7a80eaac76ef30ec759a29cc4c0572fc3d76f2fc3b4734cc3768558c34f5c99c320d78ec2ce1695c2a9fa99c105d76dc0c7e979c072ec41c030c639bf224e34be6c2c5abe4ac341bdfe26c9bdb1255abd9ac527bd1e8ce0bd0de47bbbee2c70bbee1001bbdd31babb997e48bb7aae5ebb153451baa775b7baa2dc88ba563222b8cc127fb88e6790
  | 5, 6 => 0xf80639f3f6fa0d0ff6d4653cf614393df3dfe1f1f3ba610af39fdbaff39ac089f3307391f324961cf2c212c0f2acd4f2f1abfdf7f0ba0fd3efbe6931ef34e6ceecf1a4e3ebd66441ebb46981eabeb124eaa7a910ea958ae2ea3b3b68e9c8e39fe98106e8e8bc89e2e865f876e7f68fc6e76d11f7e6dd0949e65384dfe61f112ce60dee03e5c2a5a3e4f898fee45e0e1ee3ccb81ee3a7fa03e3892f74e37442f0e3741e06e264916ae249ee3ce22da8a6e0788b91e067d8c0dfed7a41dfcd506ddfaf8c4ddf072edfddf0ba61ddc3de93dd1eb48edb1542b4da8d4fd8da120c27d98f20d9d81638afd7b3b553d5d55b77d5b5d324d583379dd56303aed4795043
  | 5, 7 => 0xffc657c3ffb180a3ff0ebfcefeb65770fe3ab704fcb19286fc6023effc065762fafbd7aefaeb4f3af9fce588f9a9c091f9863717f972b463f8c2d51cf87da3d2f878ba83
  | 6, 0 => 0x9fe35bd09fc07bf09d188d209b746fd097d4dc4097b890d097a98090950fac809296db308cde7e108adac940889d26708863d40087412c70867ab4808400b3e083b54cb08398e840823a4d307fd772d077f482b075a7b740751b6110740c2760733c968071cbfe206f1dc73066d3f060652c40f064e3f0506478f4806071a8105faa89a057c4297057b6efb05123b6e04ab5bb504a932ad048f0ce904689be60424eeca03ddfe97039bb04b03796361036b5e780343d3130327be4602dccc7a02dca31d02d7fe7702d17b4a02c27330028ea1fc02476a19020c753601f8832b01ce043e011863120113ac0500b81e3d00b7d234005262f1004494e9003609f0
  | 6, 1 => 0x1100321e10f8d08610f67c0110c11899108d56fb108072151047d2860fd54e880fbbb5120f9a1f1c0f92dd450f5fd7bd0f47b66e0f39d7cb0f23c8820ef274180eea4adc0ee187360ea7aa240e9734c10e93aa380e6838b70e5648a30e54c2180e3ab1820e25eb130e1032bc0e041c470df5f3860dd564430dcdcf9e0da947fb0d8e464c0d857c160d839bbd0d7451cc0d446dc30d397a6a0ce409300cdf040e0cd296750caebfee0caaa39e0ca1f6ae0c93d5f30c7b48900c4080ab0c3350430c2933e80bb6dc1f0b6ed74f0b6af52f0b6825a40b4fb7bd0b4757a70b4114960b40bf250b2da3630b1d876f0a75f0210a43481d0a1995440a147a1e0a136cc5
  | 6, 2 => 0x1dd494871d8a003f1d5dba1e1d325fc51d1ea7831cef32921cc312111cb8aa511c9fc74b1c9af2da1c65fcab1c6269e61bc826711b9d69451b95fb621b6f4a6c1b4992a61b1f62611aad0a981a56bbe21a53c3011a3eea021a3a64f81a28b02219cd1e46195b463519504bf51903f3b118e3578118ddf42c18c91b2d18319dc418195aff1808eb211802f5101760e0611736a8bf16845f32164d846f16296fa7161a461716120769160fe9251607b175160630d815b6d93b15798bf615642932155c635b1517a15214e5834d14d8d1fa14bf968e144c9ea412729965126e9f5b124d31b31236e76e11dbeba011bacb91118138eb117591431133706211189875
  | 6, 3 => 0x272f452c271f6d17271d110226ca91e326be4722269fb12e25fa3fed25c8119325b4900225abbe0d25a33409255a68e825365369251f965524fd335f24fb8ded24f1ce8724e6fa2024b1cbe824a6142124979b83247bad592467d0fe241c727023a9c780235ea3172335adb7232b069022fe8c5c22bdfd6f22850d93227228e32267b868224ba5a62244322e223f170821de073121949e40216eb1d72107e55220fc5a0e20f51a8220b0da2a2091f6e2208711d820765c63206dc794206cba952046f4b420352269201f9f1920182ba12013107b1ff1e3f51fb200a41f776ff91f48ed931ef1f7d31e87c0ce1e76c2501e71126b1e3308ee1df5a3d61ded66c5
  | 6, 4 => 0x31af6565318c8f93317da2953172c81b316ea087314e7ee7313868f330cc193b30afa3e630ae2a2e3087e9633055547c3030855a302d4a9e3007566a2fb7dabb2fa8ecc72f94fea12f7a1f292f60deb62f3f92682f19cddd2eb9e9312e660ed42e59e0de2e385d432dd5fe772dcaafae2da6b89d2d4ce9c52cea7eb42ca89ac32c8de2a42c84f2ec2c6f5bbb2c5b1d1e2c5204422c4617672c3e0ed32c2bec832c2570612bedc5d12b82e5772b2cbe0a2aded6172ad870cc2aabc9902aa393332a4849b72a20e39e29ce110a296b1bf329490eef28fa417628623add282d00c6282a18322829c60a27f5688927efe31427ce3234277427a0275bda6b273152b7
  | 6, 5 => 0x3ac8612e3aafc9453aa344503a3f7b983a3c85f83a18e10e3a059b1839e4ae63395fb6973954b53a39092d083906dc3d38ce7bcf38b46c3d38a3387b389ef52c388cacc0388368c4383a5c17380e1af037a32e6c379a7acf378ec308377ee7c737738a7d371c6b3f36e6240436dc7b9936d790d43654d6193643f4b236200385361803af360b23b035ef1a0d35d3ae8c3590f68a35370d8f34edaefb34aa34b0347fdc553441ee613428f4f5342163fa341d3c6633ebfd2233d8a31133afc0ba339f4b57331dd150330d1b3932eafe2c32e25aab32dbf56032ce7ac932bd4a7f32a284ca32692670325c23003258b10d3221cd1e3209c3cc31e129cf31daad0b
  | 6, 6 => 0x463818be462d907345a3072f4544d1e745407027451e4d4944f2f05d44c35bf2449996c3448e9c83448b2b1b447ce35544753e7a4444e7f443eeb64d43c748e2437d2188437cc1a84370984a430a69df42919bae429024e9427b9905426b624f41f020f541e5cbd540ff673440c2ed6f40903154407fa621406566eb40278a9d4023e632400329e83ff30f223f9cc06c3f89985f3f6eb4ac3f25fd303f1a17033ecd9d7c3e5b45b33e2a0bdf3dd719173dc65fd83dacd6bc3d69256c3d33b6af3d31e1423ce2c1c13ce193243c934a423c56e9033c1ff2a13bd2c6a83ba385243ba0332e3b73fcfe3b6e0b0c3b6c5d693b6b2d463b604aa13b161c643b0cabd5
  | 6, 7 => 0x5162d0395143f49a511c4bed511b2be45105dfe65098b976505a6aef5052da095024daa1500ed6554fee9a474fe6ecad4fac6a6c4f587b464f08a1884ed7f61c4ea8f3604e8f479c4e78cb724dfc4dfd4ddec60e4d8ed3794d88d0384d701cbc4d259c774cfc874f4cad02654c903a164c5a4d804c0b1b914bd047704bb187a74b87a4134b65ef3a4b35a3ec4a799f9c4a2c06914a0549f549f8eb244988f57849727e0e4910e5db4902ebc848fd3c8548f3d29748ecb6bf489da0b248817ace486b7145484d990f483aba7047f0c1ec47eb15b347e7a2b847e277a547bfc48d47a9131947a4bc13478d1cf347605dfe475b93834727d1dd4677a69c467546de
  | 6, 8 => 0x5be2def75be15e5a5baeffdb5ba75e925b45a6f85b3506c95af9f6f75ae716df5ad6fb145ab3ff7c5a990d205a7d12195a729bc85a0043ff59fa5b2859cc82615987f2eb59842822590a3b7658fcccf3589a85465872a8935856b38c58285f35581531cf580bd88857ea714157af2afa579eb597571d3b9057151ed656e966b156ce978556c4524a56aae3c756882d2e56841e5a565b9f97561fa53456180fad55fba6e955f2840455be26b255970e1f558eb42255660a6b5538894f552bc00f54f4cd7154e80c9d54a4565c548e238c541d378553df5a6353ae2162536973ce5310b43852ffb98252d1821852a718f4529d36265237bc1952030fc051c56450
  | 6, 9 => 0x66e3c1f666c2f93766c1a5fa66bdde116653eca766104feb65d9aaa065bc40d065a42b7365838acd657c5eed657743c76569eabc65529d7b6524bc3b650edab064f0a98964b2647264a23ad1645b96ef640ccc5d6407b1376403dacb63d91d9f63c18f17639183026366c5d6636566c0632ba17d632432d4631fc22f630dfc576303cf3662c4c7e16276205c6258e3dd62412a2d62318e466226d19c61f41b5e61dc0e24617883ae614a77ee612d6a9b61190f456100518760a1bd68607fc37d605add075f6c472e5ee03d625e917ad65e21adf85e16e1005df2cc385de30d735d78b3585d629b5b5d541f7a5d4f18e75cfb0bd05cedf8dc5cc42f7e5c9863ae
  | 6, 10 => 0x707ec0b5707ba8767051b66270311ce3701bc9cc700221d76fda28d76fbec51a6f9f04fd6f6af9866f64937a6f447bc96f37b3d66f05ae706f0101ba6eca62496e981af66e15d1006e04f38c6df6278f6dd9a7986db3253d6d72fe706cf7e33f6ce8f2e66cde323a6cb32e136c858b766c519c0b6c4e18946c3db7c26b9bd80b6b68c85c6b64a0c86b402f546b3d0e2b6b1180eb6ac7e8ed6a9e0dca6a57515a6a553dc16a3445e86a1e67a16a0d4c9969f79ff269a1621a699fbde8698e3e25697bfa686947043968efcc4468e9e49e68e5ab3168c2c63268be771368938c7168506e69682efad3680af149680069ef67a34a546777764a676fcbc2671b6c86
  | 6, 11 => 0x7a96cab87a64766c7a1d1be379dabe1879aa54e1799ba250798aee3c796c76047950306e794d5260793f7bd0793c24ac7937fd187907cd9578f8fed278cbb87478a00a1c789575cc7886a7097877809e786c39b477f9e1eb77ba599477b5da8d779b135977893be4772a3b4776efd835768c152b765fc7d87656a805759b84e1755690b57543426b752cf1377516465675134229750d211a74e6665b74af39c2748ab142747ef6a7745170c374413c5674297a2b741dfb4773b12bf97368726472f61a9b72cb6d8172a167ad7259cf00722db30d72009de371fa7bdd71df150e718f21f971626416715a93827158308a714c526c713493ef70e718c370b1a8a1
  | 6, 12 => 0x86ef59c1860fd7fd858f2038856f2ce785333c71850ca98b846fca968354467383522a8f831c8e8682bf8c4482476d0d82379d708230f0aa822062bd81d6d3ab81b812aa81ae0af4818a046181675eb981544802813e359e80ed631c80bc00a4807b0b53802b979e8026bc297ff330df7fe2a6ea7fdf11aa7fbddd217fa213347f88803e7f1673287f0cb0d37eda7a717ed26e517e8f99bf7e20fb0c7e12520c7dff91117d8764d97d760ca77d5a15497d3075cb7d19caea7d10a5ae7cf92a927cea6b917ce52d6b7cda86c27ccbb7c27c8a11017c58d55b7c398a1b7c2cfebf7c1b20c67c17b9387c149c0f7bdf6bf97b63b62d7aabb73c7aa551f17a9e55e2
  | 6, 13 => 0x8ec39f418e7f9b8d8e7e6c4c8e3382d28dffa78b8df6ed048dce82ad8d84135a8d73df258d6fb8cd8d4dd06c8d4d25538d466e798d36c1058d09ccb88d0880858ce94ede8cdacd8a8cb8cb548ca69e218c809c4e8c0e44858bc55c028bbc844d8bb335ec8baea50a8bad43fa8b510bac8b396a198b301faa8b24911a8b2227288b0269b98adce8d28ac263778abd48518a9e89748a52fb598a14be3d89fc87c789ec133489ea70d588f5a3d988f088b388de2e1a88c1f73f8885fcc388753f6b8874d7d5886d7d568865289688598de5882e9b238825b57d87ddfdd887dcf2e387d1b6a28794bf8b8771ebfb87624bd587609e668745adfe8726e30c8706aa2e
  | 6, 14 => 0x9829adf7981a7a34980b527797e87a0b97b7f6d8979c423f97942fa09769b70797601cee973dfdbb9721d7d79708b47996d4086b96cb8921969d7d61962d1d4d96053d6d95d4da2595c82ee695c21a2f9597baec9576610b9561ce5695342556950fe5f694d8cfb194a9ffbd94a71b93949bfb38948420e29440ea2094118a7693bb99a09363fdba936081499357cffb932815ae9298cecd928f1356927b150692576bb8924256a0920dd70291ca5e1e91c4952891a463809154d3ca914374ba91347abc913463cd9100ee3b90cc485990ae125990a8bedf9066fd43905dc93690519fd8902357128fe55ce48fc335a98fb0ff498f9ffdf38f9b424b8f6422fa
  | 6, 15 => 0xa211bc4ca1f0748ea1d9e057a1917b4ca0f3480ea064839ca026259b9ff1bbc69fcc092a9f9e76dc9f6dfc6a9f63206d9f18c3a79f0f1b4c9eb6930b9e9634f89e24fc289df05f519dec6b599db8a1379d4cbca09d21d3649cd4c21b9cc9755a9c9f7fcc9c8ddb069c769c849be9a9169be4b17a9bcdb1869bc47e309bbdaff39bac048f9ba8fe949b9f20a69b9687a79b927b159b6f6d719b6dd9ec9b32d05f9b1fdbf49af59aba9acffaf39ac5a1ca9ab8d88a9aa94a149a8da8149a88a6469a623a5a9a534a019a4b59019a4680c199d66b8499bd0b2a99b9fed699b75058999dbf57997ca5569914948a9904beb79894200b988cd1fd9870b60e985c6149
  | 6, 16 => 0xadf4acefadd9ac7cadcc8c2eada72c3aad6a08d2ad5eb34bad1bfa0cacd8aaa8ac9e26b9ac6ce796abfd4371ab1326a0aad908cfaa8b22c8aa3f7cedaa38ae80aa0a86bea9cf006aa9b43808a99dddb8a98859f8a9862c48a98398f3a97380f9a95f4b9aa941e03fa914b719a913d47fa8886620a83146e2a7f303bfa7cf8dbea7cf13d7a755d9c0a753a356a724a0a4a6c18d8ca6b4c44ca683fe8fa67e5a53a655fa48a6503635a6305aeaa5dca670a5a12189a577c23da5056a74a4f7a77da4b798eda49ee571a49aa225a49586ffa488bdbfa41d12b4a4001064a3ac3b88a3aabaeba3aa8a42a3a8fefea34cc412a3074a21a2aedc33a27d5c0da2570b0b
  | 6, 17 => 0xb7879458b7737e2eb75e6be4b7441ef2b73d9198b72eea31b7277feeb724fb4eb67a7f46b60f0617b5ce501db5a3cdc0b565dfccb544d005b4dc2f3cb4982e90b482e82fb450ac51b44333b8b4131c24b3c6d78cb336cb58b2dadd7cb2cf7314b28843aeb24e850fb234b33fb233544cb205c3c9b1e50e4cb1c0fc83b1aca52fb1abdaceb173adffb16cf538b162b54ab13f7718b12923ddb11b5cd6b0e4e259b0ba252db0b6bba0b0385554b03177eeb022ed5caff892bbafcbedc4af5727eaaf4cc298af47a772af392853af23fb5aaf23bc72af2231bbaf1f7650aede01cfaeddf3afaecd7e4caecbdfe5ae93e950ae6eb40dae562dbeae4cf411ae4c0445
  | 6, 18 => 0xc1c6a296c1b62d33c15f9b48c1544acdc1397415c0f1bfacc0dc1785c0d4415fc0d42c5bc0c25b63c017203fbff18ee7bfb5eb9abfb2be40bfab2562bf7f371ebf287fe2bf161186bea8f73dbe881086be4ac341be43ac27be35607dbe128aabbe0dae65bdd56cd4bdb6ba98bda60b79bcaa173fbc98b371bc560f33bc4c1ab8bc307e84bc0a98e7bbece053bbd39be8bb9bf0b8bb7a888abb081eb9badcf0bbbab77c6ebaad22ebba346190ba221a0dba04a7adb9e892e0b9d8eacdb9c9fa74b9965671b9924fe4b98347cab96a3047b95e4d82b950645eb93fc994b91b8a2db902d3eeb8d0bccbb8a685d3b88c20fab86e73a6b8481d46b7a047d4b78acb1b
  | 6, 19 => 0xce2c7aa4cdce6aaacd907cb6cd830333cd774b6ccd601f3dcd390849cd1f1f5dcd032285ccfc0ececc5bb9eccbdf9e0fcba49ca0cb5842e0caeb5ae3cab22979ca38e79cca212df0c9fb2c0ac9a0c3cdc96b188fc92f73f5c9111307c90659b4c8f7b4fec8a0bafbc87df798c87b1b21c7aa712bc76b9716c743236cc703f850c69940afc68b5c6fc689107ac658f650c61a8d3fc6031f15c5fd5e6bc5f72918c5efdecec5e8d523c5cf5794c594a5bcc56c2a25c561c6b7c5470bedc524f044c52371dac4eb3a4dc4dc0fe5c4da023fc4b6f90ec49489b5c47c1ae7c420da3dc411d2c4c3cb228bc3a5c297c39f6a87c258d03dc254d049c1f63f65c1e67874
  | 6, 20 => 0xd87a2412d8752833d81c2bd1d8112738d80d9f2bd7a9d408d77f9102d7498b1ed72d7f8bd70dda5fd6f08363d65b2102d5ecf8efd5e042a1d5c23bc3d589a8ead57a701ad534696ed5001d96d4eb080fd4bc54ffd4ad4c7dd4a65ea5d4856199d45f3e80d42a4851d3f70a86d3f250b1d38cc006d35bc774d34364c4d340ef87d31a683dd2fd3355d2e3ae07d271fb41d267e605d22273b7d1bcaae1d188ea6cd18769cfd12f78e9d114979bd0ffbe9cd0fb3992d0f3880bd0c8ac64d080ebb8d07256edd04e4225d045f4b4d03bedd4cfeeae5dcfb7cd22cfb33907cf816258cf59c549cf2baadecf19b35fcf0f0a8fcf0b0464cf016a4bceb80499ce94ee32
  | 6, 21 => 0xe2995784e279bda6e254ebf9e24bcadae21a3b07e1f12c2ce1ec1106e1de81bae1bc35fde1b71ad7e1702c77e0ad50e1e0a44614e0832093e02e1c1ee028ddf9e0268683dfc81d7cdf6948c8df459f63df4468d3df075a4cdee10163dedc5afbde855c68de6c3b51de3fee15de1efd3bddfdce89ddfa6eeadd9c8fd0dd8b76c0dd73df56dd71a4dadd30e4f4dd235edadd15d737dcf66c7cdc88e62ddc8074d6dc7dc7a6dc674114dc4d7d73dc0b084adb9fb214db2d5a4bdb0dff31db0a5d84db093ebadb0850c1db04de67daabe456da932012da9205f8da5dc6deda56722ada2e2ce1d9b1143ad96ed04bd9679a8cd95920aed932fd7dd8d1a131d8a34e60
  | 6, 22 => 0xece0d81fecdb0a71ecc683a1ecba3d91ecb5d572ecaad502ec90970bec75bf5bec5377bbec13d5a8ebbd8c15ebac8da6eb979a99eaf0ebb9eae21cf6eab22f90ea92c66fea9282efea58708dea5557d8ea4cd8bbea29910be9f68946e9e747cbe99e5d96e985b134e8afeefce83d9733e7e867cde7ddd5f1e7cba210e7a6a958e79ed4c7e799e018e771bc43e74c990fe747ed67e7406f7fe7405c6ce72c7cfee71146f7e6ca0b00e6b6a718e65384dfe6401d0ae6364af1e62c13abe601531de5b9bbe2e5735e44e56dd98be526e36ee5155e41e50cdcece4f129ece4dd538be491c08de47f20c0e475372ee468dc5de4181793e3e92481e3ccb81ee3970e17
  | 6, 23 => 0xf842a1acf829c2dcf829b291f7c03bcef74f56bcf741a4cff7317530f720847bf6eb8e4cf69c033af6953f96f691e922f68e6eb1f68ace11f66733d6f6499a25f5c779c6f5c4fdadf4c57374f4b39367f48e8fe3f47b8555f467834af465b2caf4626824f436058cf435a534f40980e1f3c6b8f0f3b04063f346830ff3030679f2d68140f2c2e697f2826097f26bb668f258c9cbf201aa8df1fee0d0f1d0b43af1c3676af18935c8f1697e6ff160a8bef13280fcf0fe1a42efc3f0faef7540d7ef530eaeef30f9b1ef2c32a8ef20844eef14cb8bee9d3204ee732f25ee2ba447edfe663fed9b6870ed5be602ed2c94dbed29ec7eed072d29ed04f324ed00c7de
  | 6, 24 => 0xffd23d20ffaf3288ff7d737eff7945f2ff6542a5ff364377ff169656ff06ee29fef0dc7ffeabea4dfea1eba1fe99ebb6fe8fc07cfe6fd2b7fe69ba72fdefa92dfd9c3617fd9824b1fd7b7556fd5f239ffd57161ffd193dcefd17e396fd091d8dfd04ad42fceeb038fca58bcdfc87a798fc4eac59fc1db866fbf0f49efbe1474afbb3c4f7fb8ba988fb687579fb410d4efb34e3f0faf717fdfaef08d7fab503d2fa74ef2bf9ec632ff99b7209f9571130f94acfaef9408501f940621ef8e4b967f8de4afff848231b
  | 7, 0 => 0xd4b6ee40cf96de80cdf040e0cd9171b0ba17e6f0b1e92010ad3b3c10ab802a30a9cd3050a82b9610a7c0fd30a4b0a760a396b950a01adfb097f4255097e4be109503ad5094233ce093c1f17091d03a5090b2c3009019cd608c04d1d0809a08b078f4498078bce0107743e2a06de02a206d1977a06a21a960674bcee05d170a0056af0ba0567fa5105197825050cdc2204f5e95404de96e804d5ad05046f3483044904a9043d33b90408974203ac249f035fde30035a7c5f034befb90335143e02de27e202db817802d02f2d02788b3f026644910262b71c02470215023e56a50235e70101dd076b015f401000bcc88900b0c5ed006e76c60069d022000832f9
  | 7, 1 => 0x1a700ee01a0a201f19e2140c19d6e254196c97d4196939d2191c880718fa400b18ceb74518b26e22183e9502181b6ec817ebe64816b5a5a31664b13216432b4615d0d37d15613a26154ef3781534d9d4151b48d314f0be4514eee25d148b359f144ddb3d144845e613ee3f8a1395806b138eec7e1357233a133723d71301f3c112dd255512863df5128412671182c6e9116a64391157991f1149f222113fa3ab10cb32b110661cc410620398105eac740fee403c0fe3bfab0f8e1c700f5e8c8c0f47b66e0f35025c0f250b2c0eec34c30eeac9300ed51c0e0eb3ce750eabbbcd0ea36c260e7871670e4ee5f00e49ffdb0db9ad4e0d824fa00d80b17a0d4c9607
  | 7, 2 => 0x26be9d04267759e5262231292610be6e260c96da25fd7cc625ecd701256a0f8e252ce78025222f5324f10a7524bc32c9249561be24927c11249240952405f5cc23db531c2371f15e23439c8823419c1122df0c1522d12cd222b0f35f229c36a32273937422696ae8226708832252a772223f170821da66e821701c682161cccc214ac199214525f5213b8299211f0f8f2116d1a5210f796620fdc49f20e5768320dcd89d20182ba12013107b1fc35d531fa9b9161f90ec081f904b671f8c66fe1eca847c1ec106fc1eb747531e6835c61de93ccb1dd645d51da690581d64beba1d2962ec1d1a31a91cf266f11c59b8491c3914211b92525e1b5aa7ce1af5031e
  | 7, 3 => 0x31b52cbf318c8f93314bd99931411d09312ec4573123b9553102705630dc869e308f3f3f301c9a442f66b7c92ef501342ed106232ec8fcf32ec4ef602ea2512b2e8c3ecf2e82a4b62e8223a12e8028782e1add622d7eac952d6297c82d4fa5152d4ca52a2d494c552d0f62852d0c54cc2cfd4cb22cf761ed2cd43f8d2cc6b4a22cbfb75d2cba42b42c98e8d32b82e5772b7e36a02b1a13992b1859872aed83162ad101ba2aca669f2ab796802a876afa2a71ab6e2a71985b2a4db51f2a36f87f29c7eff62964de68293af780290c466228b9c5e42890b9ae28775b922856342428367018282e0aca27e89eff2794709c2773e4862730f4cd27018cbd26f49688
  | 7, 4 => 0x3ff1c3053fbcee743faa646c3f53ceaa3f4a96ab3f36e8fe3ec491353e4134ef3e3b5b583e209aba3e1352903e098a5f3dac6b2d3da5f8f73d1bf2473ca978dd3c7bdb083c71c0f03c026b2a3bf742e43bc16d393bb2c4ae3b8c770a3b8623143b68a5eb3b1437703abdf62d3a8e31643a458a9839f7320a39f5ae2a399fe3d539448f99393444143827a0bb381a72d637c41bdf379261a3376784763705812c36f03f6536c90eb03685a83535d91ad335823129356bd6f7355a85df354783f0353ffe893532e67c3512e719350fd96034b8e897345c4899344e464733ebfd2233bc2613334e08c7333fecef330c30de32d4864e32c1a86e32a284ca328aacd0
  | 7, 5 => 0x4b5abdb94b1bff8e4afc9a304af995ea4aec807d4ae809a44ac8aedb4aa1f8eb4a2fa1224a04c69849cc1a8349aacb7649573b074910e1cf4887d501483de49e4808953048076a2147f35d0c47d9436847a44d394794c8ed478a6e5d473a6d924727e3c3471b1a83471022a146d5cc5c46c815c94697f60b46928162467e11b7465db2ef461efa18461e683b45db788245cb854845b671184578b586448e9c83447f5f9c4479c38444753e7a4430510f442821814421a80f43f671994341459e433fa33f43176ffd42f9159c42e4851042cb687441eec1fc41c7939f41c2afc04183cd8d417ae7e740c0658040c01d5940a279c040a1669c403a600a40303e18
  | 7, 6 => 0x56882d2e566cc8b75638994e562ee5515629f48556167a0154c2ca79545cd2795454445d540efd8e53ddd8b053bb3b3953a08b6b538b28a7537ad372537896fb53561912530f681b530c82c252bc8da352b7c42d529d105252751fef52456c6452444baf52084b2c5202c82651ff788351da043651ccfdab51bee0f35144a1d55134061f511914bb50fc017750f4e59f50b8de39506f7319505de6e35002eb154fbcfe8d4f5d25924f5a6fd74f51f5cf4f0945814ee8180e4eaa1c204e9605f64e2ff7f04e1ca4aa4e1774d94dfc4dfd4deb64974cfc97b04cc0f5cc4cc021bd4cad02654cacc4fc4c8912274c7d48184c0ca2c24bd6d2034bd047704ba56ff7
  | 7, 7 => 0x63e9d651636a2e8a63494b85632432d46324045f62ef45bf62ecca9462d8cb5d62d0549d62cd139662bc2e5c62b0a60762adb27b628ed07362626a1b6245d479620de2ab6202b13b61d10b26610a6b9f609ba3ab605add076039f4e5601407685f79b28e5f1d34eb5e8e1ede5e86d97f5e5c21de5e186b815e0ccb575da385a35d1850095cedb5f35c6d14e55c5b53905c1281dd5bc7cc085bb9c0fe5b45a6f85b212d615ac1f24f5ab8a9c85a907ed95a79a54a5a63a30b59f6299659be790659b8afe2597b5805596d1f5a5909003c58eb648158d5755358a0e85658144774580bc5755791a2b85710d068570cca1556df208056d76f9056cdf0e356cdad2a
  | 7, 8 => 0x6fe136d76fd038096fc727d96fb38f086fa9bfe86f85d38c6f6ea19d6f5dcd2d6f4a377d6f33af006f2dc9df6efd96f16eec8df16eda19446ed13d906ebb12366eaee8d86ea5f25c6e6c12e66e49775d6e47cf636deaba066dcfec3c6dcf6dbf6d567dbe6d0f80b76cf644116c873f416c55ce416c1f86fa6c15105e6bc8e66d6ba3b7796b3a40b66b19924e6ac4e77d6aaf47ce6aa0f8326a85ebef6a65ec8c6a3cf0056a161b426a0bee0a69b46fdc69a3c379693978f968cf673f68c3f13e684f224c6821124f677c92b96772202d676ea31766bb724e66a3ea2066595d0f66319257655c4e5a652e1b4b65033ab064e38e3a6499d3346482e027640cd66f
  | 7, 9 => 0x7cf49cf17cdc43aa7cbb3a6b7c85f1297c8245287c34289a7c14733b7c13b1b47beafb7e7be3a4517bb448557b9da9bb7b5ee8917a9de2df7a46f2167a3e79807a2973c979e743ee79c81d3079966c99795de8f17901098278ebe05e789571ab785ddb127836797477b45ddb76dd9dd876c5f4a1768bd090768b95547625fb8f75fee2c375bb541d7588598475374540751cf6b275187efb751601bb7496671e748913ee7440dbf17432232573cdd90f73b0c3c173a727dd733dc54a7322a3cc72d87a3472a6417172897083728607ef723af4ec7225ef357223dad171541dde70f57a3e70e532817084376f70832275707fa6697026e8ed700eb7ac7001ac80
  | 7, 10 => 0x8748b5c58738119c86e5af2086759676865f7def86453eb985d2e6f085c93bbf85b0ec5685721f6a856958398534d079850c1a6a84ffc7a184ad754a847e6dca8449779b843b1d81841371a884075be383ee801283e90b6983cd5cca83b4153a838cae8a8369a80983365d7082cf156e82c9e5be82ba2261829f1014825b8c1e82578df58232e66481ffca6f81c08e9b816d22cc81573a6980c6784c80c0e55e8079bf36806d4965803b4860803b0f177fef01ff7fe45cd57f348d087f0835e17ec15c8f7e9f37be7e7211e27e62f7477e62e4347e4f04c67e0c2b787def11c17da6eaa77d760ca77d6f894a7d6e9ad67d4e9b737d4b8dba7d197eef7cfc430d
  | 7, 11 => 0x95bc737e95aea5ed9538531494e879569476218d946f1f6a944abafc9446a4a9943bc5969427350a940e413b940116c09400e2b0936eab47934ff48a93384e8a9323bdfe92b16635928e55a491ea244691abc493910eeaf79103db51907998f890630cc99007412f8fd91ed38fd721718f422b598f176e2d8f0596a88f03ca238ef1cae28ef0bda98ed3aa658ecc8e8d8ec451bd8eb577b18e642c978e6302838e61529c8e4b49138dbe8b028db470ea8d7f7abb8cbb13f68cb0f9de8ca1dd548c9621f18c5265bf8c3ea2158bf875f98be58ad68baa2aad8b90331e8a034f03899d86de8924325588d4431e888b0dc6888486d18851eecc882c496a8778745f
  | 7, 12 => 0xa1b636a0a18ed7a9a17ec228a1746973a120bd85a0c6eeada0ba2447a09e10d5a09d1fd1a093d74aa0855b69a04bf57ba03392da9ff06fa99f969a8f9f67cab99f2750fc9ed626a69ea8900c9ea6c2f29e7c15d89debb0569daa7bcd9cebfdea9c9eca5f9c926e6c9c72a3fe9c0635639bbb16a49b9703f59b8b23ae9b722fdb9b6f6d719b53791e9b4776929ac71f4c9a8941e49a4a5fb19a43ff8699d1a7bd9940d3cb991a12f198999b3d9897bb25983633cd9827437498199ee997daa60597d02f51978f795797671cb19752bd699728c2da9723cc6896f4c4e896f4423d96d72ef996d1ba5096d01321967891449664d730964ecda796391e1e95ebf062
  | 7, 13 => 0xae08364cad5eb34bad5c62cbad4fc582ad4fb26faca6d6e2ac2bb3aaac2a5629ac117481abfb59c2abdb87ebab840341ab6f266cab49c28aab377bdcaae729a5aade6832aabd1be4aab8f28eaab8de38aa6f4d85a9925c3da97a258fa9247907a8ca7341a82101fba7df1306a7aeaa32a7a2f9dda79c234da7737c15a76b4f4da7635bf8a73369e3a6c2e021a65c5f93a655fa48a5ef34eaa5cf2e4da5bca11da5b95329a5669223a54714f0a51a2d4ca4eccd03a4e8a56fa4c4901aa4b8a863a496d994a4461e23a4374f60a3c0280ea3aa8a42a3a74f86a3630873a34bbbb0a333f748a2de58f5a2dae39ea2d963e7a2c78c72a2639c5ea21c5613a1c22db6
  | 7, 14 => 0xbccbccecbc8b170fbc7cf0b0bc17a59abbc89be9bb96819fbb93a5babb7be6e9bb61a7a0bb0721dbbb047345bb018637baa1d6c5ba52cd14ba2a892db9dc7b30b9c476c0b9a7955bb9238bb6b8ddbb05b8ba750fb88b75e1b87a7005b8110090b80431b8b802dc33b7beecdcb790846ab7904f5cb72f4b60b6a525bcb66e7038b66aa11cb6468ad3b5dcda02b5a62fd9b5994a18b57ac8adb556e661b52bb7ccb41c7ea8b4122ae2b3c5e788b3aebd22b392fd0bb38787d5b384f1aeb34d471eb2eaae39b2a00218b244fabcb1ce41b3b18896bbb1200722b0d25799b07c25b4b05f3adcaf894757af88ed45af4ebf52af0656dfaedbeef0ae8e3c58ae593087
  | 7, 15 => 0xcb43ebc2caec8159ca4dfbccca2fa301c9d5a47fc928a34fc8c83ea4c8954fe3c87106afc81312a9c78a2c3ec781a45ac7230208c722d832c71e4066c7052d8fc6e378b6c6d01dfac6af14d6c677c7a3c64bb21dc62a8d91c603f258c5f72918c55ae50bc51c6308c50fba8ac4f8863fc4f17c22c47ed87dc45e3e13c43c116bc400d2dac3e97801c3cb228bc3b607f6c37da4e6c3689f2fc2e81ec8c2d2802ec240546fc22ee1b1c1fdb18ec1f2d05ac1da1e48c178d73dc1438dfbc0e33891c0c3705dc091cb4fc01cc93ec005c2cebfc27170bf4fdb04bf4c9ffabf1f539ebeab9042bea6fa69be620e8cbe42b3c3be1ca4c3bde3f013bd5c6ceabd197d31
  | 7, 16 => 0xd72ad921d6e43372d6c6c233d69eb6ddd62c5f14d5f02544d5bb2f15d5a576d8d57dcd7bd548d74cd4f28896d4f171c4d4cf5e84d4c47cd6d47a566fd41a6eb4d4041aecd3a8e0f7d3598fafd3427a69d30d843ad2e4209ed28e4c17d24b7a5fd23889ebd2136e84d1e84d7ad1ccab94d1967357d130e37ad10ff778d0c5354ed0b612cbd09d9fafd0773d02cff10397cfe7880ecf8ca3c7cf8c86c5cf73c5f6cf5ce3dfcf5b6342cf30a2b8cf203f68cec5b634ceb14ad0ce8368cace4058d3ce3ef307ce2e0464ce0fb18fcdebb28ecd88f915cd3b7bfbcd2dab78cd2585ccccc52a17ccaa6110cc4747b0cc2a050dcbb7dca3cba2641dcb64923ecb647629
  | 7, 17 => 0xe3f10501e3b2c1dee3ade435e38f2d78e3887ac5e3156161e2de9862e2d452cfe2cbffe1e2c5e4e6e287ab1be27b5cc0e27552aee26d9beee1d5d790e1b9431ae17ef874e06117b6e0336da3e01fc44de0165a5fe00f3e87dfce5343dfa40296df99d6a4df51b9fedf4f26fbdf38302cdef54073debd9ecedea08b8ade996fb2de91cd35de8b85d3de777e7ade3eec65de182a38dd74076edd71a4dadd5aa086dd01afa5dcc58ef7dcb0e478dc080ac1dbff3966db4fc022db43c94ddb423a5ddae9d0aada5dc6deda1a3f7ed98a54d3d92fb6e0d926fbd0d9137c0cd8df48fdd8c3bfbfd809fbf4d8006828d7a22de9d7466dfad73f0427d73b93ffd734ab98
  | 7, 18 => 0xeeddbb15ee6efb64ee2ae944edf11f4dedb8917beda6a622ed9720cbed7e275fed35b18eed04f324ecf958ccecf47dc1ecc7a8e4ec99ef6dec7303baec65e546ec160347ec127ce9ec00abf1ebbb6a07eb2fdf75eaf56206eabefb5eea7ebd3fea5edef2ea50b532ea0c4999ea04d650e9d302b0e9c558dfe9827d08e97f9331e973b10be918ecfbe8da8d48e89fb0f7e8667c62e85d33dbe83db3ace808bd7de7f62c92e7bd6f55e7bb413ee7a3eeb5e79d5b38e77177a8e72b30e1e6e489dbe678ec1be6457269e62b425de62b2950e5f31a72e5b1cf64e57aa2cbe542f83be4b55a7be4b15b41e4a90531e4966ad9e492a484e448243fe43c008fe3fc2912
  | 7, 19 => 0xf951f34cf90e8f31f8dbc959f85b0967f8458245f82e5cddf7c43d1bf7b4241ef7813a1af7756ad6f7625b8ff7153a95f6fb34a4f696936ef5d4c644f58ada42f5561490f5471d38f4d2a7daf4b303e2f4852323f476a742f467878cf436058cf41d9398f3dfa310f3baeb76f38d6f6cf3733036f300d86df2d187a3f2cbede1f2b77ab3f2a9e7a4f2a7c4c3f29802e9f28241d3f2389474f2099ea7f2091ed0f1f5e801f1de31ecf1d68744f1602d61f15bb8cef15a53caf1338859f100029ef0edd598f0ec13fff0d41a31f0ccf46df0c49457f0aa7ab3f093cfd2f060b86ff02cc33eefea5e8cefd2da43efa703a7ef7db586ef3f2368ef37b997ef2e6050
  | 7, 20 => 0xff4a5af6fef8a7f1fecb1094fe9a1802fe813061fe6ae332fe559d87fe188e5cfdb35f27fda63693fd676c26fd563f8cfd0512eefcc6b33bfc8c7284fc75dda5fc398a20fc1ba1ebfc019be2fbc33c2ffb8f4419fb88fb78fb6ae381fb2f5425fb2bed74fb2a38fffb266293fb16a3affabfb2e6fab40acafa8a4467fa62bffdfa5d4e62fa5803edfa4e2945f9f65527f9c44b15
  | 8, 0 => 0x2c9d909e2aa950482956deea28a5bcb4273fec7027018cbd26c74c062664b3212595651924c639ab248349f2241a19e723f62a9c22805bc72085ba6f1eb180c41da0f8bb1d291e511d0c61251c9e7def1c4478291c1a73291c1160c61c02e4e51b9b06e31b28af1a1ae55435196939d218ed5c08180f157b17b1544815303b88141724b9140ddc3213a4ccf012a155e411f61ac011b6e00f116979de106602d20ff3ab090eec34c30ecd7e060e9187990db3a33c0d4c5b2b0b54aaed0a9f6c030a6e47250a5133e10a4a180909dedc1808b257fc07f0d02407a3890607852a5a06940e550451cc9a03e5727601dd076b01737d88012e75d200f97fa3002afec6
  | 8, 1 => 0x7278be2072141cea71cfa26f70227bd66fb38f086ea16f056cd46e566bf5ec266bf2d3266afb3f026a75398c6952e2d965fc46bb65508c2c63e033f763e020e463dabd576131850560f82c4760c081b7604bbc7e6013f4555c5597f65b1760205a9a33625a0f56b158bcfd235514da2a53fc1e2652b235144d90f8004cae6cf64c8d80f44c1b292b49dfd619492e513d48a30f4844aae86243cb072841e4c45341817bd4409f8ab4408d44063cc117773c0f54cb3a9cdd1a3a2919be3889bf72387f886f38495668381d549c36fa74a835db239335895b0434f2dc2534bd92e33265f79931b30d7c30a941483069bd2d301ce7762f1086872dbb214e2d2b64b7
  | 8, 2 => 0x9bca851898a6ec6895f9626495ed985c95546bd094ea215094dbd1b49477c987923c767591e23aae90dec3a290c13cd39094369190761323906c6bd98ed4acb68ea1b5b78e3118c78d8425078d452c7b8d29a2818c48bc2d8c27a78489cc6f6c88e1d63188c8f86088c3fb858856a097881c49d686ac8c48861b4d85861a5c81860042dd857f37778513d73f84fccbd184b9a893824f20f6821d710e81a2fbbd816c4ed881684513807372d0801c3ae380067e947ec979357e4db8a97df614bb7db3707d7d57e2b57c3a52057b9abeb87a98c0657a076bf279e86cae795af5387937382478e4f5a276e1ad9c76374ac775e04979752fd48173a4843a7331ad9a
  | 8, 3 => 0xd271ba71d205b6aace8a0c3ecddc3d11cbdb705fcad7f953ca86cefdca65a18aca5896e9ca1e5d15c9ad816cc82a4e78c634e73dc5825014c3d7ebcbc2d474bfc2a56d3fc2621cf6c242cba7c2157f87c2100adec026c9e4bff74d00bebd2cbbbe769f18be620e8cbd880469bd015709bbb7e986bab4727aba421ab1ba11faf3b9a45e1db981579cb806c79fb800f691b7f96484b7ef4a6cb25ec8e9b1f1f8aeb1838f47b0b06ff8afebc5d8ae08364cad7136f2aa46866fa9ffad1da8fc3611a8aceb64a88cec01a889de48a832ed7fa64e8b36a5ef21d7a38fee89a1f4e361a0c6aa12a08ce91fa039bc459e60f45a9deb9d439ddb52d89d717a869c33cacc
  | 8, 4 => 0xfffdfc59ffb8a6fdff0a3806fd7d53ebfd76da79fc4e4806fab21684f9ef9b5ef8ec2452f87f3071f879cc89f8037aa5f76884faf6b22f67f63e7977f46969daf28c5bebf0715766f029aa86ef2e4d3dee9a4055edb87e68eda378b1ed03ec8bea57a2c0e6b7ca32e6527f1ce603756be5856fa9e2182b15dfcb65f5dab6ff36da025fd3d7a6873cd753c3f4d7455584d6494dafd6363344d5f72ec6d58f793dd35f5289
  | 9, 0 => 0xf61649e1ee12c54de5f2c308d43a869fc708d5a6c02871debc1d1430b40748eeb158ad0fb03b1c5fa42346308f8b65ae8302b3d677cbd1824e31041e46d957713f5575473e51fe3b3ddfa6723ba45360358f846f2b694f54242a74e0196926bf
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf5f5f5f5a0a0a0a0ffffffffff00ff00ffccffccaa88aa880a0a0a0a0a0a0a0affff0000ffff0000ffccffcc00000000ff00ff00ff00ff00f5e4f5e4a0a0a0a0
  | 0, 1 => 0xcccccccccccccccc0000ffff0000ffffffffff00ffffff00aaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f05555555555005500f5f5f5f5f5f5f5f5ffccffccffccffcc
  | 0, 2 => 0xf0e0f0e0a0a0a0aa0a2a0a2a0a2a0a2aa88aa88aa88aa8800ff00ff00ff00ff00330033ffffffff5555555555555555f0f3f0f3f0f3f0f3ff00ff0000ff00ff
  | 0, 3 => 0xff00ffa0b0a0b0a0b0a0b000ff00f000ff00f0ffffffccffff0000a0a0a0a0a0a0a0a0aaa8aaa8a0a0a0a00f0f0f0f0f0f0f0fffffffcc00000000
  | 0, 4 => 0xaabbaabbaabbaabb5577557755775577555555555577557700110011ffffffffaaa8aaa8aaa8aaa8ffffffff00000000f0c0f0c0f0c0f0c00f0c0f0c0f0c0f0c
  | 0, 5 => 0xaa55aa55aa55aa55aaaaaaaaaa00aa00f0f0f0c0f0f0f0c0aaaaaa88aaaaaa88f0f0f0f0f0f0a0a0ffffffffaaaaaaaaaaaaaa88aaaa0000ffccffcc00ff00ff
  | 0, 6 => 0xff00ff33ff00ffff5544554455445544ffaaffaaffaaffaaf0f0a0a0f0f0a0a0a080a080a080a080ffffffccff00ff00000000330000fffff0f0f0f0f0fff0ff
  | 0, 7 => 0xf0f0f0c0f0f0f000f0f0f0f0f0c0f0c000000000ffffffff0f0f0f0f0f000f00f5c4f5c4f5c4f5c4f0e0f0e0f0e0f0e0000000ff000000ff5555555555ff55ff
  | 0, 8 => 0x33ffffffff0033003355775577f0a0f0a0f0a0f0a0ff00aa00ff00aa00f0f0f0f0f0f3f0f3aaaaaaaa55555555f0f0f0f0f000f000f0f0f0a0f0f0f0a0
  | 0, 9 => 0xf0f0f0e0f0f0a0a0ff00f000ff00f000aaaaaaaa00000000f0f0f0f0a0a0a0a00f0a0f0a0f0a0f0aaaaaaaaaa0a0a0a0aaaaaaaaaaaa0000fafafafafafafafa
  | 0, 10 => 0xf0e0f0e0a0a0a0a0ffeeffee00000000aaaaaaa8aaaaa0a0ffffffee000000000f0e0f0e0f0e0f0ef0f0f0f0f0f0f000ff00ff55ff00ff550f0f0f0c0f0f0f0c
  | 0, 11 => 0xaaabaaabafafafafff00fa00ff00fa005555557755555577a0a0a0a0a000a000aaaaaaaaafafafafaaaaaaaaaaaaaa00555555550000000000ff00aa00ff00aa
  | 0, 12 => 0xff00ff0fff00ff0faaaaaaa8aaaaaaa8ddddddcc00000000ffffddccffff0000ddccddcc00000000ffffffffffff0000aaaaaaaaaa88aa88a0a0a0a0a080a080
  | 0, 13 => 0xaaaaaaaaaaa0aaa0ffffff00000000ffaaaaaaaaaaa8aaa80f0f0f0f0f0c0f0caaaaaaaaaaffaafff0f0f0f0f0a0f0a0ffffffffff00aa00f0f1f0f1f0f1f0f1
  | 0, 14 => 0xffccffccaa00aa00a0b3a0b3a0b3a0b35554555450505050ffffffffffaaffaaaaabaaabaaabaaabff00ff00ff00aa00f0f0f0f0f0e0f0e0ffffaaaaff00aa00
  | 0, 15 => 0xaaaaaaaaaaaaa0a0ffeeffeeaaaaaaaaaa99aa99aa99aa99ffffffffff00f00022332233ffffffffff00ff00ff00f000aaaaaaaaaaaaaa88f0f5f0f5f0f5f0f5
  | 1, 0 => 0xf0f0f0e0f0f0f0e0ccccccccccffccff5555554455555544f0c0f0c0a080a080ffffaaaaffffaaaaffccffcc00330033f0f0f5f5f0f0f5f5f5f4f5f4f5f4f5f4
  | 1, 1 => 0xf0f1f0f1f5f5f5f50f0f0f0f0a0a0a0affffffeeffffaaaa5555555550505050f0f0f0f0f0f0f0c0f0f2f0f2f0f2f0f2ffccffccff00aa000f0f0a0a0f0f0a0a
  | 1, 2 => 0xaaaaaa55aaaaaa55fffff0f0ff00f000ffccffccff00f000ccccccccddddddddaaaaaa88aaaaaa005554555455545554f0f0f0f0f5f5f5f50a0a0a0a5f5f5f5f
  | 1, 3 => 0x330033003300335555555555445544ffccffccccffccfff0f0f0f3f0f0f0f3a0a0a080a0a0a080ff00ff00aa00aa00aaaaaabbaaaaaabbaaaaaaaaaabbaabb
  | 1, 4 => 0xffffffffaa00aa00fffffffffffff0f000ff000000ff0000ffaaffaaaaaaaaaa5500550055005500ffffffccffffffcccccccccccfcfcfcfaaaaaa00aaaaaa00
  | 1, 5 => 0xf5f5f5f5f5f0f5f0ccccccccccccccffff00ff0000000000fffefffefffefffeffccffccccccccccff00ffaaff00ffaaffffaa00ffffaa00ccccccccffffffff
  | 1, 6 => 0xffffffffaa88aa88ffff0000ffffff00ddccddccddccddccccccccccccccfffffffcfffcfffcfffcffffffffffffff00ffffffff00030003ffffffff55005500
  | 1, 7 => 0xffffffff00110011ffccffccffeeffeeffeeffeeffeeffee0f0f0f0f0f0a0f0affffffff00330033ccccccccfffffcfcffffff00ffff0000ffccffccfac8fac8
  | 1, 8 => 0xf0f0f0f5f0f0f0f5ffccffccffcc0000a0a0a0a0f5f5f5f5f0f3f0f3f0f0f0f000000000ffccffcc00000000ff00ff00ccccccccffffffcc0000000055555555
  | 1, 9 => 0xcc00cc00ff00ffcccccccceeeeeeeeffffffff002200220033003300000000f5f5f5f0f5f5f5f0f5f0f5f0f5f0f5f05555555555505550ccccccccffccffcc
  | 1, 10 => 0xffccfcccffccfccc0055005500550055fffff0f0fffff0f00f0f0f0f0f0f0f00ffffff00fffff00000000000ffeeffee000000ff0000fffffffcfffc00000000
  | 1, 11 => 0xf5f5f5f5f0f0f0f0ffffff0000000000ccccccccffffeeeeddddddccddddddccffccffcceecceeccaa00aa00aa00aa00a0a0a0a0f0a0f0a0000055ff000055ff
  | 1, 12 => 0xff00ff00ff00ff550055005500ff00fffffcfffcf0f0f0f00000000055ff55ffffffffaaffffffaa5555555555555050ffffffeeffffffee0011001155555555
  | 1, 13 => 0xf0f0f0a0f0f0f0aff00ff00ff00000000000000fffcfffcff00ffffff00ff000011001100110011f0f5f0f5f5f5f5f5ffffffccffffff00ffffffffffccffcc
  | 1, 14 => 0xfff0fff0fff0fff0ccccccccffeeffee00ff00ff00ff0000aaaaaaaaaaaaffff0000555500005555ffcceeccffcceeccf0f0f0f0f0f5f0f5ffccffccfcccfccc
  | 1, 15 => 0xaaaaaaaaffaaffaafffffffffafafafaf0a0f0a0a0a0a0a0aaaaaaaaaaaaaaa055555555555555ffaabbaabbaaaaaaaaccccccccddffddfffffffffff0f0f0f0
  | 2, 0 => 0xffffffffffeeffeef5f5f5f5f500f500ffccffccffcfffcf00000000000000ffffffffff00000033ff55ff55ff00ff00ffff0033ffff0033ffccffccf0c0f0c0
  | 2, 1 => 0xfffffffffff0fff0a0a0f5f5a0a0f5f5ffaaffaaff00ff00fffefffefafafafaf0f0f0f0f0f0f0fffffffffffffcfffcfffffafafffffafaffccffccffccaa88
  | 2, 2 => 0xff00ff00ff00ff0fa0f5a0f5a0f5a0f5fffffffcfffff0f0003300330f3f0f3fa0a0a0a0a0a0a000f5f5f5f5f5f5f0f0aaaaaaaaffffffff00ff00ff00ff00aa
  | 2, 3 => 0xff00ff00aa00aaeecceecceecceecc0f0f0f0f0f0f0a0a0003000300030003aa88aa88a080a080f0f0f0f0f5fff5ffaaaaaaaaaaafaaaf00000f0f00000f0f
  | 2, 4 => 0xffccffccffccf0c0000000330000003300ff00ff00f000f0ffccaa88ffccaa880a0a0a0a0f0f0f0fffaaffaaffaa0000ffffff00ffffaa000000000000330033
  | 2, 5 => 0xffff000000ffcccccccccccccfcf55555555555555000a0f0a0f0a0f0a0fffccffccffddffddfffafffafffafffaffff5500ffff5500a0a0a0a0a0f0a0f0
  | 2, 6 => 0xff22ff22ff22ff220033003300220022ffccffccffccfffff0f0f0f0f0f0f5f5ffffffffffffaaaacccccccccccfcccfcccccccccdcdcdcdffccffccffcccccc
  | 2, 7 => 0xff33ff33ff00ff00ffaaffaa000000005555555555550000ccccccccccddccddaaaaaaaaaaaaaaff00330033003000300000aaff0000aaff2233223322332233
  | 2, 8 => 0xf0f5f0f5f0fff0ffccccccccccccdddd003300330033ffff0f0a0f0a0a0a0a0a5555550055555500aa00aa00fffffffffffffff0fffffff000ff00ff00ff00f0
  | 2, 9 => 0xffffffffffffffcc000000000000ffffa0a0a0a0a0ffa0ff000000000f0f0f0fffffaa88ffffaa88003300330033000033333333003300330000005500000055
  | 2, 10 => 0xccccccccfffcfffc00000000ffffffccffccf0c0ffccf0c0ff00ff00ff00fffffffffffcfffffffcaaaaaaaaaaaaafaf000300030f0f0f0f0022002200220022
  | 2, 11 => 0xffffffaaffffaaaafffff0f0aaaaa0a0ffaaffaaf0a0f0a0f0fff0fff0f0f0f0fffffffffffffff000000000ffffaaaafffffff0f0f0f0f000ff00ff00000000
  | 2, 12 => 0xaa000000aa000000ff00000000fffff0f000000000ffff0000ffff0f0fffffffffffffffaaffffffaaffffff00ffff0055ffff005500000000aaaaaaaa
  | 2, 13 => 0xaa00aa00aa00aafff0fff000000000ffffffff00aa00aa0000000005050505ffff5555ffff0000ffffaaaaf0f0a0a0fffafffafafafafa000f000f000f000f
  | 2, 14 => 0xffaaffaa0000000000005555fff0fff0f0f0f0f000000000ffffff00ffffaaaa0000000000000000000f000fffffffffffffaa00fffffffffffafffa
  | 2, 15 => 0xfffff0f0fffffff000000000f0f0f0f0fff0fff0f0f0f0f0f0f0ffffff00ff00f000f000ffffffffaaaaaa0000550055555555550000000f0000000f
  | 3, 0 => 0xffffaaaaffff0000fffffffffffffafaff00ff00ff0fff0ffffffffafffffffaffffffff00550055ff00ff00ffaaffaaffeeffeeffccffccffff00ffffff0000
  | 3, 1 => 0xfff0fff0ffff0000ffffaaaa0000000000550055ffaaf0a0ffaaf0a0fffffff0fffff0f0aaffaaffaaaaaaaa0000000000000f0fffffffaa00000000
  | 3, 2 => 0xffff0000ffff5555ffffffff00000f0fff00ff00ff55ff55ffff00aaffff00aaaaaaafafaaaaafaf00000505000005050005000500050005ffffffaaaaaaaaaa
  | 3, 3 => 0xffff0000ffff00ffffffffff00005555000055550000ffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x300c0a0940300c100740300c0a0440180802004
  | 5, 0, 0 => 0x3060060b0aa80c04010607940602058303aa0601814161550e008021b09280c040b0d0514020c0c84c1ca180182c2a14501808020c0ba80c0401060594060b0a85026a030100422125068080211062840160f0603941a020083008a0601808160a5
  | 5, 0, 1 => 0x1840160f17280c0401168b140602008ac18a061500c100950180802290da80c500b0607d40602008444ea0d010041626501808020b12a80c020b0a891438020082c46a220e004220c501004421207283404010a865406020085440a0301030321f5
  | 5, 0, 2 => 0xc00c021519a80c0401058e1438020082418a021b804160c50180816360a280c020c0d84d406021a82c5ca1c01004680c5018042a3309a888380105899444320182c2aa0d01004361250102c181418a8180602180314440b078bc1ca220e0042a195
  | 5, 0, 3 => 0xe008023f06280c04011f04941a02008f818a2a0180802045018040e0f1ea870040b0a85140c03010e818a0301004183c50300c04150da80c04011d849406021d03028a020083032395018082a1b0a28180602058d940c030102c4ea0d0100416235
  | 5, 0, 4 => 0x3014160c07281806051083140602220d018a0301004860c501804161209a834020b0604d4160c0a04c1ca030583c8414501884181409a834040104831444030383c28a030803c1819506808023406281806022085541a020090018a220e00416235
  | 5, 0, 5 => 0x6814020b26a80c0401048d941a020093018a1c010042a33501808020c25a834040105929406020092436a0601814900b501004241907280c020b0a91d406440583026a06068081615501004182007280c04010883140c03058308ca06018088a0c5
  | 5, 0, 6 => 0x3008160c1ca808181b0a039406021683028a0601814162e50c00c02150da834040129031406011d03026a03010041626501808a20b06280c02150d84d4060200830a0a1c010049e0c501804163609a80c020b1384d4441c0585428a032702c18135
  | 5, 0, 7 => 0x11070021519a80c04570605140602008ec18a020082c5c0e506958020b0aa80c04440606d40602008845ca2a01808020950e008020b2aa950060105855438021083028a0601030360e501808020c29a87030010585541a020085466a06018085a0c5
  | 5, 0, 8 => 0xe0089c0b06280c04012003141a020082c34a03060642813501808021b1b280c04011386d41a010585426a0601808165a501814160c0fa81806080d965438022202c18a02008303631503008820c07280c040b06161406012283026a030100482125
  | 5, 0, 9 => 0xe008023a062818040b09039438020085436a06018084212503034042106280c160f178f54040b090501ca06018085c1b50e008020b1b287004010589d406020088458a03010842414501808022e2e281806050606540602008442aa0301004165b5
  | 5, 0, 10 => 0x680802150da80c040c0d87d406020082cbea0301178160c501808020b2ea8340401058d941a020082c4ea010606c260e5018089c0b092808020b090c5406011683026a0105830263950300c044117280c044405849444030280408a02008842a0e5
  | 5, 0, 11 => 0x1808022e0ca808020b308394441c0085436a03010044261501808820c0fa80c046705831438020606428a0301004a40c501808020b332834020b328494c8010598c24a620c0041615503034040b17287004012283141a02008e818a0301004c2605
  | 5, 0, 12 => 0x1808020b052834040b0607d404010606c72a03010049e0c501820020b21280416120983944403040040ea0d0082c1e42501804421209a83402210604d4440d0081c1ea0200824240e501808023e0aa80c0401350314d2030102c18a0301004d00c5
  | 5, 0, 13 => 0x1808020b2aa88806050082540602180303ea06018082419503034040c0ca818060206081406010585426a1c010045a0c501808022c0ca80c0401061b140c030102cd6a03010483214501004220c072808020c02039406020608028a030102c241f5
  | 5, 0, 14 => 0x1808020b39a808021b09039438023902c18a03081041e0c501808027106280c04011684940602008c018a020082c243953800c040b0628180602059bd4dc010583c18a020082c4c0e50c00c022d0aa80c0401059b5406100783036a0200854320e5
  | 5, 0, 15 => 0x1840160f092834040105969438023d02c18a0d01004ae0c50180802610ca80c0401059e540602009e018a06019dc162e501004162307281806010383d406020082c6ca0301004162750e008022109280c0401061d9406020082ceaa7401808162e5
  | 5, 1, 0 => 0x300cfc0b0aa81806052603140401048301ca2201804167d506808022109280c040b16051406101803c18a1801804182053e00c040b06280c040120855406010906426a0d008303213501804182009a80c020b091ed406010599424a02008f8180e5
  | 5, 1, 1 => 0x1004980c0728180605420314060c0d85026a020082c940e541808020b14a818040b0a839406820082c18a0301005020c50180802800928180602108554040b0a8501ca0301004167f50180842150a2804160c0983940c030102c58a030088418135
  | 5, 1, 2 => 0x19060060b0aa80c200b430314020b318481ca0601808183c501814020b17280c0401400d9406022702c2aa06018a0160c501004161518a8180602058e140601059348ca220e004161550300c0a0c0da814020b26839406020082d0aa030111016155
  | 5, 1, 3 => 0x1004820c0728181a0505831406890102c18a560082c2a0e501804162c09a80c16120a04d40c030102424a030102424145010042a3307280c040b30851444033c03c5ea1c010042419501808020c4428180605208314060200a1c18a1c0100418205
  | 5, 1, 4 => 0x1808e40b062888020b0a8c54060200a2c18a1801804421550e008181b0a28340401090654020b0a84c1ca0601808220c501808028a062818060206011406020084840a03008842a13506808020c10280c040105969406020601028a060181416125
  | 5, 1, 5 => 0x1808f40b06280c040b1305140602008311ca06018082a19503008420c07280c04011f18551a020082c52a220e0041820501808020b46280c04150c85140421060501ca03010045c1b51100c02153b2808020b0d03940602058543ea030083032135
  | 5, 1, 6 => 0x180802211b280c04011089d40c030106c24a0606808181b51100d120b06280c040105a4940602008b036a0300a441e42501004420c18a80c041b090514060200a0018a0301004822e51100c020f48280c0444108314060200a3c18a060180816265
  | 5, 1, 7 => 0xe00802290da808023a060394060105a5084a033f008020450300c042117281806020588d404010a86c1ca0300824241350e008020b16280c040b1185140602008b42aa020082c2a3950e00816120a2870040105a4d40401058d81ca020082c4e0e5
  | 5, 1, 8 => 0x884181307288802070783940c03010b8b8a0601808680c501808120c0a280c043406051430030084418a0301005220c501808166b0fa80c02110604d406010601026a0601808821250e00802210aa80c043e0605140c0d0110418a060102c5c0e5
  | 5, 1, 9 => 0x10303214072a58060205831406020082cd6a0301004c21b50300c0a0b06280c020b1304d41a02008842aa02058301c1f501a54040b06286006010a86540401228301ca0301084181f503034040b092804160f21039406010a86426a0601808120c5
  | 5, 1, 10 => 0x1808880c0ca8700401048494441c008842aa061500c1004501814164d0a280c040105a65406010d84826a0d008303613501808980c0a2818040c0c839406020082d30a220082c1e97501808164a0a280c040113879406020083040a180180416265
  | 5, 1, 11 => 0x19f8040104a80c200b079ad41a020082cc2a0301054661450300c04520628080221060e540602008d832a03010044e19501808162e0fa870040108831438020083008a0301004166f50c00c020b11a808020c0c8c540c034d0241ea030082c46135
  | 5, 1, 12 => 0x1808020b4f2818065605855438020082c4ca034e840160c506804161209a80cac0b0a851406010483026a1c010042a19501808029c06280c02340604d41a020082424a0601808d40c51100d2a0b06281806020a8cd40602008b136a06018085c195
  | 5, 1, 13 => 0x20095c180e5
  | 6, 0, 0 => 0x1103c18040a2958440352004120f606820020c0c8f5854080082c9a0e601804120f518f5844a2018042a3361100416a1060398060800830403d6068041e120c8f58440304004d00c600018060220831454030102c1814641804160f500f5844080082cc20e601808020b0927d806010583cb43d6
  | 6, 0, 1 => 0x32b41e0c0d839806ac01004160c61100d5601060118440d5502c1e0c60300c200b078319520105aa0183d60329c0608058b981a0301004161565300c040105831806720583c183d6030a806080606d806010583024136018200444058318060800848323d6110200209090398440300854669f6
  | 6, 0, 2 => 0x11034100b0607d844030583cb41461103c9a1b0a0398441c0082c189f615034020b078b984403010045a0c611020020c0d8e59602201804120f604008020b060c5844020082c1839611034020b078298444107830280e6018041e2e0d8f5844010786c243961100c02af07831844030082d5c0c6
  | 6, 0, 3 => 0xc0401058b1444030403040146110341e120c85180601078311c3d611008020c0d83980c03010d4160c60000c040b090514440300ad0181964180c04011a031806b301004161561100c100b0907d806010583d183d601820044e058319640601808160c61100c1001058299620304004160c6
  | 6, 0, 4 => 0x180602058494000606808160c5030a80608208318440304004186c601804420c4f8f580c2201820166b61100c10120c85196e030100416156112d8020b078498440300904189f61100c0245540318440800844180e60180416b5318498060801004163660182004010589d8440800830080e6
  | 6, 0, 5 => 0x112f4020b0a839844030083c18bc6030881a08060659760301004160c60180416ba060f58067a0583c183d61100c024d0da7d844b90082c1e1260182004010a86d8020b0627c1c3d60308806080608184401088313e0e6110700601058558440d009481e5a601808020b13a7d844035c004160c6
  | 6, 0, 6 => 0x1100c10300607d84403540303214601820020b0ab0d80608058547ac260182004011d03181a0105b04183d61100c1e2e0d8518440300a50181964180c020b0604d806012083c5c3d60300c100b0630197e0304004160c603088060809065806be0082c183d6032b4820f060399760304004181b6
  | 6, 0, 7 => 0x1100c020f358658440d0083c365961100c020b07b2581a0f0606c283d61100c160f46051800020082c2a0e50180416c8090f59760300830369f61103402c70783180c035682c1e5a61100d8c0106065844030083c18c561100c020b0796d8000301004421551100c02c40627d80c0304008162e6
  | 6, 0, 8 => 0x11004800f060e599a030082c189f60300c100c0d8f5804012402c180e60195810011083180c0301004161561100c020c0cb318440304004365961102002150c839806080606c283d611034020f2d06d84403078311c1461103402cb078498380801004161560183c36120a0f5806016503c243d6
  | 6, 0, 9 => 0x11004120f060e58440302804181961100d56010d84980c22058313e0e63128804010583180c2a01820161261100c16ce06051844032083c5c1460308806210627d80c2a06820160c611004680f060e5844080082c4c0e62b020020b0603980c035683c5c1b60000c020c0d84d4440f0d84828a56
  | 6, 0, 10 => 0x1100c020b0633d844030100442126110340401108318380301004420c61100c100118031806080082c5c3d611020020b090e5806080088418136111c00608058318060104aa0243d61100c02300784980c2201820166f6032b4160f090398440d008c01e0c606804160f170f58540300a441e4d6
  | 6, 0, 11 => 0x1100416a8060e580c03569041e2e601820020b06349844080082c183161100c02860606d844010783032d160182004012283180c0304104183d60c00c100110831844080086c240e611008020b090398c403010041615601af4040b06051806d00402c181461100c880b0627d8100105830260e6
  | 6, 0, 12 => 0x1805500c020f58440154030360e65d8341001058318440304004163661100c10010589d806014883c183d61100c1001061d9844010583c700e6068200401058558e82201820162e60e008020b0604980c035e808160c61100c1001059cd844030083c18d461134c020b07929806080102c181f6
  | 6, 0, 13 => 0x11004160f250e59760d0082c189f61100c020b1b27d844030082c4e9f61100c020c3b27d844080082c460e61100c027807849844036b80416126110340278078318063407830283d61100c9c0b0627d97603040041612601820040c0c851844030583c5ed666a80c040105855854030082d284d6
  | 6, 0, 14 => 0x1100c0241430318020b540314a3d601ab41e0c0d87d9060301004181b61100cf00f6d359844012603c183961128806010a86d8440107830780e60682c1e120a0f58060107831b23d60300c1002060658020b07831b03d6018241e0c0a0f5976030082c249f60000c0401059854440304004f00c6
  | 6, 0, 15 => 0x110241e0c0a295806020082c1829603088060b1727d84408008f8180e61100c023a0627d844030082db81263a00d340b079358440d04004165a6018d4020b0604d96c0107830323d601820020b160f580003010041212515088020f020398060805848283d61100c02150da7d844036d80416126
  | 6, 1, 0 => 0x593780252078318540302804164d61100d560104831806c60082c183d60e20c0401058318540301004980c60000c020b0904d4060105a50183d60680c04011083180245078301c3d61100d220f060518000d0082c181350300c100b090f58441c040041615603034100b060f58060105b74183d6
  | 6, 1, 1 => 0x5d80c10010589d806ad2083c181f601808020b0638181a020082c181260182c1814678f58000301004180451100c021106331844012903c18396040041615070f581e0c0c8501c3d601808020b0627d8440305ad0181460182002210a8f5806010583cd63d601b4010010588d844016f83c180e6
  | 6, 1, 2 => 0x59378020f0606d8440d0082d0c0c604008020b060e58064c07830283d671804160f500f5844030082c1ee265d80c020b13a7d8440800824180e60300c020f0d9659c20301004160c659808020b060398440d04004421261100c100b160518060b07928283d61102d500c0a2958000301004220c5
  | 6, 1, 3 => 0x110041e120ca958440107830363961102c1e4a0a29580602058302a1461100d8c0b0605194403010045a0c61100c100b06399806e50102c181460082c1e0c0739180601060653e3d60007004010606d40c2201820162c61100c1694060518444507830280e61100c020b4304980608010045a0c6
  | 6, 1, 4 => 0x402c180e1eb098440105aa0240e67400c040105855844037382c1e0c61100c10210a851844030583cd614601805501b090f5844ab00830320e61100c020b07829806080088418c3606805500c0d8f580608108307ac2611034020b079fd806010583c84c0601814020b060f58100200830360e6
  | 6, 1, 5 => 0x1100c160c4f87d8540301004181b61100c1001400499d21c01004160c6030880608108558380801004420c61100c02450627d8440d00a041e0c60000c04010a8654000200884180e51102016150a03980c030102c181560308806c605831844030402c181f61100c020f170f181001058301cc36
  | 6, 1, 6 => 0x1804160f378f58440d7602c1e0c60000c04010589940c0301004420c601808020b063ad806ad0583c241f64180c0401058498440107830960e611034020b0aa7d81a8301004160c6112a8160f060e580c030402c2459603088100b0a8398440300ba81e0c61100c0230430318440304005020c6
  | 6, 1, 7 => 0x11020024c06039806bd0082c1813611034020f063bd8060801004ae0c60300d5a0b079ad8060105b04183d601958100106065844030282c1814611004820f060e580c020082c180e61100ddc0b078b98300304004162c601808020b090d9844080082c940e601820020b063b58020f0606d4a3d6
  | 6, 1, 8 => 0x1100c02cb0784980c035683c241964180c04440583180c2201814160c601805940f060f5806021a804181b61100c02f107831844030400416856019f804012b83181aee0583c183d601bc0020b060f58440300b1c1e0c61100cf40b0792980c2201830329f6110041e4d0d8e5844030411016156
  | 6, 1, 9 => 0x3100c040110831844d30082c1e1261103404010606583803010041819606804120f090f58060800830321360182c1e4d0a3018440301004182060000c04010d8494000d01004181b501820020b308f5806ad1803c181f6030880608058e1806020082c18f361100de40105849844030402c24c26
  | 6, 1, 10 => 0x11034020f062218060801004421260007004010584941a0801004420c659378020b07849806011a2a0183d61100c020f7a06d80c2201820183c61100c1001400d9830030400418196018200209090f5838021a804160c61100c160f37851806020082c18c061100c040109065844030413816156
  | 6, 1, 11 => 0x7c00c040105855844030402cc21460300dee020583181a0105aa0243d61100dbe0f09051844030082dec0c61100c100106221810020082c240e60180412a8060f584403008c01e0c611034160f063d5844033902c1e49611004160f090e58064107830283d6030a8060b0627d800030100416235
  | 6, 1, 12 => 0x1808020b061258060800844183d611005fa0f0603980c035682c1e6f601820020c020f58440305a84181461100c022d0627d8440d0082c1efc611034020b07bed84401058313e39611034120f09051844030082df49f6110200215198398540d0583c9a1460180416f90639181a0107830083d6
  | 6, 1, 13 => 0x82c1e12528f5806bd0082c2a3d61107010011083180601088313e3d61103c9a1b0a295844010606d3e0e61100e00010585585422008241e0e6018041eff0d8f580c0301004162e61100c10090905180003010047c0c51500c0401058499fc0301004160c61500c100b268518540d01004160c6
  | 6, 1, 14 => 0x11004820f090398000301004680c5110341e0c02051976030082c189f63a00d5a0b078b99640d01004160c600aa01819070f581a03010041819601808020b0aa7d8450101804220c61100c027807831944030100416156019f804010585591a1c01004160c65d80c10010583180c220182012126
  | 6, 1, 15 => 0x11020024d0d8398000d01004161256f004160f06411806bd01004181b68180c1001058318000301004120c501804160c0a84d844038102c1ea360182002150c8f58440300b7c1ea361100c100c0205181001108301c3d611020024106039844030103036146018086a01058498c4225100416156
  | 6, 2, 0 => 0x82d9c0c070f58440300a28189f61100c030607849806ad05a18181f61100ce40b07849806080082c4c3d601804120f1eb01844035e82c2a1461103410010906580c2201820220c60c00c020b0605580c2a01b6c160c6030880608060118440304004242061100e0a01058318440d0400418206
  | 6, 2, 1 => 0x7400c04011083184401078b8b80e61103402a806065952010583c183d68380c040105831800030102c2a14511034020f1706d80c2201af41615601804560f060f5844010583cb60e60e2f40401058318063007830283d61100c100b0a87d838c601004160c60300c160c4f8f580c2201844189f6
  | 6, 2, 2 => 0x8020c0c8394440d0083c188e60001806020585541a010786c243d61100e1001058318440300931280c611034020b07a3184403040543214674008020b06039806020082c181f611020420c0a039806080083032c360182018191eb098440300aa02419611004160f503cd806bd2b00416156
  | 6, 2, 3 => 0x1100c100b13051806560402c181468480c0401058318440300884249f61100c020b430318440d00884189f61100c1001062398000301004164a50308806080a865806022402c181460308810210603983808010041819601820021b090f581a0800830363d631378020f060658440304004168c6
  | 6, 2, 4 => 0x1100c028107831806080082c463d60083c18191c8f580c2201820162660000c0a01059354440d0082d9c0c6110340241078b98070c01004160c61100cf40b0784980c0301120160c60300c040106065806010583c703d60000c04012603144401058493e0e611034030b07831a140301004160c6
  | 6, 2, 5 => 0x1100c100105a498440301004162c61100c101b09051844033f004161561100c040b09051844030083c190e61100c0a01260318060107830783d601bdc020b0604d838030102c1814601820160c0a04d8440304005000c61100c020b5096d8440d0786c2414611034110d058318440300ad0181b6
  | 6, 2, 6 => 0x300c10050583180c2206820181b601820023e060f585422018040e0f601808020b060d9806020082c4e0c601af4040105849806d004004161260c00c100b0605181abd01004160c606b4010010583180c2a018201615687818060205831844030082c2a9f6110048a0f060e5854030083c083d6
  | 6, 2, 7 => 0x1103c18190a0e5844080082c6c0e61100d8c010606d844080082c4e0e61100c020f063bd84403540303614611384060105855854030082c1e426718340401058318440300a50181b61100c1001108d98440304004422763100c040106065844030583c701460308806080d849800030082cc6125
  | 6, 2, 8 => 0x1102002150d839844020082c2a0e611288060116855844010589d3e0e60300c040b060b980608010042419606804680f060f5844030583c1910606820040106065844030083cd61b606804800f060f58440301004421561100c022113a7d8060801004182061100c100b11851844080082c2a396
  | 6, 2, 9 => 0xe008020b060558441c63004160c67c008020b0603984408008e8180e615088060f0205181a010483c183d61100c160c4fb09844ec0583c18396030880608108b980608008d0183d60308806080588d806100583c181f61100c1e0c1e051844030083036cc61100de0010592980003010042a335
  | 6, 2, 10 => 0x1100c031207849844030082d424a6019141e0c0a0f581e0c0c8514a3d601804160f88b91806021a8048a0c65d80c10010585580c22018208212606820020b090f5844031a82d50da60300d5a0b078e180c2206820820c61100c0a01420318060b43030283d6018200209060f580c220402c5c0e6
  | 6, 2, 11 => 0x1100dbe0f060518441c04004181965100c0401108318440300a441e126019f804011083184403009041e6b60000cac01058554440d00a441e0c65d80c020b0aa7d844010483c24a5605aa01814070f5844030082c2aeb61100c0a010606d854010583c9aa5611400020b060398440d0083cb5136
  | 6, 2, 12 => 0x11034020b5a0318440d0483c181461100c020f06459844013503c180e601004160c4f8398060805854283d6030340602058318000301004820c58a8700401058318fc020082c180e61100c020b0645180c035683c183c6110041e2e0c8398440304005220c60180802210627d844030402cd61f6
  | 6, 2, 13 => 0x18041e0c258f5800030082c2a135040041819070f581a010583c943d6030880608171718060107924363d60308806081a03180c030402c2a3d601b94040105869806bd01004740c61100e2e0b078318440304024181460083c2419070f5844010783036d1601acc040b06051844030082d68126
  | 6, 2, 14 => 0x1820024c060f581ae501004160c61103416a8060518000301004161a51100c020b4a0498440d0082d280c600060060105855406080103036146030881a0805849844b90083c2419606804980f060f580c2201820120c601820020b250f580c0359808160c6110041e0c022958067e01004900b6
  | 6, 2, 15 => 0x11020160c0707d80c0304008181b60000c042106051454010583c5c0e61100d8c0105849806012402c1813601820160c0a30d8440800914180e61100c10210607d844010583c140e65900c04010583181a020082c18156110358c0105831806e501004161261100c16a809051806020082c19186
  | 6, 3, 0 => 0xe3dc0401058318449601820160c65b0041e0c0d8f58000601808420c51100c020b09331838080102c181460300c100b0630d8440f09064280e61100c1001059ad8440d0082c18cc67400c0401060658e80601808160c600008160c0a0394440d040044215611034020b079ad80c03568241e126
  | 6, 3, 1 => 0x1100c100105a61806018d03c18e461128806010608181a012903c183d61100416b509039844030402c941461100c040104849800060102c180e51100c100113879844030082c1f1961100c1001060818440307830961461102018190a0398440d0583c941461100c1e490d851844033d02c1e7f6
  | 6, 3, 2 => 0x1100c100105a658440d02804160c60300d5a0f060118441c0082c181561100c0230079ad80c2201820164a61100c02120ca7d8160f06050723d611034020c0ca7d844030089c3c9f6112a4020b54031964de0082c1e5a61100c03060783180c2204030320e6018200401058b98440300830409f6
  | 6, 3, 3 => 0x6804160f26b01800020082c183154680c0401058318440301004220c6018200215198f58440301004180464180c040105855844010786cb20e60308806082603181e0c0d8501c3d601acc04010588d8000301110160c50300c1002208318020b640301c3d61100c0a0105849844010583cb4396
  | 6, 3, 4 => 0x1100c030b0783180c2a0402c180e601820020b26b018440d0082c1e6f60082e3c0c070f58440b07b69ac0e61100c020f06475806010606d3e3d601a68160f0607d806020082c191c61100e000105c6d8000301138160c51500c0209078f58c4030102c18146030a8060810831844010583c24d16
  | 6, 3, 5 => 0x30880608290318440800884183961100c10011b06584403040044e19601820040b09051844030402c5c1f61100c100b0ab09806020082c19206112ac020c0d83986a0b07b681c3d60000c0401058d9400030100416275110041e1b09295844030082d740c61100c020b13b318440b078323ea56
  | 6, 3, 6 => 0x1100c02270ca7d80c0d04008160c65100c0401058b180c2a01820900b601804820f090f581a012083c183d61100c020b640499d003010041661611035dc0b0784980003010042a1b51100de001058499aa030102c1814611004600f06039806f701004161260082c1e2e070f58060801004162c6
  | 6, 3, 7 => 0x1100c1102058498440304005be1261100e1a0b0627d81a030082c18136033540602058318440d0400416616000180602058b94060800904183d615484020b079358000301004740c511036040b0784980c0304008161261100c04010a8658440304054661461103402df078498440200884180e6
  | 6, 3, 8 => 0x5d80c1001108318065604004181b61100c0401058998440d04004121265100da0010583180c2201820d40c61503410010593580608010044215600070040105855444030082d421260308806080a8cd96c010583c243d611034020b508318060122aa0183d60308806081706585422018241e146
  | 6, 3, 9 => 0x1804800f060f5806a806064283d65d80c02210627d844013c03c180e61102c1e2e0a039806b30082c1813603088060c0da7d976080082c180e611070100b060518060292004160c61100c10014e031844030083c252361100e440b07b69810020082c2a0e67180c040105831806d00082c189f6
  | 6, 3, 10 => 0x583c2414070f5854030100416156110341e4d0d8518060810830283d65100c0401060658060200844160c6019f8040106065a42010583c183d60c00d6601058318440300825501260e00802480583197601058313e0e6018041e2e2e0f5844032083c241461102c1e0c92a9580c035683c36126
  | 6, 3, 11 => 0x30a80608058b98440d04004220c61100c020b431ad844030082c5c9f61103410010601180c2201820160a61100c04010d849806020082c19266018140401058318440304134361461103404010606d8100b060501c3d61100c100105a798380301004181b601820020c0d84d8060200830329f6
  | 6, 3, 12 => 0x308806410627d81a01058313e3d600004160c098394440d00844189f61100c031207831800030082c1e42501ca804010583180c08058301c3d694804160f090f5844030083cd72860c00c10010606d8000300884181351100e4e01058318440304004221260300c1021060f580022018040e0f5
  | 6, 3, 13 => 0x11034160f06075844030082c4e1560000c040122831444030082e5c0c611034020b07cb58440300a441e0c61100c020f094b18440d5e804161561100c020c0b27d84403008c01e2e60182d9c0c0a0f580601058493e3d61100c02110927d844010483c18a561100e56010583180cad0583c5c0e6
  | 6, 3, 14 => 0x340401058555d0030102c1814601820880b060f5844031a82c1e2f61100c020f05065844030402c181d6112ac020b09039800030102c181f51100c1e2e2e05184403010041623606910160f060f5806021a804161560300d5a4107849844030583cb61461100c02a8060118020b078325e3d6
  | 6, 3, 15 => 0x180602060654440105a18180e61100c6a7807b6981a4e0583c183d601cc0020b060f58440105aa018a56110200221090398440d040042a19601804160c678f5806ad0583cd61f61100c020c0f27d8000301030321451100c10010a88180c0302804160c601004160c090398440304030321f6
  | 6, 4, 0 => 0xaa0181b070f581a0301004181b601820020b1b0f5806080082c4e3d61100c10010889d8065604004161260300d5a0f171718440d040041626606958100105831844030082d280c601820040105985844030082c589f6018209c0b060f5844030082dba0c6068080248058318020b54030723d6
  | 6, 4, 1 => 0x1100c020b990318440301004680c60182002150d8f5854030402c181f60180416274f8f584403008444e9f61100c020b988318060801004121261100c020b079ad800220e0041615501805900c0c8f580c03568241e0c65380c020b7c83180c220182c249f6030881a0b0627d844010583c94a56
  | 6, 4, 2 => 0x1103404010584984401058553e0e60e00c040105849a660301004160c603088060818031806080082c241365682c1e0c0707d80c030402c5c3d61100c0401048318380d01004160c601820023a060f581a080082c181361100c02210aa7d9060301004420c611288060110855844030583028cf6
  | 6, 4, 3 => 0x1100cf00f090518440d00aa0181b601820040108831838b301004160c6018200401060118440302804160c611034020b078e1807000082c183d61100c100b1b05180c2a01820181960c00c100105849a2a0301004160c61100c020f02301806012903c183d61103410010d8499aa030082c18136
  | 6, 4, 4 => 0x30880608058d980c2201820162761103410010588d80601078b8323d61100e6e0b0627d844030102c2a146110041e120c8e5844030082c1936601820020c0db0d806080606c7ac26032b41e0c0c83980003010045a0c51100e6a0105831800020082c183951100c0334078318440300aa036126
  | 6, 4, 5 => 0xe02004010606d80c220182c4e9f605aa01814528f5844010583c253961100c10011d8498c4de0083c181b67c00c040b06051806bd010041615601b401001058558000200830360e51100c020b094e1806013503c183d611020020c0c8e58060200844189f6030a8060505831844030405436146
  | 6, 4, 6 => 0x300c04010606d8542201820020465d80c020b063318001c01004420c50308806081d0318440304004183c6150881a0107811838020082c183168080c0401058318440200830320e67400c04011f031844030083c243c60308806080a86d80209078481c3d611034020f060f1844030082d0c2e6
  | 6, 4, 7 => 0x680c040105849944030102c181460182c1e6b0a0f58060800914183d6019f8040b0605180cb701820160c61100c1e2e0c851806010583c143d65d80c1001060658020f0606c723d6068048a0f060f580608010042a19604008022106039844b9008241e1261100e000b060518065604004740c6
  | 6, 4, 8 => 0x1500c04011083181a0f06064283d61502c1e4d0a039844030082c193a6018200401058998440300a68120f601ab4160f1707d8000301004ae0c5018140401058558020f060101c3d65d80c020c0ca7d8440d8102c1e0c601820160c1e87d8440d00b7c1e0c60082d5012070f580c2201c00160c6
  | 6, 4, 9 => 0x112e4020f060118440d04004120c601acc040105849844030082cc29f611034020b07ced81ab301004160c60182018190a0f5854020082c180e60300c040b0627d8440d0083cb41960000c200b0783140ca201808160c60183c24190a0f58440907848280e60308806082085581a080082c2a3d6
  | 6, 4, 10 => 0x1100c160f050518540301004900b61100c02090927d80c035683c5c1960000c020c0c84d454030082c9a9f61103c24190a2958440f0606c283961100c023454031844030082cc61260300c100c0c8f5844010793436a560180416b5090f58c40301004181b60300c040120831844030082e780c6
  | 6, 4, 11 => 0x1820020b0930d80608058487ac26112898c010583181a080082c18c363a00e7c0b07b69804350082c180e61100c020f0dcf58440f06010280e61100d5601090658440d0082d501261100c0209540318060801004361261500c160f170518440304004860c6018086a011083181a0801004181b6
  | 6, 4, 12 => 0x11034020f0612d80608010041623694804160f060f58440d0083c921b611004120f51839838080100416126030881a08058558440800830400e631378020b078498440304004220c611071660105831800020082c240e50000c04011084944403010042a336030880608228318000d01004420c5
  | 6, 4, 13 => 0x1100c10010612d8440363004161560300d5a0b078298440d04004164a611004160f170e5844030082df20c60182c1eda6b0f58440300844189f61100c028606065806e501004161561100e7e0b0627d8440300830089f61102002120c839844a201804220c60e35404010583181e0c0d8514a3d6
  | 6, 4, 14 => 0x1820022d060f580608010047c0c604004160c1c8f58060105bd8183d61100c020b0ab31844030786cb214601804600f060f58440154030320e60082c1e121c8f5844032b004161561100c1001048d984401078b8360e61107010010606d80c0301004161261100c020b07cb5844030583c19406
  | 6, 4, 15 => 0x1100c1001061418440300854329f611004420c4f839806ad07830321f64180c0401060658020b07832840e61128806010a8658440d2882c1e0c65380c020b07c45854036d804164d604004181b070f584401078311c0e600088060b078bd4020f0d8481c3d6a0834040105831844010583d180e6
  | 6, 5, 0 => 0x1100416ce06039844012083c5c0e65d80c10010883180c2a018041e0461100c020f065118440d008241f4360182004011a0318c40301004161261100c02af0782984403008241ec06110340252078498c40d01004160c61100c020b0ac99844030280416156112e4020f0d8498440304144160c6
  | 6, 5, 1 => 0x6b54040105831844088682c180e61100c0421060519760300844189f606820040105849844030082c1945601820040104831844030082c4c9f601958020b0627d806013c03c183d61100c600f060518060b078b8283d61102c1e120a0e5844a2018041626601b5c020b060f5844180180416156
  | 6, 5, 2 => 0x11004160f505218440300d1c1e0c61103410010a8cd80c22018205a0c601b6c020b060f580c220402c1839601af404011083181a010583cb43d611020181b0a0398440205830280e68780c040105831844030082e8c0c66a80c0401058498440f0d848280e67400c04010606d844016503c240e6
  | 6, 5, 3 => 0x59378020f0606580c03568c01e0c61100c021b0927d806f701004161560583c2414528f58440d00830369f601820040b0a8519f00301004164a6150881a010483d80c2204030360e601804160c09a7d944030082c181365e808020b0603984403040041853668020020b060398440300a45280c6
  | 6, 5, 4 => 0x1100c02af0784984403008241e0a6032ec0608058318100200830320e611070100105849844030082c194a6110041e0c0c8e58440d0082d5c0c60300c100205855806020082c182e601804160ca48f5830030082c189f600070040106065444033c03c18146032dc060805855854220182002096
  | 6, 5, 5 => 0xa580c040105831844030083c183c6032ec060b0627d80209078301c3d61100c020b11a7d8440d0583c1858611034160f2d051844a201804162361100c10011d831844080082c5c0e6110340241078498060801004164a60180550120c8f581a0154030323d61100c0444058318440380004164a6
  | 6, 5, 6 => 0xc160c0a04d4060105a18183d601808020b065318060802804164d6040041612070f58440d040049a1b6030881041060398540301004181961100d480107811844030402c185865380c031a078318060801004980c6018200221090f59aa0301138160c60c00c10011683181a0800884183d6
  | 6, 5, 7 => 0x680416ce060f5844030082c4f50601804160f3f8f584403008f8189f611005220f060398440304004363661100c10011386da9e0301004160c61100c0401058d98440301004162760083c1819528f580c2201820165a66f004160f06539844b9008241e0c61100c020f065358440301138160c6
  | 6, 5, 8 => 0x74034040105831845210082c1e1261100c1001088558440907830280e601808020b060b18440304004165b6018086a0106065806014083c183d601808160c09051806014883c9ac061100c04010a86d8440d0083c5c5c61100c02270da7d806020082c19516000180605058314440d0082c1e5b6
  | 6, 5, 9 => 0xc04010906544403008442a9f60082c1e4a070f5844030082c1f3b61102016120a03980c030102c181f60300c040b060498000d01004181955100c020b0a8f580c22018205c1b61100c020b07d4980003010041820553804160f170398440301004740c67400c040105849844030408424146
  | 6, 5, 10 => 0x1aa0181b0a0f58440d0082c249f61100c160f3f8518440105a50180e61100d8c011083184501018041615603088100b090398440300824189f65b80c0401058318024c078301c3d60308806081084980c2206820420c60180416b5060f584403008d0189f61100c16860605180601058553e3d6
  | 6, 5, 11 => 0x1100d020f06051844010483c243965100c04010606d8060105a509ac0611034880b078498e80301004160c6019f804010606d854010583c9a39601808020b060c5806020082c194e601808020b06541aa60301004160c601004160c0a8399ca020082c180e61102d500c0a03980608010042a336
  | 6, 5, 12 => 0x4180c040b0605180601058313ec360300d5a0b430318060b0627c7ac2611288060b0a85180c2201820822e611004160c6603984403041101612611036a80b07831838020082c1829601808020c0da7d844030088418cc601bc8020b060f584408008842a0e601820020b0630d844010583cd60e6
  | 6, 5, 13 => 0x1100418194f8398440302804420c611034020f06351960030082c1e59603088060b0aa7d80c8301808160c60e008020b0627d8440d2702c1e126030894403058558444c07830280e6510700401058318063505aa1b43d61100e60010584980656040041615669804160f060f58440b07928280e6
  | 6, 5, 14 => 0x1100c020b061198440304030361f61100ddc0b07969806014883c243d6030a806010483d844030083c360a6110341001058d984403010048a0c61103410010589d8020b07830723d61100c020b2527d844050082c180e6110041e0c020e58060107831103d61100c104e058498060801004820c6
  | 6, 5, 15 => 0x1100c0a012402d806080082c195661100c040c0c8518060907848283d65380c020b5403180602aa804160c60300d340b078498440d040042a1b611034040105855a820301004160c60e00c04010585580003010303614511034020b13a7d80c2a01820980c601820020b0a84d8440300930189f6
  | 6, 6, 0 => 0x1100c020907d0d80608010841814600070040b060514060105d5c183d611034020b6e049844010583cde0e651060060105855806bd0100418196018200401058699f00301004161260082c1e4d073018000601808181b5030881a08058b99f00d01004160c60c00c10010585580c033f020160c6
  | 6, 6, 1 => 0x182d50120a0f58060164030363d61100c1067058319ee020082c180e61100e00010584981a0b54030283d601808020b063598060105a50243d6110360001058318100205830280e61100c024107829854033902c1e4d6110241e120a2958440d3382c1e0c61100c1e0c440518540b0793428a56
  | 6, 6, 2 => 0x1804160f173018067e010041612611005be0f0903980c080102c180e6a580c04010585581a7e01004160c611034020f170658060f06010283d61100c031a078318000301004162e51100d5601048498440300b7c1e8c6009041e0c070f580c0304008420c601808020b061858440304104181f6
  | 6, 6, 3 => 0x6808020b0627d944030100416126
  | 7, 0, 0 => 0xa84403008241ec2201804160f0950dc06b304004160c1eb988060107830363d703088060f0606c28ef811020020b06039c455906804160f063888060107830335870300c0241078307ae2201804160f06301df0220082c1e120738a8020b078301c3d70008806080085466c2201820020b09165df02201804160f46381844030402c182e7
  | 7, 0, 1 => 0x11034060b0784828e00110d4160f6d0399f022019e8160f063888020b07831ac0e71500c02480583c7ae2206b78020b07849c4403040d402450639d044030082c1e2e75908806012083c18e2201805220b07831c44030082c1e0cad3800440105c78180e6110346a012283c18e001100c020c0da7d8000b0783028a51eb1d044031a82c1eda7
  | 7, 0, 2 => 0x11020020b0627c1ce0011034020f2686d8000304004420c1eb018440d01820160c7112e406010783032e001100c100120831854220583c1814073888060800884189f7ad8881a010583c18e0011034024107831844a2018200221063800060154030323d61a804160f060387ae0011004160f170398440300ab41e120cb800441c04004160c6
  | 7, 0, 3 => 0x300c020b078487ae2a1100c900b07851c00225c804160f0930181a010583c183d71100d7a08008e818e220180416860607dc440359820160c0a38004403040049a1b601804160f090507ae0004004160c070f58c4220183c181b0a388806a40082c1e1270308806410783028e030082c1e12518f5c00010583c240e1eb188440d7702c1e0c7
  | 7, 0, 4 => 0x8806010583cb6c2201bdc040105831c44030583c18140ebac8440d0082c1e0c71100c020b0784a30e221a82c1e0c0a039d602201804160f09388807220082c1e0c71100c10020583028e2206804160f06461c0c0304004160c1eb800060105b38183d61100c020b0783014e061100d660805831c542201804160c4fb888075c0583c18147
  | 7, 0, 5 => 0x6020083032a0011020160c0a0398c42201804160f173800440b07848280e6003a006020082c18d331100c023407831cc422018d4160f6d380044030408418146a0834020b078307ae035e820040105831d642201820020b0638881a080082c181571100c10010583230e2201d74020b07831cc42201804171e063ac844030082c1e127
  | 7, 0, 6 => 0x881a01058313ec6201804160f090f5c0c220182c1e120a38000c220402c180e60008a52010583c24c22068041e0c0c8e5cc40d0082c1e0c1eb889c6030083c181b71157806010583c18e2201cf8020f0606dc00061100c102106308806350082c189f71100c6a0b07b69ace83018041e0c0c8f5dd02201820020c0cb9d00c2201820160c7
  | 7, 0, 7 => 0x6a80c1001058307ae220583c1814070f5c440359820020b11bc3c06010583c183d76a80c020b078487ae2201804160f0607dc020b078301c3d613835aa010583c183d7115041a0b0783028e741100c020f06065c44012402c1e0c52b888060107830334e71157c06010583c18e2201804160f06399cc40304004160c1eb80044030082c249f6
  | 7, 0, 8 => 0x1100c020b0627c7ae22018d4027807831c440304004160c8e398844030402c181471100c020b0783208e22b080c020b07831c44de018041e0c0db98844030583c241477c00c020b079287ae030583c18141ed81cc4220682c1e0c0a381806010583c245971508806db0082c18e224180c100105855c44830183c18190a3889060300a041e0c7
  | 7, 0, 9 => 0x1103406010483c24eb601804160f060f5ec62201804160f06388806080082c192073101844030402c18eb211034020b07969c440d6a82c1e0c0a38a81a030082c1e4d711035ee010583c24e001100c1001058d98002201820020b13b4cc4403009301e0c71100c160f09051ace030082c1e0c170f5c456201804160f063888020b0783024397
  | 7, 0, 10 => 0x1128806080082c58e0601ab4900b07831c0c2201804160f1c3889060379004160c77408806080082cc2e001100c10010a86d844030082c1e12613800440301004161561135406080583028ea701804160f06391c06017702c1e0c1eb88806f704004161270008806010589d3ed0f1100c160f06051c44d50182c1e120a3888160f06134280e7
  | 7, 0, 11 => 0x110367c010583c18ea701804160f060f5c44030082c184d4fb80c10020082c181571100c10c60082c18e22b200c020b07831c44037b80416a806380dca0801004160c77c088060b0792828e0611354060805831c00061100c100b1730a8060107830323d7003e006020082c18c62112a4020b07831c002201820023a0631884403008ac1e0c7
  | 7, 0, 12 => 0x1120c06010783110e2201822480105831e1e0601ab4160f06388806010783032d670000c16a8060507ac2201af4020b0627dc44e301820020b063800440380004160c61103406010783008ea6b280c020b07831c0c22018041e0c1e3888060b078305c1471138c06010583c24e2201cf8020b07849c44e306804160f063888060200920160c7
  | 7, 0, 13 => 0x15088060f0606428e225100c100106065c440304004220b06380006020082c189f61100c020b07831eae2206804160f06169c44030082c189f663801440301004160c6018d4020f060647ae741500c020b07935c00033f008020b0630881a010583c196670182c1e0c0a0f43ee030583c18120a0f5c44830082c1e0c1cb8881a010583c18597
  | 7, 0, 14 => 0x1100c1001058324ce22018200a0105831c00030400418191eb08806010483c241471500c020b0793428e00018041e120c8f580022008241e12073088060800830329f71100c160f0605298e2206804160f0659ddd00304004160c1eb8001a0107830323d6000a8020b079341cc2a1100c100105855e6622018041e0c0db889c6032202c1e0c7
  | 7, 0, 15 => 0x1100ed2010583c18e00110041e0c0d8e580022068048a0f06308806ab0082c181270308806010483c24e220180416a806369c5422009301e0c073888072a04004160c71137806010583c24f331100c020b07925c440d95004160f06381806ad0583c182e71100c020b0784ad0e0d0082c1e0c1c8f5c440300844160c4fb888160f0604828a57
  | 7, 1, 0 => 0x1804160f0628c7ae830182c1e0c0a0f5dd02201820160c0a3800440d07830321460000006020583028a22b500c020b07831c00220083c180407300044030402c181f61100c02910783180ef81100de00105831eb62201804160f06388806081a804161571100c6a0f0606428e001100c1001228318002201804160f0531d006010583c183d7
  | 7, 1, 1 => 0x3108806010483c24e0003088060806065800220180416b509301844030083c180477c088060105a8418e037b820040105831c00000300c040b06288adc010583c180e7b6888060b0783028e2201804160f065b1c00220182018190a3088100105830240e700088060f0906428c22018041e0c02051c456b01804160f093800440d0400416156
  | 7, 1, 2 => 0xa080c020b078307ae000183c181b0a0f58448301aac020b063888060105a5018c071103406080083036e2a11004160f060e5c440d01808020b063800060105b20183d61100dca080082c18e220583c1814b7839c440d018041e1b0939d044030583c181471100c0245078307ae220182c1e0c0a539c4483019c8160f0638881a0800920160c7
  | 7, 1, 3 => 0x1100d66020082c18f331100c020b07849ee02201804160f063889060304004420c7998881a010583c18ef801804160f090f5df00d0082c1e0c1eb88806080082c2a3d71100c020b060553ee7401cf8020b07831c54220083c181b073888060f06064283d71100c024805aa018e225100c020b06055c060107830323d61380044030083c36596
  | 7, 1, 4 => 0xc6a0b07b687ac621100c020f2486ddee010583c180e1eb80c020b07831ac3d71100c020b07831c8e740300d5a0b07831c44350082c1e0c1cb8000c2a01820160c60000c020b8f0307ac001100c160f6d359a662201820020b063ac844010583c18397000881e0c0d8514ac22018041e0c0c8e5df00304004160c1eb98844030083c18047
  | 7, 1, 5 => 0x8806020088418c2206c34020b07831c44e3018048a0f063888073e009141e0c71100c10010583186e001100c1001168318002204004160c1cb0004403008c01e0c611504060b0783028e0001804160f170f5800220082c1e121cb0880601568241e127110d4020f0606c1ce00032b4160f060398440304008020c0db800440355804181b6
  | 7, 1, 6 => 0x8788806010583c94e2201af4100105855c44030083c36120a3800440800830360e6000880401058301cc22018221a0105831c44030583c18148fbbe044030583c2414701820020b0627c7ae220182002110627dee2a701804160f06380044010786c240e67c0881a0b0783028e2a0182c1e0c0a0f5d440304004160c1eb88806010583cb74c7
  | 7, 1, 7 => 0x1508806720583c18e22018055a0f06011c44f70583c181407380006080100416156033e044030402c18e220182c1e0c0a359c54220583c181452b81844030083c36127030881a010783036ea601804160f060f5c440d01804800f06388a020304004160c7740880608008f818e2201804160f065c9c44010583c180e603be044030402c18147
  | 7, 1, 8 => 0x82c1e0c6d0387ae2201dd4020b07849c1a010583c183dba380176030082c189f6115cc06010783032e220082c1e0c1c8f5c440300920160f603ac844030082c1e5a70008806013c03c18c031a82c1e0c0a0f5c440d01804120f06380044030583c5c1460180416a8060487ae228080c020b0627dc00bb01820020b063018440304004181b7
  | 7, 1, 9 => 0x150880601078311ce0611004160f17039c54220082c1e12073bf844010583c180e71508806080088418e220182c1e0c0a161c00030402c18141eb000440d0082c1e5a61100dee01058313ee220083c181b070f5c00030583c24141eb00c100200920160c74180c0234078307ae000682c1e0c0a0f58440d01820020b09388944030402c18147
  | 7, 1, 10 => 0x1100c160f060524ae2201acc100105849c000601820160c1eb088020b078301d6073108806010786c24e2206acc100105831c0c2201804820f093988440d0083c181b711034060105aa018ea61100c160f06051c0c2206804820f0638a844080082c180e7030880608058313ee2201804160f065d9c440d0082c1e0ca4381844a201820160c7
  | 7, 1, 11 => 0x2a4020b078307ac2206820040105831c542201820024805b88806010583cd61f70008806ab0082c24c1c01820040105831c542206804900b07b88806010583c1977711004160f0613472e066a80d5a0b07831c000601ab4160f173188440304004181b70000006010583026a001102c1e120a295844030082c1e4aa63818440304004820c7
  | 7, 1, 12 => 0x11034020b07832f0e001100c100110849844030083c181bac3800440d04004420c61103406012603c18e2271804160f060e5c0022008241e0c07308810350082c180e70000c04010583024c226a80c040105831c44350082c1e1207388906031a03c181471100c10020082c24e220680c020b07929d06030082d500c1eb88806081a804420c7
  | 7, 1, 13 => 0x30881a010583c24e00110041e0c0ca9580c2201804120f063888020b07830736671102c1e0c0a2947ae0d0082c1e0c500f5c44030082c1ef406380044030082d0c0c601804160f090f580e0011020020b09039802480583c180e1eb81844030083c5c5c701804160f060e47ae061100c023407831d441801820020b06388806010483c18147
  | 7, 1, 14 => 0x115041a080082c18e22018200221060f5ef42206804160f06388a820d0082c1e1271103406012903c18e001100c028107831844b9018041e0c0db888020b078301c1f71100c020b5403028e220082c1e0c1cd9dc0c2201820020b09388806010583c1979700088020b540301cc225c804900b07831c000300aa0181b1eb08806015683c36127
  | 7, 1, 15 => 0x680c10020082c18e220583c184d0a295c44080082c180e1eb80044030082c2a9f61103506010783032e0011004160f250398440d7b8d4160f06380006ad0583c181f63a08806012603c18e004180c040105831844480583c181407380c020b07bfc183d7110041e0c0c8501ce00112880601058558449601804160f063888020b078481c3d7
  | 7, 2, 0 => 0x1acc10020082c18e000300d5a0f060658440300920160c4fbdc444030082c1e0c71508806014883c18e061100c020b07929cc42201820020b09380c1001058307b607310881a080082c18e06110041e0c0c839cc42206804160f09380044012603c180e606804160f060f6c0e224180c100106065cc42201804120f06388806010583c94147
  | 7, 2, 1 => 0x8806020083032c0001804120f090f5a1e2201820020b063888160f06052b00e71135406080082c24e2204004160c26839d06030083c181b1ebba0440304004181b711035aa080082c18f0f1100c020b07849c000001808020c0da88806010783032f37878881a010583c18e2206b54020b07849c0c2201804980f0638a806014d02c1e4d7
  | 7, 2, 2 => 0x38020082c18af811004160f06295df02201820020b253889aa030082d500c7018d4020b540307ae0615004160f06039c00b26f004160f0630881a03009041e0c787888077b0583c18e225e820020b06039df02206804160f25388806010783032c071100c020b0784ab0e22068041e0c0d8e5c441c01820020b06388806bd04004420c7
  | 7, 2, 3 => 0x3a08806010783036e2201804160f1707dc45730182c1e0c0a380044010583c1839615088060105a5018e220680c020f2686dc440300ab4120f0638881a010583c182e71100c020f0606e9ce2201bdc100105855c0022018041e0c443188440398004160c71100c037c0583c18e2a01804980f060f5cc42201804160f253800060801004420c6
  | 7, 2, 4 => 0xa8060b0793428c2201805dc0b07849c44830183c181b0a388afc0d0082c1e0c706804160f060487ae00018041e0c020f580c2a01804900b07b888020b07848b20e70000c020b540487ac621100c024c07831c06014d02c1e0c1eb8001a0105aa0183d60308806012903c18e741100c026a07831c0601be82c1e0c1eb80010020082c180e6
  | 7, 2, 5 => 0x1508806080083032e221a8048a0f06039c44030082c1e12a639d044034d02c1e0c71135406082702c18e061100c020f17065c440d0082c1e0ca6388a960304004160c7150881a010783032e2201c08020b07849c002a01808020b063018060801004160c701820020b060487ae2206b549c0b07831c0022018241e120a308972030082c1e127
  | 7, 2, 6 => 0x88060f0601028c0011004820f06039806010583c183dba3ac8440d0083c181971508806050082c18f4f1100c100105831c060b07830296f1eb9884403009481e0c7110055a0f060641cea61100c020b07929ce82201804820f0638a844032603c1814700004160f062947ac2201820020b06531c06010583c183dbfb8184403009a81e0c7
  | 7, 2, 7 => 0x6020082c24ae811034100105831c44030083c9a1b0a3804160f060501c3d7000001a020082c18a2252004160f06039c440d01804160c4fb88806081a804181971500c020f0606c7ae6201820040105831c44030402c18120a3800440107934360e6114a406010583c24e22068d4020f06065c0003010d4020b0630881a0b0783024147
  | 7, 2, 8 => 0x8806080084832c2a01804160f26b01d060304004160c1eb81844030402c181f70308806080583024e00110341001060658002201804120f51b089ee010583c18397030a806010583c5ce001100c100106081844030082c1e0ca43a0c06010583c243d77408806080082c24e0011034020f0906580c2201804160f05383506010583c183d7
  | 7, 2, 9 => 0x3a0881a010583c18e2201804160f09539c06350083c181b1eb8881a010583c194e71100c020b079ac18e0300dec160f060f5e6622019c8160f063adc440304004160c71100d6601058313ee2201a9002480583dc45800182c1e0c0a388806010783036d676a80c10020082c18e225100d660105831c0c010583c180e1eb8881a010583c24397
  | 7, 2, 10 => 0x1100c0401058313ee00068041e0c0d8f5844030083c18190fb80044030082c1e8c615088060f0606c28e225100c10010606dce82201820020b063889440301004160c701804160f063cc7ae0300910160f060f5c440304004160ca7388aa60304004160c73a08806010583c24e2204004160c0a839c44030082c1e0c0eb800440300aa018196
  | 7, 2, 11 => 0x1100c1001060647ae061102c1e0c0a039c002201804420c4fb08906030402c1814701804160f060f580e22018041e120c8f5c440d0083c18191eb9884403009041e0c70000c10010606c7ac224180c160f09051c44030082c1e0cbc380044030083c188e61100c020b0627ea0e2206a0c160f06051c00030083c36121eb088060800830369f7
  | 7, 2, 12 => 0x8806016503c24c001100c110d05831800220683c181b0a301844030082c189f799dcc06010583c18ef81100c020b0796dc44030583c181479b88806350783036147115cc06011a03c18e061120c060805831c06f70583c18141eb80c020b078307b5a7018049c0b078307ae2201e04100105831c00220082c189f07300c020b07831403d7
  | 7, 2, 13 => 0x1e08020b078307ae0601804160f170f5c54030082c1e121ebbf806010583c183d71100c1e0c0c852b0e225cb54020b07831c440304554020b063888060b0783028c0715034020b078307ae030082c1e0c248f5c454101820020b063800440304030361460008806020583028c22a080c020b07849c00220183c36120a30a806010583c181f7
  | 7, 2, 14 => 0x1100c020b07849ace2206804160f06359dd00304008020b06381854030083c181971138c1a010783032e2201af4100106065d642201804160f173be0440304004161270001844030403036cf811034100105831c00a70082c1e0c0730a806080082c183d70000d7a020082c18c0001b4010010583180c2201804600f063be0440d0082c1e127
  | 7, 2, 15 => 0x8806080082c5cc2200920160f060e5c44030783036141eb80c6a010583c243d7068d4020b078307ae0001804680f060f58060107830363d613800440d0082c1e2e6113dc1001058301ce2201820020b06359cc42201804160c4fb80006080100418196c188806010583c18eb206804160f060f5c1a030083c18191eb889ee010583c240e7
  | 7, 3, 0 => 0x1100c020f0606c72e220680c024507831c44030400416124fb8a8060b078302958711504064e0583c18e0006804160f090f58440d04004160c4fb81844030583c5c14715088060b0784828e225100c100105849dfc220182c1e0c0a380006010483c183d6150881a0b0783028e220182c1e0c24851c454b01820020b0ab80c10350082c183d7
  | 7, 3, 1 => 0x8806014883c18c220680c1e0c0c851d4c2201820020b0638881ade0083c18197030a844030402c18e2201804171e060f5d4c2201804160f093a98440d0082c1e0c7116101a010583c18e229f004160f06039c00030400416121eb088060b07830296070001844030410418c0006820020b060f5844d501804160c4fb8a844030402c18147
  | 7, 3, 2 => 0x881a0b0784828c2206a0c023407831c00220082c1e0c6c300044030082d680c60008806090783028c030082c1e0c1e87df0c2201804160f06388806350583c241471100d58080082c18e220082c1e0c2c839c0022018d01e0c0a308806350583db43d73129c06010583c18e2201e14020b07831c440d01820020b0abac8440d0583c18147
  | 7, 3, 3 => 0x1161c060b0783028f0901804160f060f5c4403009e01e0c6b39d04403009141e0c70008806080082c58c0001804160f250f5844010583c19680738184403040d4160c70008806080584828c032402c1e0c0a0f5c06010783032141eb889060304004680c71100d48010783032e2201acc100105855d64061100c100b063800020f060641c3d6
  | 7, 3, 4 => 0x5d88806080082c18e0001b94040105831800220182d500c0a30880608010041615700088060105a5018c00110048a0f06039844030400416274fb8000c2201820161260300c020f060647ae226a80dae0105831c0003009301e0c1eb0000c2206820160c60008972010783032cb71100c100105855c44010583c181252b88a54010583c180e7
  | 7, 3, 5 => 0x1100d56012402c18e030082c1e121eb09d762201804160c4fb800440304004421560008806010583cd6c220182c1e0c0a07dc458806804160f06381844030082d0c0c77c00c10020082c18e2201804680f063cdd6422018041e0c0cb88ae6030083c181b70000c0401058302ac001100d8c0105831844480583c181452bbe0440380004160c7
  | 7, 3, 6 => 0x88064c0783028c001138c020b07a819d02201804160c4fb88806010583c2439701bdc020b540307ae228480c160f06051c440304400020b063888060805830283d700088060b0792828c220182c1e120a0f5c44e3018d4160f6d38881a0b07830283d7000881001058541cc22018d67c0b07b69c0c22018048a0f063800440f06064280e6
  | 7, 3, 7 => 0x3a08806010583c18e001100c0a010583184403008c0160f06381806ad0583c181f70300d5a0b0783024e0304008020b0627dc00220180418194fb08806010583c198975100c10020082c18e2204004900b06039c067e04008020b063b8c1a010583c183d70308806080082c2ae62018041e0c0c8f5c0c220183c18190a380d7a080082c183d7
  | 7, 3, 8 => 0x1100d7a080583028e0001804160f26b01800220082c1e0c68b08806012283c18d6711594060b0783028ef80082c1e0c070f5c440301004160c0938880608058309a1473108806010583cfee621100c024507831c440300dec160f25388952010583c183d711034160f0613428e2201804160f094f5c44010583c196f07398844a204004160c7
  | 7, 3, 9 => 0x1af4ac080082c18e220680c020b07969c000304008160c0a300c020b54031b43d70308806bd0402c18e2201804f00b07831c44030583f140c0a3834060b07830283d700088020f0606d4ac2201944020b07831c0c2a0182c1e0c0a3ac844037702c1e0c7018d40245078307ae2271834160f06051cc42201820020b0ab98844030783032147
  | 7, 3, 10 => 0x5308806010583cfee001100c1001059859f0220583c181407388b16b90082c1e0c70008806016f83c24c000300c1002058318450d0082c1e0c07381906035682c1e0c71100c160f06051eae22b980c020b07849c0003009041e0c1eb0881b730082c1e0c71135406080082c2ae220182c1e122c851c4403009301e0c60380006f701004160c6
  | 7, 3, 11 => 0x5480c020b078307ae06110041e0c0d839c0022018200209093000540304004164d61120c06080083036e22018d48a0f06051c448301808020b063888078c0082c1e0c700088060105a8418c0011034020907849844030082c1e0c8fb8016c010583c183d6000a81a010583c9ac2206a0c020f0606dc0c220082c1e0c1cb888020f0606c280e7
  | 7, 3, 12 => 0x1100c029a0583c24e0304004160c0a8f5c542201820024c06388aea010583c180e70008806410783028c000300d5a0f0606d8440d018200221063ac806010583c183d701804160f064607ae2a11034024c07831c44030082c1e0c6b38a844010583c18a5711504020b0783072ef81100c020b0627dc44e3018041e0c0cb888073e0083c18197
  | 7, 3, 13 => 0x1100c0209078487ae2201804160f06161c002201820021106308806010783036c071103410010583024e001100c100106011844031a8041e0c25b800440301004181b631088020b0783072e030092016a8060f5c44030082c1e5951b800440d0083c180461100cfc080082c18e001100c1e4d0d8518000b07830280e1eb08806010783036f37
  | 7, 3, 14 => 0x8806bd0082c2ac2201804160f06495c44030583c18148c3889bc030083c1819711354020b0783072e061100c020b07969c00030082c189f1eb000440300844189f61138406080082c18e2201db8020b07849c0c030583c18141eb88966080082c180e71161006010583c18e2201804160f06635c0c22009041e0c07388944030082c189f7
  | 7, 3, 15 => 0x30880608058302ae22018041e0c020f5c06080082c183d61bba0440304004161570000006020082c2aa2201805020b07831c440801004160c0738880608058302a147112880608008b418e00112ac020b06039844030082d500c093888060801004420c70001806ad2083c18cb21100c160f06051c542200920160f07380044010583c24a56
  | 7, 4, 0 => 0x1103506080082c18e0001808024805831806b368020020b063e3806010583c183d71100d48017e83c18e2206a0c020b07849c542201820020c0db988060b07830283d711004160f090501ce2271834024007831c0c22018041e2e0db888020b07849460e7150881a010783036e001100c10010a8659642206804a40f063800440800884180e6
  | 7, 4, 1 => 0x184403058313ec0d7b804160f060f5c0c2204004160c07388806080082c24367b888952010583c18e2200ab41e0c0d839c44010583c18a51eb81844010583c240e70008806080082c4cc000195810010583180c22018200221063aec06080082c189f71100c100105831d6e224180c100105849d640601ab4160f06398844030082c1e5a7
  | 7, 4, 2 => 0x1120c06082202c18e2201804880b07849c440d0082c1e0c79b88806081a804181b71100c04350082c18f331100c022b07831c440d41910160f06388906030082d500c70001806ad0583c24c037b820020b060f5cc422019c8160f0638881a350083c181b71100c037b0583c24ed50182c1e0c0a0f5c06f70082c1e121ebac8440d0083c181b7
  | 7, 4, 3 => 0x11034020b0784a86e220082c1e0c26a95c1a030082d500c1eb88806010583c24c0711034020b0783180e001100c10010d8498002201808020b0934cc44030083c18197000881a080083036c00110340401058318001c01808020b06308807540082c1e0c71100c100105831e6e0001820020b0604d80022068041e1b0930184403009041e2e7
  | 7, 4, 4 => 0x8806080082c46c00110041e0c0c8e5844030082c1e0c9eb800440300aa0181b60182004010583024e22c8034020b07831c44037b82c1e120a380c020b078307b7771100c024e0583c24e030082c1e0c1ee3dc44d501aac020b06388806080082c18c073108806080088418e010583c180e1ed81c001801820020b06338c06010583c183d7
  | 7, 4, 5 => 0x1804160f065a07ae00150880601078118440304004181b1eb888020b07832b00e711034020b0783092e22018041e1b090f5c0022018041e0c1e33e04403040041615711034020f0606c7ae061100dee0805831c542290804160f0638185403009301e0c787888020b078301ce0611035ee0b07831cc422019e8160f063888060107830361f7
  | 7, 4, 6 => 0xc0245078307ac2206804160f06581c0c2201820020b1738004403040047c0c61508806080082c24efe1100c100105831e1e2201804160f37b8a8440d04004160c701ca8020b078307aef811004160f25039c44d5019e8160f063889c6030583c181471100e7c0b0783028e0611034020b078b9c542206804160f093bf8440d0082c1e0c7
  | 7, 4, 7 => 0x4180c10020082c18e225100c100105855d642206804160f0938881a030083c24197000881a012003c18c2201804820f0607dc000105aa0180e1eb08806670082c1e0c71100c020b0783324e000680c040105831844030082d680ca7388806010583c240a7110055a0b078481ce220182c1e0c2c851c44030082c1e0cc8b888020b078305c0e7
  | 7, 4, 8 => 0x1157d72010583c18e0011034020907831844030082c1f9306388806081a804161271100c1e0c0d852b0e001100c10011a031800030400416151eb000060f06064283d6110346a010583c24eb211034100105831d4c22019e8160f063804160f060481c3d71103406080083032e2201820020b0aa7dc002206804680f06300c020b54030283d7
  | 7, 4, 9 => 0x881e0c0c8514ac061500c020f0606dc44e3068041e0c0dba9c44010583c180e7000881a080082c24c0d00920160f060f5c44035e820020c0db88806bd01004160c7112e4020b0783024f331500c020b07935c00220182002090633e044d30082c1e0c71100e540b0783028e220082c1e0c07531c000359808020b0630a8440107830320e7
  | 7, 4, 10 => 0x7c088020b0783072e001100d560106065800220680416a806343c44030082c1e2e70000c10020083036c22c380c100105831c45940182c1e0c0a3834060107830363d71100c020b0796c18e22c580c020b07831c0ca701804160f17380006010583c18e46018200248058307ae22018d4020b54031c0022019141e0c0a30881b870082c1e0c7
  | 7, 4, 11 => 0x401058301ca061500d340b07831c44030082c1e120fbba0440304004420c711034020b078303ef071100c100105831c000001808022106280044030402c2a1461100c0234078307ae0001820020b0630d844350083c18190738000608058307ac261100c10020083032e220583c18120a039c00220180416a809300c020b07832de3d7
  | 7, 4, 12 => 0x110341001058307ae061500c024107831c0022018041e0c25b01844030082c1e6b71100c020f0906428e0011020020c0c8398002206804160f2530881a480583c181470001844030402c2ac2206804160f090f5c001c04008020b063000440107848320e69980c020b078307ae2201804120f060f5dd02204004160c07388806080082c181f7
  | 7, 4, 13 => 0x112e506010583c18e000300c0401058318002206804980f063088060105a84194c711034060f0606c28e2206804160f06411c002201820020b25308806010583c197f711035bc010783036f961100c020b07831c440304120160c0a388806080082c243d71103612010583c18e2201804160c0927dcc4220180416b406388807950082c1e0c7
  | 7, 4, 14 => 0x1500c10020082c18e2201804160f06661c459701804160f0639d044010583c180e70308806082402c18e061100c100106065c4403008c01e0c0fb800020b07830723d60008806080093018c22b1034020b07831e142201820020b06381806010583c18c070308806010784832e0611034020f06065c450901820020b063b54060105aa0183d7
  | 7, 4, 15 => 0x11036ca010583c18e227180c023407831c44030583c2414ac3889c603009001e0c7110341001058309ae220083c1819070f5f322201804160f06380c020f0606c283d799888060b0783028e621100d8c0105831c4403520041e0c0dbac84403009481e0c77c00c160f060507ae000083c181b070f58440300a041e0c79bd8c440d0082c1e0c7
  | 7, 5, 0 => 0x3108806010784832e03040086a0105831c440304004160c1b3be0440b0783028a571100c10010589c18e2201af4100105849cc422068041e0c0cb800c40301004160c6110357a080082c18e220680c020b078b9c0c030083c181b1eb88b34030082c1e0c7000881a012903c18d0f03088060805831c00225c8041e0c0db08aca030082c1e127
  | 7, 5, 1 => 0x680c1001058307ae2201c34160f06051c000304008020b09308806020082c181570003410020082c18c0d01804160f090f5c44030082c4e0c4fb818540304004160c71138c1a080082c18e621100c100106065d6422018041e0c0db800440b07830283961120c0601058313ee061500c020b07849c44e306804160f093818540d0082c1e0c7
  | 7, 5, 2 => 0x88e0030082c1e0c711034020b07848b2e006a80c0401058318002207830361407301844030082c1e6f7
  | 8, 0, 0 => 0x1844030082c1e2e7000a844030082c1e127003f844030082c1e0c7000a8440d0082c1e0c700088060107830363d71135406010583c181481508806350082c1e0c80000c020b07831b43d73101844030082c1e0c80008806f70583c181473108806010583c181480008806010583c18c071120c06010583c183d800000440304004181b600000440301004160c60000044030083c36126
  | 8, 0, 1 => 0x440304004161260000c02480583c183d700000440d04004160c600000440d0082c1e126000004403008241e0c687be044030082c1e0c80008806081a804160c70008806350082c1e127000881a350082c1e0c7002c8440d0082c1e0c7000881a030083c1819711505aa030082c1e0c80008802ad0583c180e71138d06030082c1e0c8000a8440304004160c703089aa030082c1e0c8
  | 8, 0, 2 => 0x1135406015682c1e0c87c08806010583c194c80008a12030082c1e0c70008806080082c183d70000044030082c1e4a653089aa030082c1e0c80008806480583c1814700088060107830321470008806010583c243d7000881a010583c183d700000440107830320e60008806010583c181f71100c6a010583c183d85318844030082c1e0c80000044030082d500c60008b0e030082c1e0c7
  | 8, 0, 3 => 0x3e044010583c180e70008806010583c2459700000060801004160c60003406010583c183d70001854030082c1e0c700089c60d0082c1e0c70018844030083c181970008806bd04004160c79988906030082c1e0c81138c06350082c1e0c81100c6b3e0082c1e0c800088060b07830295870008806080082c184d7000881a010583c184d77c0881a030082c1e0c80001844030083c18197
  | 8, 0, 4 => 0x313e044030082c1e0c80008952030082c1e0c70000044b90082c1e0c6998a844030082c1e0c80000c020b07830283d70008806a40082c1e0c70000044030083c9a1b600000020b078301c3d61120c06f70082c1e0c80008806015683c18197000881a030583c18147033e044030082c1e0c8000881ade0082c1e0c7000880635009141e0c77c08806010583c181481100e54350082c1e0c8
  | 8, 0, 5 => 0x8806f70082c1e127000881af70082c1e0c71100dee350082c1e0c8000014e030082c1e0c60018844030583c181470035406010583c183d71508806f70082c1e0c8533e044030082c1e0c80000044030082c189f60018806010583c183d70001844030583c1814700000440b07830280e60008806080082c18157002c844030082c1e0c70008806010583c191870001806010583c183d7
  | 8, 0, 6 => 0x881a012402c1e0c71100c020b0783024148000004403040041615600000440307830321461100c020b07831b43d800088020b07830240e73108806010583c1849800088072a0082c1e0c71135406012702c1e0c80008806010583c1968700000060107830323d61100dee010583c183d81103406010583c1812800089c6030082c1e0c70008806f704004160c700089aa030583c18147
  | 8, 0, 7 => 0x3e044030583c1814700000440107830360e600088070d0082c1e0c7150881a030082c1e0c80000044010583c183960308906030082c1e0c81100c02480583c183d83108806010583c181281120c06010583c18148004cc44030082c1e0c7003e006010583c183d71100e54f70082c1e0c8000881a030083c181b700088060800920160c70308806010583c181f80308806010583c18128
  | 8, 0, 8 => 0x184403009041e0c71508806010583c18148000a844010583c180e711356ca030082c1e0c800000060b07830283d63a0a844030082c1e0c8000881a0304004160c70008807750082c1e0c77c0880601bd82c1e0c8000881a030082c1e1271100c02ad0583c181281103406350082c1e0c80001844030083c181b7590881a030082c1e0c811425aa030082c1e0c80008806010783036147
  | 8, 0, 9 => 0x44080082c180e60008806010583c24a375901844030082c1e0c80000044010583c240e600000440304004420c6000886a010583c180e700088060801004160c71120c06015682c1e0c81103406010583c183d800000440355804160c6000a8440300920160f73a08806350082c1e0c8030a844030082c1e0c800000440b0783028a560008806b304004160c70018844030083c181b7
  | 8, 0, 10 => 0x1100c020b07830283d83108806350082c1e0c800088020b078301c3d71138c1a030082c1e0c85918844030082c1e0c80008a820d0082c1e0c715089aa030082c1e0c800018440304004160c70008806015683c181b70001844030082c1e1271103406010583c184d800018440d0082c1e0c7310a844030082c1e0c87f3e044030082c1e0c80308806350082c1e0c80008806010583c24147
  | 8, 0, 11 => 0x8806015682c1e127003e044030082c1e4a71100c020b078309a14800089aa0304004160c70043c44030082c1e0c700089aa030082c1e12700088020b078309a0e7000881ad50082c1e0c71135406350082c1e0c800188440304004160c70018844030082c1e1271135406010583c191880000c020b078307b6071100c6a010583c18d6800188440d0082c1e0c70008906030083c18197
  | 8, 0, 12 => 0x20c06010583c183d7003a0440304004160c700000440d0083c1819600000000301004160c50008806350083c1819700088060b07830241478788806f70082c1e0c80029c44030082c1e0c70008806010583c194c77c08906030082c1e0c8000a844030083c181970008972030082c1e0c70000c020b07830243d71120ee6030082c1e0c81135406010583c183d800000060105aa0183d6
  | 8, 0, 13 => 0x1120c06010583c18f381120c06012202c1e0c87c08806350082c1e0c81508806014d02c1e0c80008a82030082c1e0c700000440307830361461103406f70082c1e0c87c0a844030082c1e0c800088060107830323d70008906030583c1814700000060107830363d6001d044030082c1e0c70008806010583c194e7000881a010583c1839700000440304004181960000044030083c24196
  | 8, 0, 14 => 0x8806080082c189f7000001a010583c183d60308806f70082c1e0c8000a844030583c1814700089440304004160c70000c6a010583c183d70000044030082c1e2e60000044031a82c1eda600089ee010583c180e70008806010583c18d679998844030082c1e0c80000044030082e3c0c6003e0440304004160c7003e044030082c1e127003e0440d0082c1e0c7000a806010583c183d7
  | 8, 0, 15 => 0xc020b078307ac270000044a90082c1e0c6000000c2201820160c61508806010583c18c080000044030402c181460000044030583c24146000890603008d01e0c700000440d0583c181463108806f70082c1e0c81103406012402c1e0c800088020b07831b40e70008806350583c181471150406f70082c1e0c80029844030082c1e0c70000006080082c183d60000006010583c243d6
  | 8, 1, 0 => 0x4403008241e1260000054030082c1e4d60008906030083c181b70308806010583c182e83108806012402c1e0c88781844030082c1e0c800088060b078309a1470308806012402c1e0c81142506030082c1e0c81100c02480583c18148000881a010583c18a077f0a844030082c1e0c80008802480583c180e70008806010583c183973108806010583c18da800088060b07830283d7
  | 8, 1, 1 => 0x3a01844030082c1e0c8000881a830082c1e0c700088020b07830280e7000a844030083c181b71100c020b07830243d81120c06350082c1e0c800088060b07830296f7115041a030082c1e0c83108806017702c1e0c81508906030082c1e0c80008806080082c18127030881a030082c1e0c8000881a010583c181270000044030083c180461100c02ad2402c1e0c8000a84403009301e0c7
  | 8, 1, 2 => 0x3108806010583c194e800000440d0083c181b60008806010583c18f370008806350083c181b7000000c035682c1e0c60000dee010583c183d70001844010583c180e700089060304004160c70008906030082c1e127
  | 9, 0, 0 => 0x1100c020b0783028e0011004160f060398440d01804160f06388806012402c1e0c71100c020b07831b4e2201bdc020b07831c44030082c1e0c26b88806010583c183d70008806080082c18c001100c020b078498002206804160f06308806350082c1e0c71508806010583c18e001100c020f0606d8448301804160f06388806010583c18127
  | 9, 0, 1 => 0x88060b0783028c0001804160f060f59f02201804160f06380044030083c181961100c02ad0583c18e226a80c020b07831cc42201804160f06381844030082c1e0c7
  | 10, 0, 0 => 0x44030082c1e0c6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfcfff7ff01ffec8ffffffff01ff648fcf6f3ff31ffe58030008003400012ff090cfffe009b7fcf6f3a5014b208f0f482ff01fe440fcfef3ff01ffec8
  | 0, 1 => 0xccc271ccb999f1c00f6f30001ff648fffd8efffffedf7abae285a34b5cd2a8afe0fac1f5fe05451d7a5014a208fcfff7ffcbfffedfcf6f3ffb9fff5c
  | 0, 2 => 0x57501b05340a01aabae285a04b5cc2a8a6205a30b5c500f0b7d00fe01bbf03090c5afeb4df75451d7a5cb4a32dabafecfac7f5fe3f0f482a5ff4a9b7
  | 0, 3 => 0xfe009b7a8af205a40b5ce00f0b6c00fe01bb7ffffffffff4bbbfa8ae205a00b5cc0a8ae205a00b5cc057501f053e0a01fffffffa5014b208
  | 0, 4 => 0xabaf2c5a76b5cf35759dfa5cf4a3af5451d7a5cf4a3af0001045afeb4df7a8ae205a30b5cd0ffffffa5014b208a8a6e0fa81f5f4054501305380a01c
  | 0, 5 => 0xa4a5555acab476dabae285a00b5440a8afe0fac1f5fe0abae285a34b5cd2a8afe0fac1f5fe0ffffffff35ffedaabae285a3401892fcf6f3a5ff4bbbf
  | 0, 6 => 0xf0f482ff01fe4405450d3a5894a30cfbfeaaff35ffcd2a8af20fac0b5de0a8a6205a00b5c40ffffffff01ff6480000000000b4440a8afe0fafff5ff7
  | 0, 7 => 0xa8afe0fac1f5fe0a8afe0fa81f5f400000005afeb4df757501f05000a008fcf6f3ff89fff4ca8aee0fa81f5fc00002710000012085451d7a5ff4abbf
  | 0, 8 => 0x5afeb4df703090c00ce001a7a8aea0fa01f5cc0f0a400ff00b4440a8afe0fac7f5fe3abae2800ca01125a8afe0fa01f5640a8afa0fac1f5de0
  | 0, 9 => 0xa8afe0fac1f5fe0f0a480ff01f4440abae28000001000a8afe0fa01f5ec053500a05340a012abae285a00b5cc0abae285a3401892abafe8faf5f5ff2
  | 0, 10 => 0xa8aee0fa01f5ec0fffefba5014b208abae285a34b5cd2ffffffa5014b20857501b053c0a01ea8afe0fac1f5fe0f0f4d3ff01fe64857501f053e0a01f
  | 0, 11 => 0xabae2c5a3eb5cd7f0a480ff01f44405451d7a5cb4a32da8ae205a00b5440abae285a3eb5cd7abae285a34b5cd25451d7a5014a2080f0b2c00fe019b7
  | 0, 12 => 0xf0f493ff01fe448abae285a34b5cd2dcd3f7a5014b208ffdbffffff4bbbfdcd2f3a5014b208ffffffffff4bbbfabae285a30b5c50a8ae205a00b5c40
  | 0, 13 => 0xabae285a00b5cc0fffd8ea5014a000abae285a30b5cd057501f05380a01cabae285afeb5df7a8afe0fa01f5ec0ffffffff01ff648a8afe4fac3f5fe1
  | 0, 14 => 0xfcf6f3ff01ff648abaf2c5a46b5ce35451d3a5c14a328ffffffff35ffedaabae2c5a36b5cd3f0f482ff01fe440a8afe0fa81f5fc0ffaf2cff00b5440
  | 0, 15 => 0xabae285a34b5cd2fffefbff35ffedaa8a7245a72b5c71ffffffff01ff648232d0c5afeb4df7f0f482ff01fe440abae285a34b5cd2acaff5facbf5fed
  | 1, 0 => 0xa8afe0fac1f5fe0ccc271ccff99fbf5451d7a5cb4a32da8a6e0fa01f5e40ffaf2cfffeb5df7fcf6f3a5474b2aba8fff3fac1fffe8fcfff3ffc9fffec
  | 1, 1 => 0xa8afe4facbf5fe557501f05340a01afffffffffffffff5451d7a5c14a328a8afe0fac1f5fe0abafe8fac5f5fe2fcf6f3ff01ff64857000c053e00017
  | 1, 2 => 0xabac595a34b4edaffafecff01f5640fcf6f3ff01ff648ccc271ccfb99f3dabae285a34b5cd25451d3a5c94a32ca8afe0facbf5fe503000800fe00137
  | 1, 3 => 0x3090c0046000a35451d7a5894a30cfcf6f3edffdbfbfa8afe0fac1f5fe0a8ae205a00b5cc0f0f482ff01fe440abae285a34b5cd2abae285a76b5cf3
  | 1, 4 => 0xffffffff01ff648fffffffffffffff0f090c00fe009b7fbfeaaff35ffcd2505082a5014a000fffffffffffffffccc271ccbf99f1fabac085a34b4cd2
  | 1, 5 => 0xfcfff7ffc1fffe8ccc271ccb999f1cf0f482a5014a000fffffbfffdffffefcf6f3edb9dbf1cf0f6a2ff01ff440ffad0cfffeb4df7ccc271deffbdfff
  | 1, 6 => 0xffffffff31ffe58ff090cfffeb4df7dcd2f3edb9dbf1cccc271ccb9bdf5cfcfff3fff9ffffcfffffffffffffffffffffa5074b20bffffffa5014b208
  | 1, 7 => 0xffffffa5434b229fcf6f3ffbdfffdefffefbffbdfffde57501f05340a01affffffa5474b2abccc271deffbdffffffd8effff4a9b7fcf6f3ffb1fff58
  | 1, 8 => 0xa8aff1fac1f5fe8fcf6f3ffb94bb1ca8ae205acab5de5abafecfac1f5fe00000005ab8b4d540000005a00b4440ccc271deffbdfff00000000ca00125
  | 1, 9 => 0xc027100fe01bbfccc271debdbdfdeffffffa5054b28a03090c000000000fcffe6ffcbfffe5f8ffe2ffc1fffe05451d7a5c14a328ccc271deb9bdf5c
  | 1, 10 => 0xfce6f1ffb9fdf5c04015500ca0032dffafecfffff5ff757501f053e0a01ffffd8efffffedf70000005abcb4dd60002710000b5648fcfff3a5014b208
  | 1, 11 => 0xfcfff7ffc1fffe8fffd8ea5014a000ccc271deffbdfffdcd3f7edfbdbf3dfcf6f3ffb9fff5ca0a4005a00b4440a8ae205a00b5cc00052f300014b208
  | 1, 12 => 0xf0f482ff01fe44004015500fe00bbffcfff3ffc1fffe800000000fe009b7ffffaeffffffdf75451d7a5cb4a32dfffffffffffffff00010400ca00125
  | 1, 13 => 0x57500e053e0a017f0f482ff014a0000000005af8b4df4f0f6f3ff01ff648000104004200021acaff5facbf5fedfffffffffffffffffffffffb9fff5c
  | 1, 14 => 0xf8ffe2ffc1fffe0ccc271debdbdfde0f0b7d00fe01bbfabae285a34b5cd20050d300014a208fce671ffb9bdf5ca8afe0facbf5fe5fcf6f3ffb9fff5c
  | 1, 15 => 0xabae285a34b5cd2fffffffff5ffffaa8aea0fa01f5cc0abae285a34b5cd25451d7a5cb4a32dabaf2c5a34b5cd2ccc271ccff99fbfffffffffc1fffe8
  | 2, 0 => 0xffffffffbdfffdefcfff7ff01ff648fcf6f3ffbffff5f000000000000000ffffffa5014b208f4f5d7ff01fe648ff090cfffe009b7fcf6f3ff81fff48
  | 2, 1 => 0xffffffffc1fffe8a8fef35a01ffec8fbfeaaff01ff440fffffbfff5ffffaa8afe0fac1f5fe0fffffffff9ffffcffafecfffff5ff7fcf6f3ffb9fff5c
  | 2, 2 => 0xf0f482ff01fe440acaf755acab5fedfffffffffffffff03090c007e000b7a8ae205a00b5cc0fcfff7ffcbfffedabae285afeb5df70f0b7d00fe01bbf
  | 2, 3 => 0xf0b7d003401a9aece671deb9bdf5c57501f053e0a01f03000c000600003a8a6205a00b5c40a8afe0fafff5ff7abae285a3eb5cd700501300000a008
  | 2, 4 => 0xfcf6f3ffb9fff5c0000000000000000f0b7d00c001ba8fca620ffb8b5d54030008003e00017fbfeaaff354b892fffd8efffffedf70000000046000a3
  | 2, 5 => 0xf6f300014b208ccc271ccb999f1c5451d7a5cb4a32d07001d003e0001ffcf6f3fffbfff7dfbffeafff5ffff2ff598effff4a9b7a8ae205ac0b5de0
  | 2, 6 => 0xf3fc8aff05fe4c203090c000400082fcf6f3ffb9fff5ca8afe0fac1f5fe0fffffffffffffffccc271ccbf99f1fccc271ccbb99f1dfcf6f3ffb9dbf1c
  | 2, 7 => 0xf3fd8eff01fe440fbfeaaa5014b0005451d7a5cb4a32dccc271ccfb99f3dabae285a34b5cd203090c0040000a000a6710000b5648232d0c1246240e3
  | 2, 8 => 0xacaff5fafff5fffccc271ccb999f1c03090c0046b44e353500a05340a012545186a5cb4a125a0a4005afeb4df7ffffeeffffffff70f0b7d00fe01bbf
  | 2, 9 => 0xfffffffffffffff0000000000b4440a8ae205afeb5df7000000003e00017ffaf2cfffeb5df703090c0046000a3333d8e2146420a3000051000000208
  | 2, 10 => 0xccc271def9bdffc0000005afeb4df7fca6e0ffb9f5f54f0f482ff01fe440fffffffffffffffabae285a34b5cd203000c003e00017030808000400082
  | 2, 11 => 0xffffaeffffffdf7ffafecff35f5ed2fbfeaaff01ffcc0afaffdfac1f5fe8fffffffffffffff0000005afeb4df7ffffeeffc1fffe00f0b7d000001208
  | 2, 12 => 0x220000001000000271000001208ffafeca50141200ff090cfffe009b7fffffffffffffffffffaeffffffdf7ff095dfffe00bbf0000005a34b4cd2
  | 2, 13 => 0xb0a28003401892f8ffe2a5014b200ffffffa5354ba9a000000000a00005ff59dfffff4abbfffaf2cffc0b5de0fbffeafff5ffff207001d003e0001f
  | 2, 14 => 0x5a34b4cd2000000000000000f8ffe2ffc1fffe00000005afeb4df7ffaf2ca50001000000000003e00017ffffffffffffffffffffffff5ffffa
  | 2, 15 => 0x5afeb4df7ffffeea5014b200a8afe0fac1f5fe0a8afe0fac1f5fe0f0f482ff01fe440ffffffff35ffeda04015500ca0032d000011000000008
  | 3, 0 => 0xffaf2cfffe019b7ffffffffffffffff0f482ff3ffe457ffffeeffffffff7ffffffa5cb4b32df0f482ff35fecd2fffefbffb9fff5cff0b7dfffe01bbf
  | 3, 1 => 0x5ac0b4de0ff090cfffeb4df700000000ca00125fbaea8ff35f5cd2ffffeeffffffff7afaf7d5a34b5eda000000000000000ffffaea5014b000
  | 3, 2 => 0xff090cfffe009b7ffffffa5014b208f0f482ffcbfe565ff0b2cfffe019b7abfe3b5a34bfcda00501300000a008040015000a0000dffffaeff35ffcd2
  | 3, 3 => 0xff090cfffe009b7ffffffa5014b2080050d30001fe648
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc7000001cc0fffffffffffe000fff0300a3415c10fff0380a3414012ff0000fffe00000fff030002000000f2f000ffdffe000000e00000001cc0
  | 0, 1 => 0xcdc030ccb999f1c00ffff0001ffffffff000fffffe000fffe380a3415cd2000fc0f0c1e1fe00001c7f5cbea000000fc7f5cbebfedfff030fffffff1c
  | 0, 2 => 0xfff0380a3414012000e08000001cc2fff0300a3415c100d0fff002001fff000fcfffdffffff0001c7f5cbea32d000fcff0c1e1fe3f2f000000001fff
  | 0, 3 => 0x1fff000fc0000001ce00d0fc0002001fe0fff030fffe00000000e00000001cc0fffe30002001cc0fff03f0f3e1e01ffff030002000000
  | 0, 4 => 0xffffff0a3415cf3000fcff5cbea3ef0001c7f5cbea3ef0001c7ffdfffffffffe300a3415cd0ffffff002000000000000f0c1e1f00fff0300f3e1e01c
  | 0, 5 => 0xf2f1c70a141432dfffe380a3414000000000f0c1e1f00fff0300a3415c10000fc0f0c001cc0ffffff0a3415cd2fff0300a3400000fff030002001fff
  | 0, 6 => 0xf2ffcfffdffffff000000f5cbea30cfffe38ffffffcd2000e00f0c001cc0000000000001c00fff030fffffe000000fcf0001fffff000fc0f0c1e1fff
  | 0, 7 => 0xf0c1e0000000fc0f0c1e1f00000000ffdfffffffff03f0f3e1e000000000f5cbebf0c000e00f0c1e1fc0000fff000001fff0001c7f5cbebfff
  | 0, 8 => 0xfcfffdffffff000fcff5cbea3ef000e00f0c1e1cc0f2f000ffde14000000fc0f0c1e1fe3fffe38f5ebea32d000fc0f0c1e0000000e00f0c1e1cc0
  | 0, 9 => 0xe00f0c001cc0f20000ffdfe0000fffe38002000000000fc0000001cc0fff0380f3e1e012fffe38002001cc0fffe380a3400000fffff8faf5f5ff2
  | 0, 10 => 0xe00000001cc0fffe38002000000fffe300a3401cc0fffe38002000000fff0380f3e1e01e000fc0f0c1e0000f2f1c7ffdffe32dfff0300f3e1e01c
  | 0, 11 => 0xfffe3f0f3e1fcdff2f000ffdff4000000fcff5cbea3ef000e00000000000fffe380f3e1fcdffffe380a34140000001c70000000000d0e38002001cd2
  | 0, 12 => 0xf2f03fffdffe01ffffe300a3415cd0cdc030002000000ffc030fffe00000cdc030002000000fffffffffe00000fffe380a3415c10000e00000001c00
  | 0, 13 => 0xfffe380a3415cc0fff000002001ffffffe380a3415cd0fff03f0f3e1e01cfffe380a3415fff000fc0f0c1e1cc0fffffffffe14000000fc7f0c1e1fe1
  | 0, 14 => 0xfff0300a3414000000fcf000001ce30001c0f0c1e0320ffffffffffffcd2fffe3f0a3415cd3f2f000ffde14000000fc0f0c1e1fc0fffe38fffe14000
  | 0, 15 => 0xfffe380a3401cc0fffe380a3415cd2fff1f70a3415c31ffffffffffe0000323fcfffdfffffff2f000ffdfe0000fffe380a3415c10000fc7f0c1e1fed
  | 1, 0 => 0xe00f0c1e1fc0cdc030ccb999fff000000f5cbea30c000000000001c00fffe38fffe15cd2fff0300020000e3000fc7f0c1ebfed000fc0f5cbebfec
  | 1, 1 => 0xfc7f5cbebfedfff03f0a3414012fffe38fffe15cd20001c7f0c1e0320000fc0f0c1e1f00000fc8f0c1e1fe2fff030fffe14000fff0380f3e14012
  | 1, 2 => 0xfff1c70a341432dff0fc0ffffe0000fff030ffffe0000cdc030fdfbfbf3dfff0300a34140000001c0f5cbea32c000fc0f5cbebfedfff038fffffe33f
  | 1, 3 => 0xfcf0000000e30001c7f5cbea30cfff030ccb999fff000fcff0c1e1fe3000000000001c00f2f0000a1414000ffffff0a3415cf3fffe380a3415cf3
  | 1, 4 => 0xffffff0a3414000ffffffffffe1fe00d0000002000000fffe380a3415cd2000000f5cbea000fff030fffffff1ccdc030cfbf9ff1ffff0000a3414000
  | 1, 5 => 0xfc7f5cbebfe0cdc030ccb999ffff2f000000000000fffff8ffffffffefff030ccb999f1cf2fe38ffdfffcd2fff000fffe14000cdc030fffffffff
  | 1, 6 => 0xffffff0a3415c10ff0000fffffe000cdc030fdfbfbf1ccdc030ccb9ffffffffff0ffffffffcfffffffffffe000ffffff002000003fffffff5ebea000
  | 1, 7 => 0xffffff002000021fff030fffffffdefffe38fffffffdefff03f0f3e1e012ffffff0020000e3cdc030fffff9ffcfff000fffe00000fff030faf5f5f10
  | 1, 8 => 0xfc7f0c1e1fedfff030fffe00000000e00f5cbebfed000fcff0c1e1fe0000000ffdffff1c000000ffdffe000cdc030fffffff1c000000f5cbea32d
  | 1, 9 => 0xd0030002001fffcdc030cebd9dfdeffffff0020000c2000fcf000000000000fc0f5cbebfe0000fc0f5cbebfe00001c7f5cbea320cdc030fffffff1c
  | 1, 10 => 0xffc030fffff9f1c0001c700000032dff0fc0ffffe1fe0fff03f0f3e1e000fff000ffffe0000000000ffdffffde000fff0001ffffffffff0002000000
  | 1, 11 => 0xfc7f0c1e1fe0fff000002000000cdc030ffff9dfdecdc030fdfbfbf1cfff030cebd9df1cf2f0000a1414000000e00f0c1e1cc0000fff0001ebfff
  | 1, 12 => 0xf2f000ffdffe32d0001c7000001ffffffff0f0e1e1fe0000000f5cbebffffffe38ffffffcd20001c7f5cbe0320fffe38fffffffde0001c7f5cbea32d
  | 1, 13 => 0xfff0380f3e1e012f2f000ffde00000000000ffdfffffcf2ffffffdffe0000001c7000000021000fc7f5cbebfedfff030fffffe000fffffffffffff1c
  | 1, 14 => 0xf2ffc0ffdffffe0cdc030fffffffde0d0fff002000000fffe380a35fffff0001c70001ea32dfff030ffff9df1c000fc0f0c1e1fedfff030fcf9f9f1c
  | 1, 15 => 0xfffe38ffffffcd2fffffffaf5f5ff2000e00000001cc0fffe380a3415cc00001c7f5cbebfffffffff0a3415cd2cdc030fdfbfbffffffffff0e1e1fe0
  | 2, 0 => 0xfffffffffffffde000fc7f5cbea000fff030fffffff1f000000000001fffffffff0020000e3f2f1c7ffdffe000ff0fcffffe000e3fff030f0e1e1f00
  | 2, 1 => 0xfffffffffffffe0000fc70001ebfedfffe38fffffe000fffff8faf5f5ff2000fc0f0c1e1fffffffffffffffffcfffff8fffff5ff2fff030fffe15c10
  | 2, 2 => 0xf2f000ffdffe01f000fc7000001fedfffff0ffffe1fe0000fcf0f1e1e0ff000e00000000000000fc7f5cbe1fe0fffe38fffffffff0d0fff002001cd2
  | 2, 3 => 0xd0fff002001cd2fff030cebd9df1cfff03f0f3e1401200000f000000003fff030002001c00000fc0f5cbebffffffe380a3415cdf00f03f00001e01f
  | 2, 4 => 0xfff030ffffe1f00000fcf0000000e30d0fff002001fe0fff030fffe15c10fff0380f3e1e01ffffe38fffe00000fff000fffe140000000000000000e3
  | 2, 5 => 0xffff000001fffcdc030ccb99ff1f0001c7f5cbea000fff03f0a341401ffff030fffffff3dfffff8ffffffff2ff0000ffffea000000e00000001fe0
  | 2, 6 => 0xf2fe08ffdffe0c2000fcf0000000c2fff030fffffffff000fc0f0c1ebfedfffffffffe15cd2cdc030ccb999f1fcdc030cdbb9bf1dfff030ffff99f1c
  | 2, 7 => 0xf2ffcfffdffe000fffe380020000000001c7f5ca00000cdc030ccb999f3dfffe380a3415fff000fcf0000000e000ffff000015fff323fcf0204040e3
  | 2, 8 => 0xfc7f0c1e1fffcdc030ccb9fbf3d000fcf0001ffffffff0380a3414012000000f5cbea000f2f000ffdffffffffffc0fffffffe00d0fff002001fe0
  | 2, 9 => 0xfffffffffffff1c0000000001fffff000e00000001fff0000000f1e1e01ffff030fffe15c10000fcf000000000323fcf0000000e30001c700000032d
  | 2, 10 => 0xcdc030ffffffffc000000ffdffff1cff0000ffffe1f00f2f000ffdfffffffffff0ffffffffcfffe380a341fcdf00000f0f1e1e01f000e080000000c2
  | 2, 11 => 0xfffe38fffe15cd2ff0fc00a3401cc0fffe38f0e1e1cc00d0ffff0e1e1fe0fffffffffffffe0000000ffde15cd2ffffc0f0e1e1fe00d0fff002000000
  | 2, 12 => 0xe38000001cd2000fff000000000ff0fc0002000000ff0000fffe1e01fffffffffffffcd2fffe38fffffe000ff01c7fffe0032d0000000a1415cd2
  | 2, 13 => 0xd0e38002001cd2f2ffc0000000000ffffff002001cd2000000050a0a00dff01c7fffe00000fffe38f0e001cc0fffff8faf5f5ff20d003f00200001f
  | 2, 14 => 0xffdfffcd20000000001ea32df2ffc0f0c1e1fe0000000ffdffe000fffe3800200000000000000000001ffffffffffe14000ffffffffffffff2
  | 2, 15 => 0xffdfe1fe0ffffc0002000000000fc0ffdffffe0000fc0f0c1ffffff2f000f0c1e0000ffffff0a34140000001c7f5cbea32d00003f00000001f
  | 3, 0 => 0xfffe38fffe00000fffffffffff5ff2f2f000ffdffe01ffffff8ffffffff2ffffff00200032df2f000ffdfffcd2fffe38fffffff1cff0ffffffe00000
  | 3, 1 => 0xffdffffe0ff0000fffe15cd200000000000032dff0e00ffffe1cc0ffffc0ffffe1fe0ffffff0a3415cd200000000001e01ffffe38002000000
  | 3, 2 => 0xff0000ffffea32dffffff00201e01ff2f000ffdffe32dff0e38fffe01cd2fffe3f0a341fcdf00000700000a00d00000700000000dfffe380a3415cd2
  | 3, 3 => 0xff0000fffe01fffffffff0021ea32d0001c70001fffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 60 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 60 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 411 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 411 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 411 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 411 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 2
  | 4 => 13
  | 5 => 644
  | 6 => 2868
  | 7 => 3993
  | 8 => 915
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xf6c93458b93c89ef
  | 4, 0 => 0xff6bae79fb00c4f0da43c3e3d6feffffb5f121d4b4917d8b9fd794ad68c9ad475d89a183580e381c414c543323be508812330a9a
  | 5, 0 => 0x1ac1b6bd1a5e4bdb195e22e1193c0a3e187139b51848ada0174054e316cdfd1a167cf4b0157683cb1454789313fe581d13e340cc13ba385a12e9cc4912dd255512cef4ba12c33890129ca68211bf6b4b11b1382310fb7ec910d1f10010a855600f92c27d0f7937de0eace5ab0e67827e0e44b0690ded5f730d74a6a70d3a2bb60d1a52c20d16c4db0cf520700ca45a7e0c3202b50bc1c44d0b590a960b5253e70b37cb660a595b4609fe35bd0914137508a3b8080868a9bc082f29d907ede7d1074ea55607170ded06f786ca0654b4cb05a0496d0477d962046743000444024e03ff788e034a2f5902d04b3702578699019064a70112ef730107c6d9001b75f3
  | 5, 1 => 0x33dfd23031bcbb4231b3296231a6c4a2317d75e93165a7a6312d195c3087e9633081d43b2f03bb742e97d7702db0f1062d647b4d2d4f37e32d3ee9aa2ca75d3d2c4617672b315c872ae4762d2ad2acb92abf04be2ab6ca752aaaf7402a904dcb299280a2297feff8283955ae28251bbe28195f8028164fc127a707b7278b5adc26ceeff6255a68e8244ecf2823e51e8a23b101ac239f716d237707292350f70e22bd301122a2f0db22850d93227a170d22309912216312382161ef9f2157a0f3201bd4a41ffcb5121ffaae831ff3d0d41f99378d1f8636cf1e6c054d1dddbd1e1d6b5ea11d4cb2fa1d1496b81cc0176a1cad36971c6db6b51c3adece1c2d6577
  | 5, 2 => 0x4c09b13d4bb405534ba9d3944b96dc2e4b8978ee4b848e294b44f9364af660f54aedb5a84a5fee9f4a3df3df499cb8d44977f09f493b4c604837134647ee52b247e4d284478a934a46ee1cf5462e6cb7451a6107450251d144cd06ff4424ac41442473624415c843440a990743c748e24370984a4347b31b42c3febd428bb378427375374175d78340b560d23ef37bf73ecd9d7c3e961dec3e4979f73df6bd7b3c7b2f893c08d7c03be799f43bdaab8d3bbf3dc43adc28d63a5081293a4cfcf7395e3259393c2099385b106737e2ab0c3767847636fb7e4d364ed4763603da323603955f3585f7cc3584cd2c355c50213552251134b8e89734a9aad0343f5d82
  | 5, 3 => 0x67acb6d767a7e12d674a337b6725d63f65d5bfc96544cf1364b0e8b76489281964864e0c64215c7163d323336394ed8f6360cb6a634570b363273b4a6231683f6092fd8a605e84fc605d7a576010c3fc5f80ba105e21adf85dc76b025d3fe1ce5cfb0bd05bb1a37e5ae716df5ae45f785987f2eb5985620c597803b35947741858622f2457d90ed157970a7f574c35f957185fa456fd80165696c4b656323c7e558d6f1a5516f425544a7e0653a08b6b539fee065284d92252735d2d525953bc51ae207a51955716517eccd3514b9d1e5125f799510c750a50a903535098b9764f985a844e85297b4e7846c14e6c738c4e4a143d4de8ce674d7f5a384c12fd02
  | 5, 4 => 0x7e8d78a27d9e8f637d45ee307cfc8d3b7cf49cf17ce66c567cbd1d617cb4d1337c8245287b6bd7c47b4c17937ae9689c7a8a9fc679d1b990799da6de795f61c778b3eb537812641577c57dbb77ba5994779f584676e707f176bff35276b52711766bfc2376497a51759e3f2d74fa670e7417315673be4b4b73b27816739c7f6a7394cd53738c634873467b92733e782b72cc02257259aa5c723b7076710fe1987060d0187031fe9c6fee784f6fda28d76fa0026a6f83f8696f460a756ee8e35b6eaf31f46eaee8d86ea0b83d6e02c23c6dca6b646aa153f06a0bee0a69fdbd6f699109b2698e3e2568d9b5d768ccce99688db7a568761e01680a03476800b9b5
  | 5, 5 => 0x978772aa96e49ac596b25b9495eb32f3953a1532948c0eff93f5367e93409454922dc75d90f6cfd190e68770908b167c90519fd8904d2b3e8f29d14f8f1173c18ef3f5ff8eb779868e9654bb8e93c3dc8ddd399f8d6fb8cd8c4810ae8b9cd58a8b1fe6ce8afd3e988a14606789c03f7e899363b0895c3717893f3414892b7c2e8929730788c88d3f884ea2b98789bc2a87624bd58649408b8612d688860fd7fd85fb2d0284c6be9a83b44a5f82ef6e5382e340f98288b15182476d0d8225f37d8221abcf8200918781e0f62581a4e094813288cb811f648580e41d3680804c448048d560801d869d7fec9c967f9785867f4518767f023b167ecb64f67e9dc2d0
  | 5, 6 => 0xb53e5c23b4b84c1db475de2cb4131c24b37b441ab3697a83b2753e84b1c37edfb0b6bba0b0b42ac1af126fcdaef8d1d1ae93e950ae7cd101ae7180b8ae644dadadfb2990adf60e6aad1db363acd6ab4cac8149f1ac493f94ab1e9e70ab155db4aa0789a2a9f34fcca8cd695da832ed7fa7ebf78ba7defa31a7169cc2a6a281dca627b92aa6112ee7a57513d9a555bc34a4cc4d0fa4ae22eda4925a39a4483fa0a385e144a2e493eda1fa22a8a187cadfa1539b76a05a8fc7a04b4a2ba02857c59faf670e9ef723e99e5fd4619e3d5ca69d7d06559d1a7aab9cc9755a9bd3e0619b405dde9af65b449ac665b59a15e12b9a027da49848aa6c9847bf6597ff27e4
  | 5, 7 => 0xceb3f6e0ce85e822ce0d196bcdf2ab7fcd9ac4d8ccc67f21cbdbe786cb883d04cb6bc722caed1400cae140cbc9d5a47fc9c773e4c97f35a0c8f23aa3c8cbe5cec873d4e1c8499254c7ca702ac78fa75ec6b2c11ec5914eb5c527f104c515e70fc4d83499c41a773bc3f9bfedc3f4a4c7c3dbc6cac39f6a87c367eaf7c32a81dfc3146927c2ac1b8dc28ffeb5c22150adc181f03cc119e4ebc0a4a65dc065cd48bfbc805abfad09b3bf38cbfcbf10cfc7be65272abe35574dbe207e4ebddbb3eabd41d7a6bcaeca2ebbfb51ccbb714bedbad7fa66ba6821ddba404871b92e95dbb7f8b905b796d1d4b7247a0bb680222eb5d4c322b5d0f9c0b5a82bdcb557258f
  | 5, 8 => 0xe75e55f4e6ebfe2be6c7f4c6e615e78ae606b937e5b3c652e5575db2e4e29a5fe4b52049e3683fb2e321b874e2d52262e2a8c1d3e260cee7e1b6cfe2e1447819e08373bfdfddab26df0eceebde4d8d66de3ee06fde210fe4de04e48addd5c2e7ddc9efb2dd0deaaedccbf376dc0ad8dddbf5874fdabe412dda896896da8460add9fe50a7d9974defd95920aed929183cd918a1dbd86edbfbd7f2f5bdd7f0d7f8d7201e1cd6a33cbad5bc4157d4ca5b88d471823dd46f781bd4605698d41ad444d3996f07d38a4ee1d35bb375d34b73e0d2e9435fd2a52f41d263b7edd15e6693d08a5713d031fbd9d0236e9bd017ff4acfb91286cf69b8dfcf04a089cece20fb
  | 5, 9 => 0xfd5fcb71fd5cec51fd505d59fcea9488fc5b4fb0fb9aaa01fb770855fb34e3f0fa5bcd89fa135ca2f86e4c75f8552533f7a11779f75d13c5f727b22bf721c11ef6c488b0f5ba4108f5b9639df5942530f590e500f55a4e36f53eb6e6f52fddf7f46ada71f38dfeb8f3592511f32b352bf2f23675f22a52a1f20c83abf194d5c8f16bbf5ff108fd68f0cbfe98f0376b89efe211f2efb1dbbceeec0b71eede3636eeddbb15eedb2a36eecf8a7aed9720cbed88f030ed7e9e86ed5644efec7c4019ec2fa2c7ebbad7b4eb8bec76eb3b6d87eb23ff33eae65983eabcd4eeea1badd6e9980564e95fba9ae95a49d2e90108ece8a4f03ee79ed4c7e776916be7675537
  | 5, 10 => 0xfea3869bfe651026fe5ea665fe0cae1a
  | 6, 0 => 0x64b4e8c061be1a8060d890b060b6b2305d9b1cd05d170a005c96b770595e4d30578731d0518a3ca050f60c60501fccc04ecf32c04d9c09304959c4e048ca432046ce6ee03c6b205039a1ab8038ac30f037fe1f80366ba1c035cce180353e872034befb9034099cd03093f3002de27e202b87f8202b86280026fb32a020679880200808501fd5b6101f700cc01de085301d604e901d284ff01c3dbb801c27b4d01b4c242017bd8e6017427e8012e75d201204537011a8e440112bf0800f97fa300eb4f0800bf18a700b4d4d000b3917a00b0c5ed00985c9b008ef8bf0071916c0070b0dc0066ab54005d541300598859004e0ce3004aa3d6002afec60020203f
  | 6, 1 => 0xad4ffde0abdaf6d0aaeeb100aa7510e0a93b0b90a9226900a69035a0a33c9650a12d15209fe995709fa4f0909ee89ed09ca9298098966830987f7400985bd9e097c3224096f4223095df83e09583acf0952c7e2093dfb9909391c3b093220780923a4970914961209141375090ff5b90908404008f5170008d7f62e08c0a81c08bb56c808bb0c7808b7694a08b43d9308a2a72608816f3c0878bb18086ba10a085e2346085b5d06085020220830e6b5080feec907cb6a9d0790179a078a44df078357e00780a4b70774e56c0754866407110017070985d806ec6f6f06e534f106de02a206d7d4d106cced2e06c07c4406a582fc06a21a960673fb50065dae71
  | 6, 2 => 0x119e02c511891111116a643911273e5810d4dc4310b1aed2109fe3291035652c102d8b60101984b40ff9c9c20feca8e60feba8540feae66b0fdcc0330fd57abd0fac569b0f9a08660f9704d90f325d7e0f256f9e0f24bd2c0f04c5770f03d0170efd143c0efb269a0ef6fab40ef055f90ee805830edb19680ec5242c0e98ea110e4fac7f0e418fe80e2146200de27b1a0dd7aed90db66e8f0d88b97c0d7d8ee90d7bf7b10d0961450cf520700ce525af0cd9ae480c8940ed0c76f8640c52d78b0c47ac020c30b6980c16912e0bd88d5a0bcaf55b0bc1c44d0b7126830b6f56da0b68ea910b39b91e0b368f5c0b35739c0b0751c80afdc6150ae3e4550adf8294
  | 6, 3 => 0x1667a03e1666401416457cff1632aa0f1621851a160346691602b08315e7f43a15d3253615ca3f9015c04a9815a61ff315a12e69159977a9156c4b45156753ba153dcfa6152137ad151b48d3150c0cd614dc884914d85ffa14c27d3214c1172b14beb3d014b5304e14b244821499cd7c146875f8141724b9140aa19d1408f41e13e340cc13ace8e213a4ccf013a3eddc1399f582139237b01391483313810b821374ab17136baa381351849b132eb40112f2a72312dd255512da78cc12b7be2112a155e4129ca682129405d312784db71263f20b12579dc71231d42a12211c2e120bf0641201f13f11fb68da11f61ac011d3590b11cc674511b7618e11b21043
  | 6, 4 => 0x1d030f481ce17dde1ce0e26c1cccd5731cc31faf1c89d32f1c660f9a1c5f19eb1c4d38c51c4478291c2d5f6d1c05c47f1bcb8cb21bb0581b1b9d562c1b89e8591b341f851ae554351ac9177d1aace10f1a78208a1a5d94531a402e661a3a89461a3943d41a1c86c41a19a3f01a1065961a05c8c119f0853419e6ce8d19e4c60019d2a752198481e8196af589196a26af1969f4d519599dec191c1d091904c9bd18a9974318a91c1e18a367bd18a0344318888fd018612db918310ff4182024e117ed9d6317b1544817af6d5b17ace86d17909d47178efae8177c24c61761af98174fa9fc174cb2f217400e65172001c71711556516fa5b5e16dd523316d756d3
  | 6, 5 => 0x23293976231e141323163a4722fbe34522fae07122ee824a22abcb4422abbc4a2291b5cd227596d8226aff23226ade83224f4a542243b2fa22426e962233dcb0222f4cf521e9507521e3cb7721dfa99b21aa0476219bbe50216dab43216d51d22118ea5b2118a80e20d921aa20cc9fc120a75a51208a8efc2061bbdc20618d49205e640f204e03f6203912882035ed1f2014f6ab2009ce721ff2102c1fde28751fc5389d1f9fc1111f2e441e1ef377bb1ede71661eac43f21e882d5e1e84d39d1e5ef3fa1e586d1a1e4ec9911e4c05241e42a4481e06cafd1df000af1de661951dcca48a1dca00fa1dbda2b31d9d66821d7da8e61d6bc8531d69ae611d4a39ee
  | 6, 6 => 0x294afea82948ae4f28ec851f28d0b46128b9c5e4289b3cdf288899a1286511dd28563424282d30592819579928174d1f27c49f3027aef11627ad9e4427a098852761db50274e2b5c274baa95274a02f627306a1c2718898926ed46ef26d0258626c1dd7026afb4e626aa273826947619264c59172633fb8926167dc7260bdf7625da014e25d3b5fa25b8dc8325b7e230259d1e2925999f7325715e52255cc8bd254edb9f254c0e9b2525d3522521c3bc24ffc07724f10a7524e5027224c8464a24ad3e8c24a79bb524a0aef2249561be2481161b24705666246e433424686f8c245e633c2451cd312430e401241dad4223e43a4123d8eb8323d0964b23afb7a9
  | 6, 7 => 0x2e15065a2e07228d2df4b9d02dd4e35c2dba70d22d8527902d6297c82d4332fc2d42f9ae2d42af412d1c918b2d0021542cd0a1e52cbb56392cabab1c2ca7cc942c8f642d2c5c9cfa2c4f8a622c4d53ac2c4ad8132c48fe702c450c142c1b4a8c2c0c12ae2c040b052bb9308c2baf016a2b694f542b5a38982b49dca02b2e8b242b2b2b1b2b2696852b19bedb2b08d3c82aed83162ab796802ab43ebc2ab3b9702aaf4fd82aa45fa12aa453d62a9afdeb2a967bff2a94f8172a8e374a2a7cf6542a794c2e2a6e83b72a631c1c2a4b07c82a0116ff29e30a4529e1d72929d13faf29a74be729a4439229a2ff2e2970b27c295edce8295e1aff2956deea29504f25
  | 6, 8 => 0x34f2dc2534e8c4b134e71b0e34d6572634bd92e334bce12034b17abf34ab5128348ac5243460efb6344e46473445ac783423a66433fef8aa33dfd23033d3f763339c73d433979bf333919786337ab51a336d12e1335dbd2c33576786333c7658330c089032fc7e7c32e7a7d032e7704a32b2dc7132987cab32486827322483ac321fb2d231f586d0318db08c3183e00b3170dc453165d13031420106313203ec3131420330f7acad30ecc57e30e9941330bfac23309ac58b308615692fdff5812fd5f8b82fd1274c2f99bd652f60fe5e2f581e4f2f4d878a2f387eb52f2f56ba2f160e542efd524c2eee73662eeaf34a2eb9fa512eaac7592e9707072e69caef
  | 6, 9 => 0x399037f5394d62d63938d67c39208708391caa7038ed18a738d83c3a38b1aec238ac047238aa52a7389df1db3863f6f4382bf0e7381d549c380a72a337ff808f37e2ab0c37be5c913780644d376dd1f337656a283758e108374adf8d37471223374316fc373c034937310dc6372d374c372823063723f062371992e836fcf88636de281c36db4df636d0d61136ce84b636c7714036af89c336ae182236abd66636a6dd2236a6195b369f127c367f0fb3366fe9f03639ca033619abb13613cdd6360a039d35fe3f6335d510b835c3cefa35861d65355f7f113557ba18354a253a3548304e3529ecbc3520161f351c8c793508e3263503a5e834fd1ced34f43b9b
  | 6, 10 => 0x40614b0440599961402b5e28402549a3400eec873fe41e243fb9c1a73f76477f3f4744ac3f2774f63f0e7f533f0181f93ecaf5d43eb6674c3ea34f7a3e9009563e8da0723e4d56133e37689b3e34fd013e0e5c3b3e06074b3de638cd3ddfa6723d8c93f73d8bb3243d89d03b3d76e6313d6089e83d5df2543d5352743d4a40f23d4098773d3ceb933ce6c8863cc15ee63cc117773cafee803c92456b3c80a6b73c7069f83c5012c73c46c9e63c3f6cc73c2d8a3e3bec28d83bd534063bc41bb43b9349603b8c13483b77629b3b77550a3b29f8e23aae1e7e3a9af2043a5775a33a13663a3a071bb539cf2ca839ccf31539c4ea2239aef38239a098a9399e07ca
  | 6, 11 => 0x478c4b3c4787814f477421a14773740b4754f6b247231ce846f98fba46e79ea746c838e7468f12384655c1c8464349f8463881954634f79546175dfc4600f82345fb4dc145c5cf9a459408804578b5864578564b4575de2a455fbafb44da438844ace2ee44a566a9449592c24479c3844477c29f44710aff445019af442f43e04428a7a344193257441460eb4412b24f440a76e843f1da7743ef795143e76cac43a70adc439512ba43744b934318995042f46b5042d4bebe42a4af03427ea5714226e6f6421865d941ef8bcd41de866341989c9141817bd4417ae7e7417a81cf416a807c4134889e4115d79440e0e81e40c8f13b40a279c0406bd4874068b78e
  | 6, 12 => 0x4e3b60b84e2b664a4df6701b4de88de64de770304de53e394de141694d99122d4d9002874d6b451c4d65df644d35fbda4d2725ab4d1dfa294cfc15214ccad26f4cc528d04cc370e84ca79e034c95892d4c8b1b1f4c89bd584c7d48184c73db3b4c594d194c5641f24c539e434bdad3e54bd83c1c4bb5b94d4bb4df4f4ba0153e4b4c3c914b1796b24b0fa7a84af190c14af1515b4a91a1d24a53d6ef4a23a4084a19bcad49fe440d49f3106149c80e9649a764e4499ae775497e066349316529492e513d48facd0148e46cb248dc2c5248887538487ef9fc4875a0c448429267483c32a9481f59ed48118a2e47eb872547bb965447afdb6847a44d3947a1bc5a
  | 6, 13 => 0x5316267e5306af2e52f963c752f79b6e529418b1528d92955289ed70527d243052696cf4525b8321522c2f295207172551fa822e51dcd8a251d568b751b439c451b21f5e51a4f4b6518aa9a5518491d0517fe6835178b9ea51169650510575fa50fbe91d50f06eb850e0bece50d9e98350d26c1350be3cf650bb78895097ae2350886b2e507bf28d506c9b0f5065f03750511da3503e11f55026f4055006eae95002eb154ffa43464ff308cd4fc1be7a4fbd1c374fb3bc0f4f6494054f50bab84f42d0414f3c8a664f2ff8c64f281bae4ef6d1bd4eeb233b4ee7f42c4ee2ed5e4eb5c3e54eaca35f4e9649bf4e93f4da4e9296cc4e838fd64e5c64a14e3e6ac0
  | 6, 14 => 0x585e098b584187bd582ea79358268e11580bc57557d77a0357bbd11357b4f31b57957409578b6ea157607dda576071865747a9a0574409b95738c8965734e57457337d5a5728d46556fbba0f56cf917b56b1c8ce566fad15565b53c4562c596856265d955622c6bb55dccf1a55c4169d55b54aa0558fc3035553148455455442553f678d55215ad35520ae915517b8c05511616d54e584ef54e2df8c54d5761054bd76e954bd4cef54af0e2654990dc1548f39c554645f6e545ba0d7540d544c53fb761453df5fc153d562f853d2da3e53d151f653b6b03253aadfbc53a1e9eb53a08b6b538ea922538b28a75357b00e53465784532a8b4153218092531a0384
  | 6, 15 => 0x5e0ccb575dff2b7d5df171055dec9f995de2da045dd0a0a35d8c77265d62d43a5d3c85d65d065b8f5d013caf5cfc81f05cedb5f35ce4828b5cd1fa5f5cd197c45cca2e0d5cb6f9d75cb3d67d5ca71da65c6dcb6d5c63cea45bfabc615bf99e595bd662ec5b7fce8d5b7cc4a15b7204975b5195e05b4e44675b3e07a85b3cff035b31d4305b314af25b2407705b2204c45b1d88185afc652f5af14d9b5adaca6b5aa5839b5a988a4f5a84ed8c5a71e4615a5cd0885a3da5995a3807e55a2cc3f45a226f3e5a169b6c59f67feb59ea78bf59e5124659de2feb59da3e2959cb4dd059c7302e59b9896958f800e358d9029158bcfd2358a4780458a0e8565881838a
  | 6, 16 => 0x638408e76379b4ac6365f1496354f61e633801c26326848d62f9be1062d8cb5d62d4cf1462cd139662bcb89d62bcab60629fef38628ed07362763da0625b486f623bcf52622561c8621acc27620e4b49620d3d456203c89361fb7b9f61e1b47f61daa59961d2dd3a61ced26461a1b9e7619552466122fa7d611415316108626f60facd9160f82c4760e9fbac60e632c660e5799a60c081b76097a36960819097606cc44e60526d4c602cf47e6006bee35feb93185fba1e575f997dd25f8dc4f65f689b0d5f5faf6a5f3c4d2a5f1c9e2a5ef98a875eecf7f25edc70685ed72e925ece28215eb54d625ea270ac5e8ffa395e8bb1c25e8ade185e7c2a645e5c21de
  | 6, 17 => 0x694beefe69417703693707d46930cedc69228bb6691a935468f6001168bb602a689a1b716880ee5b687b23b56872073d685d18f76859eedb6833b79368259450680e947f6800bb1e67f61d7967bb5db467b9801767851a74677f730e6768206967592818675483a16745f66366ed643066e801ce66c5cd8e66bf861a669c125c6687018b66702af66653a71d665034bd66427f5766394799661f1eae65f4f59965f19f2a65f0242d65dff25b659e4551658af43c64efc60c64c5878964b32a6d649ace4564966de964885671647d6e436467d5df6466010e64532fc06430b18a642e4c1164271f8d64149f4b63f913cd63ec0c7563bb1afa63a53a5963908571
  | 6, 18 => 0x6eb30d0d6eaee8d86e8cc7816e565c756e42a5e46e401e1a6df49c4d6dcfec3c6dc27aa56dba67706dada1a66d9d90eb6d8896f16d83ba036d7166536d58bb746d5586316d53b41f6d50b4c56d3b22586d20b6cc6d12f0786ccb3a196ca9d2f06ca5bf656c961c6f6c6c985b6c44762d6c2e46eb6c0ebe6a6bece3506bb5cefa6ba3b7796b940a056b8dd6d46b82de606b6338a66b5825316b417a766b3d5c0c6b3a40b66b2a36a46adbb1976ac2197c6ab7dedb6ab77fb76aacd6a96aa373cc6a7df3b26a315ce76a1c1b206a10c1d96a0d0f8b6a0bee0a6a0bcf016a0bcb2769f9950a69e1724d6990d97a69904ec969828d836975486a696412b96951f911
  | 6, 19 => 0x736c3eab736a3f7e733dc54a733b72c5733b1c33732d60a57312370472ef6dca72eb043272db4ed672c8c46a72a982d0729d18f5729b5e4e72924df8723ff3427237e0487237ca7c7235ac5c7225ef3572141cea71fd47b671c7c507719850ac71945e0e713f2e4b7135661a713453707120d86f70f57a3e70dfc3eb70c44dfb70c1fba770a7dd8670a708437094f36d70832275707cb9347075260d70702599705d736f7055ac32702e6e6e701e9a3d701d616370123227700e75dd6fff1ba16fd554986fb38f086f8d894e6f7ae8a46f7735996f69f5166f57b3336f545b446f5418d16f4bdffe6f2dc9df6f157d856f135fc06edea0696ec0b1296ebf862c
  | 6, 20 => 0x79cb499b79ae7c75799c5dc7798356af7907543d78f437b178d6c3f578ca870578c7d28f78987801788d8c10788cb2f07868fef8786210c778553ffe784770c3782b1be078079e1377e9db5677e1cdf877a7ff5977a49c03779c9310779b3237779ad85177869c70777e2201775c2cca773faa47770cf12a770c07a67706196e76f1123b76c5f4a176c411d3768ad1687685c3257653cf62763156b3762b99697614b79975fed14275f7442f75b1263a7574eae77570152e75661eea755a75f274ec777a74bf6b5174a0de697484140c747902a3746db68a7458d14e743223257431d7fd7430727673f2e4d673ee7b3e73e4a71d7396ad0673957adb73706ce4
  | 6, 21 => 0x7e8731f47e8699747e83bcdc7e78cbab7e5dc07f7e47db497e47523e7e37b4557e006f647df48a967df0a6257dea7c8e7dcaccc77dc4607e7db65dcb7da7bd827d671cf77d5bca797d5b91cf7d3f5a427d3aa82b7d11b6d27d114b2c7cf49cf17cec990c7ce972b07cd6a5b57cd64e1a7cc688107cbd1d617c863db17c7ad7507c79e57a7c707df47c6faa7b7c61fcef7c49ea547c1dbcf07c0522277be36d2d7bd7a8117bd61e6a7bb3b0bc7bb3936c7baaeb9d7b9971867b9492287b8095e67b63c4287b4b9fb77b4713e07b3832d67b1c1e097aff6f477ae0a11d7ad431057ac5db0d7ab6d2f37ab0c1a77a98c0657a6b64b67a2973c97a09a79879f1ee44
  | 6, 22 => 0x84327dd8843155b58427dd32841501ef84142cab84075be383fa9a7683e486fe83d6954983bc605c8393586c838d7845837e5317837baa6283630e5b8353cf19833bb76a8305f2998305193682e425b182cefd7c82c95fa182c1f60882ae743e829e5dd68289014d827eca5f825b8c1e823530ea8228a2148215ffa18208b7c08207cc8881f0db4581684513814aa8b48135cdd38128cd0180f9925780dbdf5c80b6753880a38eb08082426280602682805c0b0b804156e88028736b8018a361800a2dae7ff908997fecd1877fc580a97fa017a47f8a21047f85c0f17f5d10be7f5b88137f4615d47f2fe2bc7f2dbfdb7f07713a7f055fda7ec979357e9a32a2
  | 6, 23 => 0x89f5a01189f45fd989f449dd89e1a52689cf5cba89c7895789b24e35894e7b878938c82088bcbace88bc794188b703e688a7561e888e4727888611be887ad6648857c5fd882bf7ff882b853088272ad888214de5880a213a87eea63487ee866087d2994d8788ae348755af518726edca8725dfbd871a86e487187852870499ba86f0d18786e8b8ef86e5af2086e13e6586ddff0586aa78bf86a82f1b867c503f8678b78b864a71cc86306012860042dd85fdb1fe85f2124285e8c30685b4e03e856a29a6854e1d108546a1388534d0798503471a84fccbd184e8a69384cac8a184b9a89384b537d884b3b35684ab77f88492cfb984748c57845fe1da8444f924
  | 6, 24 => 0x8fe077778fd91ed38fa02b9a8f8e9e668f77acfb8f7355108f645a338f422b598f3f99948f3e5d988f3a79278f346e288f284b608f273f538f176e2d8f1173c18eea0f128ed095c18e7435ef8e6f22a28e5c00018e3247668e282f308e2533ff8e1c90338e1911db8e01de268de710788de6c6338ddce0d78dc4aa528dbf145b8d8f1b4a8d69318f8d3c4a758d308dd48d19fd948ce5b5b88cdaa7638cb6acf88ca664548c95ff338c8682cd8c613eae8c5be1158c5265bf8c46b2778c0ca97f8bda19dd8b8668218b7e11088b37cf798b083eee8afece998af9171d8af54e778abdc7e18a8c85e18a62ff1e8a53e7248a44b6498a3804e08a2c31ab8a2b4731
  | 6, 25 => 0x94fce6e194ebf02794e7b02b94e00b5394bd3a2394a6a86894a06433948f529d948a3f8c948253399462057d9446a4a994123f9e9411c91993f9119793deb73593ca2cf293c8c7bf93c097ed93b46e8f939f32ad937e3be0936b3009931672a6930ff49c930fe1899302532d93006bfa92c42ceb92bd31c992a4939c929488759282cb8592822d75924ff370924822c49246a790923349c5922ec4bb9212f612920b300091db2e5091cea01791c9cb3291b2b53a91617a92915a6830915663909154f0719135e46a9111e4119107cc8b90ff6d9e90f9298090d7d07a90cf615e90c6acb590adc94390a93d3090321fb7900f773b900704ef8ff53c7a8fe5001f
  | 6, 26 => 0x9b3a244d9ac3ed139a9a7ed29a8ad20e9a858e1f9a702e839a6688a69a36ce599a28967799f2d2ff99ec999a99dd1caf99ce7efe9964ff269962aba49955afab9937a8dc9933a96b99097d1e98f3d56798e76d2a98df9e5b98d171ed98b1f56798a3bf6b9879c55f98583b8e983633cd9835773b982a4ea1980fb0d398075cab97fe578a97d1c23297c2bb3c97a78488972df096972711ec96fc24df96fac43b96b47fcc96b0ab7f96ae59c6969a8ba79678914496688732966701fe965bf35d96599d9195f4aa3595bf726395bdb7e295bc737e95b007db95929fde958ee02b958797ee9571b0349534a1ad9518050595150182950732379506079794fdc24f
  | 6, 27 => 0xa10d01b2a0ff2c78a0ee889da0e6a73aa0d7918aa0c58fbea0b21949a09efb30a07cfdbba0536d43a045cebda0369b3da01335679fc63fd09fb31afc9f954f749f6f31b49f4c77cd9f1a8c4c9e8f9e689e8bc6529e8514949e7c15d89e749f319e712d1e9e626cf09e3af5a69e1785909e0a52b39dda28589dd12faa9dccd3d09dc8dc759dbc71569db78f589dadf00d9d9609859d7534c89d6ff8c19d5dda139d4da29d9d41f5dd9d2c0dc79d13f6189d0fb4a99ce828869cdd57e49cca540d9cc2d1359ca19e4f9c5a41159c372a6e9c33cacc9c09233c9bbf1e349bae19ba9bab57a29b88dbb69b7259b19b68e9b19b668a169b47fb0c9b4329a09b40782f
  | 6, 28 => 0xa63adfd7a6312a79a62d50d2a627b92aa5c8880ea5c87ad4a5b1e3aaa5781b91a5673831a5564fb6a5363430a5100a1ea4e8a56fa4e7718ea4e0dc78a4ab62c9a493f8f7a485ad2fa47ff999a471b47ca46b4488a45cb37ea4461e23a441b36fa4417914a4374f60a409ce84a3f1695ca3d33496a3cc9e87a35db91ea359fa69a31b2210a31650a4a3032c0ea2efb3d6a2eb6155a2e6e4a9a2e44c15a2d1d891a2cbad1ca2c9265ea2c78c72a2c5c1c0a2a8f40aa29a7d58a278c9f2a274dbafa256ce95a22d3e62a1fa22a8a1c3cea9a1c3cabea1a143eba1975ef1a187cadfa1806ac9a15172f5a144aee8a13475baa1289943a120bd85a11bc242a10db6b2
  | 6, 29 => 0xab66b3b5ab56f3efab4c6bb9ab397988ab20dfe5ab0e2876ab05c894ab042badaaf85fbaaaeeb904aabd1be4aaa73c34aa9b2af7aa8607f1aa6ef013aa1d8d64aa1d68d9aa097993a9ffad1da9f17c82a9f04fc8a9bf2e4aa98ff388a977e12ca96993e6a9399e09a904316ca902b10ca8fc3611a8f0b9b8a8e1f313a8b35a85a8aeaf38a889de48a87131bda87024eaa86320fba832ed7fa83086a5a824bce4a81e0691a81ac566a7fdb069a7f478c8a7cadd28a7c8618fa7bc16c2a7b4efa9a7adabefa79f2218a79b63c4a781b956a73e56e3a7290bfba71ead27a70b9c6ea705aa9da6f17c66a6f101bca6d16c6ea6c7661ca687e194a65a6e97a63dbfd5
  | 6, 30 => 0xb1cf5807b1cb02cdb1c37edfb120c14cb1183badb0cd1403b0b94d6db0a8cc00b09b0c72b093c22bb092519eb085b193b0812bbeb0724125b05f1be8b04c36d4b0461cb7b02b03d9affd621fafebc5d8afe72911af9c0e64af6ade8caf600455af3e209caf363f39af1cd4d3aee958dfaec51220aea8fd80ae91c8e1ae7659d4ae4bfd07ae30a9f3ae2bd887ae280eb2ae146348adf51cbfade9db15ade09183add8f584add63a89adc701dfadb980bead73aa6ead71daabad59d44aace41355ace33122ac9e4558ac9ab39cac990b93ac8e14e7ac671d8fac4e5660ac2e0563ac251fbdac204404abf1ff3fabddd6dbabcc453babb50b20ab8aeba8ab89b6cd
  | 6, 31 => 0xb80b3e32b808e08fb7f8b905b7ef4a6cb7d4727fb7c831ffb786613cb75d0de4b75bbd33b72a1d97b71a5bcdb716589cb703ac90b6e8401cb6d96952b698fd65b677471eb640a7e6b5e41617b5da9890b5d89775b5d4ff1fb5d4d4d9b5c19df4b5966e61b54b0e2ab51d3c0fb50dc171b503c39bb4efdc6bb4e173bfb4c8bb29b4c4a403b46f1bf6b467f503b447b110b44397e4b42da63ab41c7ea8b3e29f32b3d88913b3cfbe5fb3c9f8b5b3ada903b3992520b3638027b35d6696b34fed3fb2fbe44eb2d752b1b2d68814b2c42d7bb2bcc0f1b2ae9742b2a00218b28ea75cb2898c85b26cd05db24c7633b23ef8cab2307a3cb2147c4cb1d44c50b1d0cd9a
  | 6, 32 => 0xbc9fcb20bc7cf0b0bc666679bc257656bc02dad1bbe6f976bb9c096cbb975e1fbb95a876bb89727dbb29b1a3bb170330bb166232bb0721dbbb018637baf622b4bae3eb25bad38974bac4eebebac1f935babc4087baa4ab67ba737ed6ba6821ddba1f2e66ba170c41ba01270db9ef37f4b9ec2d77b9e33eabb9cb82fdb9af50ffb9a7955bb99c9ed5b9728d11b9711a74b96c3b16b9667fbeb95dba9fb95505a7b94da143b9479944b92a4454b925e2fdb9069c77b8fec2abb8fdb001b8fd64e9b8f3c6f7b8bee1adb8b031a1b8abd9f3b8a22e9fb89ea6acb884b052b88370b8b87d3235b84a2a37b8398683b839822ab8372b24b834fc82b81d72ecb814fb7b
  | 6, 33 => 0xc16fbfaac1617518c143d56ac13bae3fc1326504c12bef61c11139d2c102473fc0f74b8bc0f15c2cc0c9406ac0af5e87c0a4111fc0920075c061d492c054c4bbc0469238c040b426c03d06bec01c23c1c00a5228bff74d00bfdf7576bfccc23cbfcb92a9bfca9f88bfc9fccebfc64ef2bf958d1abf8eb4d8bf8876c4bf5423d8bf47a386bf38d789befce039bef08d03bee53345bed3a99bbec685c2bebd2cbbbeb73b7dbeb0ee8cbe94f2a9be542df9be50801dbe442c7abdf6d75dbdec18abbdd1d4b1bd9e98fbbd8fae35bd89220dbd8114cabd7efd72bd7a82cbbd6d1549bd6c17ebbd562d9bbd3e4778bd162c7bbd015709bce75020bcd80225bccc3fbd
  | 6, 34 => 0xc6c2e64ec6af70cec66e9dcdc6508e85c64fd114c61cb4a8c60a7666c5fed3c6c5fd5fd8c5c8d218c5a12d84c5974629c595c9a3c585252ac579cd23c524ee60c51549d0c4fe96b8c4e06cfac4d6fbcac4bcfb37c4b75fa6c4ad9bd3c4a34fb4c47f7ae2c471f9f9c4617172c44aa36ec4465ac5c421d62dc3fc8378c3d7ebcbc3c9e505c3c9bb30c3b8bc8fc3a5fa49c3a296dcc3a0f8edc384b9a8c375602bc3689f2fc325c5fec31a87c4c303281cc2d474bfc2d2802ec2b5fd4bc2a82ffbc2a4d4e0c2a3de9dc26a78a7c2621cf6c255b933c2403145c20df43dc20c9bb4c206fdf5c1f2d05ac1cd7f08c1ccb776c1b2d593c1a5528cc18ede3ec1749f08
  | 6, 35 => 0xcbdb705fcbc5b1b9cba969dfcb294a92cb1fda0bcb0513fbcb0259f8cafdaa62cae02973cad7f953caada248caad8242caa5a732ca9ffcf9ca8b5299ca65a18aca535851ca46476dca45900bca446c1aca030ab4c9f252bac9d21451c9bfb480c990b2ebc95a5a74c9572ffcc94c1667c94ba3dac937d373c90f7890c8df430ac8ccc4fec8c94c6ac8c92d96c8b11986c89be6bcc86ef00ec86ceb41c8642ecfc84fa124c84099e8c837839ec82b613cc81aaaf5c80c1e2cc802f560c7e2fa0ac7d5d0f8c7c3bc22c7a0ca2fc78474e7c7757afcc7697435c75964a9c7537d95c74c2a18c740fadcc730334fc72cbe6bc710710ec7052d8fc6f93f4dc6e378b6
  | 6, 36 => 0xd1feb09ed1f4a3c2d1c29181d1c0e224d1bdbc6ad1b6990bd18e0737d161a9ead15b7c90d120b6f9d0a27bbdd094dab7d0810a62d067ac59d044a14ed0230066d01d2a6bd0120a66d002ffaacfc740b6cfc51c62cfbe6a17cfbe4a27cfbb7ba5cfa8f7fccfa54707cf89d86acf5ce3dfcf5b6342cf32111ecf25a3facf1f0be2cf13f5a2cf0532d4ce9e60f1ce978d00ce8a0c3ece34e223ce2e0464ce1e0615ce09d48fce09c8a5cdf2fb07cddf09b0cd997d95cd6d55c6cd5a621ecd387336cd2f9a87cd261d27cd22b074cd021b4cccd65c3cccd55627cc94e79fcc7ed7e9cc74acd9cc5c0cffcc45eeaccc276fb5cc26c3bdcc22a61bcc12f33bcc0050b3
  | 6, 37 => 0xd8985f4bd88beba2d876f3f5d86fb5f7d86dd411d8564288d7e65f92d7a00e8dd7939e80d746b826d73b93ffd737e40fd7338ed6d72db6c4d727d14ed7229076d6d8e430d6aea5add66aee4ad65a4e6ed6519c4cd625346cd613e68cd60d2029d5d52a99d5bb2f15d5b44c55d59bf783d597b88fd59249e6d5680784d530776cd5194543d50378e2d4f28896d4e44f14d4d3cdcdd4d1b38dd4c47cd6d4bc77add4af73e6d47ba179d3fb8e72d3dc439fd3c1526ed37e706ad35f6e95d3443281d33c00f7d336918ed31c3f13d30b69e7d2ee56bad2c83a3bd2a224bdd275dc95d266fb8bd25c046dd24a5369d23c6c30d237d620d2301433d22f524ad205b6aa
  | 6, 38 => 0xddc34c48dd92a514dd82b20add5bfc6fdd50f47fdd3e145edd178c4fdd1354c8dd03c0c0dcd75261dcd0c6e5dcaa5b6fdc8730b5dc688578dc529120dc3e4a2cdbf558f4dbe22f99dbccba7edb927dc1db73f5efdb4cddb6db46fb2adb42f560db38500bdb348c9adb2d20cfdb20a6cadb19ed00dada85eddacbafbedac7ff08dabe7fdfdabd0d34daacdb56daac6b09da8297ceda824915da774895da6d23ceda6a801fda676918da4fa832da4c2816da33e1ebd9facc05d9f82856d9ef1df8d9e68685d9cd268bd9a47bd8d9a3f541d98a54d3d97cc62fd96fb1f8d96a2915d9606380d91fa3fad91b4121d9174612d9111637d8fb0a08d8cca263d89f7044
  | 6, 39 => 0xe428fb4de3fad28ee3f8c59de3f3e19be3f20de0e3dda00de3887ac5e379c85ce365a37be359a516e348098ce33584cae31d7194e313e1a4e30e2846e30baf4de2f78934e2eae22be2e49d85e2de9862e2d52262e2b963f6e2afef9de2acd9bde2a42a8ce27a9b0de2615caee25e4431e228a5abe2002aeae1f00fbfe1e19c9fe1c56b03e1a755ebe1885413e169db84e168ce8ae13a157ae123288ee11d910ae117a9e7e0f2cafee0bf409ce08d6cb2e05960ace046dc7be0431105e0024511dff0e917dfd0b93cdfb5fbb3df7f5edfdf7d9686df1a13c9df10da7adefaf852def65571ded27f9ade8b85d3de79aeb9de55b67fde2255edde10a4bdddce5438
  | 6, 40 => 0xe93527ebe928f3b2e91831fce8f64f92e8e92525e8e023d2e8dd7182e8d65e43e8c56f10e8979bbee883b926e84a610fe831f23ce81ae351e7f80ed3e7dc91f8e7d805e5e7d0eff4e7cb8b1be7bb413ee74469afe72b30e1e707d935e6df9386e6da59fae6bae24ce6b7ca32e69514d1e684f0d1e66e6249e66b0d5ee65dcb42e6527f1ce6457269e6082f93e5f09fb8e5deab32e5997e0ae58efb54e58d3c5ee57bbb4de579986ce56c9c05e56c1e92e55e8b7ce5519088e5243a57e51701ade510a412e50b562fe5074554e505fcc5e4fe499ae4dd52a9e4bde3ffe4ac95dde4935635e47fa1dfe477a166e455f1cae448c649e4474ac7e444e43de4321785
  | 6, 41 => 0xefcad51aefaa2decef8f1cbfef870443ef715510ef6026bbef58c7c9ef44e89deee1b39eeeddbb15eedb2a36eed64d3deed405d9eeb193b9ee807901ee8074eeee6ebdc1ee2007deee0bb427edbed1ffedb94c7eedacc304eda378b1ed6b46b5ed54c446ed48f9eaed29d796ed2150faecf47dc1ece0d73decc16893ec7303baec62164dec52cbe9ec4d4ae6ec4582deec359c19ec1bed4dec0852e1ec0790f8ec00abf1ebec02d8ebc3a4a1eb9c23b9eb98445ceb95fb18eb937305eb27da4ceb115d17eb0212ddeaf8fceeeae06f51ea860c8eea5b271bea51004fea4a3315ea455382ea2f34afea2c2a3fea108035ea05bfe9e9d10177e9aa516fe973b10b
  | 6, 42 => 0xf5a72baef59588a4f590077ef582bca8f5773be6f52fddf7f5298d49f524d58ef52330dbf508f10df4fcbebef4e06af8f4deb7f7f4dbffacf4c96b27f4b96c46f4b14b4bf48b7aa6f47c6b52f464102df4315cd9f40f8089f40bd775f3ef4c18f3aa84aff38f4ae2f38e6321f34e3fadf3338a1bf3250e3af314027af311eb25f30425ecf2d42b46f29ac903f2437e1df1d2d624f1ce3760f1cb50dbf1728c4cf16e8f7ef160d5c7f13e6566f13391d9f12f6704f0f5a88ff0e30da0f0d92ab4f0d596b7f0d41a31f0b56743f09469dff08efda6f08112b3f0780a3cf056e02af04558ecf03ec0acf0262dfdeffb4bc5efed1b2aefe31034efd2da43efd0bb64
  | 6, 43 => 0xfba5fce7fb6c680dfb389739fb2037befb181012fb169c46fadc1e7cfad84e70faca5bb6fac540dffac0b4ccfabfb2e6fab77557fab70f77faae0fedfa9dc80cfa8356a9fa5da1aafa5803edfa55e754fa4e5d03fa4a1c21fa49c312fa3a4dbafa360f1cf9f80e4df9f65527f9c1a603f9a3a35ef953f007f94c4774f921e64cf903a508f8f29373f8e1983ef8d599cdf8d42d78f89f5afdf897ee73f8803baaf876a225f8483ec3f834ec3cf7bd0abef7b58552f7a692e6f7a33656f77ddaaaf75a2b47f7343b1df7334bc4f72cae95f7286e2ef6fc9d95f6e1e3b1f6d0e4d7f6bf1d67f683f982f63d7f15f61d80b9f61688daf5e8ee32f5d9df02f5c25693
  | 6, 44 => 0xfffe80fdfffe5913fff239c3ffbe1585ffb8a6fdffaa177affa8e7ccff8b0941ff3cdabfff37bfb1ff303329ff2c8b0fff23417dff0bc8a7ff01193eff006d09feee4b4efee8e2c0fee3b85efedc1980fed4b1bffecb1094fe6259f6fe485e07fe1fca71fe185d14fe108933fdf66f8efde37fcffde10eccfdb6bc3afda72069fd9e316afd76da79fd6b64f3fd5fcb71fd41ae5bfcdc1811fcc34916fcbcdc33fcb012f3fc8ddee7fc816ad8fc398a20fc315194fc140777fbe8cc93fbd3707ffbd2a384fbcdd2c2fbc8a7a1fbc354e8
  | 7, 0 => 0x4ba5af104ab1eb904a641cb047e8d1504715e160455404a042980a2041c8a420405c08203e863b503e0152903dc30aa03d235f903cc064103c8775403afd08103ad58cf0351243e034f05360342ee7a03354fe402f6d6ac02f6c71502f5fddb02e42d5302de5f1b02d3625402d338cd02c57eb202b05e9c028ca67a028c367e02828f6e027dd2a4026929af0265ec620263fddc02463e470229321f020a349501fd268701d2b75801be086c01b6da56019f51af018fecda0188bf72012e56c9012d94cb011c1cd2010818cc0103fa1500f97fa300f211cb00e52d7e00a318470097d0320040134f0025265100242408001c45a1001887d9001528ba0010041b
  | 7, 1 => 0x82cbfe408147536081030a608028ac807fe25ca07fba0f207d5316f07cf1f6707cb813407c6446507bfab4607a1618d07983db60778512e077833fa07690b4f0749dc20073325e00715ddbe0706e0bc0704b88106e534f106e0c14b06d7851e06d133fa06b7bd3b06a471e5069fe792068b2e440683e8ed0682030e067c58150676a099066e67c60620bd3c0612866c060c32230602652505fcd06d05eabb9705e338f105e20df405e0f05005d594d505b8ad5a05b329cf05b2eac505ab745c05ab6a7705aa94bf05a8d0ad0573298d05674b4805507aef054d63170544cdf605406a460533fba6052d6e8604fa6d9d04ec2fca04d7638104d064d104c9b54f
  | 7, 2 => 0xbb25d320bab8a350ba8a9e60ba04a110b9a38680b9552ba0b8161930b7770420b70e1e80b66943c0b56d81a0b4e81820b236e970b0e6bee0b0751c80accc2510abbe7140ab116ce0a9737740a6e47250a61674a0a5db90d0a55568c0a51d1c70a4ac91e0a4a18090a49c2db0a3643350a3159330a2a7b3c0a26329309e8829a09d8b2ad09c8d28f09be62a209bde61609baeccb09b4d5c009a5de5c099ec7cf09980d66097a53e00975296a096b96440956ef76095537f90953c412093426e00933f6f00931d26309193e1a090ca4c608d2a61808cb9ce108bad87408b257fc08a69cdb0895d519088ec9d50883b66b087d45640879c04c086df8bb08359101
  | 7, 3 => 0xf0c631e0f083d150ed7bfa40ed4b88e0ecd8bd50ea78e1e0ea0a9c90e90f1540e876d810e68f5ce0e66fc050e5684bd0e4719060e418ed50e0e7ce60dfa82c30df7943f0df429b60dee402b0de6999b0de4b7ee0de27b1a0de050250db8a9780db0d3410daeef0b0d9d32bd0d8f47a80d7fcf030d644cb50d4180e80d37803a0d2adaf40d21590a0d1a20270d152e4a0d0b05da0cfdf2310cdeb64a0cd5fefe0cd3e9650cbb9b490c9f1b370c98ae110c9328990c7f8aac0c76b2fc0c7515ce0c684c340c65e0af0c5be1980c4e5fdb0c4a18d00c3025590c2d1daa0c1de1fe0c1b94cd0c11c00d0c0fe2340bf1fbec0be9eca30be1d1830bb9a7120bb35515
  | 7, 4 => 0x13196f6513185e1512e4a74a12cd7365129abc0812864bf012788d2e12724f811255565b123be4cd123727b51231c29f1230bb6c122e34fb1229b7271221f70f120cca601205328f11f61ac011eceb1011cb084411c9fc591194d57e1171a556115e91051158bc8d1157a4901152080511319c93110eb72b110c69a71100bba210ef39b010d1043d10c7913810bee58f10ac283a109cdc0a109959ad108dfb0010873aff1055396f103db42410391595101cf310101ba337101984b40feeb0ce0fcf05c80fc844780fb89c5c0fb5a8b10fb172a50f9f8c4e0f8f22d10f83c09e0f69f88b0f63d76b0f39231c0f2a25db0f27162b0f26a12a0f2488970f203bde
  | 7, 5 => 0x17d6c60817bee38a17bc20f017b1544817acc8a51796a807178c789d1783d36c1769b970176707ad175df26a1746a36f173b2b291738f7f11718532a17103fa916f761a7169475e8168f70151682538b1674e95d166f10fc1656f99b16526a8415e3d4b915c55c5415b8d2ee15b4f3c5159e41e51567d14915665d44155cc957155737d015554fd015527e7c15522f70154ed0c3152d86e3152b3c7114f979f214de37be14dc9baf14d4441014bb663f149a4ea114916fcd1487069a146907d914490e76141401ac1405c61e13fda56313d0451e13ac2e7a13997a1e138d3a4f138bc72e137cb4c9136868e9136087ac1345c7c5134044b8133bd655132320c4
  | 7, 6 => 0x1c02e4e51bf4b44a1be8573c1be1ed621ba52b111b9b06e31b97141f1b96e8611b8f4bc21b77905d1b4255d41b28af1a1b1cf3f91b070ec61af7262a1adb9ef91ad3b1b61ac71a951ac4e12f1ac426e21aa0dadf1a939d131a79dde61a76b50e1a6be4b01a601e661a21454a1a0397ba1a01da1419fbd81019f8581619f1854419ed676819d3606619ce14f019a909b8197b0f9f197692e6197293191969f4d5196926bf1968ee0f195e4838192b0c0a19123bbf18f4e10a18f4153718a9974318963f0b18917f9418889a7a18828941186d307c185ae1601840553e183b2a0c182077a4181f27cb181dbe2818166d28181336c217fc1a5217f4260017e17fa4
  | 7, 7 => 0x202fc846202d9691202b40b22014b8841fe9942c1fe518381fdaa3d31fcef5c61fc1b3651fbf3ceb1f9d5e2c1f7a48501f5c9dfd1f4a28031f0cbac91ef377bb1e90cba41e85d81f1e84d39d1e835d671e82e74f1e56cbc31e282b9f1e1b2e8b1e108f861e0902fe1e0058df1df5c4f81df000af1de210981dc7c5df1da1c6791d837e7b1d828b091d7fe65b1d7da8e61d714dfe1d6fd3dd1d1e89ac1d0f04c81d0d8e921cf2098d1cf1ce071cf060ab1cd131811cbe09f11cbc6c011ca711891ca64f5b1ca1fc5c1c9e7def1c9385c61c92106b1c90119b1c7cb5f41c7cb0cf1c6d03511c6a0b401c5ed9b81c54452b1c34b9c01c1695531c166f5f1c037711
  | 7, 8 => 0x24c4815c24bff09524995a47248db16a2466b75c2453159c2430e401242a74e024295ab6241a19e724097eca23efb98523e95a4623e5f4a623e1233a23dff6a623d4e82323c9233623c83e5b23bebf2123b46a6b23b0b507236bcd4e2363757d2355864123450ca4232fdfb722e4e37422e36ade22c3e59722bd091922a39c5a226fc5be226d14ea226360b6223ec96b223e9b96222943e522034eb621f5914321f0ebfc21ecf4e021e04fa921cd4f7721c06e8b21883b5721677a51215072a8214e16c2214d3e852146d9af2118d8ca20fb4f1320dc8f2f20d6bd8420d3d93220d26cd220ce3f9320cb0c8a20b14afe20a37ff7208cb324206a3766204cfb9c
  | 7, 9 => 0x289b7f93289037b82885da4d2870857728640cad285eafc8285eadc5285080302841347c28346bd9282ec36b282a54532821f566281da14c27e1c49e27d27a5a27bcf2f727ab8edf279325f427872db927629bd02749ceb72739c3052732949c27298cb72726dd472717c442270d63f026c8b5c626b4857e26aab89b269d04852686e1fb2675e9362664b3212662215c2619a1e42618390d26144d3626099ed52608ac442603916d25ff055a25f197ff25c5d19325b3bde225a1f56d259918d0258b998625836aef25613c15255eaa50254ab6f825492096254384522511132624fedbc524fc8f4624f4b17d24eee44c24ec528724e19c2324e01f0f24dae08e
  | 7, 10 => 0x2bfeb53a2bc930302bc2ebfb2baf016a2bacc7542ba046762b8e85242b86ba172b848d452b6d142c2b694f542b687fcd2b66e9a32b4473df2b3290202b1b995f2aff1c0f2afbe5a92ae868082ae6ef722ada82fe2ac865b32ac5b9242abf74ef2aa950482aa184d62a9460b52a8cc4462a898de02a7ffae22a7f6c962a7eceb42a77a1e52a6a8d172a5f79ad2a5af2ea2a5a95a02a5362392a469d852a20277c2a13024d29edc53c29e31ab929de0b2229bc6f4d29adcfb3297b6d73297400f829676491295e1aff2959a0af294ed9c1293c0fd529357dda292ec3ba292cb8d42920d6ee291ea95328fbb79628ec52fa28e07b2128b7dffc28acf73c289dd9bf
  | 7, 11 => 0x30563133304644a53044b910303247ff302c87ea302a0ae3300226232ff0c8502fda9edb2fd90f922fd47d2f2f7e3d872f7e31ac2f7c7bea2f20df522f03ee1d2f0037b12ef590472eee210f2eed69452ee0625e2ebebfd22e7ade792e6fdb5d2e5eae5a2e57191c2e56b2672e43c3c12e1f778a2e1d68462e19d2062e0b2d532dfb79522de751402de5036e2ddbe4da2dd5e4112dd212e02dcf06922dba570b2db91aba2dae03b82dab107d2d9502332d8b0efa2d8989c62d48cd4d2d1928f62d1731fd2d0b08af2cca49c02cb917f12cb128462cae43012ca651be2ca5acfa2c93efd32c87d0ef2c6a0b732c4e3a172c2c2a242c13df762c13baf12c02931b
  | 7, 12 => 0x34c730bd34b3dda734aeaf24349f594334928089348ee9a3348061db347c4c27347b36313471507334702a65346be80d3457b9423451beab343c575b34323c713429636f340c055d33e6e1d133e033d933c0972033bcfbac33b8069c33b70ba633addc9633a8a2fa33a22547338c9ad23384501a337cc8dd337098c0332ff0823326806b32cddf6a32c2068732b417ea32ac8e81324bda943247800a3240f91531f3ad7631eb022d31e18fb631c5019c31be316231bdaf9d31a815e73192b64b318e383a317bb894316e3c873135a5ca312efe5b311656bb310fb7433107d3ae30f1220030da716d30c9794130c2219f309c69a1307c5741306caa7b306461c7
  | 7, 13 => 0x39faa42b39991f0b3963cb483963a4d139639f4c395f96ae393fefff391f6c3e39133bd7390a721138e99df938df448338c12eb938a2f291389c6cc9384ed6f0382d8f77381d549c381129013809d1e03805db1037ffa65537c182f837b130ac377c37923775f50b376d3853371fff31371be021371992e83709dfc936f1a5a336e5af4c36d40a5d36cc818736a73b1f36948cac36817d76366071743638f44e3622fc1e362234e33620a0303600263635db239335db1d2535d968a535ccf2f835b2263035a8cf6a358f846f35895b0435782bc4354c0f9d353f3678353b912135389f97352cda7b350e8d433508e3263502d30834eea3f034e9c49234d9b7d4
  | 7, 14 => 0x3d60479d3d5db2783d5a64e23d55903b3d4fed473d4d12c53d4a40f23d481cb73d43831d3d39b9683d322fcb3d0ab7d33ceaa2313ce213743cb7623b3cb0bca53cafee803ca51e343ca2ddd73c9f81c53c9ce1933c7eb0e93c6977bf3c59c13f3c46c9e63c061eeb3c05e1c63bfbc27a3bea78c83bde33b73bd890743bd508813bcdea913bc1d7b63bbb8b303ba52a863ba453603b9f59253b943c443b901f663b7204a93b5cfef23b3468f53b33f5c33b27d3a13b1fa0fa3b02a7df3aefec363acf64c13aca73853ab79c7e3a9deb413a9cdd1a3a9050163a8040e63a6bda603a6372fa3a581bbc3a5731083a46f6ad3a123b9e3a0de91d3a0bdc6339fdabc8
  | 7, 15 => 0x4222f01b421140cc41ef8d5a41bdb2bf41b3c285417c5d424177f91141588a44411b3e6b410dc9c041065a884103ace240e6327b40e06b1a40df7ef740d524be40ba3bb340b04b79409b71f7409a68f44099a799407c20344047e3ea403df3b04026b9343fe1dd833fc6f07c3fb0be803fa0ec1e3f9fabee3f96f1e83f5575473f4744ac3f25e83c3f12e7d53eecfcd43ee60e733ed033b73ebf5c103ebdeb8c3eb53c103ea34f7a3e9af0b63e964f9a3e5acb203e51fe3b3e4b93c33e297faf3e2548743e2424c43e1a70753e19f81b3e066e433de802233de6cc3b3ddfa6723ddba7eb3dd0bcdb3dccbcab3db339ed3d7d0f9c3d75fd263d71fd593d6b71c5
  | 7, 16 => 0x469151e1467e2ca44658d75546588d094651693a464a487a46348890463352ca4613b524460bd4db45eb319d45bd00e645bb0fe545b5059c45a4de7d459ded53459be4e14598e19c457ce1024566e491456621344561370c4559b20f45220b3b45206810451cb28d4516096f44f3d80d44e281d044d0438444ce231c44bc6b5a44b0b53e44946273446609b6442d00d1441fad5c440bbfca43ff470e43f9671443f8662a43ebd26343e1b84b43c11da543bdd2474394feba43860e61437f917b434d0023432b8d264309b3d642c943f742ad945642a5c7fd429d17f4429d04e1428dfa8a42797bb74266f78e4265101c425c015042581b1b4250f7a44246a26b
  | 7, 17 => 0x4b0f0b5f4aee95694ad796b84ac7c9004abb17904aaf9a9a4aae98814aac3dc34a9c955e4a93fdf64a690cf74a5567234a547c6b4a4cd7ba4a4cbebc4a4b0b574a4801a34a1b18154a07ce474a058ddf49f28eb049f19482498b03c6498aeb9049875221494f1930494860864947538c492e513d492238204909972048f6d41848f1dfcf48ed8a9548eaf00048dba13248c1dde948996c67488b4d57487d7dca486b9cc54860daab4852601f484eea4d48240f184816b57647e55ee647dbd53547cfbd3147b44314479808d74781a3b047810543477cbc9a477912bf47583802471a06f246f898cb46f78d6b46eb3efc46d9577146cfadf846a6e05946a5aa93
  | 7, 18 => 0x4eaa869d4eaa1ddc4e8e6f4a4e8393474e8225634e7f95ac4e682ae94e5c64a14e5aaf8b4e54edce4e548ad54e4ee7924e3c11704e3b44e64e382ed44e31041e4e2e2ce84e29b0c84e21bcb84e10be834e07ed664defa2b84def43ed4de485074dd9ec3c4daa4ce14da171e74d7df7ce4d7c1ea04d722d3e4d677ab94d5e53024d2037214d1dfa294d121f5c4d10dd8a4d0f26634d0e53624d09c6d74cf75ca14cc3be474ca9aba14c7de44c4c56410d4c36b62c4c35789e4c2e2dab4c25cfc94c1937c34c1264334bfbeabe4bf1bf454bef9b8c4bea604e4be9badf4bb6a0f34b92e1064b7cf24e4b7079c84b5a26174b550f714b36da2c4b3060ba4b12ef35
  | 7, 19 => 0x5329a815532862f0531f29fd52f219fd52b7de0e52b2351452afc25752996d67529076df528577355271f78f5270ec6c526f455b526d371c526918bb525043505241775352368d0152345c9d5227159e5226ff28520b52db520822f251ff9fc651e877c651d54e51518fb9a9518aa9a55174bdf3517228ba5141b62e513f899f50fcb6f250ee0ac550dd7dcc50ccd476508907865073ca92506ff96c5051574950429db5503e3f22501fecb150039fe04ffb3acc4fc4b6674fc12e744fbffb174fbcef414fbc45a84fb750c94fa5f8804f968dac4f961a4d4f94cfd04f2b68574f201bb64f1338b14f0a1a614f09552f4f028d144ee60e444ec6e29e4ebdb768
  | 7, 20 => 0x56cabbf056ca673256b4d23f56ac910056abf8c1569e151f5679d04356793cdc5676aba0566bde3d566836425664e71356590b9556580f695650ca125647245656415b8a5638135156337c84561314cb55f8209255f262bd55eaa36555e7a0d655d9162255b79cbc559fef4b5593c9de55784b9c553eb09b5539a68b55215ad3550f9dbf55073dee550243ad5500dccb54fe18e954e0433154c9caa654c74ec254b57d03549d2d76548e9fb35478803b54617bf95431b23f542a9fec541cbc5753fda5bd53f8e5f453dc75bd53c3f8a45396465d5395b0f55388ee41538785705386450a537f76e6537cb1a6537c49aa535d66b7535b431e533d603a533c8eaa
  | 7, 21 => 0x5a6418995a545ee25a2cc3f45a2a9a325a28d9625a1effc55a1eb2ec5a12f6085a0603555a03245a59f313b859e3c8af59d8d2e559d8851359ce8f2059c6666559c482ae597840fb59378d3d5922191e59166efa58f9f4ac58ec85ee58e3a88858deb7b458d6963f58ce1a6458c7da5458c66bd658c2ef5958acce9758814a3c5874c9ef5862b63e58612ef1585097905827cd6658224c155813e3f4580cf400580aba2258039e4a57f9a6c757db40a857c698e757b5072c57af25ad57986259576edc045769d3f65768e8df57520b7f574c8434574a3c075743f16f572d6c5b5718f8f75713d2f357106ce8570607de56f5ae6e56f51c3656ee1a7156d199a6
  | 7, 22 => 0x5e7206805e5dd2795e2b0c335e1f89135e1bc7155e053f7f5e0044cb5dfffcaf5dfc82eb5df824895df400aa5dd52c035dd275755dad314a5d995c535d97f1e35d45a2725d312dda5d1815015d05a0265ceb59e05ce7760f5cda332c5cb2738c5ca5bb045c8704475c7c04cf5c70547a5c48820f5c46243c5c4617e25c2749f15be7e2d45bdf82ff5bdb091e5bd9e76e5bcd8fcd5bc465f75bad55ca5bab6f9c5ba4f13f5b996a2d5b9481c15b8b47325b7722cf5b758b0b5b6d2b365b6d297d5b68e28d5b60eb4b5b445df55b1760205af6329a5af3e0e15aca5d735ac4f8ad5a9cf1fb5a97e7f35a910ab55a7fecf35a757c235a6c9d4f5a69b42a5a656b81
  | 7, 23 => 0x6228a12362284e6d62125aeb61f7222a61f0d00c61e99ca561caaf5261c7627361bfce0461bd9d9461a3397a6185b90f610788a560e6e5d160e5b79460e23c4860db985060ab036f605c2bfe605adc25603fd012603b6d7b602ebcf1602bde88601d50b96013f4555ff7d54a5fefbc7d5fdec53c5fd3a14e5fcd3a315fc49dce5fbd928a5fb986bf5fb27f205fafa1015fa494c65f6c6d735f66e6445f6459b65f51c0685f4dc09b5f48864b5f3975ba5f13a1b05f0fe0325f084a655f00935f5efe19785ef8a6be5ef7b5895ed1d7c75ed02a425ec7066b5ec362915eb5a29b5eb355125eb14dbb5ea7c8325ea6fcaf5e8bb1c25e88f3ec5e8670c95e7b8a52
  | 7, 24 => 0x6739e7116722c01367138494670c829366fc2b5266f87fdc66e0f1df66c18c7966c0728d66ae513366a96d15668c78806620cb606608fa686603814365f1537665e93dc065df9c0165dd7ad3659ce0e76597be8365854d72656b230a6555e603655258d6650131ff64dee93764ddb7c064d8318264ba9d1364b7656c6493563e645e3d00645afafe64499c766445143a641fc32a63fe5a4f63d0bb3c63cde3ec63cb509c63b72ebb639d7a8163965c286390d8276358a8536348c331633cbe4b6337c363632afeaa6325ca356324bf90631a3e7162e9c1c962c41b6f62b7c7fd62b4f35b62ad6d2f62a0b64a629faa9d628562b1627d29de6257e37662516725
  | 7, 25 => 0x6b158de06afb3f026ad963c86ac5e7666abb4c916a698cb76a61a2966a5db3226a578aeb6a3e19af6a30f65d6a2d75566a26506369fdfe6a69efc45d69cae70769c1222869bc6b2669ba488d699d81266991695b69904ec9698f8f776986998d697e8c35695a5de869548d24693c5b7b690f0d69690b0d3968ff83c268f18a7b68f140ce68e2355b68ddca6368cbe03668c39e3368b536bf689eda7668975dcb6872073d684af3b76833007268094b1867f8c41b67ea980167e36ec267dbbb9d67d0bec567c8226267c5038567c3a34567bd3c8767b603b4679b211f6785dc5d67851a7467792da067767087676c7cd96767de4a675c996667598af76742a7d3
  | 7, 26 => 0x6f6e8d686f508a4a6f2968226efc04706ee1075e6edf7c9c6ec76a1c6ec296556eb29c216eab821e6ea95dc96e9f61156e9f0d0f6e83e6036e550da16e503e8c6e23ace86e0b83d76e09f0ed6df0fec26dbdca856da035b16d87aff76d72199c6d6bc3106d652fc36d6197ab6d4cc7806d1b550a6cfd717f6cfba4ef6ce5ba546cda2eff6cca26066cc879026cc810516cba40576cb455396ca18c5c6c894d266c81d66a6c7197d26c6b07056c4a4ff06c4414f16c2842a76c195fe56c0ecbaf6bee9c076bcc8d236bc7b2ce6bb6c94b6bb38dc86babee2a6bab9a0f6ba0ff156b9ca6a46b6f4ef26b6b65bc6b69aeb66b504f2a6b3804a96b373abd6b2c6e18
  | 7, 27 => 0x72b04c0372aa3811729b2e07725cc5e4723aa9bd7233e9a8722f62307228d63e720ffa16720a67ae7209e55f71fe46de71faf0d171f9882271f70b6271f5e34a71ece1b871ec22a271ebea7c71d3a02871cfa26f71cf631e71cee00e71afb5527199d05d71941256718fab96715adeae713d5d89711f3d30711d53cd711403f87111a5c070f6156570f31b1470e8ab9670d39c0270d1106770cd5ae470cbec1270c6591f70a559ba709f4df77093662f70827fab70813c8d70767187707653cd70599449704a6590703dc8e97039e2087019dcc16ffa923b6fd024f66fc2e2136fbe06486fb2fb396fabc8ea6f9bd6eb6f997bbd6f976d6a6f9250e46f6efb41
  | 7, 28 => 0x77496a09770282c076fe0e0e76f6e2e376ed0d9476e3013076d1319476bbf7e376b692d376af784d76883f0f767cc2da765f42f5764a109f76443b0a7631c5f1761777c4760c4d2f75f001ec75d5a71f75c09d2d7571a8db75580d3b7529db2574fb6bb774f972b174f8aee274f44fdf74f0902f74dd2a1a74d9759b74bb12fe74abd54f7480d24774730a6574391d8f74381a6274261ad87412504373ff5c9c73e4978d73d5181073b7125c73b1119373a9b87d739ea513739d6ef273964a89739446207385c8eb737229507371dd96736cfd8e736c3eab73609e99735d6ad27331ad9a7325284773241c6273237cff72dc9b3e72c7a5f272b32c5e72b1c499
  | 7, 29 => 0x7c1ebfe47c1b1b3c7bde17317bd8a2127bd6da417bb3936c7baf134d7bac4d1a7baaeb9d7ba229a77b7879927b460a037b3657e27b2874407b1495a87b103aa87acabd817aac77f87a9eb29b7a923e327a9173177a6a91547a666c3c7a5716df7a552bc07a451b037a32e6c47a2c5ad27a0d69f379ef6f1079d94eb879d5350479d2650f79bcff0679aaec477995e6907983e476795752d27941415e793ef93078ec302a78e74afc78db4aa878d8d13c78d0df7878c9ddb3789e7b0c7887bc037881ab04786dfc597862d6897860e639783a65af781ee0f3781e31107806e96477e1ca6377cbd18277c666a777ba09df779b7d20778b3aad776ef61277540ede
  | 7, 30 => 0x806943d1805bd7b9804f9fa38019ed81800baced7ff6ec087fe5b2e27fda735e7f8650e17f8349fe7f6c93bd7f69d64a7f5b88137f54d9f77f5292427f4a638f7f4922517f2ae24b7f295a5c7f1dbf9e7f1a8fd67ef423fe7eeda02d7eed37017eda57947ec979357ec462ed7ebb02347eb814087eb5102b7ea0af847e9e811e7e62c7897e5eb0787e50c5867e4db8a97e1ef2e07e151cff7dec58af7de629e77dd66db77dc7732a7daf3cfa7d90ea117d87c3987d752d6f7d6871597d5bf3e27d4a419d7d38678a7d22d1117d1c992e7d0c8cbb7cf70da37ce0aeae7cd7e9d47cca0cc87cbc05d27cb55eb97cafc4267c9e43157c37e6097c355bb07c2e85b5
  | 7, 31 => 0x846c3a68844f16318432d450841ff6a4841cbaf984135e958402508683facee083f5e88483e19bc583c148a483b377ea83b31a7d8394a9d48384e7c1837e28a4835af2d983597bf78342e1458342a82b833dca22833c7e948315c73283079e278302b3d682f350d882e013dd82d9947182ca2daa82b0af5c82ac6266829ec21482944ec18280f90f8277192482733c94826c495f82656536826158d5824a6214823546b782156be581de8ea081d04d8b81cc6ff281b1675e819b4b0881957b358189bb9f8180580881738817816cbadd81594699814ef0318147aab08128f3f380f77f8180e3c6c680dc986880d3e75480c5100980962d468092bff0807f8a09
  | 7, 32 => 0x886e940c8869664f885da7408856635b8852fa5b88451f7088447e7a8840b5e587f2185f87e29fff87db306f87b698fb877fa18c87693cd587614874875b509f874f8de9874a584a871dd38d870fa2f2870c485c86f3432c86eeafff86e9c02a86cf65c786bb989c86b551a786b1a48786a484638687ba568682ae83867b4f91865fd91e86515ff1864345b3862d03eb861a5c81860c2be68602dca985f68da185ed815585d6dadd85d4446885c3ded685b1d8b385aac05485a8a32585a804b88599d41d857f3777857bf6278577d8858574e55285646c2b854e403f85437c80850cdfae850580bc84f3169584e91fc084de923184cf4acc84cdc56e84c8f402
  | 7, 33 => 0x8d3bd3218d2a939d8d145d498d0895508d04fbee8cd3a2d48c9fdcc18c89107e8c8729448c6dff2d8c4f1d258c48bc2d8c47312b8c3afb688c1d6ca58c13567c8c0bcece8c095adc8bf682a68bed6fce8bd6858c8bc8a39f8bb2b8e58bab14dc8b9ef31a8b9aefbc8b8681f78b793b1c8b6d2c9d8b6a2f168b59fba28b55b5f88b414eb68b1eee678afca5e58ae6cf518ae474e18abc62618aaa1a038aa94f158aa2abe88a7a9db88a5549208a30541f89dd480289dcda8889d4996d89d0fe8389c7447a89a3748f8998ffc9896fc1ca895abefd8952d7948949da1a8944bb888931b3178925f4158923bea489008caf88d4a70b88c3bb4f88b703e6887ad664
  | 7, 34 => 0x920b519791f26bdb91f2424191cac90e91c3067b91b813ea91b41eab9180cfe59150aeb291327d4190f6af8390eb9e8f90e97ad99094369190880b6590795527906c0e75905bb37c90443a79902e169a90211671900e35ef9003d8178ff6a4168ff3586c8feff76e8fa3c7cc8f8b65ae8f7d9fa58f7bf8f38f6eb9328f4ddcde8f3647458f2a5d038f215ec08f155ba08f088a868ed6728c8ec351418ead3fb68ea062728e902fad8e7e64258e68f6f78e5910f58e46ca478e3d634f8e2a20bb8e26e5f78e1c0a778dff31bb8dcf754a8db72a9c8db48e2e8d96fa418d8425078d8031598d7aed198d7869e68d76345a8d6006dd8d51c4d38d4088668d400881
  | 7, 35 => 0x95da1b1495d149f795cc8b0495c7433b95b8ff499595db799575e192956ace78955beb7b9559c76795546bd09553881e954d6df6954a07bc953310fb9517d5a394da3a1b94d7aff394cc010994c0b93294bebddf94a4c5db94a0c60e949a11839493f2d8948c7b2d9489f60f94825339947cc7b294726a869466b5f3941fa722941f45fe9413c88794123f9e940b2572940012bd93deb73593da0a2093c5474f93a98caf93a6378693a54b62939807a193779839936f4b1e93593a8c9340ec70931a0c2b9314969e930c846492f9ae4292f52b4c92ea53e592c8c63892c2d20f92b77e2e92acd3a9926b630292646ea3923924e7923619c092352ad9922628d2
  | 7, 36 => 0x9a199fe199faab6499e5a3ac99d4af6c99bb987e99b7a33f99b2b20c99a6111b998e521e997c980a99729ca9995d02aa995421089937be1a991e560f990ffb6b9909388398f5fe4c98e4747098a6ec6898a20661985f075a985348ae983b3f259836ef269811ba83980f33cf97fd6b5a97d1cea797c4975d97aae8e997941ecf979419349785ee349781008d977147d6975f76de974fe9e9974a5a399747c874972ece1e972d529c96e7d77e96e09d4d969e14c4967e837a9669ddb7966887329660b504965f6287965c9589965008f0964d7ec8964c72dd9643a1c0963c85e896305e10962c2147961f8f0b961e4a5f961cab3596004b8c95feb81b95e626af
  | 7, 37 => 0x9d4055a89d3e8f329d3df8079d15405a9d14bd429cee05e09ceadadd9ce83a339ce503cd9ccdfc249ccba03e9c95ad469c8fffc19c79a6219c73ed129c6d66999c65d4a19c5870b19c4f30c59c33cacc9c2ced709c2b33e99c0945a09c029e899bfb0ed09bea9eb89be618e89bdf7df39bd6e3609bba10939bb7af889bb3769b9b8f6eb69b6f9ad19b5bc9869b5bb1f19b582d4f9b56ad2d9b2dce579b1d4b609b1a9d6d9b0e75849b0524c49b0132a19af3a5179aefe65a9aeb76b19ae939cd9adea2a29adaaa209abfebe59abb768e9abae1599aa9e49c9a9d4eb79a91e6059a8bf7aa9a791ee89a67f3379a5a55db9a4707359a399e549a1dcd2a9a1c8ce8
  | 7, 38 => 0xa11122c0a101dc92a0ffafa4a0f982e0a0eca533a0de5c31a0c9df3ca0b9cc7ba0a58af5a0a0262fa06bbb55a04743e6a03a73baa02ac808a027b6b4a0004a119fcd5d299fc81bf19fc674529fc352389fa3366c9f954f749f72a7ea9f607b5b9f56ae149f536e7d9f487e6f9f14279b9efa02b19ed42a8b9eb1c3c19ea32c7f9ea199589e93c3c39e92180a9e80f06c9e7bfcdb9e796cc19e6f30de9e5b2f2f9e4ff7719e416f139e36b0469e33d4ec9e2dbe589e2c0da09e2954c09e0665df9e04ec509df4f9a79def74f69deb9d439de8889f9de491ff9ddd9fa89dcf7e389dccd3d09dc17d239d7c50a79d78660b9d6a31f99d6869949d5d266f9d4e037f
  | 7, 39 => 0xa54da927a5438ba2a54213c6a53f8738a51841d6a511c71ca4f18a74a4d4300ea4d35194a4b7b929a4b61439a4a016b1a4980255a479732ba4456160a440ff2ba43fb11da4234630a419bb41a406231da3de66afa3d9c2d9a3abc8b5a39c9fa5a39a85eca375a935a3731f65a35cf660a34e5791a33be304a32d150fa32a47dca31f9e69a304b735a2fae475a2f38e3ea2a0d34ba26fa34ca2664e8ca241a4fda23ed8b4a23d3a6aa235f9e0a235e5eea22b5e22a22151bea21cbd28a21811dba214873fa2066a62a2020a5ca1faa13aa1f4e361a1e9e045a1d11e04a1bcf586a1bb1368a1a22f76a1a20c5ea18a3923a168d47aa151f049a122a967a11d5534
  | 7, 40 => 0xa88bf54ea87daad0a878a120a862e3a3a84c5cd9a843d86da84135a5a83d9ec8a836e608a836e0efa832ed7fa82b7fa7a8255610a803cea5a7f552c4a7d16140a7cadd28a7c8dcf2a7c8618fa7ba6418a7a821cda78d74c2a78974f5a7752a14a7683111a75d1072a7352dc1a7301243a722f6c5a721479da71b1cf9a7171d2ca7070867a704c7d4a702d24ba6e74e9fa6e6197ea6d7c214a6c7661ca6c1121aa6b98ca1a6b5c86ba6b0199ca6ad5109a6a6d81aa699bdbfa697cd48a6768364a63833fca6375980a628d244a6128193a5f87e3ba5ef21d7a5e48c4da5d302cca5cc6a95a5c501b7a596fabaa593fad9a57db4c8a5695ebba560ab03a55ba7b1
  | 7, 41 => 0xaca46ad4ac9defa9ac8550d0ac671d8fac49d75fac3db7aeac3606a3ac2cf0efac203c81ac12f907ac0f0be6ac0970d1ac0704f6abf9e0bdabe1faf9abd314e6abcff13eabcae0e8abbc5544ab7e7032ab7e2dacab607af4ab5bc0d2ab36f3b8ab0e0fa3aaf7e2b6aab912e5aab4bf78aaa3eea3aa9397d0aa740c63aa72cb2caa6547cdaa46866faa452991aa396a82aa0d8957aa0163e3a9deae22a9c34916a9bbb7c3a99b3b80a9851227a9744f92a9704008a96555b6a94b83e0a946f7e0a927f774a91df0a2a917ebcda914a754a9041706a902b10ca8fecf04a8d0e661a8cd2faea8c61426a8c08a8da8bd2881a8ab98d9a89c906ba89a1b07a88cec01
  | 7, 42 => 0xaff1b80eafd5efccafcba3e6afbe655dafb5dacfafa392a4af9eea97af9a1b56af957413af917ef3af7f6045af7e5c2daf78aea8af662dc0af552038af4d78baaf42aca9af3e8548af3e209caf37dfacaf2bc6ccaf2b7937af196d51af0db67aaf0c0464af0aef8caedd696eaedc0c4daed5d7dfaed1f523aeb8f7e5aeacd1bbae8c1e47ae843760ae7a07f8ae72c9a6ae55d511ae45eeb5ae448bcfae44786dae3f359dae23e4ebae1ce326ade7ecf7addac176add89541adcd7a96adccddd4ad88c7dcad663d78ad6516d7ad3347adad196c1aad13ee5aad0a7c02ad09eef0ad00c023acebc603acdda434accedd9baccd493bacb82031acb391a9aca71451
  | 7, 43 => 0xb39f4e8bb394a505b36a5ba6b3687d88b3686ebfb3325a4fb32ac193b320141eb31af106b3129c5ab2f700ebb2f6e7e4b2f3fa9cb2c832e2b2b9b9e5b2b6ffd8b2a359d7b2a179deb29fed24b299699db28f99edb28cc84eb284a922b27defd6b258d772b23ccd8fb22e5d43b2295fe2b20383f1b1fcd682b1fc1499b1f47964b1f1e989b1e9f931b1db2302b1a60c98b1944398b18a7eb9b1838f47b177d426b15b9b5ab158ad0fb14b4412b146c193b10fea2bb10d989cb1079b9ab1074dc8b0f52f1ab0ecb274b0e9a2f8b0e0351cb0cb711fb0c038ebb0bd8805b0a709b0b08e6291b083be70b044ba39b0443e12b03b1c5fb02adef8b00c87c6b00c731f
  | 7, 44 => 0xb8f0068bb8cbcec9b8bf43d0b8b4c543b8997bc3b88ffe7db8674ac8b86683b3b83b2fd6b82ebfcdb82c1784b7f96484b7d97460b7d57de9b7d4d1fdb7c1e9f1b7bb2e37b7a8f6efb7a54ad1b77bed4eb758a4ccb73f38ddb737b8cab72bfc32b6f1867ab6d95c73b6d59dc0b6d35d7bb6cf96beb6c85317b6c56101b6a66bffb69bbe27b66db2f5b645a547b6426a65b6358400b61ab201b6187b80b616cd90b600f92eb5e1844eb5df9bc7b5d34d7eb595f587b533f09fb4ef2c52b4e4a8ddb4e02a7bb4d28f2cb4ced778b49f5dfab4982a93b47fc8dbb4734b87b46b6fb3b46a988ab45fa2a1b41f3c63b40a363cb40748eeb3d88913b3b5ccfcb3a27b62
  | 7, 45 => 0xbdd6d212bdc4de85bda57b5bbd926250bd8cffe8bd6d1549bd5df9cfbcfe4169bcf80b4bbcf63dc2bce03adabca2e28ebc9fcb20bc9baf27bc885194bc821cd9bc5e719abc4e049dbc1d1430bc1a4499bc0f5555bc0db1ecbbfb3c7abbecc5edbbe89d11bbe6e79bbbdea910bbd3b528bbca237dbbb4f983bba39de3bb9f5d81bb806eedbb7a6e24bb6bf353bb49c479bb482591bb151e4fbb05c3b9bb02f466bae435a9bad23f71bac524ddba729db3ba3a7919ba2cb096ba0bd188b9f8020cb9dd9279b9cec865b9ca7d3ab9c48415b9bb368db9b2867db9a8cac8b9a2ae57b985498cb97552a9b96455b7b95c709cb9414607b93a9098b90f9e2eb906533f
  | 7, 46 => 0xc1b1df49c1a5528cc19f7e1cc18ac36bc17bc8e3c16eae9ec1358a15c10c93d2c10adb92c10593c9c105920dc0eb33dbc0e7a473c0e54a04c0e46e0dc0df4715c0c437dac0c03210c0b58cbbc0b000c2c0ad9bb0c0aa5d7fc0a7fd53c093a4c1c0933a44c090a6a1c088956fc06ae177c062bd7dc0511894c050f8ddc0324461c02871dec00a5197bff74d00bfe5d187bfcda32bbfb77d48bfb0bb14bf8fc338bf8928b0bf851e63bf53833fbf195232bf1361a9bf12c69abf12365abeeea0dbbeec053cbee48814beac5dc1be8e52e7be8849f2be70b324be5daad3be54e56bbe4929dbbe390894be36b069be274891be159bfbbdfad6fbbdf2ad4ebde508e2
  | 7, 47 => 0xc4e571b1c4dff209c4cf5180c4cefe66c4cca2acc4c06a34c4b98e87c4b7d4cdc4aa0b3fc4a34fb4c4a0e251c49fc19cc465bac4c45d83d5c45b15b3c44c184fc44253a6c43bc447c43040dac40fc27bc3fc8378c3f04a81c3e51636c3e22da4c3ddde01c3b1ebf5c399cfbac37df2b8c372122ac36b8638c368bb42c35a0575c3583e79c33155b1c32e9a76c305f318c2e7ba3dc2de98edc2cb6f59c2be2e09c2a56e5cc2a56d3fc29d6816c29ce6f9c2680f2cc2652823c2491e4dc245b8f5c22b5b90c22b236ac2100adec20f561cc20c9bb4c20805b5c2023a04c1fd94bec1fc4355c1d6c684c1cef2b6c1cd9172c1c6e769c1c0d374c1bcd408c1b903c7
  | 7, 48 => 0xc972d9b9c96fe6b4c95e2ae5c949b499c940735ac932e57dc930a359c92d0f93c92b194cc900de10c8e2cba9c8e24968c8da031cc8c9026fc8bad4eec8b8c183c8b38556c89e822ac88bdcdec87c4895c85246a6c836a0a6c7ffd91cc7e24d44c7db80e1c7bad76cc79e44c6c7792e45c7780d90c7757afcc76ab8eac72a8082c7147b79c708d5a6c6da919fc6d9a3e1c6cc81b1c69e7be3c6967e60c68f4af9c6552034c64c00a3c6363909c62acd25c62abf24c61fda14c61b879dc5f87b2fc5d82793c5c58b1fc5c197f6c5b0e1c9c5a7e8ddc590c57cc5825014c576e732c562ab32c5617e63c53e8a00c53b428bc532c1fdc51fc777c5182a83c4fda151
  | 7, 49 => 0xcdc8a123cd65b544cd572452cd3ae17acd387336cd2c15e5cd242085cd20c72bcd197cd1cd021b4cccffafb3ccf8b549ccf8af74ccae100fcca8a52dcc9040d7cc82ff76cc8206d9cc7fb1e5cc6ea15ecc67d89bcc5e9a47cc4c7484cc32a41fcc2a346ccc231894cc16c363cc0b3171cc03e04ccbdf3f38cbaf9afccbaaf856cba1d31acb9fc35fcb9f0c58cb7d8f0bcb7c3922cb6cf6becb5012d4cb3cd9c2cb3a78bdcb349801cb1e07d8cafc3a61cae7dc61cabe2c2bcaad8242caa8f2f0ca7074eeca5f00a4ca58af00ca546425ca5242a8ca370778ca2e9058ca011952c9f3d846c9d34933c9c45eccc9bc0c62c994fe55c9916261c98e47ffc976101f
  | 7, 50 => 0xd2c027f3d2b6b026d2b65212d299ea63d28da698d27b8dbbd271ba71d257e8b9d2442e06d23f035dd23c8d64d22f524ad20a21c3d2098388d205b6aad1d4b423d1c7e360d1c63222d1b1b30ed1b1315ad17fd6a4d1793065d1625c5ad161af79d1563e9cd1241b8ed0eed897d0dc1e2fd0b94866d0b92cb0d0b2fbe9d09d5641d098916bd07fa50ed04fd562d008a737cfffa44ecffac402cfed907acfc11dcccf8faeeecf8adf10cf867ebccf80cba4cf2e0516cef660d3ced7dda7ce9c09acce87f1f0ce84f52dce766a17ce43ae61ce423197ce41eb94ce32cfb9ce2cf911ce1e9f5fce16ae03ce0776eccdfbffc3cdefb0f9cdeac098cdd100f8cdc8ba32
  | 7, 51 => 0xd64c8853d64732f5d6454c3ed636b048d61a4d78d61026d8d5f32ba2d5e6dcbdd5d805fbd5d51448d5b44c55d5b41e40d58d792dd57fac65d57f7a4cd5619c4ad55bb967d5443201d5220327d520bf1cd51f7162d51b2164d4f63bdfd4eb7512d4e7262dd4e3be7bd4ac5803d4957d27d481a302d4807a1cd4717dc1d45e380ed43a869fd425abe6d41e742ed41890d1d4138bfad40806fed3ff0dd7d3f50a7ad3ebfa71d3d3e2c2d3cbe778d3c5c492d3c51035d3c35b2dd39eec29d398ba62d3659800d35f5289d35e21b9d33cbd10d33c00f7d338bdb8d3370e3dd336892ed30f1c3fd30aab47d2f50777d2f274dfd2d9b452d2d954e0d2d4b27bd2d200f6
  | 7, 52 => 0xda61dd2cda448fe7da34e9b4da28fabada16f318da05cd18da02426ed9fa4268d9e0ee8ed9c736cbd9ae8c4ed994259fd984ba31d982c8fbd96efa81d96a2915d969b20dd95ef62fd95bb36bd91d9832d916efbcd8f349e5d8f29331d8d63aa6d8cca263d8cbd40dd8bc4c27d8bb2459d8a12443d8a0dad5d8940a09d88d0844d87feed3d871e3f2d857bca8d85167f6d8316a54d8192466d8114742d80d970ad80abb2ad808765ed7f3d8bed7dd9946d7d7b214d7b7ad4dd7991e66d793416cd7899138d788d87ed7809995d76b15c1d74112a8d73c146ed7293679d7093c13d7093176d6f1bbdfd6e7a459d6de9e40d69b5c72d68847bdd6827ea1d673bc16
  | 7, 53 => 0xdee0cbf0deba57b5dea4a2f3dea40e09de9849e3de8a8201de62c61ade5b4365de4dbcd2de49630fde42884bde3a34dcde351d26de25f21ade1d78b4ddf55066ddea6151dde8eb9cddde2f58ddb228ecdd8ac6c1dd4c907edd4a50d8dd2587bbdd22f5f6dd09945fdd06e3d7dce85762dc9865f2dc8e32f7dc8da6cedc7a461adc79da45dc46d9ccdc43e269dc15be7adc13b6afdc0b8b92dc054a56dbebde8cdbd48203dbc7ee71dba270bddb94eee6db7824f2db6dff49db655438db51cba8db4b83aedb4ac3addb42274adb3dab48db27b5cbdb24685edb09f474dae88803dae3d806dad3c4a1dab3b076da868036da803c01da753f05da6b4749da6a175a
  | 7, 54 => 0xe2fac3e4e2dcb27ae2c0314fe2b50a36e2a3a791e29557f5e28a04cae283c095e2785dd5e2435519e2322f70e2314fc8e2141889e20b1b97e206060ce200ad7de1f74cd8e1f35799e1e4d452e1e47322e1e14979e1d6e68be1d29937e1b4299ae1b210e2e180ffd0e17a72cee173acfee16485f3e14d27b3e1416888e12ddecce114a939e0d36f7fe0cee255e0addcd6e092c8e4e08a5211e07f22d5e067ae13e0500651e04d6edde0413963e034b207e010dfbadffb111edff99953dfdb1714dfd01b60dfc6ffc2df982f04df8df90ddf8c6ff5df7be3cbdf73472fdf6ad04adf651a2fdf5eba71df4ac80fdf138139df0e0eeddf0bc77bdeeb28eddee561b0
  | 7, 55 => 0xe65553bee6341ff9e6334511e6318b73e62acb36e626c786e6195402e603756be601c490e5f2c308e5f263e5e5e1b3ece5cf2b27e5b8d187e59a34f8e597bface5728106e550f252e550134be53ca5cfe529538ce52648e8e51dd469e50d18f3e50cd6afe50bc1f0e50845f1e4c29c88e4b9956de4af6b02e4ae5858e4a9c7bfe4a63fcce4930f01e46f7636e46b7003e4595c52e4594d50e44a5e60e44081f1e4247b2ee40a1f57e4052d0ee3ea2a81e3e78eb3e3d77857e3b089eee38d9811e3866ba8e37f5dabe37bd4e1e378c9bae3764d97e36a7336e3518b52e3412cc1e3370993e32a3eb6e3154e4ee30df211e30c55cce30712fce301e49ee2fc6dee
  | 7, 56 => 0xe9942c9ce985868ae9840b59e983a883e95c5000e9430aa7e93d90ece935373ae93527ebe92b2b22e8f7f07fe8f066e6e8e261d2e8dbda89e8d96715e8cf8ba4e8cb3923e881f5cbe86ee786e86982c0e8538ae5e843adcfe8336057e818f2fae803d04be7fc714be7f47e11e7f0ef27e7e40de4e7e0c4bee7deeac6e7de0051e7bb79b9e7baf5ffe7a81ddce78f22d7e7589527e75621b1e73cfea4e7253829e71ccb0ee71705cde715a04de709cdffe6ed781be6e4ee01e6dd4db2e6da59fae6d9f1c0e6d5aeade6d3c175e6bbc9dfe6b7ca32e6b4c439e6aac4f1e69d81e7e69551c9e694d16fe686a276e67b2052e66af5e9e669c3c7e66072a9e660692d
  | 7, 57 => 0xee04b134ee00b611edf34286edd69c6fedd34704edc1daccedb87e68eda378b1ed9c5f5ded8d83bded8bc5b5ed7b3b92ed454e83ed2d3eceed217aaded14ef64ed105b43ed0b7057ed08e3c9ecf12439ece2987aecd8d1c2ecd30ed8ecbae705ecb2ef96ecb24acbec8250d3ec72facaec43e29bec41d777ec3e49e4ec1d97a3ec1a7a9bec0790f8ec066234ec01c0ebebedaf15ebdffeb1ebdaeb21eba52384eb7e1f2aeb781bb7eb584f55eb49207aeb406b8feb3c7bf6eb2cd24ceb295266eb222eefeb1daaa6eb0b12caeadc87a5eac36ef1ea8b3a97ea6a2fdcea4107f8ea38ae46ea290b9aea00f266e9f1eafae9eaae4fe9dbd0a2e9d791d3e9a4ea40
  | 7, 58 => 0xf148351cf1411580f136cbbdf11de759f1195156f1167821f0f73096f0e1485ef0de03e5f0d81ed1f0d78073f0d596b7f0d31038f0cebdb7f0ce90d2f0ba83bff0a4ef4bf09b91cef08aaa96f0857a5ff07b02c5f06c71b1f06a7954f05ab396f0523c8ef04f03a7f04df3e5f0296f4deffb4bc5efe6400aefcd2b36efbc7647efb37568efae69a2efa40b52ef95be8def95b2abef8d023cef57b8faef502352ef4915d9ef408338ef335fc1ef2f1956ef2e4d3def2c4c96eec09033eebbf367eea0108bee985603ee91d2c2ee803053ee7eb29eee769129ee6fe928ee58d852ee587cc0ee576d3cee4b5c2dee459ecdee36c9a5ee343295ee30b5daee12c54d
  | 7, 59 => 0xf60e6587f5fef830f5e05daef5b82fb1f5b4f1e4f582bca8f57ec026f563e839f545a6acf542c7dcf5415b42f5175256f50c685df4fa5cf0f4f34cebf4f3286bf4e87bcaf4dc6efcf4c930adf4c177d5f4a1f9dcf48e01d5f46969daf4211c37f41c0488f40b158cf4081177f3f82decf3e12f91f3de57a4f3a8a818f39c2f4ef37209e4f3380e55f329d785f322257ff31a1c8cf311152cf2f55546f2d2b8d4f2c6f385f28a7aa6f280ddebf2751edcf2713ad7f26e249ff26e0304f25bf616f2543717f253d2baf25261f5f24fb088f2448c8cf2437e1df205c88bf202c713f20136dcf1eeb49af1ce1097f1c80b63f1be3c8df1bbfcddf1a6f290f1505bae
  | 7, 60 => 0xf98630cef9502422f9434ff4f94130b7f93a5051f9353317f930d311f92e4bd3f9091736f9072933f8f50a85f8d21566f8d0f82bf8b7da0ef8806e93f874971ff86ed2d7f86c0bf7f8697190f85feedbf85be198f848f742f821a1bdf8037aa5f800cd8ff8000cb0f7f8234bf7f54a0af7c46fa3f7ae3710f7a3d856f7944e70f76884faf768559bf760f6a9f75b3d8ef75143c9f75095bbf74885ccf7428814f7420b39f721c153f6f4ac3ff6f4507cf6f2f403f6edace1f6df3c68f6c05a35f6b5bc52f696d015f68f2ba7f68e4a3df6825476f6823732f67bfea6f66671a5f65e2a99f65218f3f6436489f63ef3b6f63bfaf0f61cbe91f61649e1f60f6f16
  | 7, 61 => 0xfebf36c8fea4321afe82066dfe7e7e7afe6b4daffe6b2bfffe69f639fe547aa8fe42784afe35d11cfe24198cfe068ac9fde85556fddee251fddd6bbcfdcab952fdc30601fdc2104efda54c19fd7d53ebfd6e64c1fd3ce5b2fd2b54d2fd201151fd0cb047fcead73cfcd4c3e5fccedd08fcbd4b15fcb0afc1fcac7d7dfc8bca0cfc611810fc52099dfc457a4bfc1493defc021a49fbe4dceefbccff43fbc7748afbc1bc8dfbbcb1d0fba5fce7fb8a5da7fb71c623fb50f6a5fb3e6e67fb372713fb31eed1fb2d2338fb2abd33fb1fc498fae88c98facfb439fac7c221fab0dfb1fa546e3bfa4e962dfa25ad8bfa2256f3f9f2d9eef9df4065f9b355c2f98d80d1
  | 7, 62 => 0xffff0634fffea3a6fffd9e4bfffbf863fff2f8a6ffbca339ffa2d0f1ff9ff7b5ff945926ff86098aff7887b0ff640b3dff541ec5ff5111d8ff4da10aff46578cff3d1588ff3babfeff241b79ff22015dff1f3eceff1510cdfee73185fedd3cb7fed70af0
  | 8, 0 => 0x1101c9f510eee49c10dfc44d10af5719109989db108a8de8108a262d100a04a90feca8e60f88aeee0f1c517e0ef521b50ed133ec0eb2ba8a0e532e160de1f81f0db6ae630d359d660d31a8270d2c2e290cf6d6570cda57470cd4669f0cd29d6b0c9500f20c5bdf350c11c00d0c041eab0bedd9ed0b8bbf6b0b203b970af1fed609d69a7109c8d28f099993f309703723092808eb0907828d08cb2a3508719fb80790ca2a0769545207540f0806d33f74066458cd0626d89105c078cc05a02dba0544cdf604be9b5d0426a5410402104d03be3f610346c6ec0327c54502f5fddb02c7e1c6020fff7e01c0cf2f019bcd0d0132a60a011dc73700f26ece00cbc9bb
  | 8, 1 => 0x1d9a46a41d43fbd41d42c60e1d3ebfa81d22f2e51cc1ea541c91f0b51c8eac3c1c8d2d2f1c7f660e1c3bd1d81b7dd38d1ad3e37a1a51558f1a3039c419b15e6819959b0d1983ef5b19728323196926bf194eea6e194d07b4193f069f1917953718daafeb18bc18ae18b98c20189246be186b8f5c18097fbf17c02815179ba568178028051773f915174164871703b38d16ed244d16c885cc169f5cd9169ad4dc167ebc1d161ad833159b56a614c25be7147be17a147387c8141f8fdd141a2b1713b478a2134220d9133606d9131d3b5412d88d1712cd736512c7ac7e12b5374512a036a6128177ed122bc8a9121b9e4011c9fc59117fcfcb1157a4901106cdc7
  | 8, 2 => 0x31c32ec3315f0dca3150d6fa3116eaad30b17a1b30452eee3015b40f300d39e92ff1212a2f1583e82ee5f83b2ea7d59d2d6782ad2cc710002c8995d12b7a0cc62b5379482b3beed92b384c952ad2a9b42a9cb8fe2a53615b2a5066c52a339e292990644b292c0d972900b4f7280d857f27d93e0027a4a97827928aca26dddbc7268e2ccc25e008592563fe192547379b25029ba324f1d90e24c4815c24ba3ed6249231972481a082244d7067240356ad23bebf2123937e8522f2b39022b3913a2238b79e2232fccd21f40ce021d460ea21b4474221a9023c214b274120bd10b4204508b51f505e561f28e87e1eda7fdc1e586d1a1e21c84f1dbf2e791db36f6a
  | 8, 3 => 0x43cc419643a4cbbe438a0115436b49e54307780a42ed440f42a809fe41a234a6417604ab414c6349411da5b740f62fdf40b9cff8409e34a43ff9b6cd3ff1a89f3fd89f2f3fd242ec3f643da43f521ef63f1911403eca17bc3eb72f933e22f7d83d9f9c853d9cd9ed3d88f5423d7b1e3a3d4b1aee3d41059b3d0bb5b13d084ce73ce83b323c8ae61d3c79d3023c5cd0913c2d8a3e3c05e1c63bcc4b8e3a4a87f93a1aa6c23a0bdc6339a4d20d392a121938db834b376a4f69375c328c36f7f7a036aa1577368f6cac3661bf2535a83339352b3a5934bca48e33e83ed833dbc03533c0c90033ac494933833edf33549545333c765832db8bcc32c96d1e327c9e7a
  | 8, 4 => 0x555e780a552f3dc7552c15ca5516b86d53e9ff78538ed0be532b31af532569085310cae852fb438552d41b9452c6dafb526f455b52652dd552377d0751bbbb7551b439c451a2f1b55164663951529dc45123e0195111b38450c1bb7d50ba5f8b509f8ca3509cfade4fed6a864fc5f4ae4f85907a4f1c75a54f01e97c4ed13bb34def43ed4d2f3c8a4d2e4be94cfebf194c1adfbd4be20cd84bba97004b8b4c2a4b43cfa04b0d46544a93910d4a258bc549c137dd4937a4af490e14d748be36e9482cc711480f820f47e56217479295b94749554c46d9577146cd9c50465f78f845d1eda14541e848452bb7f644dbb461449d41de44333198440fed9243cfd022
  | 8, 5 => 0x679b211f67851a746722ad006716b473664b1a336640f86d6608c41365be917464ede01564bb1a68644d15206448c29f63ff7f4763ce0236630363cc62ba882062a0b64a6257e376621b7fc562125aeb620d6f8d61d2dd3a61b0ce8d619f6a45611f665760f5b64260bf4dc960965ffb6091d258608a602b60364b42602cf47e5fecffb25f6ce3e65f67b3fd5eec2d245ebd6c475e6214035e471a635dfdbd4f5cfc81f05c6c86d75c0fa18f5bf8a09c5bcd8fcd5b8a9b545b7badac5a910ab55a448281595bb8d458c7da5458871ddb58652e3d57c4634857520b7f56cdce4e56a65876567ab1f4567057c4563d6c9d563a3637560409b255fdc57d55e7a0d6
  | 8, 6 => 0x79ff8fe979fc07f679e8d72b7985c0977922d59578d7caf178ba6f2e779b444e773a3b4c76cf8eee76b73a477673e45e7663a7c6764d3db575b7bbb075a33707759045d87530df3e751d0c7d74e1c74f749a204b742c1b037414985b73f742fa73be14ec739f2b3972f58c2c71e530e771e3fb2171bc7d3271801e4470e422b070821968700149d46fef2b266f36b6b86e3ca8b56d42739e6d16df326ce0bd3b6cb455396c96dad26c8cdfa26c4c1a4e6bf88c416bee9c076be3cd786b3d020a6aeac5db6ad542766a866f276a314b076a20792e69fc3c1a69904ec9690b8184690b0d3968f8c50e68bb602a68866d45686021f6684ad96a67e36ec267a3692b
  | 8, 7 => 0x8a3f96dd8a0e7ad089941c668969c355895dd9a188a3b6dc8899f1fd87abe572877f470c87263362871dd38d86bb27768646d6de8614c0f085db428985cf5b4385b3ccb185a804b885a3bc0f85823cea84d2c17584d0ab2d84135e9584013fe783b31a7d836cb1a683490ab08319913682fc963682e694cb828241fd824ebd768208b7c08201726981d2870381477311813745fe8130b34b8128f3f38124f5e781127705810644fc80d29a3980b185228077f719804dee4d7f82a65d7f2d59fd7f1e4fa97ed5e67c7e2a903d7dd7bdf57dc3c7c37db0481d7c20a1c37c1b05047b84bff87b7c8fb07b4367897af98ef17ac3e1087ac297f57a5ac6337a05332c
  | 8, 8 => 0x9b582d4f9b4c7f429b237b579b0e75849b0132a19ada27799a8d182a9a80d3c49a00e6e399d4553f99661cd8991cda3d98fd6fd798a7fe43989ed467988b180e9839f57d97de4ccf979476b897941ecf9790a9e0977c745d97181da996f519d996608734964fc4fc95cb9afe95b97c509595db79958aec45956af0e494f8991b9492ddb2948431fc9406f9df93a06ffc93080b4c9301e1e192e1305c92c42ceb92bd4609928a057691ffdd07917f8e9791505196913e368f911bcb6190970119903af60b8f95124e8f66a91b8f0950aa8f0252678e96f8e18cb80d3c8ca877188c8c40a78c5ba5cf8c53b6888c0b847c8b9a7c8c8b992cb38b3625d88b1d15ca
  | 8, 9 => 0xacd99b96ac8d40bfaba98afbaba7945fab2b8525aa7319c3aa70fe3daa6baa8ba99d0106a96bd003a9536d8da92e1f67a906a98fa8fdcabba8dc75baa888922ba7cbc393a7787976a6ea9da8a5dd0329a5c5513da5937c4ea55b949ea54e664ba549f6c7a52b97c7a4c9dd97a4c92733a451de4ea42a80b8a3dc3944a3d3d878a3bebdf8a3ac4ce7a304b735a2729855a26835d3a203df1fa184c90da0bdc985a05927dda04f7c219f574e1a9ee8568d9e626cf09e34edaf9df24a1a9de491ff9dd97e959dc6e8679dc0a26d9d3b975e9cf9c3bc9cee05e09ccdfc249ca6bdbc9c6b500d9c4ff64e9c4dfd449c31e4e49c26fc249c0a3ca09bea8a5f9b87d20b
  | 8, 10 => 0xc3101f35c1cef2b6c18ac36bc181f24ec169a7a0c1522335c11b76cfc0edcc81c09a3c09c08ae272c088584ac0716189c02126d4bfeb7902bfb0bb14bf942fc8bf75efa6bf0397ddbdb79b24bd95ab3dbd4e9e51bcc844cbbc64b401bb67486ebb5f66ffbb553d6fbb2e47fcba7a062eba53eca2ba322c81b96ac126b9653685b940c30cb93140c9b8db3bf4b8b93da7b7794bf6b75bbd33b6c414e4b6b375dab5f481dbb5e0fc76b535655eb51da5ecb3ef6d88b3c7f7b0b399a266b19e29acb158ad0fb14a7c74b0bd8805b0b62913b0316723b01ce2bfafe37ca7afabcd08af8e44b8af359018af1d0a4eaf0a244eae6ff2a8ae31a166ada97aa9ad1f9a1c
  | 8, 11 => 0xd4034cd6d3f12e28d3ba0645d358ca24d304bc80d2e6725bd2cbc550d2c7c583d2b37aa2d277431ed23eabb7d175aa0ed118e234d111535ad0bc3a17d0ab1f49cff609b7cf54f589cee4c42bcedaf033ceca0d03ce63f497ce16f6e3cdef810bcde6a237cda49f1acd7d2942cd79adfbcd52d7cdcb78c448cb694c08cb41d630cacb121cca965058ca94fea2ca93785dca8c625dca446c1ac9d21451c98e47ffc972257ac92fe007c9123a57c90dcec6c8f91191c88323f1c87c4895c7fd48dcc7abb727c796c13fc77d5d96c6dc9e7ac66c1ee5c6579413c629c73fc5ca4838c58557c3c5742e9cc5547d17c52d073fc4cca2acc3e57ed0c3753fb4c33bcbb0
  | 8, 12 => 0xe72b167be6c3db03e6a45857e6918e0be68136c5e62388c3e5685c65e5563db7e50d18f3e3a3bb46e3412cc1e337d007e286305de27df1c3e2760958e183f5d5e07b3ab3e042b81de010dfbadffd34dddf5c7d15df1b03fddf0b1436dee0cbf0deae0fc1de355179ddf5fcc6ddce86eeddae2572dd44ebefdd3b2710dc851221dbff73e2dbe0235adb747efcdb4ac3addb42274adb30089cdae1e332dabcacbbda76303ada70651bda2371fdda1ba67fda067d68d99ad6ebd982c8fbd97d862bd963f390d916e5cfd857bca8d7c3a15ed7c1c93cd749a837d6d37c15d69e5019d676da41d673bc16d5d1e85ed5be2d13d544585fd5053b33d4c65289d45c4130
  | 8, 13 => 0xfabb6945fa359d84fa34b161f9d0f0ddf98cef47f8efc2edf7a272fef779aaaaf75ba0adf6b00b97f6a010b9f5b49804f4fa5cf0f4ed8e48f4da989ff4c886ecf4643038f42e45c1f3c7c4c5f36e4cfcf2894adcf2437e1df1dccc71f1af9c79f0ef3257f071128bf05ab396efb5a3deef2e9b0fef1c2e8feecba126ee18b783edacebaceda65fbaed876edbed71f1d3ed69ac1eed6973f8ece124ddec85e6b5ec663512ec4ae460ec43e29bec01c0ebebf3dd49ebeba476eb8687baeb7d2b56eb781bb7eb6b0ca8eb5881baeb406b8feacf38b1eace13c6eac36ef1ea5d0618ea36d74ae9b88a37e9877a69e95ac8b5e8a9e5dbe892c0b4e78c552be7311744
  | 8, 14 => 0xff89d50dff652815ff257e59ff123350fee73185feceb7ccfebb539efe96364ffe5a0e72fe09dc14fdf7bd66fdf4a2a0fd1304b1fcd4c3e5fc453af5fbd97b37fbcfa734fb3c38d9fb1f7172
  | 9, 0 => 0xfe971ab2f9554771f92dd199f582bca8eab44034c68acfd0c43bc065c0a94172ba47a138b749d50aa0e187959437159c8ff96af669904ec962a89ff75d017f5144efaef6448b58423ef2c9303d084ce71957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x820000000c9100803b28402c84a010018045085304000000000000000000000000180000000200800011450085304000000010020000000000384180086a2862981801814508530400288a02126040000104120814ba0102c80a010001a45085304002304281c60800000d010481800000800510040508050064020000000014202556050800900b828402803201470c55210d40300000000822030945040009008000000001080c70c55010d4032aa028400480400000000184040000000400808000010002200
  | 1 => 0x308a0a106040046085400c13b24002c40a01001195010930200202840806040046085008c10000aa1005181000d545085304001928a10a6080042508038c08008400c07181000004100a205002128410860400460c5028c0c000018282102800000008410000034a0a106040036514214c100084a2842982000c950109302000006800a40c0046085304c100084a82841810010800806302001928400c6040006914314c0c00841280318100108511013022aa02648048040045140314c0c006a99284181001183140e303
  | 2 => 0x8200440a0042508018c08008402c849810000000006106002104001c6040046085320c10008401407181001095210130200210421006040046085204c1000c2212091810011831480303001b2840806040042140324c0800c0a10401810018051509302002100a00c6040040508008c080064a0284181000c942080302000008208040a0046085028c10008488009181000000000e100000008201040b9d45040009008008c10a809820010850109302002100b20260400460c5020c0c0080a88849810001905909302
  | 3 => 0x2104201c605010600603900800c0a1020981001944240630200230628186060060508038c08000d280849810018142084302000aa840146040000000008400008a29062981800000590420500192841086040000000018400008c19240181000c55210d303000000000000a0042514008c080000000620840005542002302001908a10a6080000104420814000502c84981325141000240200230628046060036508008c0bb22002c80a01001081000230200000000142000042402048c080064a1209181000004100e205
  | 4 => 0x3008481c6040042140414c080042280849810000000041106002100101c6045940402039008008402c64981000001000e2000032a841006040040508200c0800c0a1003181000c94200230200212841006040042144304c080000000648800011825002302002028a10a60800068d5420c0800001aa821028010851109302002080a01460a0042040038c0800002084010280108500853028c29062a1a8060046085424c100064a102018100114354853040031080a006040042016200c080000192821028010820006302
  | 5 => 0x328848046040061141424c0800c02120318100109420023020020284082604006114d424c0a020c00c052010018051508302002028401c6040040508210c080064a1284181001444250130200212a020a6040045008314c0c0060a28429820010925012302001b2841006040042508100c08004aa08011828010815080302000008220040a0016140424c0800849000918100108520c530200000000000020042144324c08008429060981765000590140200308848046040032544424c08006ca10409816705540402402
  | 6 => 0x809920a00c8040045514214c1000c0a1001181000c9505083020e00c0b2028040002816420c08006ca1003181000c55010d30300228a090a6080045115214c10aa80a1201201001090181230200302840806040061109200c080046228629818011542080302000000000000e0003114314c0cb280804052010010142006302000b20b2126040060109048c08008a02c42982101180080e402001b2841086040042144204c08008410020181405090500640200212070246040042094008c080084908091810010150109302
  | 7 => 0x6a90a408000014043480c008080c07181000d802812302000008480440400000c130080c000019284901000d41000a30200000000000120000040048808000021007101000000010410500000050244080000140214810000000040082800004240e204002000b202604000001402881400000aa6010180040008123020010284100604404600202900800c021220181000d94200a30200300a6a126040061109038c0800caa10051810001a4200e3020000000010200556210100900800a0a80849810010821002302
  | 8 => 0x840824040000108018808000001409101800553240230200000000000100036494048c0800c21820518100000058c5203003008a99260400000c90088100080992801810000032508202002002001c6040006416414c0800000000408280000000000040000003024404003550d200c08000028a84102000000000a106000b28a004604000000602880800c228286981000180180a302000000010a20c000010121481000002286290180000450852040000062a1a4060000108200808000020264902000000000e105
  | 9 => 0x14070246040000145424808000028264902000000080e20300000a018a4060061109028c080000282841010000041081205000000000420a0060514324c08000010a8410100000400122040019201014604000010920080800000aa091020014d5010530200000428244080032505008c08000000005082800590080a302000004a80440a0000109420810002a92801181000000081220400000428044080000816404c08000020007102000003241220400000429924080063515200c08006482c80981000c900806302
  | 10 => 0x1a801014604000014042480800000140710100000008122020000c0501c60400000c9048808000020005102000002100a202000000b21a4040032402048c080000210421010000000000002002304081460400000c500880c002c804091810010132402302002020a00c6040000101420808000021284101001944040630200000840804040032440048c08000028084902001944140230200308608246040015509008c08006ca90809810000000012105001920a00c6040040040028c08000012a01101800003140e203
  | 11 => 0x22820004604000180e048c0800000040510200000424122040000064814408000014042480c000022a0510100000510c9202000000a8244080046480038c0800002020910200000520c1202000000001c2060010002028c0800000002408280059250023020019220014604000000e04880800c2202051810000032485204002120a00c6040043514214c10000012809101000000381220400232a0192604000005504880c008c00405181000020180a302002028001c6040060105028c0800001aa841010000052101203
  | 12 => 0x20014404000014830480c00002104090100000001081050000062a10404000010800880800002120910100000320122040021a0a00c604000010902881000648800118100000435002040000080814408000010140080c0000000800828000005909202002324081c604000010d420808008a0800518100000520c520200308808246040000085424810000010a80102000000280e2040000062900406004040e048c0800001928010200000028122020030082824604001000a048c08000010a051020005543402302
  | 13 => 0x30840824604000080a048c08000000000001801192048030200000a221240400000d5420810008c98a0118100119214123020020a070246040063505324c08000001062901800004040e20400000070244060000141410814000d1aa40181000003048520400000842124080042440008c080064a122018100000521052020000c0b1926040000141424808002c82c80981000002140e204000000b20a404006010d100c08000010007101000000200e2030023064880604006510d028c08008081407181000002000e203
  | 14 => 0x2888498260400460c9008c08000d22a401810000005885204003084081460400018d4028c08008c88209181000000080a2020000064900404000005502880800a0a8064981000005210d204003108a9826040015501008c08000021a84901001193240630200312828146040065002048c080082814071810010d10002302000000501c40600434c9100c080003014091810000040080203001928a00460400510c9304c08008a0040518100184504c930200000a421a406000001402880c008c01407181001842040e302
  | 15 => 0x64814404000010802880800200140718100000520c5203000140b1926040000105420808008080c0518100184454c9302002304088060400434c9008c08000022a60101800000340c20300080070246040000094008808008480c071810011920406302000004000440600000d4028810000d1920918100101018123020028864a026040036494008c08008088205181001191040a302003284080c6040032540414c08000100c07181000005140c2030030a84a106040032509008c08000029282102800002040e204
  | 16 => 0x2022001c60400450c9204c08000002a0510100189450c5303002020b19260400000c9038810000101c09181001193240a30200192800806040062501400c08004a00409181000005150c2030028864a126040001914028c080000298809018014443501302001024001c60400000c10488100080a0005181000000000000a0021aa020a6040040509104c0800c0a2862981801944140a30200232648246040016514028c0800ca202051810011925002302003088081c6040053540424c0800c022a62981001094040e302
  | 17 => 0x64a02408000001640480800002124210100000020122030028886a126040041416324c0800c429a80981001013500a302000000101c408004240a038c0800c4a020518100000058c9204001b2a420a604000014043481000001828410100101028123020000086014406000008004880800000002008280000200122030000084a0a404000080a038c08008c902091810011432402302000008a9924080040514028c0800a4a8082981001804140e30200000608144080061149434c080000192849020011820402302
  | 18 => 0x22a6490a6040003816404c08000100c09181000590080e30200192030246040045144204c0800c422a629810011920012302000004082440800414d4028c08008c18a60981801804240a30200000a01924040000109038808000018a0910180000008122030000064004408004140a048c08008a02c62981800003140a203000008a0044080042501018c0800000040510180141450c53030030284a106040040402038c0800002824290200000454852040000042a024080046085038c08008c828051810011545081302
  | 19 => 0x8480440800100d4028c0800a4a88809810010d01812302002326488060400464c1018c08000021a861018018d425083020021203014604000001404880800c222a609810010132441302003284082460400454c9104c0800a221240981000002101220200000a6a124040000080028808000019240902000000280220300312868146040032406028c08000c00c071810018853505302000820b2026040000081028810000021a8610200040058c93020028864902604004550d200c08008c90a01181001050080e302
  | 20 => 0x200440000008d4028c08000021280901001183148130300202200146040001816404c08008c992011810018d4050030200192050246040061115204c080084880071810011920440302000b20b1026040042416324c08000000062083800004240620200202200246040042514314c0c00000000308280000059082020021a0301460400000c004880c002000407181000002048020200300a2a1a6040042501028c08008c9aa4018100002058c930200288869026040020480048c080064a02031810008005881302
  | 21 => 0x202010146040032501028c0800a4a2862981801805250d3020021a050246040042402038c0800c0a120118100059058c13020022a649026040045514314c0c008c9820518100000450c9202000808a0146040040402048c08006a00c05181000c94041230200292a42026040036514028c08008ca8a6498100118514c930200232608246040000148434808000001c011018010d058c9302002300101c6040000085304810000028a84101000d92001230200212050246040050544424c080000192609020000000005106
  | 22 => 0x2304081c604000010c00880c0000298849018018d424c9302000008a99240400000852048100084a0220181001140180a3020022aa21826040046416204c080080a286298180000350122030020a010146040032505028c08000502c809810014d511093020003003024604000000800880c000122805181001885150d302003280501c60400650c1018c08008aa2864981001050081230200212a22026040032505048c08000018a041018000043080203000002000c40000000d400880c000010284101001885050d302
  | 23 => 0x628184060043440028c080064a908698100000434c5203001a8828146040051016404c080064a0220181001193140a3020021a20024604000014931480c008c98220181001091000a30200000002022080043402018c08008699203181001193141230200192a22026040046081200c080080a1201181000d44040a3020019284a026040046141324c0800a6a88809810010905901302002120100c60400001092148100064a12031810000042500204001928a18a60600460c9018c08008aa884098100000214c8204
  | 24 => 0x21020400000004004100000000428820000000806202000000001c2080043402028c080064a1a0518100145501093020022a0b19260400520c5434c0c00808820718100000514c8204002322081c6040046085008c08008680409181000194500a3020021a648246040010016404c0800a0a28429820018143402302002284a0046040063501324c080086a8084981001090080a3020031080804604002050d200c0800c022a4298100119504c9302002304080c6040000109100808008c90a0718100000324c8204
  | 25 => 0xa2a0240400000d520080800002280110100000434062020000000212206000010500880800002020710100000325052020000080824404000000000841000002888090100000000c5103000000101c40400000d521480800000000108180000434122020000064804404000014131480c00000000908180000154022020000080a00408000000042441000000008688200000000c0103000006080c404000000030440c0000282829010000000012104000000021a206000000002840c000000042081000000000a104
  | 26 => 0x40880404000010103880c000019203101000000000810300000808144040000140414808000000c07101000002040e202000008a192408000008104880800000004008100000000c91040000062982406000000020440c000021a051010000051081202000008a900408000010110480800002026090100000058c9202000004281c40400000c100880c000002c409010000021402202000006a01440400000c921480800002280710180000400402020000080824406000010d1008080000000800818000000101103
  | 27 => 0x809024040000115304808000018a01101000004000e202000006498a4040000109028808000022a401010000045485202000006481c40600000c1028808000000040882000004340220200000608244040000105304808000021a6490100000204802040000086a0a404000000030441000000aa40102000004050020200000a21824040000145324808000022a40901000000008010300000002182060000000048408000022805101000002040a20200000648244060000101100808000022a629010000000006102
  | 28 => 0x2001c4040000085028808000020a4090100000304402020000084004408000008101880800000008408200000000c91030000062a1240600000d520081000001000910200000424022030000082a024040000000424408000010a09101000003140a202000008080c4040000040008808000019220101000004000a202000000001a20600001010088080000000408810000032501202000004a0244080000081008808000029282901000000500620200000649024040000105038808000000040882800001040e202
  | 29 => 0x208244040000101214808000002807101800000501220300000868244080000101008810000018a809018000040402203000008a10240400000d5104808000022a2090100000535012020000060804408000010930480800002000710180000058c12020000062824404000014943480800002024010180000304022020000064982404000011531480c000012801102000004140a202000000a01440400001404348080000028051020000041412202000006aa004040000095400808000018a40901800000000a102
  | 30 => 0x86804408000010d324810000028a869010000025441202000008098a4040000016214808000021007102000004340e2030000060814406000010921480800001aa4090100000414c920200000868244060000081008810000000064881000003150020300000a4a024040000101324808000021a051018000000085102000008a0044060000141324808000002c62901000005050d202000008690240400000c9400808000021a80901000001040a202000006299240600000c900880c000021240901000004340a204
  | 31 => 0x2002040000000100408000018240101800002000e204000000001220600000140488100000202051018000000002102000004081c4060000000038408000021a0110180000424c52020000040824406000010903880c000021209101800004348020300000a42024040000000430410000000006081800004500a2040000084992404000010d104808000018207101800005350520200000608244060000109104808000021a4010100000500c9204000000019020800000c9104808000010a869020000043485202
  | 32 => 0x41440800000004008200000000c110200000000822040000000314408000000080881000000010d102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x800
  | 4, 0 => 0xc0160280000901001c0000600a01001802
  | 5, 0 => 0x4c0181482804e0981281504808c1102104007c0f01d03806c0d01903005c0b01502804c0901102003c0700d
  | 5, 1 => 0x4c0001e83c0640ec1d0370340e41c03706c004070350680701980e0120601903101c0c01782e05a0b01582a
  | 5, 2 => 0x1c0382301908a1100f80e0860a00704204e064108250821000700e02805c0703f0300c00703e0740381b837
  | 5, 3 => 0x1c038070560901542a053028148288500440b81680e09e1381d01709a1302584a092120180470740d01b826
  | 5, 4 => 0x1e128260190c8064318540c41841f04802e1800e0200be05c1805e0ba0382e00a01e16c0b8150b41642c057
  | 5, 5 => 0xe21c0378170dc16c3680e02e1b02b82d0201ac3180e03c1102506a0d21480806805a19c300180cc0c009065
  | 5, 6 => 0xfc1f41e8200f819c1887b0a60380b81b0f40c43c8780ee0983b04f0ea1d01100e0ac0583981201c0383901b
  | 5, 7 => 0xee06c2780e0200384381f05c0603208610a18c0400e0661b00808406020c0708201c2041f01c06a2000e07f
  | 5, 8 => 0x124038488820740dc0709001c0382380e0a82003f88f0602384688c02a22c4508901c0603a0880e41981a054
  | 5, 9 => 0x6a0380709c13617c0d89a1320b8000671301904b8850362580c02212a118108220642503601812609c1a00e
  | 5, 10 => 0x1e0382502d1500384888e11a1c85380e14c19c5288d020090520a3144284170a013e17c4f01f1122744400e
  | 5, 11 => 0x1402301c0b31640d4390b10be0885803715e2401d0ae15a0dc078ac01c0384a06c1560b4480aa1242a41b818
  | 5, 12 => 0x401d82c0be028064560bd01c0385e0b517618c1f03a1740540b8b91702dc318b612e0540806301e2d4100b4
  | 5, 13 => 0x1c1d43a0c70ec0b86300e114314070c40ea0f80c0c31840e4608c00602fc0708e02e06c3a09701c23c0c863
  | 5, 14 => 0x32038668300ea3306300d0320604485c04432c6501c01c2b4358190da3244c0771201d8488c805c18c378af
  | 5, 15 => 0x70348688170a81ac6804619e2144485b0962446700e18c0b81103018a0f81301705a0e86103911a26c2404c
  | 5, 16 => 0x640b86c84c18e3600708605a318450d70940b8430d614c1144c8d51561d86a03307403807837056088250d3
  | 5, 17 => 0x1c01cc190461be3781689301e0740e01b0940b46e8dc0ce1282585201c0fc6d8940be06c1b8180320386d00e
  | 5, 18 => 0x8060238810083940c0761c824c3007f024340718e203e2283a80e0323841881914c1b44c8171360a052072
  | 5, 19 => 0x1d6380110731d403c748e80320382402d0ec1d80700e0441701308d12239c3a81b0603980807502e0683585f
  | 5, 20 => 0x1361a86c876
  | 6, 0 => 0xf23e40d0631f0040770a704c2707b8f61e2068390f51e83cc1f89c1e43c41300e03429c780ef1dc3b476098
  | 6, 1 => 0x212420839061cc06c829040aa0580d0cf2064088081b0ac324800ff03206c0b05c1f83f87e81a1143f07d8fa
  | 6, 2 => 0x2364688611923045c8b0020ec4543004a03c450899121384100c89c2220480d11021e4387a10d0f84308590a
  | 6, 3 => 0x25a4b04e10c0b04ac8d92a1384a49412724c494920192464884e1212184808391f23c2708a10c1e829c8e91c
  | 6, 4 => 0x344f49e06f276410989042742b89c81b0604e09b9361384d40d85c14e4149a0912664c8989300344bc9702d
  | 6, 5 => 0x960dca694c0361bc7614b294524a414728c504a294428629c07142282500770cf27e4f8071041e441083907
  | 6, 6 => 0x1ea56cad018036410539372b25600710420e4780d1572ac554838172a8410379532a418c1d151206540a794e
  | 6, 7 => 0x1e25a80b0f42d25a0b386d2884dc4e1661365948c1072c858c83962118584b009c2be578ae86d13857082937
  | 6, 8 => 0xa803cbb1752e818c9b9442e6038b91712e0058b78542a85b8a69441e25107983824e1bc9b96d0e4150b616b
  | 6, 9 => 0x2146181718520a610aa1002c060cc10f12ec604829802fe5f87b97d14e1d8be17b2f406cbc8fd2f05dc8000e
  | 6, 10 => 0x1ee3c81618431e46c5e11d31c06c8206f01c628c698c31462cc501b3126200d105208450821870de270aa016
  | 6, 11 => 0x2cc668ab19914e18ccc11403465ca8991288658c899526a0500d80e32833cc989126e410c91913204dc91947
  | 6, 12 => 0x2d8038d40cf03669c881a634a41cd21a3344578d09252884d4959040441bc9897934029ccf99e33a670cd820
  | 6, 13 => 0x363d0d689c308554799193586449d9ab19e6a89185c352408828722760409a01813807c8b17924e52c95931
  | 6, 14 => 0xf80e8998672284e41b9b32f66c8539b120a5a06990426e4b0d80cf28219c7a9541386bcc890535c6807a937
  | 6, 15 => 0xde6ecdd0ff2844fc8600e37252cdc1b736c19c8c11d2086d41a144036414a799101e4e8da1102205f80b100
  | 6, 16 => 0xe47184e09c38a510e20a33861bce101b14406ca91c113e384e012b21a4b4df8ee37c06c9b9051b26f4de010
  | 6, 17 => 0x2260582e01b27e5882e1cb39406c8614119e4700c9c803629c6781b34056c958551e8724e401b25a620201c7
  | 6, 18 => 0x3ae610b69d6090754968163a8180e991a29a0c0819043a40388b1d101c048e8107138410e794139c734e600e
  | 6, 19 => 0x2c2a8071df33418c8210a01e450a2114034238ef07423c774241892087709393c23676c0c9da288764ec01b
  | 6, 20 => 0x30a1d8b706f27e068f21e325a46c9e19f2dc684f100d218410f081928c06c0b01933e270cd9762187801415e
  | 6, 21 => 0x3d67a8cd1e91f04c40b1180de7a04e1062006240d0f43ce7984717c03406c969bd034404188dd3ca0387d140
  | 6, 22 => 0x3e47c4f80f70344100d00e22846cf79c21e83f84090405c7b8f69890da6109b96820a33c7b9ec2543e00b185
  | 6, 23 => 0x168510fb9f60327d48e0163000589e00b32c270fa01a01a414791001664140d1ba2160388201630e058f9904
  | 6, 24 => 0x361bcaa82201c554a59310ec4bcfd91b1227e8c409c3ba4a0fc95e248058ce075208410fc10420e14c7a902
  | 6, 25 => 0x342700d86f40a50c8f12a2185090213f406038ec019404805000482887fcc89103fc3d4fe9fc01e0889d016
  | 6, 26 => 0x3fc8241d1073ac3dd0410420e0dc8a15427206cac9321382e9039d82c21700c91b3fe0387a2060b86cca69dc
  | 6, 27 => 0x20a1209615f41a29cc21d601c4acb701914e3d882154218830ee1c939629d058fc03e411050f4346410821d2
  | 6, 28 => 0x2823d43789c2203c45f12b02a3dc0b1002082704f9540c68485e81b25677037907036038af90442284107a0e
  | 6, 29 => 0x438064fa90433486c8209c14e8680b9520901bd0c9054300390b8f223a53878a161e84110a9db3b40390a213
  | 6, 30 => 0x4484110e84a446834cf222068199108a74401d90f86f0de06c0d21e2104901809122c0690e9002fc7f08600e
  | 6, 31 => 0x1ec33c61a2902c0b4cfa283341bc891bf3b406c88105228440c4a2744c300c510017e1c837985034894c2927
  | 6, 32 => 0x2208b91690f26e7243790c32a52c87a2c3f28511597a14e129151770de4ec0c13119e72c0d81b0de06c3796e
  | 6, 33 => 0x46648cf91664648b8539443d48c47a2302684ec8b1373fc7f00d82d2483c51797b2285507a16001c2444e1d0
  | 6, 34 => 0x3fc06c0d1ab46e3e8822362288d4181004681d8ae169218410828913fc068ad0f240606c8a01b24e7780d92f
  | 6, 35 => 0xec0691f81612246c1ba3e2088f4fd9690348f0881bb47606d1d17d3326f51c81614e270d42383520388609c
  | 6, 36 => 0x23c6048118a2aa6cc37a4402c1d8fe81b12206d2195929e9092097b44252caa9912080b4ba9544804103e1c3
  | 6, 37 => 0xea5848610c3140640109119641065221064920df94c06c33d2381a48c1d0790f519e41cb902e03627122991
  | 6, 38 => 0x19e92d250722b4410ec0f3348478e3166492430679022fe7b47e1c40ea41c8a1bb20a3d00d09c31486c07091
  | 6, 39 => 0x344302e01b3343c91ea5049e9388a10c0369348223e23833c888163e64509790532687ce485c4985704e128
  | 6, 40 => 0x3683f01114438606d1690f034954eea543b694ced19126e068f715402c4012901b33e831289233227740c81a
  | 6, 41 => 0x3020381118a4b4058c88cf2fa4b4d992d218068821042080601112b4b29600b1072a895c8206c21a8b12b072
  | 6, 42 => 0x3148d00d09c2904149916835046d2f01a23c794860a720805c3925d4b803903a374b658ca213f13017008177
  | 6, 43 => 0x948e47a01902c13c0812c4c48e04e24c0908a8a480e27698431a60262110cd19a20897c0da443ce06cf3107
  | 6, 44 => 0x4d23507a90405a1d93401a12233c8d81b17e41cf680e0364b5339070b899932a140de9907a0cf03698c7e1eb
  | 6, 45 => 0x2a89bd2315e19e0693700f4588d0d481e1129b40d9cb2c806d3626b0449a8c21fc19e7cc7710f47c29c0d184
  | 6, 46 => 0x4e406cee17919e33cff8f12227e13896e204400299fe2004308201a032864419184e05e400171218410a626d
  | 6, 47 => 0x4a09dc0d8f114e9d8bd8193509d44e06f3b8360b114d2207ec7910011a4013a1114629cc7995b3f07607f0d8
  | 6, 48 => 0x4f806c8390219e4140706f0326213d9fc12206c2405d3407b93d27925662d288cf1e87f4bf81b4f04507a182
  | 6, 49 => 0x33e46c538263144141019d2083f00ca8024a8fc8214b20a7493f9354fc9f40710d3a84e51093b0343c40f03a
  | 6, 50 => 0x50c038820cb50a329420152620d94181b05e1d9079dc0bc2700d904036a080d864288a048f1004da4107a0cf
  | 6, 51 => 0x2ce4dc8814d0640dc82a89036a20169910346701901a2ee120aa9611e284c2e21d320668b69042a86a14389f
  | 6, 52 => 0x51c2712890c30a0688601720e5114681a02ca302f9072883d00d11032267145a8a3388650b82e1e23d40d8cf
  | 6, 53 => 0x2243bcd49540ea06d49a542cc5c40ca6e0b84dc8602e29c19cc18a752441433291312551481bb35027147984
  | 6, 54 => 0x41845c0d9145308a8070750303dcd99be01e671281371e4a5cff0762dc9b86789c0eaa58ce074206a554a01b
  | 6, 55 => 0x2c44fc0ca9d2004dc8214d036a70cf1145365014d01a5326746790403606c2e01b138550ee01b2080691886f
  | 6, 56 => 0x1cca884680e06ea8482aa04687606791514e1b00d1033fea7ccd0302c84dc221142089a94f1423f84ecbd1ea
  | 6, 57 => 0x347d40d90519e0b956104314aacc914b55439d548f420eaa1538224f2a9952aa4276610e5a2119ea8c1d1c1
  | 6, 58 => 0x34096c0d12a55e3d51b8f41e4ab89ba4c0de06cac28109489c1d0a71ee0dc0b8cf282ab52492b0344dd2e00e
  | 6, 59 => 0x254038820f4246acc7a8e956441083ab1208ac00d90222c5b48792d26e5540d10525a4ec8215d4ba4c44e182
  | 6, 60 => 0x4cae95c86f5702700b22c28233c82ab7324ad95aa7e3764f82e21d14e06c678160b82700d0160365115a035
  | 6, 61 => 0x57a3780da4119e3c80c2240206442eabc02c06c8206f0e40647b9f33684955d87a000a748d90443a06c5380e
  | 6, 62 => 0x38433c2e2c14deb013f18903449c0d8190fa0689192357e04cfc1254060640b0cf57c6148b01f3323d444817
  | 6, 63 => 0x2e7f8cd1822e00388a0b11ec06d4d89c2d238d1a02011a058d005e384b0c1001f5846740d81a03241053975
  | 6, 64 => 0x138b1437a5d02c0391fa5c19e0556201b23c96c8383a2a2950829281e84147701505c41c881244f633c880f6
  | 6, 65 => 0x36270821040904acdf13c220b254bac837441c488ed2d090d6395e060b184e10420a430678cf0365108212f
  | 6, 66 => 0x2224b47f1042ba5e40b28259c2445f94419e171668fe2225609dacc20e990162cb1e89b93194f45cb280d993
  | 6, 67 => 0xb8550a201b02c000aea6a2580c92817d2088349681b01a9a4bd9025a032967a9e064560a20cf19e5111a00e
  | 6, 68 => 0x1385116a0632085500d90413805969a4b43252c072d24220c80b1ed01e1bc7f81a24e41d16a5130240968964
  | 6, 69 => 0x7453d2603714e05c9894421823c98876034430678910367248012d0be1509b86f1f819cc50f45aa17c8816e
  | 6, 70 => 0x278b681e1042fe3fc6798230e4609c80b20a510fe1085b20647314b2c241d6c26d3de4316bad625ea787a288
  | 6, 71 => 0x3084a41705c5324804e15c0606f8c8adc060550ad2974f2b043795c57e408ad04a57c41489adb54a6448209c
  | 6, 72 => 0x302478f71103200648f89c02e5117115524aa007b14d3966a03790a5c229d3f1035c00656f9610908dd6f2dd
  | 6, 73 => 0x200529731485ca270c92795c85dc8292f196a100d01619e4400d8f1034b8d538f1082244200a7036a087a924
  | 6, 74 => 0x30e564b090502c8dc0d8260364113724b26a1204a96629a7f8678cf298a24aa0191d8061740cf01cb9ce5aa4
  | 6, 75 => 0x3027507a2542185e40d86729c410828cf20a4147897b0905b89219e03406c8f12f35066837ae920a0c146991
  | 6, 76 => 0x5da430168763405e48299a2e4bb0b82eb3de450b783a2e233cc40631ec0dc3795403412407141288ba80d293
  | 6, 77 => 0x14e5d82e2f13381400d8485e04ac8b89c11a3c00d9cb22e510181b426a6f8c50cf2a441c800a7478a5d77aee
  | 6, 78 => 0x2180809581a3a47717a0762b0155732a020e944ae0722045688d92c53c8344e19c354599798cf3fa3c8c0af2
  | 6, 79 => 0x340688581b02a5548381a2f44c48101b348064a20163b81288516e03629c9baf526ea908295d28e0b0b3019
  | 6, 80 => 0x1de41c942e414e0b4b890502a5804e0630ec5987a9372142717c1001ee5597b9414b80808001519e6497b151
  | 6, 81 => 0x3fc6a40b93a0daac4cc9e62366245714020a7b80d2f92961bc9d89c19e4d4d981a308b68a881714e4108401a
  | 6, 82 => 0x362a315c24925833c311b32b41517e966384184828540367497e1375f6594071042184108c93719ebe8822b1
  | 6, 83 => 0x20a9b882b023b817c823014483d48110c20a92d80183280548be9750de4e16793c5fe930e197e2d24cd7f15c
  | 6, 84 => 0x2201bc0b8fc5de270181355d87011501b03680c889dc0360698218b20a3648288c606060391fe1e841cb080e
  | 6, 85 => 0xdec30319542b206d8595b614068aa15e45a46d8481914e06c0c1070de1018430720ac180b12a23e47982848
  | 6, 86 => 0x2ba5c867945218564b696f3aac483795847ac458800e376c3c7f95114e271871040de589869043662604e193
  | 6, 87 => 0x5962f0d02ca19e1b8de872034540cd10531446c87ac921870c6791b228c54381ba628584679045c42718980e
  | 6, 88 => 0xce66c829063deb3c3381a03606c9689c20a174ce8f420a068861843ac06d8bacb20e72082b162083dc820a7
  | 6, 89 => 0x11c33c2e104294c688209c228c649612d30e29d8c1ee20a6117c9d6
  | 7, 0 => 0x341708d99237ac90ec15d14ec09919ff644440cd321640c751f18a63e0698f0f663a4b4aeaa50de48d8e31b
  | 7, 1 => 0x4689319701a65acb19501b036cacaa32a034ca80d15c02cc780d3296445058f32864e41437b2064c55192b1f
  | 7, 2 => 0x6681bd99b2f0324b54e81b13846c379fc0346119931f23a4e4cfb316580695281a44605882330236cbd9206f
  | 7, 3 => 0x6724315a173034ce00d1bb66ec6cc8b3623a1bc96a2e0b81200d01a1ec440be81723a06cc801b308c90b9b35
  | 7, 4 => 0xded04cf9182dcc74ddb1f682d019f8f667cc908d86f67a5508db3c036ced9a0f633e0586791d0364319d168
  | 7, 5 => 0xde6f4ba9446846e8aa1006481d88806f690cb00d01b68ed191615e68a611a2250034bcd901840de511a1b42
  | 7, 6 => 0x6a8d4da911b034d45a8110640cac0d06f0de069441e069ed380db4d698d2d9db4a6929d8bd329230ca5979d8
  | 7, 7 => 0x27667c0c9cb26ead18eb24640c89a3b59034d6037b2d036d503793b6ae1bdab3552bc72d9b3542c20643785c
  | 7, 8 => 0x6662703b13b20e06c2e15c3962448f1882dc5680d3546b633cb735a37a3cd9335463aa74880f20908ac0d191
  | 7, 9 => 0x2b45847db60340c75af8f92780640b1bd3b01bdaf09c3b04dc0d31b036c71911f266cc81ae81b6b8058de91b
  | 7, 10 => 0x6520699ab410de0680d1dc0361bca58fb666431ad01b1f24e40db593dc64c0d3622b85844895e036cd1b0b1e
  | 7, 11 => 0x6d0d9caeb661da0680db2266c69598999138d94dd15e6a8c800d32d0de4343786f6c841c379316c63c40db5a
  | 7, 12 => 0x2b8c9837a342b45b92906f2b8db0240f13221d80d1730367608d89163acc5b5b6a2ba7fdaa0191ec06c37b69
  | 7, 13 => 0x2144b59015a63c5718e9bd3b0cb43795a3fe6a1b83220dec9db7b2d1e2cd837b311e8681aa2376dcdb40d93b
  | 7, 14 => 0x66a06d2806f19e6448006f65add8a4b756e806db99d869e5cdb306f0b855cae86f6e47bdb895c3fe06c0d32d
  | 7, 15 => 0x23e400b481a060510a2128200cf8aa173248de99606f6f25cc37a516e8058881446e2cb088378034da4b9b77
  | 7, 16 => 0xde069b137e0de41c7690c3b04303791b0ec068b7144122cf5bc18437adf45395425edf1a010c37a5f1bd876
  | 7, 17 => 0xdedd9ad379702d54cfb736f21bcb3380662948d512a20e5e9bf86f0ded308b12d69a33cc433003606d9f354
  | 7, 18 => 0x280e29c4b1d14ec789b90a220e218f9f2636d5037b872004f1c3336138c90379734a6e15c23836a849dc1173
  | 7, 19 => 0x2a86580db8c688a29a893765a06cb731d0364a87897d334069961b320806c3786f63acd83781a036d50a6b8b
  | 7, 20 => 0x67c1bcd9872036584acb1c20ae388d95c034d75c69b3034da03790567640caf38c636cf80d01b220170d981a
  | 7, 21 => 0x3448d9a110036410b0b79314cb47b01a5e6d743924c0ec571a886f4966788b331034069b106f2b4c7990328
  | 7, 22 => 0x220de40d10c2dce4c0d10f036e48de9100364dc9e06f0dee44881a7650da08832b220551c832471e0689b86f
  | 7, 23 => 0x2a4440b995d652c900d92a6a80686786f220851cbb2572ce54ae355662d30378f119ed6d0a06f21ee508db44
  | 7, 24 => 0xe47f0de8f623646c37b9a65ae64ec01a0346f4fe01b730dd4b4161428c9c7b3335b64400d9100c606c0d06f
  | 7, 25 => 0x288cb59b373138058fe35d20ecb079364218c81aa1a866cdb1ce81a032e7087b54736068af016680550b981a
  | 7, 26 => 0x19e4dc8d9ff674068d2b4c214ce0879bd308cf8ae94463ae811f06f73ee2917af3648c75cf23e036c700d388
  | 7, 27 => 0x6d2c980d1572e65cdaa1bd33e4580d01b638c7483b5d6401bd9a86f03606dc93a271ce84b981b090761c69d8
  | 7, 28 => 0xdec08850486acd509d86f65ee11aa399746068941bd6fe4dccf86f6464909396021e1bc3911013848da386f
  | 7, 29 => 0x138058bdb680346499a1160de4100d388034584b9b24034069bb37966c06cac81a6624bc0dba420e3d878b68
  | 7, 30 => 0xde1bc0db9868060437927036069d336b70857091b546aa42898ba52180680d95a034cb0be81a71443d4836c
  | 7, 31 => 0x74ec7483b1d0361bc881372bccd9c71070dec6c7aa6f66c1d9aa3346d4429aa09163a610de8f63081bd98954
  | 7, 32 => 0x34ea9d492d036d41d406f2b8cc8cf92d6726ecad11b6568d0cf8f463cdb8c80fb63a2708531e0de4c5a1379
  | 7, 33 => 0x34cd83791002c46d9c3ab4a6d519015d036cc4deb240362718d90f218170883626ba569a62515106f596b84
  | 7, 34 => 0x5ec911d71bd1e806c8831e4a4ccc0d9c203406d480f263667c0db1d1e2eb48801a64ce30fab1e2dc06d9d3ac
  | 7, 35 => 0x2ccdcc4890425aa21a63af6a8de9a581b6925512bb2c2ccd71c895765e3d49686f0de5100d32c0de598de8f1
  | 7, 36 => 0x3fe06da0bb173e18d50940760e649693d0c606c87b416acc74ec01a218d68af3980348d00db2d636d7ca6b4c
  | 7, 37 => 0x1f64580d375510a980d31f510170ad06f640dd07cb7c29aca9aa0f36b6170b4b8e0341bd9001b766e340dbb2
  | 7, 38 => 0x34c743799b138a75c681a220cc49381b3081bd9a104036578e590347c610af3a00de41d9da3e6ccc78ae331
  | 7, 39 => 0x67c6f5da376034c99c815c1fccd8ae1370360580b2663dcd65d415a034e79b695a6a843c37b1d6c241d9a320
  | 7, 40 => 0x66cc7031907292435b3b71036c0837baf2ba429db364208551c1370648d698e8cf0366f59786f648ed49b973
  | 7, 41 => 0x347608635219ec880db6b1383d88d90466c7fdaa10522006c8031d30876124b3d0341bcd29846448b9ba105
  | 7, 42 => 0x46e41c37b222bc9e52601a714ed48292863a33ddbb881e21bc9206f034665c732a650b6d2481a034d752638d
  | 7, 43 => 0x6d0610379ff68ebccdeb9c37a7fcde81a2142709ba4c68e6a088354034068379bd25ec6db435563692579954
  | 7, 44 => 0x7744dda09876cecd00d14120acf0a91106488fc378f5772c809bb75288a35c03393b0c7598b1e3b0e049bbb8
  | 7, 45 => 0x63ed5191b860de510aa22c236cf88233d034e0ca210c2183c4aa06f486069163315b6d75c81bb26eccddda34
  | 7, 46 => 0x19e41d1632c0e45edc0168308de9900630b81bddeb2a69c568a23bc66c8b14eb4468206c0d8f10de058dd279
  | 7, 47 => 0x70006c37b2a236d319f3bf0346659f3361e6bccaa181322e9d99b2f37ad098d81a6b0ccd99bbe2fac740b016
  | 7, 48 => 0x672551e015d23606d3781a236d499201a314cbd5a37c4a644113b4c034e8cdd3a4034cb1bcb242e65cdd0191
  | 7, 49 => 0x2c6407cb963fec91e1b3134e535c605c19e06cd001a6a833de106f6d0e7cde81637ad988f1a0782068b9944
  | 7, 50 => 0x63c5698db4c6d04e5acb4e0de0680db44036771d3b2c0b81719a01b71e6800d0fb37a069b614b3101bcde984
  | 7, 51 => 0x1dad00883b6750401e291026e06c0db5a768d6876bc46f44299790c19e550d99bd1e4270ae110658c818d81a
  | 7, 52 => 0x345a5b58ed668cc4a0bab1fc1bd481546887718f16e64844037b3102c0687d3206b24000d31f6dc4400db9f
  | 7, 53 => 0x2c2cb40d320652571c21526d006c0da886ca3e8b0b340de3f8c211e2a8069ccb2222233c8db3137a1bdd60fe
  | 7, 54 => 0x24ef184e25014ed74ad27f4a2c8091b9e19e41de3b2d442c884e3c626e5100d2501fc440989160ded3cc8bae
  | 7, 55 => 0xdecb12816668e1bc0b32d30ada097b5923606c4e39c37a944b43650346280d2506686f49b93765a3d037910
  | 7, 56 => 0x262cf00d32445c1bcaeb6e0ded3c2e1840de9448806f792625948f5220069e435a33e411ba0f163c1bd28b71
  | 7, 57 => 0x1e644037bbe0347600d01a0340680db2c2b4cd43781a6d8b6db631e730cc00d81b034a75ccaf322006d8fbca
  | 7, 58 => 0x6a806597b84668069cc31e2785240d3403fe5019686f220ccd9e90a2a8d508d91068ee449e06f034b6daa173
  | 7, 59 => 0x34d500b06f2880680d33120850081b1e0dec8c8181a2c20689e0f1034d55d0382334cec969733026200db6c
  | 7, 60 => 0x3fec7081bcc6f2ccdaeb23568c8837b1d034d45c201b69067c0d06f69618c67b466a062979b3420629c0d3cb
  | 7, 61 => 0x66ce9d8db28236d503781a63606c8f0190de4dc0d01a21a1bcaa322730ca1931730345cdc7b2f6480699fb31
  | 7, 62 => 0xdee34b738d0346700c9870364140d01a6507c998b3703218c4e31d6d4e3991b59650c8dc6b1b79a0680db79
  | 7, 63 => 0x756e8cc2b23734c708281b2ba17037bb06b2611ae81b6c41bc9c81a02cc888e90c45ce38539056ea121a2334
  | 7, 64 => 0x638410cc81b3b04dd9f3346ba584838480ec760c49ff0de4dc0db362dcbcc7b1730ded51988f67581bd29154
  | 7, 65 => 0x794d65c7adb788e7085391646f240d36e032550793290decb5d006f0342718f14163ec800db344a41bc37b1d
  | 7, 66 => 0xb841dd80f62200680d95a6385740cb5d6824408806f02c069adb5f0dec6dd006f6dc4008201a2c255037b1f
  | 7, 67 => 0x29a41ca686f0de06c0d0fa032b108835479cce9c701a6881bc0d1c82dcce0deb8d1e492c863750de0680bb2d
  | 7, 68 => 0x2c2c740d06f0b84400db491385743792d660de8b737966cc919223e02cd51c296e6a44dcae86f48a67c0d31d
  | 7, 69 => 0x340684885c0345a1d231b0de4c43781a6b405837b6d6ecd95cf01b3b043db3110648e3837bbf71a46c96973
  | 7, 70 => 0x37a06c0d144122068aeb2f09050437b1e45c524b99926585cc37b2063a67db3b2c0347fc0cbaf308121b8173
  | 7, 71 => 0x248e200d23720e5840db5465e5799501a0341d8a91ba37a244a0b3414e3d98111b6ca058af06f2201d8c9288
  | 7, 72 => 0x1381bcde91e2b44bdac31b138535bcb1d648505a381b2bcf45a8bd00364a1c53b5218f3d90107468410deb3c
  | 7, 73 => 0x4dad51bcb46310ea00d8f526ed6dc0b266d86f483b1b34ecb498b5a77ece4b481b2b84298d9002b8568cfb65
  | 7, 74 => 0x5b405878b220de579d6016034069c216e6ce3c5be9dc5b61bdaebab220551e99c27a4dedc8234690400ae288
  | 7, 75 => 0x2eefc3b1dc65acb4ff8482dcc7c488f60b81bcddb1c7a8e19c6b66230a75acb246ba431c181a73eb6ce1154
  | 7, 76 => 0x640cbc0d9543b85508606f2fa06c0d95c65a5c488324034d583795c658d9cbd95c0de5680d01a384d68ad048
  | 7, 77 => 0x6483cdeb17303406c678f1788d6deab793b01bca23bf7907fc0d01a2e6068801445bc6040d30251a1719031d
  | 7, 78 => 0x2205743781a7b05519796e65edd5c0b37034760c21bd638f5cc509c0de3c5ad954658d740d34c236069d186f
  | 7, 79 => 0x3433de20f32e61d8d9ad4636df496b1d034069bdbc537a56837b200de7d5c0b360346f42e0f679cb6c0d354
  | 7, 80 => 0x34d30489bb340d640d144138db43901a0de06d8d90f0de761a7b1b6c87600d9d85107fdecb9972cf3cff990
  | 7, 81 => 0x2cce080d91b7b6440a201a6b45118f81a644f108510d0def680d86f22c5707d81667c0699cb2063e058ad0f9
  | 7, 82 => 0x4f2d30aeb5b3349e59501a5b6ea00d90f3dce7c801442e649dc63201ec575db3dc5200691690024618caa392
  | 7, 83 => 0x2ef81ef81b456551c711b034f7886b5a20e06dad01b20e0688d81a6d267d8e9057ba4315a31d5207604e105
  | 7, 84 => 0x6f23fc853c620e431a01373dee34c390519e4dd99b687c21bd9f3cf3decec8db3267c5a0deb7a0de4c480368
  | 7, 85 => 0x3de43c4e3303108dc8810703441db415c0b8ce59217330e06c0cb2f0ec411b09052b46943906f248e499001a
  | 7, 86 => 0x7c66119ab407c43e48790a53a6118f17d138bcccf89c30ee059535402c414f91a8220d6c3781a2dc645b281a
  | 7, 87 => 0x69c441aa15e23aa740db22308b099d31b794d099e01a63655037848214e899c3242a843d4401a5e63ed91b29
  | 7, 88 => 0x67a6f4ae05c0e4d1c0d3441385b83795a7c8cb58eb5163a4dd188912b406db0b3c034dbcaa01a320069c6937
  | 7, 89 => 0x720069f337e19ee098d81a63ae91aa354214a21f2b516881c8379006401bd9b3410de5edbc01903446daa01a
  | 7, 90 => 0x20e568e5b9a78ae600d3507225000d38c64c06c0d9bd6764f1959076aa4413b01a0360640d9732c21bcaf01b
  | 7, 91 => 0x3fefa08f1bd510d319201a636271cc91b0367fc0d81b71ecccabb2c56852c3795c2bccc5f39c22a8db09d863
  | 7, 92 => 0x75e5040d35a73e06996b317444a1ed81a03449179b5c6c45059794427c8b4823a73b04b5d3b246406f47915d
  | 7, 93 => 0x6d83d18e90f27243082b2f0348dca919f0e4d108781665433d9896e29a4019125266829c97b4c0de1bc83ba8
  | 7, 94 => 0x19e72cd438473cc79cfb1e332e808c1316620689381a2a48dde886f034cd0aa32d25a48d961840de29ca0b34
  | 7, 95 => 0x36c783781a6402459034419e1bdb4166138fa8b73752bccf98f961220761e53e92a4c75811ff25acd1b7137
  | 7, 96 => 0x54a3d498bdc698cbc48adb122ca00db2064806de4816666599bab7403606994b3e732c81b8a490ec52dbab67
  | 7, 97 => 0x66e1bc0b0910de5e837b9f0b8cf42e3356525cc0d86f2bae103181b308069c69612ba584a23682cc06d6db24
  | 7, 98 => 0x341bc31b1b2206ecc206f036e3d9f36e6524316db7a19e5ccbd3246f2d1c37973672068b40762366948501b
  | 7, 99 => 0x200cf9f5b4c63e400dd09c2364299201b0de8d04e01a68e5c5bd01a3085758e954034bcc4e17a0de1bda1107
  | 7, 100 => 0x68e1bcaf358034c740d35433e1bde8b476406680d90463ad51b633023606c0d34e036e4dd005c034068da1bd
  | 7, 101 => 0x6f2aa99986f034cd4a2320034069f632222053437b8a3101bcc201a036441c40f12e61bc9517363618c96baf
  | 7, 102 => 0x21efbcaa1842360599001b2e676198b990344dc9401a71e611a611b0de7c88606f03441d98bee208535a93ed
  | 7, 103 => 0x6d0d4482b3737a3e5b132403451037b3371cca5911736a86cdab379648e35b415463cfa037b5168e27082378
  | 7, 104 => 0x690535cf86f37a068a234637a669f811b37a069c20f36624100d10525a6a92981a03406d9201a2967707db55
  | 7, 105 => 0x6628b00d32c0de1bdb51bd21e1bc7b1070c61bd2915432244088105658de40d14d034de5aa0a70dee41b8b34
  | 7, 106 => 0x340580d3334281719301a288270beb3102cdf99a31d6be069c716e2201bc4e32f37a069c692465a1bdb401b
  | 7, 107 => 0x63eea1eab556e806886b364ecd640db5b69edc58f01a640d51f886f220db0a23646406cd92334668c9c37b2a
  | 7, 108 => 0x70806883b40034cc48623e036c7037b2a2e633d9235d65870dcf8a76c406ccfb6c3f8c74c825063a0699036e
  | 7, 109 => 0x350430c20f06fadf0bd9733b055cb8b7b27606cff81a46ece88810a39029cb4b2133ece0f71bd2360698fb67
  | 7, 110 => 0x644a419212520e4409b89c034069ccb24676d700d81a3e4bcdd0100036db5be3412a806c0d378322720b981a
  | 7, 111 => 0x748401f9b676a2c888b36e7b469c0d3f21381bc0d8f10de7448db5a654dc1c997366ed9c0d01a39043c0d12d
  | 7, 112 => 0x2e6441b6927658d847b1bd2464f08dbdc66c5a59b1840346f5dab8403406c0d8f164051037b546a8171ad149
  | 7, 113 => 0x6ea6f4cd3667e86f4943316ca5798eb92668e28e881624843df13882360680d31b65e1bda231d6cec759881b
  | 7, 114 => 0x2c2cb59986f64040c8515c636cf88835466641df7931678bcda3bf5648510de92f66806d1f01a65e0698e01b
  | 7, 115 => 0x34cbdc781a6a8e0d9791065e3cc0d12863a9414eb426b6f889232c45c069da1bd2142700d3207eccd87a816
  | 7, 116 => 0x3b8de44e3d52300699681b63a67da581b7f09d80d86f2961bc0d1a725ec6c8c3a8034cd04e3367eee192896e
  | 7, 117 => 0x2305f40b3fc288ccdfdbc66a8069a601b0b85ed9232d7f4c900d10a648068deb9925ac91fc81a1e86f5f131e
  | 7, 118 => 0x662e7dc69540344f86792a1e6da199b8a292d319f9d8036c758db54302d1c0db88208e340d12d3dcf69ad336
  | 7, 119 => 0x5103c9ac81a218550be81a236441ad9ac2f6d980d18a034e7d921102e60683785c65a5cdcd354034c7cec38e
  | 7, 120 => 0x5e646d8d97337ac8caf1f520e1bd9b32d6a8df8b306f638068a69256a86040db732a806daeb246cc7d4c201a
  | 7, 121 => 0x26e1bdc735d0b8ff4c51311f4068fab2071a2709b86372ce5837954034d64b715d034d318e900636069ad06f
  | 7, 122 => 0x3406d7986f6363c5e23206d2611a63a0220df80b15402cca8ab81b034c900d81a7bac6cae01a0341bcad019
  | 7, 123 => 0x220e60a232d332ea1bb214640069c139f1380640d81b034e887b37552083990253036d31cc90426ed01cb359
  | 7, 124 => 0x32d654dd18132063ad75b8336218d30803686981bc0b10f03467daa35422cca09401a
  | 8, 0 => 0x800068883266aabcc0d3a0798f31fb1bd7fc5500d1bd034e49aa86f798551d001a37ae81c906f7fed51fb3fe
  | 8, 1 => 0x655006014032210048d81a2201bdbab550dec8d90402740c6caa01a034fe2001100de4400d173220d81c9401
  | 8, 2 => 0x22006a013890346f5c481a7ec6f4aa31f6486f601c017f0f46001bd036c75aa9bd6aafe08811066c1bdaa389
  | 8, 3 => 0x74101a02392221008aa110034c81b340337ac900d3f8036440aa3f8036fe1e8b297a2551921bd37b0158fc04
  | 8, 4 => 0x804e61b33d1036d8037b98220ff9903990deffc0d3896cc441b03666cec7837b2003500e01bfe220c7dfb401
  | 8, 5 => 0x7f0fd9e8b2837a069e886f650e2591401740c7e0081b6c10000d910034d5194b367feffe00b670de069cc3d1
  | 8, 6 => 0x34441a901a7ec06db33668061bc88354220fe0debd180c1bcaa331724e25e8c067a3019b336e220069943a0
  | 8, 7 => 0x724e499201b034440883ff035009d03a07a2cedc93667eccd80d352036d9a019546a40688d9bd74100203360
  | 8, 8 => 0xdee81e601b8050020001b220c91b701a2a806d9532d63f001d03667fed99d0320220c6db301a79806d9b3a0
  | 8, 9 => 0x6c0441ff06f37a1bde62f3640c7e023cc036440de86f2a8d008806f6526f4b9bf871244201402034cd80d36e
  | 8, 10 => 0x2205cc8811037ad54b9b55220069ccaf303606a023317f06f4379bd6aa06837b1f63f0140d01b2a8440de81b
  | 8, 11 => 0x346f5fc4066ea44037b1d806cd80d3546c0c8c883fe0dee819186f6ea550de81a2e6c8d8f81a64700579b60
  | 8, 12 => 0x7f0068deb6637ac90dec010341bc3791022006cdebcc8066f6019bd7f0c74aa1bd640cda00b546aa33c0d01a
  | 8, 13 => 0xde6f5c93d17fcc7888354740d9cdeb5566c442033f880cf45b3c0463c06998b67034fd9c4c06808441923cc
  | 8, 14 => 0x740441aabff0de5519136e0350100d01a800441e8bf87a26f5b3366220d99ff3550de6f6021100346f488366
  | 8, 15 => 0x63e4420339271300dc935265444037ba0802da1d01bd7401bcdebff220c800d3226361be00b24806d55ff322
  | 8, 16 => 0x6ccc799d9100361bd9d954712bccdec000361bcdeb54680ca5c93f8724f45d0401034e25d03f87ecf45fb320
  | 8, 17 => 0xdecda0101a65ad51fc3996680680d86f66206dba9bd2a8dd5e881b6cd002001bd236c980d33b0df009fc3d1
  | 8, 18 => 0x37afd8b991063ec7d9681b6cc5cdcc3ff2a8441b306f65a4418f3d1036cb437bff63ec760001a65a441ffc02
  | 8, 19 => 0x37aff80d91063c441d03f86c1015fb3f87f0069a0bcc220e48de973036c7dfc4047fed05d001a0365ccdeb24
  | 8, 20 => 0x804db80d06f80cff9e6401220d820001a809012013607401bc3791037b0108806f800d81e606f66cffa02b92
  | 8, 21 => 0x6cc06992401035018884067a26f40db3463e0680d86f7f0f440d06f650e25cc86f741019ff31f6aa44088110
  | 8, 22 => 0xdebccde81a6a8fe1e8b206cccc600b66740f300db666c0e2598c03808cc4aa110798fe200c010df015b301b
  | 8, 23 => 0x346f5aab36800d51b3392036e60deba037ae81aab75804ffde61106a8441fc3f8034f45e886f6c0e81c4b89
  | 8, 24 => 0x640c91e881a034da18db667a2ca9ffb5503406837b6880c1bdb411064006837b666cc1bcaa33b0de0688831d
  | 8, 25 => 0x6ccca6019106544400d3402e6d000db1e652d00883660df00c37c050de4420306f655019ffbff65100dc9110
  | 8, 26 => 0x346f58eb99668c6d9b110662f459a06f37a1bdc481a0dec99c93312206f5923f86a4c99d001b740c99fb01a
  | 8, 27 => 0x37a4418f81a808f31b74020346f596b2d036cb5e8bf87f044196c000de6f5e8b9980006c0d954740cd1fc331
  | 8, 28 => 0x10100d4047401bcde81a19ec7c0d3417ec55037b410de1bde8b41
  | 9, 0 => 0x440aa1542a8550881bd2a8550aa154220440aa1542a8550aa1542206f4de9bd
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 1 => checkCutEntry dom_56 roots_56 5 s ws hint
  | 2 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 3 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 4 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 5 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 6 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 7 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 8 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 9 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 10 => checkCutEntry dom_45 roots_45 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 11 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 465 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 464 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 465 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split (range_split z5_112 z5_128) (range_split z5_144 z5_160)) (range_split (range_split z5_176 z5_192) (range_split z5_208 z5_224)))) (range_split (range_split (range_split z5_240 (range_split z5_256 z5_272)) (range_split (range_split z5_288 z5_304) (range_split z5_320 z5_336))) (range_split (range_split (range_split z5_352 z5_368) (range_split z5_384 z5_400)) (range_split (range_split z5_416 z5_432) (range_split z5_448 z5_464)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1586 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 1584 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1586 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384))))) (range_split (range_split (range_split (range_split z6_400 (range_split z6_416 z6_432)) (range_split z6_448 (range_split z6_464 z6_480))) (range_split (range_split z6_496 (range_split z6_512 z6_528)) (range_split z6_544 (range_split z6_560 z6_576)))) (range_split (range_split (range_split z6_592 (range_split z6_608 z6_624)) (range_split z6_640 (range_split z6_656 z6_672))) (range_split (range_split z6_688 (range_split z6_704 z6_720)) (range_split (range_split z6_736 z6_752) (range_split z6_768 z6_784)))))) (range_split (range_split (range_split (range_split (range_split z6_800 (range_split z6_816 z6_832)) (range_split z6_848 (range_split z6_864 z6_880))) (range_split (range_split z6_896 (range_split z6_912 z6_928)) (range_split z6_944 (range_split z6_960 z6_976)))) (range_split (range_split (range_split z6_992 (range_split z6_1008 z6_1024)) (range_split z6_1040 (range_split z6_1056 z6_1072))) (range_split (range_split z6_1088 (range_split z6_1104 z6_1120)) (range_split (range_split z6_1136 z6_1152) (range_split z6_1168 z6_1184))))) (range_split (range_split (range_split (range_split z6_1200 (range_split z6_1216 z6_1232)) (range_split z6_1248 (range_split z6_1264 z6_1280))) (range_split (range_split z6_1296 (range_split z6_1312 z6_1328)) (range_split z6_1344 (range_split z6_1360 z6_1376)))) (range_split (range_split (range_split z6_1392 (range_split z6_1408 z6_1424)) (range_split z6_1440 (range_split z6_1456 z6_1472))) (range_split (range_split z6_1488 (range_split z6_1504 z6_1520)) (range_split (range_split z6_1536 z6_1552) (range_split z6_1568 z6_1584)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1317 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 1312 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1317 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640)))))) (range_split (range_split (range_split (range_split (range_split z7_656 z7_672) (range_split z7_688 (range_split z7_704 z7_720))) (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800)))) (range_split (range_split (range_split z7_816 z7_832) (range_split z7_848 (range_split z7_864 z7_880))) (range_split (range_split z7_896 (range_split z7_912 z7_928)) (range_split z7_944 (range_split z7_960 z7_976))))) (range_split (range_split (range_split (range_split z7_992 z7_1008) (range_split z7_1024 (range_split z7_1040 z7_1056))) (range_split (range_split z7_1072 z7_1088) (range_split z7_1104 (range_split z7_1120 z7_1136)))) (range_split (range_split (range_split z7_1152 z7_1168) (range_split z7_1184 (range_split z7_1200 z7_1216))) (range_split (range_split z7_1232 (range_split z7_1248 z7_1264)) (range_split z7_1280 (range_split z7_1296 z7_1312)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 297 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 288 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 297 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 (range_split z8_192 z8_208))) (range_split (range_split z8_224 z8_240) (range_split z8_256 (range_split z8_272 z8_288)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 24 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 24 → Z 9 i = true := (range_split z9_0 z9_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (722838990306172927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [5, 0]⟩, ⟨.not, [7]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [12, 14]⟩, ⟨.not, [15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_126050__k11_aux

theorem PEqualNP.Outside.V_meta_126050__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (722838990306172927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (722838990306172927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126050__k11_aux.upper, PEqualNP.Outside.V_meta_126050__k11_aux.lower⟩
