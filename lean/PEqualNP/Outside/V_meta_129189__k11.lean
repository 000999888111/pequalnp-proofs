import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129189__k11_aux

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

def dom_37 : Nat := 0x3300000033
def goal_37 : Nat := 0x50505050ffffffff50505050ffffffff50505050ffffffff50505050ffffffff
def roots_37 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_52 : Nat := 0x11001100110011
def goal_52 : Nat := 0xfffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ffff
def roots_52 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x8800ddff8800ddff8800ddff8800ddff8800ddff8800ddff8800ddff8800ddff
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0x50f055ff50f055ff50f055ff50f055ff50f055ff50f055ff50f055ff50f055ff
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xd8d8d8d8ffffffffd8d8d8d8ffffffffd8d8d8d8ffffffffd8d8d8d8ffffffff
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x88888888ddffddff88888888ddffddff88888888ddffddff88888888ddffddff
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0x5050505055ff55ff5050505055ff55ff5050505055ff55ff5050505055ff55ff
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xffff88880000ffffffff88880000ffffffff88880000ffffffff88880000ffff
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xffff5050f0f0ffffffff5050f0f0ffffffff5050f0f0ffffffff5050f0f0ffff
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xffff0000000055ffffff0000000055ffffff0000000055ffffff0000000055ff
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xd8f0ddffd8f0ddffd8f0ddffd8f0ddffd8f0ddffd8f0ddffd8f0ddffd8f0ddff
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xd8d8d8d8ddffddffd8d8d8d8ddffddffd8d8d8d8ddffddffd8d8d8d8ddffddff
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xffffd8d8f0f0ffffffffd8d8f0f0ffffffffd8d8f0f0ffffffffd8d8f0f0ffff
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xffff88888800ddffffff88888800ddffffff88888800ddffffff88888800ddff
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xffff505050f055ffffff505050f055ffffff505050f055ffffff505050f055ff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffffd8d8d8f0ddffffffd8d8d8f0ddffffffd8d8d8f0ddffffffd8d8d8f0ddff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_37
def pairsG : List (Nat × Nat) := [(32, 0), (33, 1), (37, 5), (32, 36), (37, 36)]
def r1sG : List Nat := [32, 33, 37, 32, 37]
def r2sG : List Nat := [0, 1, 5, 36, 36]
def mpG : Nat := 0x1f
def pool6G : List Nat := [40841464774656]
def xsM : List Nat := roots_37.map (· &&& dom_37)
def goalM : Nat := goal_37 &&& dom_37
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2efdd135
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3300000000c0000000c2200000022
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 38 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7e96
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6386
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_37 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_37 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_37 goalM u ys) : RunD dom_37 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_37 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_37 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_37 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_37 roots_37 goal_37 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_37 goal_37 := by
    have h0 : isConstB dom_37 goal_37 = false := by decide +kernel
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

end S_37

theorem low_37 : Lower dom_37 roots_37 goal_37 4 := S_37.noCircuit

namespace S_52
def pairsG : List (Nat × Nat) := [(16, 0), (32, 0), (16, 20), (16, 48), (32, 36), (32, 48)]
def r1sG : List Nat := [16, 32, 16, 16, 32, 32]
def r2sG : List Nat := [0, 0, 20, 48, 36, 48]
def mpG : Nat := 0x3f
def pool6G : List Nat := [17661173956608]
def xsM : List Nat := roots_52.map (· &&& dom_52)
def goalM : Nat := goal_52 &&& dom_52
def NN : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x33bb089f
  | 3, 0 => 0x9059d85f62972e651b5e8d6301e72fcb
  | 4, 0 => 0x62972e65
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x400040004000400002200000023100110000000088000000880000400040004000620022002000211001000110010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x82
  | 3, 0, 0 => 0x831c78e6a71a3
  | 4, 0, 0 => 0x11e3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 53 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcb237fc8d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x144f8b2bf3c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_52 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_52 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_52 == dom_52) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_52 goalM u ys) : RunD dom_52 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_52 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
  scr dom_52 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_52 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_52 roots_52 goal_52 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_52 goal_52 := by
    have h0 : isConstB dom_52 goal_52 = false := by decide +kernel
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

end S_52

theorem low_52 : Lower dom_52 roots_52 goal_52 5 := S_52.noCircuit

namespace S_27
def pairsG : List (Nat × Nat) := [(16, 0), (9, 1), (17, 1), (18, 2), (19, 3), (9, 8), (24, 8), (9, 11), (26, 10), (19, 27), (25, 27), (26, 27)]
def r1sG : List Nat := [16, 9, 17, 18, 19, 9, 24, 9, 26, 19, 25, 26]
def r2sG : List Nat := [0, 1, 1, 2, 3, 8, 8, 11, 10, 27, 27, 27]
def mpG : Nat := 0xfff
def pool6G : List Nat := [20972644073472]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaeebf789
  | 4, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00a0a0a0af0f0000c0c0c0ca000a00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x50b4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xde26b6f5db184a2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe0e96e00f98e80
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_27 == dom_27) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 5 := S_27.noCircuit

namespace S_29
def pairsG : List (Nat × Nat) := [(16, 0), (9, 1), (17, 1), (13, 5), (9, 8), (24, 8), (13, 12), (16, 20), (17, 21), (29, 21), (24, 28), (29, 28)]
def r1sG : List Nat := [16, 9, 17, 13, 9, 24, 13, 16, 17, 29, 24, 29]
def r2sG : List Nat := [0, 1, 1, 5, 8, 8, 12, 20, 21, 21, 28, 28]
def mpG : Nat := 0xfff
def pool6G : List Nat := [32010877796352]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xedb92b89
  | 4, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x330033008888888b3330000c0c0c0c22002200
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x50b4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe7ab5efa5a48a5a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc7030ef80fc8000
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 5 := by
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

theorem low_29 : Lower dom_29 roots_29 goal_29 5 := S_29.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(32, 0), (33, 1), (34, 2), (37, 5), (32, 36), (33, 35), (34, 35), (34, 38), (37, 36), (37, 39)]
def r1sG : List Nat := [32, 33, 34, 37, 32, 33, 34, 34, 37, 37]
def r2sG : List Nat := [0, 1, 2, 5, 36, 35, 35, 38, 36, 39]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [40841464774656]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcba815beb6f5a4a5b418ce349b5b93196ebc81c13e9727f5
  | 5, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfa000000fa5500000055ff00000000aa00000000f0000000f0cc000000ccaa000000aa00000000ff
  | 0, 1 => 0xf0000000000f0000000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x592145218457214532645324432104
  | 5, 0, 0 => 0x53214
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xca8d5fff2ac20c4ca800
  | 0, 1 => 0xc20f7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe995fc260e62e49a80f
  | 0, 1 => 0xe4067
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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
  | 4 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xa7119739795226fa76e5fe7b5a501a91
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_37 roots_37 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 6 := by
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

theorem low_39 : Lower dom_39 roots_39 goal_39 6 := S_39.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(32, 0), (9, 1), (33, 1), (34, 2), (9, 8), (40, 8), (9, 11), (42, 10), (33, 35), (34, 35), (41, 43), (42, 43)]
def r1sG : List Nat := [32, 9, 33, 34, 9, 40, 9, 42, 33, 34, 41, 42]
def r2sG : List Nat := [0, 1, 1, 2, 8, 8, 11, 10, 35, 35, 43, 43]
def mpG : Nat := 0xfff
def pool6G : List Nat := [45256758263808]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000000f0000000f00c0c00000c0ca0a00000a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfadcf2a88556
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf00cf0fc8f46
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_43 goal_43 := by
    have h0 : isConstB dom_43 goal_43 = false := by decide +kernel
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

end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 5 := S_43.noCircuit

namespace S_45
def pairsG : List (Nat × Nat) := [(32, 0), (9, 1), (33, 1), (13, 5), (37, 5), (9, 8), (40, 8), (13, 12), (32, 36), (37, 36), (40, 44), (45, 44)]
def r1sG : List Nat := [32, 9, 33, 13, 37, 9, 40, 13, 32, 37, 40, 45]
def r2sG : List Nat := [0, 1, 1, 5, 5, 8, 8, 12, 36, 36, 44, 44]
def mpG : Nat := 0xfff
def pool6G : List Nat := [49672051752960]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 3 => 1
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5a587e98
  | 4, 0 => 0xa69388dd8ccd95957fefc1c27abd39526d6501a23db6e974
  | 5, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000000030300000303cc000000cc032320000323288880000888b33300000000c0c00000c0c222200002200
  | 0, 1 => 0x111100001111cccc0000cc0000000003333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x251a49213451384257342536425434
  | 5, 0, 0 => 0x25134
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
  | 0, 0 => 0xa10567ceaabeabef55a98abe
  | 0, 1 => 0x541fff0aa
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf00067ce0f9e01ef00f98000
  | 0, 1 => 0xfe1fe00ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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
  | 4 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb2d38d4e90d2d75080b37b3d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_37 roots_37 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
def pairsG : List (Nat × Nat) := [(16, 0), (32, 0), (17, 1), (33, 1), (18, 2), (34, 2), (19, 3), (16, 48), (17, 49), (18, 50), (19, 51), (32, 48), (33, 35), (33, 49), (34, 35), (34, 50)]
def r1sG : List Nat := [16, 32, 17, 33, 18, 34, 19, 16, 17, 18, 19, 32, 33, 33, 34, 34]
def r2sG : List Nat := [0, 0, 1, 1, 2, 2, 3, 48, 49, 50, 51, 48, 35, 49, 35, 50]
def mpG : Nat := 0xffff
def pool6G : List Nat := [20972644073472]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 2 => 1
  | 3 => 7
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x4ab8fba9
  | 3, 0 => 0xf73c930ae78103638f75f00786cfa7d06e81a4a145461aab10f8c8b1
  | 4, 0 => 0xd90fca06cc3cd03a6e81a4a15da721134213af5933c1537129c5ac2a23682363
  | 5, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x80008000000000000f0000000fa0008000a0008f0000000f0000800080008000800000000f000ff000f00000000f0008000f0000
  | 0, 1 => 0xf000a000f000ac000c00000000a000a000a000ac000c000c000c50005000500057000700070007f0008000f0008
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x1493184314731363143314534323
  | 4, 0, 0 => 0x14b344bc24014331e4b41bc6414dc414bc414ba4
  | 5, 0, 0 => 0x14bc4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf82a054407d5044007d5f82a07d5
  | 0, 1 => 0x37ddc020354cc670cab3fbbf07d5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5400507f7540af805440007fff80ff80
  | 0, 1 => 0xffccd600754cd6708ab3abbfffc0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_51 == dom_51) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 6 := by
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

theorem low_51 : Lower dom_51 roots_51 goal_51 6 := S_51.noCircuit

namespace S_53
def pairsG : List (Nat × Nat) := [(16, 0), (32, 0), (17, 1), (33, 1), (37, 5), (16, 20), (16, 48), (17, 21), (17, 49), (32, 36), (32, 48), (33, 49), (37, 36), (37, 53)]
def r1sG : List Nat := [16, 32, 17, 33, 37, 16, 16, 17, 17, 32, 32, 33, 37, 37]
def r2sG : List Nat := [0, 0, 1, 1, 5, 20, 48, 21, 49, 36, 48, 49, 36, 53]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [40841464774656]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 3 => 2
  | 4 => 14
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb8fa7c3d3cc889c3
  | 4, 0 => 0xfd9cde85fbba17ddea0d9de9cf1e7bb9cc73faabcc341d238fb39881701ec6ec666f6958600260f040d8a9ba3ddc1e4c360edae11381a607
  | 5, 0 => 0xd6ebbf24a9f456be77ec0a576f7e33ba4e565e094b506e3348a5ed2534e74be6327f83aa218c6610
  | 6, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88008800cc00cc0000000330033cc00cc000000023002300230023c000c000c000c330000003300008c008c000000003000300030003
  | 0, 1 => 0xc000c000c0000000011000000110000cc000000cf3002200000000cc00cc00c000c300030000000008800880088008b3002200330022
  | 0, 2 => 0x33003300330000cc00c000cc00c30002000300020
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x430988203
  | 4, 0, 0 => 0x2887042a40d4289e941240642a04042886e42886441a5a642b043458949440866428867410ce64288804
  | 5, 0, 0 => 0x512408510d495014696a48a21a556510d2a010d264015021a14434994a21a40a5888695
  | 6, 0, 0 => 0x288694
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe7f41e5f86bfffc0401e5f868fef
  | 0, 1 => 0xc040602f86b818f86b010e6739fd
  | 0, 2 => 0x3fffc7d7010
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa6fc0bffd02ddfcac2de0b500d4f
  | 0, 1 => 0xca81203487ed40ffc3200a672dfc
  | 0, 2 => 0x3fe0ffc20b0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 19 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 19 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 19 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 19 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 19
  | 5 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe778cd88d0f2582fc3d1acaec2166630bdc5ce2ea456bc0b9f9ae12e9736108a920bac4b887918bb6d7445de5bdd7c97531db19e50a540c0447c45c430c22fcb2ff20cfc2f79f19622d1617b
  | 5, 0 => 0xefae9e0ce28df28bc718bdfcac23ff76a7355e989f0353f59c09c6a78c308bbb8ae29d8263aac002531db19e43ca2f9142547b2615d5e500
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x81100061000a100000000000102100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2455a721691408
  | 5, 0 => 0x1229229248a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_52 roots_52 5 s ws hint
  | 1 => checkCutEntry dom_37 roots_37 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 14 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_53 goal_53 := by
    have h0 : isConstB dom_53 goal_53 = false := by decide +kernel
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

end S_53

theorem low_53 : Lower dom_53 roots_53 goal_53 7 := S_53.noCircuit

namespace S_57
def pairsG : List (Nat × Nat) := [(16, 0), (32, 0), (9, 1), (17, 1), (33, 1), (9, 8), (24, 8), (40, 8), (16, 48), (17, 49), (24, 56), (25, 57), (32, 48), (33, 49), (40, 56), (41, 57)]
def r1sG : List Nat := [16, 32, 9, 17, 33, 9, 24, 40, 16, 17, 24, 25, 32, 33, 40, 41]
def r2sG : List Nat := [0, 0, 1, 1, 1, 8, 8, 8, 48, 49, 56, 57, 48, 49, 56, 57]
def mpG : Nat := 0xffff
def pool6G : List Nat := [27595584307200]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 3 => 5
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf0043509b0cb31e0a26c90b49b283ddb44785a65
  | 4, 0 => 0xf0043509bc812ecc4b3af45d3aad88273a3b6a6615c724c6
  | 5, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8080808080808090301030103010380008000800080000000003030303c0c0c0c0800080303030300000000c0c00000c0c000202020002020200
  | 0, 1 => 0x40404040404040400030300000303c0c08080c0c080b00030003000300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x21532163154332132103
  | 4, 0, 0 => 0x2153218b421874287a42918421754
  | 5, 0, 0 => 0x21874
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 58 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xaa3c77db88240f6df8b6f0920f498a2c
  | 0, 1 => 0x55c3f0b6af7dcce4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaa1c77ff880000ffff00ff00ff00aa00
  | 0, 1 => 0x55e300ffff1ccce0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_57 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_57 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_57 == dom_57) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_57 goalM u ys) : RunD dom_57 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_57 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
  scr dom_57 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_57 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_57 roots_57 goal_57 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_57 goal_57 := by
    have h0 : isConstB dom_57 goal_57 = false := by decide +kernel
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

end S_57

theorem low_57 : Lower dom_57 roots_57 goal_57 6 := S_57.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(16, 0), (9, 1), (17, 1), (18, 2), (19, 3), (13, 5), (9, 8), (24, 8), (9, 11), (26, 10), (13, 12), (13, 15), (16, 20), (17, 21), (18, 22), (19, 23), (19, 27), (29, 21), (24, 28), (25, 27), (26, 27), (26, 30), (29, 28), (29, 31)]
def r1sG : List Nat := [16, 9, 17, 18, 19, 13, 9, 24, 9, 26, 13, 13, 16, 17, 18, 19, 19, 29, 24, 25, 26, 26, 29, 29]
def r2sG : List Nat := [0, 1, 1, 2, 3, 5, 8, 8, 11, 10, 12, 15, 20, 21, 22, 23, 27, 21, 28, 27, 27, 30, 28, 31]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [32010877796352]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd1c7c689
  | 4, 0 => 0x72936bf77170eb50430d996f42d60cbd07ddb788
  | 5, 0 => 0xb41bdfa3add065275051d66b14e17f6b
  | 6, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaf0f0f0f00000ffffffff0000faf0faf0f0f0ffffccccccccaa00aa00
  | 0, 1 => 0x55555555ffffaa0055ff55ffff00ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0xa610446194821746105443104
  | 5, 0, 0 => 0x8617550461044617054861b5
  | 6, 0, 0 => 0x486175
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcbad76c20c20000d62fff29dca0d62c20d6231c218ca0d62
  | 0, 1 => 0x345289ffffff35f29dfe0fe2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9ba936e6fc20000ffffff000fffd20e6ffffb9cb18990900
  | 0, 1 => 0x6456c9fff90066f6fffd0fc0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 6
  | 5 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe85616cc876df49b747287c06669ff9f3fddde72216e4565
  | 5, 0 => 0xf8b3c781e5b85aa692b4184b599be9b23385d7e81f16380d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x100000801010810080100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x12408
  | 5, 0 => 0x2471b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 7 := S_31.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(32, 0), (9, 1), (33, 1), (34, 2), (13, 5), (37, 5), (9, 8), (40, 8), (9, 11), (42, 10), (13, 12), (13, 15), (32, 36), (33, 35), (34, 35), (34, 38), (37, 36), (37, 39), (40, 44), (41, 43), (42, 43), (42, 46), (45, 44), (45, 47)]
def r1sG : List Nat := [32, 9, 33, 34, 13, 37, 9, 40, 9, 42, 13, 13, 32, 33, 34, 34, 37, 37, 40, 41, 42, 42, 45, 45]
def r2sG : List Nat := [0, 1, 1, 2, 5, 5, 8, 8, 11, 10, 12, 15, 36, 35, 35, 38, 36, 39, 44, 43, 43, 46, 44, 47]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [49672051752960]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 2
  | 4 => 14
  | 5 => 33
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x94833c445a9d0f6a
  | 4, 0 => 0xfb8afd83f8ff8f52dcc606fdd82f5da6d19f2df8ca1e1becc85d7a50c1a4d0a97f0efb7d6c5fc9a6569cf0824f75ea794be924d3432ec8d0
  | 5, 0 => 0xf92659b3f4d8388be9bee8a2e31a21ebd4683e24d3678ae5c052c6c3bda4b1c1bd1ea264bc0fc686b970fc94b87eb177b2f0e612aa368a0fa3ae237098fa57c18d56c5b38b778fc183c024c88338758a80db3d7a7764c7f86ce020e0666ea14b43cdc83c43c98ccc3f371ee53125dd2b2a9fc29f25ef70e4254090942156b4950e0202b8
  | 6, 0 => 0xef3886a8d975ad84d0d157b6cec1e1d5983672417f3856a26bca2ef05b081aa81f8672b614f99a1c058fe46505616d1d
  | 7, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000f0f00000f0fffff0000aaaaf0f00000f0f00f0f00000000f0f00000ffffcccc0000ccccaaaa0000aa00
  | 0, 1 => 0xffff0000ff00aaaa0000aaaaff000000ff00fafa0000fafadddd0000ddddf0f00000000000000000ffff5555000055ff
  | 0, 2 => 0xffff550000ff55555500005555cccc0000ccffffff0000f0f0fafa0000faf0f0f00000f000fafa0000fa00
  | 0, 3 => 0xfafa0000aaaaaaaa00000000fafa00000000fafa0000f0f0505000005050ffaa0000ff00050500000505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x201988203
  | 4, 0, 0 => 0x785c343928e49902043b02043c82043c42043c02e47882e43b58b43a8204204094390284384064290204
  | 5, 0, 0 => 0x3b435d29c817014ed105ca7c902e53b42ec2b42e3255e72040af9902e53d88172bcec0b95e7885ca76916e53902eba9dac0d55a20b92a7b10355
  | 5, 0, 1 => 0x3b48baabce40d54edf05ca56903d579d41729dbc0b95e40b92a7685c353b761729daa0d540720408f385c657948172b481aa54ed0d4cad505c95
  | 5, 0, 2 => 0xd605c95
  | 6, 0, 0 => 0x1daa0b940d205c953b481755807685c653b5840b98ed205c9629da40b98076b02e503ce40b94ed205dd601da40d56676902e6
  | 7, 0, 0 => 0x76902e5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff2ad3cf3cfffffffc30c303cf28dc30d7230c208cb2d76
  | 0, 1 => 0xffffffcb2d76fc0fd2cb2d7634d289c30020000d5234d289
  | 0, 2 => 0xfcdfdb34d28930c208fffebdcb2d76c30c30cb2d76
  | 0, 3 => 0xcb2d76cb2024cb2024cb2c34000000ff2ff634d289
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0001863cffff936e79c30186000e79fffbaeb089a6900
  | 0, 1 => 0xffffc09a6936fc0fc0fffd36ffffc9e79000000fff6596ff
  | 0, 2 => 0x3ffd9fc96596c9baeb3ffffc30fffd30e79c00fffd00
  | 0, 3 => 0xfff9369a6000fff000fffc30659400fe6fc00002c9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 31 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 31 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 31 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 31 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 7
  | 5 => 47
  | 6 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf905e0b0cea1a128cce607f5b87eb1777d93bf004d0ea35513ce368a
  | 5, 0 => 0xfdae0f0eef989d35e55cee25e4e4d186e2acd566d5c12d9ccc5577a9c5ac41f6c13f19d5b6929e85b4166494abded2d6a835d8cba7e636ca9b8f49e191f890bb91de7b0e7c1ba1ea7167d63b712b0a596e3dbf6c6716144b66b9fe15600da1ef4f9c2c00463cb7eb4617139e42c4c1123c805a783b576e7938250ba935a962672feb7fd12fbfb5e12f9f757d2d5c1b3f26d517cc2628fcbb246b0ba31bb2d41619fcdcbd137fdc2e106623970f49110e05b257e8055b765905345356
  | 6, 0 => 0xec19ac9ce9475e4de2354b11ddfd62dfdb303c9fd37ae575cb56f506bcaa8a54a7be4e76a2db35a48151f4be7bde9db27247e48c67219c70578aea25517a5e2a3f42ac8c3c6da0a33c08d0233b576e792c66de4118745f7a14de6d040bf0396e058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x420200320404000508080041100001022020000000000648800000210000000004000384000003080000c41000001c202000000060064900000c0101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1120110
  | 5, 0 => 0xce3dc7279c28a8ab9a47904786765543
  | 5, 1 => 0xb6b5fce2739df7c
  | 6, 0 => 0xa2227aa222aaa2aaaaaa72a72
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_45 roots_45 6 s ws hint
  | 1 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 2 => checkCutEntry dom_43 roots_43 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 14 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 33 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 33 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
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
def pairsG : List (Nat × Nat) := [(16, 0), (32, 0), (17, 1), (33, 1), (18, 2), (34, 2), (19, 3), (37, 5), (16, 20), (16, 48), (17, 21), (17, 49), (18, 22), (18, 50), (19, 23), (19, 51), (32, 36), (32, 48), (33, 35), (33, 49), (34, 35), (34, 38), (34, 50), (37, 36), (37, 39), (37, 53)]
def r1sG : List Nat := [16, 32, 17, 33, 18, 34, 19, 37, 16, 16, 17, 17, 18, 18, 19, 19, 32, 32, 33, 33, 34, 34, 34, 37, 37, 37]
def r2sG : List Nat := [0, 0, 1, 1, 2, 2, 3, 5, 20, 48, 21, 49, 22, 50, 23, 51, 36, 48, 35, 49, 35, 38, 50, 36, 39, 53]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [20972644073472]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 7
  | 5 => 110
  | 6 => 91
  | 7 => 14
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb8c9b46d651dd04460d2f9d13ff677bb28f69b7d1fe99d591284b46c
  | 5, 0 => 0x94b502b1945a99ae8a4af61488e957fc85f9b1df85b8b60782a10b3f804c07927f3855897de3d0bc7c938eec7c01311f72ca846871d36c9c7009cdba6caf5faa6b21f2aa6acc47df68e4d5c368caa21e666e4fe0641ab4a76223796d600b4d045e9d6ee95df5e72a5d88ed8f5d5546bd5d3b1318540c4f1f53e55a0151ff397c4db463094d851dbd4a19e9e847609a7241d930fd3fe1672a3fc733853d441c763b7c5d123b17d4a738f99d6738f94603378a6e782f18bbbe2cd7e0f3298fdf03288edec82542ac7522b257691f10f7e31ec068cf1dfea6a41b0ce9d91a96905e18186c9d16d9999c15d804b51403c47b0eb127160861772b07cecce201484fbd
  | 5, 1 => 0xff661da4ff4e66f4fc534415fbc0e648fba6b2a3fb652f28fb039081f8086da2f7ee39fdf75bdc30f369ed96f1feca97f1bad456ed2e17adeab9f0c6ea9fbd21e903e7d9e8f72cdce74e1e89e348b541e3034816e1e06807dfcb022ddcc853e6db802bbadb65f815d851d1dfd4da8723d406fb6cd3f7ebbbce9428b1c935b575c6123ee7c46c8874c3ae4c00c30aeea4c039702bc021b201bc5b4ad7b511d02ca7cad954a7913e2aa757ac58a36d917298bfa3c6956c00ba
  | 6, 0 => 0xb1c1db33ac3a71bea93cb40fa542467ea52812d9a0dd3c669dc1d6c89b337c3c990c6155984bc6ab970ccded856379f184f7d11f83be0b2d82112b268092c70780816caa7f7334ba7e36a1b87dc654b37d794bf17cb261947a7e291279ebcb4579d197a0792c266a74e14ff774c71c52742a57f472c2b7ec6fbe06c26d2fac366579038663cc237f602887c15f28bf5b5ed935a35df5e72a5c4907235a3bd4ed59a155e65990c8e257d137ce54cd4d39535d14a64bbf496a42976d7140c6c3393f1df3553c111c862d117dc029cd67c8258291551e286fb2186a9eb3180b7bd416bc180e15c82aab1570480013a671bc0dced23305381bf6026fef6e00d1709f
  | 6, 1 => 0xfe76ec8ff96c7141f8c743faf23c6a10f0ed9ce9f05af2a0eb5a9133e9a5e9c5e55b1352e49934dddfcb022dde1e2226d3461684d32be2dfd2103efed02a1e79c257229ac1bbf05bbfd22cbebe98f3a0be4f6e8cbe0c4c27bdf21882bde63789bc2e9100bb6f0173b9c2216c
  | 7, 0 => 0xfc6186b5f7570b67bef1a836a7f84cc5963660d167d0cec255bbd1f44082079727b801ee236d2b7b2352f7d60322b61c01e8f02a003c1023
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00f000ff00f0aa00aa00000000ff00ff00000000ff00cc00000000ff00ff00f000f0ff00cc00ff00ccff00aa00ff0000f000f000f000f0
  | 0, 1 => 0xcc00cc00ff00ffff00aa00ff00aaff000000ff0000cc00cc00cc00cc0000330000003300000000ff00ff0f000f000f000f000055000000ff
  | 0, 2 => 0xff00fa00f000f0f000f000f0000000005500ff00fff000f000f000fff000f000f000a0cc00dd00cc00ddf000f000ff00ffaa00aa00aa00aa
  | 0, 3 => 0xaa00aa00aa0000ff00aa00f000a0fa00fa00000000cd00cd00cd00cd0000550000005555005500550055aa00aa00ff00ff0000ff000000ff
  | 0, 4 => 0x550055005000505500550000000000005500000000ff005500ff0000ff00cc00ff00ffcc00cc00cc00ffff00aa00ff00ff0f000f000f0000
  | 0, 5 => 0xcc00cc00cf00cfaa00aa00af00af00003300000000cc00cc00dd00ddaa00aa00a000a0aa00aa00aa00ffff00ff00aa00aaff00aa00000000
  | 0, 6 => 0x550055ff00f000000000000000000f000fff00ff00ff00aadd00dd00cc00cc00000f0000000ff000f000f000c055005500550000
  | 0, 7 => 0xff00fa00ff00faff00fc00ff00fcff000000ff00ffff00ee00ff00ee05000500050005ff00ff00ff00ccfa00fa00fa00faff00ff00ff0000
  | 0, 8 => 0xff00ff00ff00f0ff00ff00fa00fa000000000000ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa0400b4040400a40a0808940a080084061c10640a10080406080804
  | 5, 0, 0 => 0xa1c10034a3400f32294610126052852e3868c51a5861014a146801855428d283082831a0079050a3400616a1470d263141871a3032851a0091050a1c20020a348801e4146801e18528e1a3048a5
  | 5, 0, 1 => 0xa0468c12a14696187d429e1a0062851c3400f50a3400f34a346061229400c0c60528d0030d8a50a3030930a1420d0069418d3a3082851a3049b50a34b0c0ca146803841428d003042851a0091b5
  | 5, 0, 2 => 0xa9068018a8c6802029428d1e404a85003c8185083401014a14680444142841a404a8504340195423400c14a14680186546910030328d186448a50030c9814a1468c20814382004052811a0060a5
  | 5, 0, 3 => 0x6a068018a1400c5661428d003152a9503400c50a3400f0ca0c680187d4297503462821a00d0a50a106800ca14680189d42821a0132850434d0950a3400c4aa0c10d0019428e1a0092850e080065
  | 5, 0, 4 => 0xa086b120a386801e29428d003182821a0030a51a0079a14a14b8d1841428d00bc828504343095061438220a1468018b9428d00416a850e0080b5043480914a146801e65468018ac52851a016105
  | 5, 0, 5 => 0x1a3c80914a007903029428d00cd328546340105503400c14a00282020102a81a304a821a00c8a51a0061914a1508d0031428d18644a850030c9851a0061f14a1410020c9428d187c4a851a00d0b5
  | 5, 0, 6 => 0x1811a00628d004058a51a0062614a3461a1229400c346052836c3461050a3480916a1468c4c2542801898c285186849850a34b0c34a3400c0cd55a281a00628300303185
  | 6, 0, 0 => 0xad8680184182bd1a0061060af010d004180021a0080a5001410d2025428d003083b67014680187d86b9003080a6741410d0041828e1a0061b60a1c680186982b9003081860a3400c322981850434010670146801819828d00308376
  | 6, 0, 1 => 0x1540d003142a81a0061066814680184181851c3400c67014696184180051a0061950a3400c3241828d003084060614680186982871a0060660a08680202982bf1c3400c6521470d003182be04340106001410d0019438d003080a6
  | 6, 0, 2 => 0x6146b9184180051c346095003400c3429428e1a3080960014680202d428d3a0061060014680189940051a30d095001400c3461548d003080a6521468c2025948500308186061468018ad8691003080a6000c6801819400d003c80a5
  | 6, 0, 3 => 0xa386801829828d0030d0a6061438d1841800d184048a50000610302940051840498506146801819828d003c80a68214680184182821ae40106700c6801841828d00308356063400c2029800e1a0060a51c3400c2029818500308186
  | 6, 0, 4 => 0x1a006192029828d184048a60a00610302980050e080105001408d0031400d003030a50a3400c20c9828e503400c6841468018419c051a0061a6001468c0c254005003031857a3400c20299a051c3400c60014680186d428d003081b6
  | 6, 0, 5 => 0x5043401a5521410d004182bf1a0061060a386b90031828d220061060a3400c0c2980051a007905703400c20299c051a308096001420d0041400d0030c8a5
  | 7, 0, 0 => 0x14680186954851a0061060a1c68018418005043401050a35c8018419c051a0061060a3400c202980051a006065003400c202940051a308095001400c206141851a006106001470d0031428e1a006106
  | 8, 0, 0 => 0x51a006105
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe03ff578c0088ffc02a8700020ffc02a870ff75e33ff77800080
  | 0, 1 => 0x1c3fdd78cffdd003fd5470f070e3c022800ff551fffdfc730022
  | 0, 2 => 0xe3002238000801cffddf800080e00020073f072e03ff578ccccc
  | 0, 3 => 0xe3333338c0088e30022073f3731cc0088733333e33ff77ff00aa
  | 0, 4 => 0x1cc00887300221cc008873ff771c3fdd470f070e33ff747fff7f
  | 0, 5 => 0x1c3fdd78cffdde3c022870f371e3002238cccccfff33bb8c0088
  | 0, 6 => 0xcc47800080003fd57ffffff1cfc1c87f002ae000200733333
  | 0, 7 => 0xe33ff77f0fff5003fd57fcfffd1cccccfffffffe333333ffffff
  | 0, 8 => 0x3fffffffff33b8000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfaffe031c8800ffea8037eaa00ffffe037eff70d7bfc03a15580
  | 0, 1 => 0x5d3d7ff5effcc92bfc0174f070204023c0055ff17aa9fca100ff
  | 0, 2 => 0xffffe03a1550028557ffa155ffe855601f5f073e8557ff1ccccc
  | 0, 3 => 0xc7330035eff80ef6200176f27328400cce33333c7377fdb500ff
  | 0, 4 => 0x38ccc00e322002840002ebff00dfbfffd74f0ffd7bfffc5eaa00
  | 0, 5 => 0x5d3c1ff1cccff204000174f173c7332031cccfffffbb335eaa00
  | 0, 6 => 0x44cfebaa0000001ffffffcc7dfc9c014007fe855400e33300
  | 0, 7 => 0xfffff33fffff092bffff7efffc10888cfffff70ef77733ffff00
  | 0, 8 => 0x3ffff80fffff300000ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 67 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 67 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 67 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 67 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 2
  | 5 => 238
  | 6 => 267
  | 7 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xbf7a1257a343e918
  | 5, 0 => 0x409f3e1c408207974065cc1b3bd9b1ef3a16c88438df125e386d0460356a32e5345c4235345678dd32d7b03e30116bc2300ba26a2ff16ec52e5118262e3291202e297cdd2e06b6102cc02b602c1f8af32c05574e29bbdf9d29a1abf827ba80db27b801ee271e94e925b22e8925593020236d2b7b2352f7d6213c63e81d7b9e9b1a043d4719a9975a192493dd1913723018ffee9d1635af2f16173a8e1587127d1468151613478ea81122086510f1d9f410d7a64f109eab7a0fbb1d040efcb8350ee284900e941e320c8ccfdc0c4001060a9b4fa20650792f05a7b1fb0513e62d04b999520329e49802602c6c01e8f02a015b6d87012e1c1800c90fba00aedc15
  | 5, 1 => 0x7c3af5e67be6fd7a7a7e29127a29bd647a24dc5d7885932778834cae77d9601c76e444897538c7657420890f72823a9c70edf0f2706cd4c26fbe06c26f0791946d6cc1456d2fac366ccf904f6ca4b4b96c0d387b69cf768a678e696066a846a26607c1e765790386655ce4ca62cfc17f620945c8610071f15f932acd5ee665c65d8d17515bd46a245a563011577129cd570762ee56ca83a65629b3f455e07d8655c649e154b51dcc537644ee52b68163518c533e517b736e4f9a838e4d9a2f644c92df214c7798c74b7a95a349a574a34934670f484808ae482cc254472ad69845c86692454e2b1844e9909c44cf5cf742ca0fd1424c45e8418c2a6840cbe546
  | 5, 2 => 0xe1626cf8dcab91a3dbcf2ee8db9230abdb6d9a38da08c481d97f5530d8ef86edd68a38cfd2fdc38cd23f8453d23f625cd2252eb7d12896fcd02a1e79cd11eb17cc274cf7c9a57aa0c8e457c9c281578ac257229ac0cddd6ac0912a16c0077e5cbf0963b6bd84674dbc713771bbc0772cbad3905db76a69ddb59fecddaf580819ae954663ab4bb944a7f84cc5a73d78b3a60f60c6a5e2e6eba2f2a240a1c48a53a1aa56ae9ed019109dcde3b49cd1ee859ba073789ae88d339a84c6fb9a566f8099c3f270963e98c3961debb8955ee8589555403194cf060b94493f5192dba6f191f3c2509069393585d3710784288f0d83f11cf781889a947f8be3bb7d4fb6c1
  | 5, 3 => 0xfe31964dfdb93c9ffce345a5fc6186b5fae95cdcfae919c3f9c06dbff9ae7b1ff96e662cf9631b57f69b4b37f57e6cd0f4e43a9bf299d130f259d6baf241efc5f0718f88efb800b9ef6d9ea3eec746bdedf71952eda75cbced787ce4ed484b52ed1cbd50ec5647fbec26b915ec20ba37ebecc2f3eb5a9133eb22c830ea623ca5ea5fdeefea309744e9e6352ee7b9747be62dbc88e615087ce59b5ebbe5812b16e4d32b9fe4a4dc82e2e91471e2d58cf4e21cc6e4e17ca09d
  | 6, 0 => 0x39f23b4438ecd9a837b848e436a95e2934fffba8341dbe9632abd2bd3262073831010f7f30d5817d2f7892332e91394b2dd340302afc17e62aa13bac2a78abc3284bd6bb26f831bc25cd91e925685db0243a45c321ce839f2182bb76216887d11d13a5461ca84b1a1ca1fe751bda94ab1b9eba861b3fc8261af7b175186f05ca183709d617eed76d16ea88c316340d9316175111153da8bc14a6b23414697dc0145f2cc213d1ffbe13c0a56112c3ee3b12bc9db91249c6e810ea4d4910aca41e1085cab80ffabc5e0fe011240e50dca60d1976be0aa9465e0835f194066ea6de065a08fc03fe560403de457102faf5b5025175fd01e5f44700dc434200804d26
  | 6, 1 => 0x783eeb3e7824b7997399131573259031706cd4c26fbbb0286f8fdf3e6edab9be6ed249926e9c74856e4fd0276e1126bb6ddf7d246d9883a06cf22bba6c6c579d6c5436476beba3996b56a6106b454bb36adaf0ae69e6349c691c5f1e68c866b2688ac3ec68111a2b6499e9c363f25c0d63069edd62457c0660769a715f214d135f12804e5c8656655acf0d6c5a37d1f356baafed568436f9567cb6dc566a035455bbd1f454cfd6d554cd250054b51dcc53a251f45246f9234f3d47dc4e181c254dd5ab314d567e6d49ec9e6449a9e39047cf14f8479e5ac546d497d945ceecab416dcc4a40ea8d6a3e5066413d22f5d73c7becc63c61b9213c031f573bdaaa45
  | 6, 2 => 0xac319b0dab525bfcab07f9e6aa4a6ff0aa303c4ba912d827a82ef62ba7f5426fa6bd2373a6a2efcea5e2e6eba3c9ec13a3330130a2103d09a0669921a04dfaec9ceb4dcc9adf2fac9adb30cf996aad23987754ad972f164d9661eed395f8d0d3941ee1eb93b1f77a9367956491f62c13917273a591225c2090aa02728ffb421a8fd40b788f1cbef18f028b4c8dfb50e08d251d198c5f2bff8bef95da8ae39ac58a68fb8789fffa9188c6349f87e8588e8719549887022125863cd90785f297128538e82284d010b8841e9048833ecb2a825fe467811e803b80acfaac802b286e7fb17ead7f5901157e344fdc7dac210e7cd87af27c89c1b17be4219c7a374195
  | 6, 3 => 0xeff69d78eeae1337eda75e71ece08e9decb5009bec090fb3ebabc705eb919360e9b0a380e703f20ae5da9ff9e540dfade445f68de2e69821e25e28a0e242e246e114841ce0ba0062dfe6ef12deffb08ede0f33addd1e0fa6dc991669d891550bd887ca38d85638f6d40b6283d3f12eded3806238d071de20cf4fe8d5cabdc41ecaa27dc4ca278bb4ca21c25cc8f59dbdc75f4c0cc635aae5c5933e73c53e9485c5095a34c3d6d801c3d1ff8fc1ead472c1d0a0cdc1975700c16b656ac1070e10c0f8fbd4c0aa4293bfb70f65bc5f6c20bc45387bbc436a2eb4d44326b437223bb3c0ed24b2872732b2815ddab1452999b0da472baeadde77ae954663ace8e794
  | 6, 4 => 0xfffe8025ff793b59ff1c5b1cfe4eff39fcca0c88fab4a6aef6b07824f363ac62f267f812f0f1c6abeffbfaff
  | 7, 0 => 0xfab4a6aef150752eede69525d8f9f269d1cd36f1bf98b147ba2e0454a5e2e6eba3f876e69661eed382092a6e6e21827556811df344608fe23ed527902cc02b602932dee32659db281249c6e811927a610ed4e76f0893e084
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6001440012204800002088180000004801924000000000c00010823140e20000180208c10388018a051000180e2000501c4000000000182031003040a2000881c4000602880000600812040620000102206020388020062900324c02006810240081038801a0011000000e1020100c40002028801226010000000001
  | 1 => 0x18a200001044000005080204c520060902400c90388018a01100324062000000c204c9008800000508241481200001022080002840882071001040a20068902401043248000007080000c81024088240000038410006208100085104000042040002840c0001081800061036298040000000009800710030006200
  | 2 => 0x21440000608800000610000180200002044000001080000c9100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x80
  | 5, 0 => 0x3470d8f34643982e58a942648691203c70d0c3058a12203860a10182
  | 5, 1 => 0x5285401509cd270c98e0c4a9118744849142680f8e2678d00284c11d
  | 5, 2 => 0x46b4ba8026961426691ab083940d2618784423860b240101f2479512
  | 5, 3 => 0x349cd1a24c549244998274a9cba84cb402f3c6868f3434f9a524972a
  | 5, 4 => 0x5a0490442499203e1cd34443ceb34c10d244864d12643c21e16c8e1a
  | 5, 5 => 0x48c8d124601b974c886a5481c697383d3354c8950d6c9d33538a1397
  | 5, 6 => 0x249833c0ca9292765c5871800d2d18d5d3914682b806087a61a3d9a5
  | 5, 7 => 0x11046429e811ab590d4634cbd
  | 6, 0 => 0x5468d22826a02244d4e2244f51277e88e1234a1f995a8952d44f8b9c
  | 6, 1 => 0x388992a8434e1a2e6a0a2850a34082716a2871623d7c5e1a284b5140
  | 6, 2 => 0x32cd6c33510d3d5a6869a5a11ea235099c68311f465a68e443888243
  | 6, 3 => 0x4a921ad34aa3447e4910b3508e433909a9c4488d27250599a8a68e22
  | 6, 4 => 0x6511ec444ca19a54fe11c850891c84b544184f8e12828a2a28299122
  | 6, 5 => 0x86496c47a496c588f493d2e721283904d12500223e084969a2488222
  | 6, 6 => 0x850a0c286b539a388a1c47a496a28698e254888e267f08d1c847168d
  | 6, 7 => 0x5b00d19348a23d8cf8d224515ec27a68e43670569c32b623d8088d3d
  | 6, 8 => 0x109ab5006a09234cdfa8
  | 7, 0 => 0xd123848912444891c38489123448912444911c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_53 roots_53 7 s ws hint
  | 1 => checkCutEntry dom_37 roots_37 4 s ws hint
  | 2 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 3 => checkCutEntry dom_52 roots_52 5 s ws hint
  | 4 => checkCutEntry dom_51 roots_51 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 110 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 110 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 91 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 91 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 14 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 9 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 9 := S_55.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(16, 0), (32, 0), (9, 1), (17, 1), (33, 1), (18, 2), (34, 2), (19, 3), (9, 8), (24, 8), (40, 8), (9, 11), (26, 10), (42, 10), (16, 48), (17, 49), (18, 50), (19, 27), (19, 51), (24, 56), (25, 27), (25, 57), (26, 27), (26, 58), (32, 48), (33, 35), (33, 49), (34, 35), (34, 50), (40, 56), (41, 43), (41, 57), (42, 43), (42, 58)]
def r1sG : List Nat := [16, 32, 9, 17, 33, 18, 34, 19, 9, 24, 40, 9, 26, 42, 16, 17, 18, 19, 19, 24, 25, 25, 26, 26, 32, 33, 33, 34, 34, 40, 41, 41, 42, 42]
def r2sG : List Nat := [0, 0, 1, 1, 1, 2, 2, 3, 8, 8, 8, 11, 10, 10, 48, 49, 50, 27, 51, 56, 27, 57, 27, 58, 48, 35, 49, 35, 50, 56, 43, 57, 43, 58]
def mpG : Nat := 0x3ffffffff
def pool6G : List Nat := [20972644073472]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 2
  | 4 => 78
  | 5 => 347
  | 6 => 232
  | 7 => 25
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa00240c55fb2e7fd
  | 4, 0 => 0xda6dcb1dd617bba9d50b361bd480a248cd4ad74ccc29e4b3c804c279c36c9935c333b9a0b76a9036b05d0d5caff30d3cab70aa54a4c8fef1a1e893b19e4618939c5318c2955e22df8f5432da8ccd50f38c67f7cc84a3a6b8831d406d7ea6fd437e7285f778d350e874355ad270854a906ebce5406d5828fc6b5684406a2faf04688eb995683b74f06063045155a9cd115572b7de4d5f37724861c1034685e6a03fc600af3e33d6513b3f4aeb35af66c433bb6f47303e78152e99eb192d99a40e2a582f0b2622211424fd95992373db4a1ea9386e199facfa17b5d7ac160326aa15b30d5b14752c6b146c0d491086ef320b75e23608c56c0c042c750301b68479
  | 4, 1 => 0xfe8a7e4efd0f83d0fabd3090f5cba042f5277068ea646eaae9fa6e8ae898737ae3456104e1238ef0df7ab939df4c4bc5debdcd6ddaae3142
  | 5, 0 => 0x2a789da52a3a5d152a1fbd4829ba930f29173c012834717e28346a5728316a1327882bf8255ff36622dc3e6d22d54cf522a400fe224fb61421bc0f79201e6a521fc687291f6737061ef791511ea9386e1e43c5491e2789001d4b00d31cda33801bfb56be1be2ea841ac8d303197af37a1949a20216f15a3616e7a7f516e1138415895c04146c0d49140ddbe014020d2913b84069139abff410eeeb95107f45e0102a3ea20ea00dc20e3feed10cda3c8a0caeed630c8490080b8a289e0b20287e0aeb80120ab024fa09a2140a097b154408c56c0c07a91009067edab106799a12053ff4f8046b1af803cba63e038be1c90271c23e0190d498014cfd7900e2fd59
  | 5, 1 => 0x56186ab8560dd1c25573caa2551c652054853f7b533c5b15531963d2523c08f650cf245950a8cb80507306415029bfb34fbfa50d4fa50eaf4e9fa99d4e29dd804de777ad4cdceb944ca6f86a4bd0a69d49f5fcd349dd143849bae84648b0d70d4847501f471d339a45107b9544c40fa4448232dd44349e33421f50a94201a078409155b540460df33fbaabfa3e7ccb0a3dbfdf083d8a7e9e3d3bdeee3d0aafe33ca3a3563c9adb5e3ac566ee391d65cb38c268bd38ab0798372a7c5d3681ce44359ae65f3591c73d34505f063337229532f929b832c77ce0329e8b6832404985317d2896302618602fd7bb072f4793972ee03aa62ce12c232c9b9c2a2b5dbb3a
  | 5, 2 => 0x871dff6d852940ef84d18a958449d6ed8363d7d482d990a8826ea7448268fc17823f130f81d512ef801570617fb16bb07f013c727e9866e07def52a67da53f8a7d941d3d7c5eaaa37bf4df697781b6e67732ef6b7712113174f81c1d74c073ab73e40ec8735915f872bb3d4172a3e43f720d3f387131ddab6fd26d926f46ea896f2cf4196eecf4856e84f1666e7577b76cdd46e76c925be06be53abb6bd2c0496b889296699167cb69877af768a4bde068876cac683b74f0683a1d5e671857de6621577a641c25aa6415ff42623e14e261b93a7c619595245ffc89cf5f5990455f53c9ff5f26cc2d5eeb51b25c608809586708a557a28dd357a142ad562e41bb
  | 5, 3 => 0xbbb18dc0bb1566adb71c186bb7160504b705d192b6b2184bb5bb3732b57de566b53403d7b3b99276b33a1feab305a89eb2e82829b1ac75d2b1591820b1259e0cb0c9d09db0723cd8afd2503caecb0535aec7bfd4adb6406dac4fd0d0a9a217c3a98f3acaa8c87d79a87a2496a6e88dcda66d24eaa5cc42e6a576a76fa558b22ba52a0f5aa39a19eea3961694a1eb4ba39fe9a6e79ec2d1ab9e3d16699dc255ee9d892c919a6e4a0c98efb2e297eb2351967b719a955e22df955b14c693efa3009373003292c2774192949db792273db091715b76904a863a8e0f6f7a8dadf82c8d16bbcd8b3fa4ad8a6d2ada8a3cefb88a3121018990b98388d59205889fc2ef
  | 5, 4 => 0xeded11d2eda7374cebdb231ceb6f1ae9eaf32525ea9da106e9f1708be97dba26e92a7c6de89edf8ee62e0954e5748865e55c07f1e4f03003e3162b5ce287aabae237f4cde12cd62ce09087b8dfdebdeadfb3d43dded285b4de61b469de596cadd99a7c53d7205751d702c3dcd6c905a6d67bb658d677e492d60e7ab6d5305f29d3c0077ed3226381d25e1dc5d2183c47d0cc87dfcf7e460ecf2943e5cf1bf316ced09d90cd231f05ccc2bc33cc2883d7cbdfaa51cbc8bb1aca89811ec80adcfbc6d5942dc6a21a19c68a05b6c60ec60cc5eeb8e5c3e75581c3e5d254c2ef1302c1f2c1f0c160739abf6bd287beea647abe950111bc986908bc1135adbbc3b8cb
  | 5, 5 => 0xff8a7c76fe1889b2fcf9690afb5854c7fb02c9d3fa05cb83f9813da7f8c01b92f80426c7f7327156f60dac91f5ae51f9f5a65c3cf5a3ac71f530504af505f26bf4d6245ef4607347f42597fdf223f341f13a407ef11b29a2f0fd1e05f0a9b8b8ef9f34b5ef5321c2ee1eef0f
  | 6, 0 => 0x43c9baf23fc300563f6479383f4d42f43e70bac73dffed743de9876c3dbfdf083cfbeaba3aeb8cb53a86e47f396d0f6e385ec8e536b68c0236af15f83591c73d3527c71d3483af6e31a80ded3060454f2f4793972c72e1272c4877812c18e5692b7939922adb6a2a2aa0cf3829dfe903255ff366249d61082432575c22b211b6220bc5662092ca611f67255c1f65d2121f37eee91c311d641c2b91e01c2883c71bc5544f17a94e0315ba0beb15862d3b14fef9e014ecd21f12edf1a312a67e2d125ffa721240e39611f3f23f104786800fd568ce0f63a6900e5af45c0e310d2b0c94d4dd0bbb60490b95e68309310292090c821006b4a15706a72c5f01b641ac
  | 6, 1 => 0x7b0a16d17753fbaf766ca3b67493c4e07361c2ea734caeea724eeebe7010d4096fc3cde36f4f97746ecbae436d558b646d380ad06b26dd0e69e39a5d696d0a13670c46a4641c84cb63b066636325046a61acb0385fa23d215f90f1ee5f4421ba5f2fdeee5edd3ff35e6198e25dd032dd5d06a59a5cf4d2525ccf1b7f5cc48cba5c47e82459d0c18c56e8cac256132c01556511fc545ec2f5541ee3ac53f08e0653de039153660379533c5b15531edaa0519c681a518fca9750fd74fb5005f49a4ddcc4a94bc13e3c4b7aca9c4b74362b4a25c1144a002b7b49ce25c8495a244b4928d85448ff2ff048d48d6a48b0d70d47e1077644c40fa444ac605643e5a6ea
  | 6, 2 => 0xc1f2c1f0c1a9de74c0b515ecbf8fd7bebc5f363ebb78fa15b81bfaa1b76cb34fb71e5a6cb6520438b4448e57b438bfa0b3e83135b2273fe4b1259e0cb0b5f857af39fffdac2d6267ab56daf5ab5661eba8edd36da828d88ca60b8ae6a5f74489a576a76fa5240f61a3ff4a9ca3f04d9fa38eb60ba30732c0a119afd0a01711039f150c9a9e068e3c9dae82859b397c4a9ab47a21961dd61195da5ee893cd76c59374a8b292e607d592cc13e392590b099257979f8f8041d08c9020d68be91fc38b8e71108aab8d5f8a730b7f8a06ed4989612ee4883e11d2881a6c7a8747e98182bb4f18826ea744801570617f60166a7e891f7a7d6da2187d43f9b47bb05641
  | 6, 3 => 0xff7f26a1fd1d9b12fc4496c0fb02aea3f33df63bf0dd32ccf0dc2aa3f0a9b8b8ee82f3c0ee6432c6ebaf3b12e63fe7e1e5f13f96e519d867e4fac21be414ccf6e3671ea8e2496314e021f484ddc13115dd36efa1dd0d473ddc3b20a1dc02bcbcd6a39f5ad6572792d50c53cbd3d117a3d3cad621d2dbdfc6d2502e8fd0c36bd4cf7e460ecdeaa29bcd938a26cacf28a6ca1aedeac9f14586c84a408cc59e75ec
  | 7, 0 => 0xff13f26aebb17d13e4fac21bdf9b2bafdd329d31dabd96f6d55e7994cf7e460ebc5f363eb5f0be62a967b5099d544d899374a8b29113e54389a9dbc07d6da2187d43f9b478f12a1a7407ca1a6ecbae435bafac8c4638bc03104786800f0260ba0d6ebd47
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c08080c0c0808f0f0f0f00000000a0a0a000a000a00808080808080808a0a080808080808f0f0f0f0a000a00f0f080808080808f0f00000f0f0000
  | 0, 1 => 0xd0d0d0d0d0f0d0ff000f000a000a000000f0f00000f0fc0c08080c0c0800a0a0a0a0a000a00a0a0a0a00000000c0c0c0c0c0c0c0c5050505050f050f
  | 0, 2 => 0xd0d0d0d0d0d0d0da000a000a000a00f000a000a000a00c0c080808080808f000f000f000f00a0a05050a0a0505f0f0a0a0f000a00808080808000800
  | 0, 3 => 0xc0c0c0c0c000c00c0c0c0c0c0f0c0ff0f0a0a0a000a00f0f000000000f0fa0a0a0a0a0a0a0aa000a0a0a000a00f000a000f000a0000000000f0f0f0f
  | 0, 4 => 0xf0f0a0a00000000c0c0c0c08080808c080c080c080c08303030303030303f0f0f0f0f0f0000f0f00000000000000000000a000a00a0a0a0a05050505
  | 0, 5 => 0xc0c0c0c08000800303030303000300a0a0a0a0a0a0a00c0c0c0c0c0c0c00202020202020202f0f0a0a0f0f0a00c0c0c0c0c080c08f0f0c0c0c0c0c0c
  | 0, 6 => 0xa0a00000a000000202020202000200f0f0a000a000a00c080c080c000c00f0f0f0f0f000a00a0a0a0a08080808f000f000f000a000000000050f050f
  | 0, 7 => 0xf0f0a0a0a0a0a0a00f000f000f000ff0f0a0a0f0f0a0af0f0f0f0f000f000050005000f000ff050f000f050f00505050505050505f0a0f0a0f000f00
  | 0, 8 => 0xf000f0000a0a00000a0aa0a0a0a0a0a0000c0d0c0d0c0d0c0da0a0a000a0a0a00a0a00000a0a0000f050f050f050f05f0f0f0f0a0a0a0a
  | 0, 9 => 0xf0f0f000f0f0f00f0a0f0a0f0a0f0aa0a08080a0a080800000000a0a0a0af0f0f000f000f00d0d0c0c0d0d0c0cf0f050505050505f000f0f0f000f00
  | 0, 10 => 0xa0a0a0a0a080a08e000e000e000e00c0c0c0c0d0d0d0d0000000000a000ae0e0e0e0e0e0e0e000000f000f000f303020203030202f0f0f0f0c0c0c0c
  | 0, 11 => 0x50405040504050400000000f000f00f0f0f0f05050505505050500000000f0f00000f000000f0f0f0f0f0a0f0af0f0a0a0f0f000000f000a000f000a
  | 0, 12 => 0xa000a000a000a000030303030303f0f05050f0f0505505000005050000a0a0a0a0a0f0a0ff0f0f0f0f0f0f00a0a0a080a0a0a08000050500000505
  | 0, 13 => 0x505050505000500507050705070507f000f000f050f05f0f0f0f0f0c0f0c000050505050505f0f0f0f0f0f0a0af0f0f0f0f050f05a080a080a080a08
  | 0, 14 => 0xf050f050f000f00f000f050f000f05e0e0e0e0e0c0e0cd0d0d0d0c0c0c0ca0b0a0b0a0b0a0b00e000e000e000ec0c0d0d0c0c0d0d000000005050505
  | 0, 15 => 0xf0c0f0c0f0c0f0cf010f010f010f01302030203020302f0f0f0f000a000a000000000000f0ff0f0c0c0f0f0c0ce0e0e0e0e000e00303030302020202
  | 1, 0 => 0xf0000000ff0f0f0f0f0f0c0c00000000f0f0000e0e0e0e0c0c0c0c000000003030303f0e0f0e0f0e0f0ef0f0f0c0f0f0f0c00f000f000a000a
  | 1, 1 => 0xf0f0f0f0e0e0e0e000030300000303005000500050005f0f0f0a0f0f0f0af0f0e0e0f0f0e0ee0e0c0c0e0e0c0cf0a0f000f0a0f00f0f0f0f0a0a0000
  | 1, 2 => 0x30003000300031010101010101010000f0f00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2000330201003
  | 4, 0, 0 => 0x600170b40607160d406001514406130912406090b0d406110004406001008406000f0b402090a0d4060e040d406000b04406000c0b402000a044060009084020600074060005044
  | 4, 0, 1 => 0x908184020600044060015044061f0b0d406000824423221604400041821400130920406001f0840206040d406001e0b4061d000941c13091b406091a0d4001904184060b100d4
  | 4, 0, 2 => 0x6001f2d406000b24406002c0b406000b2b402000a244062a001040601001640600290b4090b0d184060014164000b041840228001b40227000940600260b4060b240d40600250b4
  | 4, 0, 3 => 0x6000e07406000f08406003104406000408400090a30406002f0b402000418406000316402002f0a4000b101840600070b40007161840206001040619040d406000b2e4000e04184
  | 4, 0, 4 => 0x62a0937406000b364020022044060004304000b24184060b040d416040d1840600042140635000440600340b4001f0b1843306000440609080d4020009324
  | 5, 0, 0 => 0x2063d00095062a00090b50613261b0d53c060004395000600090840600091b3b50600131f3950613251b0d51309390d185063500091b50600130b24506003a093950600381b0450600131e1b506001b0b045001b1604185
  | 5, 0, 1 => 0x4000130a0450006000b0443c001f1b185000016041843c0609390d5060013392b500131739185131b040d1854000090a1650600411b245400600130750206002f1b50638091b0d5063f00093e506091b0b0d5091b160d185
  | 5, 0, 2 => 0x4013090a0d53c0600173953c061b040d50006090b0d4060013441b506002216045060004393e50600134304506131f1b0d5020022091b5063f001314506001b162b50600090b0d50600091b3050013090b1850600090b425
  | 5, 0, 3 => 0x63d09421652322091b3e5064900130953c001b2418506131b2b0d50648091b0d50613040d4650600090b4750609393e0d53c0600090b50600091b0550609160d465063d0016045060009451650041091b18506000e09395
  | 5, 0, 4 => 0x60e091b0d50600091b0b53c06000b105060017393e5060013044c5061b043e0d5064b001b245063d13040d5020600090b50600134a395063d13420450013093918506000a16045063d09160d50200091b0a506000e1b045
  | 5, 0, 5 => 0x6000939475500200091b5000200090a40006000e0443c060009395001b243e185063d00190450600071b1650600191b245064f001f1b5061100091b506090a160d506004e090b540060016045060013073950600094d165
  | 5, 0, 6 => 0x60013551b5060009164650613071b0d506001b04475230600090b5020600093950600091b545000600090b4400613040d5060053090b5063d190942513091b0d18506001b0b1050600091b5250600131b5153c0600092d5
  | 5, 0, 7 => 0x6005b090b506091b0d4755a0600090b50206001b045065900091653c06091b0d50600091b58506001304465063f0009165060013095750013171b185000600071640019091b1850628001b3e50600560939506004104395
  | 5, 0, 8 => 0x620600090b50656091b0d506004117395060013096150600091660506001604395060013095f50206091b0d5001b24185e55d0013095c53c0600171b53c06001f0b5064109390d5060019071b50006000b104063f0013045
  | 5, 0, 9 => 0x130968185061309426052322091b165400013260a5060009165c506001f1b0b506001b24675060916390d50600131b6650665130964500091b182152322130939506001309635000206000440600131b2e506001304605
  | 5, 0, 10 => 0x6c0600090b5060013096b5001339241850600171639506001309085061b16040d56a0600130453c06001f3952322131b045060009395e50600171b3e506001e1b4753c06000b245061304390d53c06001e1b569060009395
  | 5, 0, 11 => 0x61317390d53c00090b185060016040d506000e261b50600381b2450600130b045060041093950600421604506001b0b245001b16241850600091b4750006001f0b400091b6718506001b045e55d0600130453c060009685
  | 5, 0, 12 => 0x13261b185001304184c50013090a70506270009165131b240d1850013251b185062800133950600411b0450613090b0d5060013096f53c0600392453c061f1b0d5000616040d4060013096e506091b0d5e506006d091b5
  | 5, 0, 13 => 0x600091b725060041171b5063d00162453c0600261b53c061b240d53c0600251b5060039243e50600090b0853c00093918540000e090a5060013711b50641091b0d54000130a2450006000b24400091b0b1850628001b165
  | 5, 0, 14 => 0x63d13422450600190939506000a16245690600091b5060076091b5064f00090b506000e1b245060100131b5060075090b53c001b041850000090b18406001374395064b000939500131f1b185061309390d506001309735
  | 5, 0, 15 => 0x600191b04506001304705063d00090b506001f1b4750600171b1653d0009161850600261b3e523060016045063d0013265061b243e0d53c0600291b53c091b0d18500131b2b185064b001b0450009393e18506001317395
  | 5, 1, 0 => 0x91b3e0d1850613171b0d50600131b7850600130b1050619091b0d53c06002c1b53d1309421854006000e045060041091b53c06001b2b5000e091b1853c060009575063d0007165001b043e1853d00130418506007709395
  | 5, 1, 1 => 0x60013092d5000939185e53c063d094254000130418562065b091b506001309395060038341b50600413924500060019044400600090b506001b244750600090b3754000090a3e5063d13074253c063d00045060079091b5
  | 5, 1, 2 => 0x410939185063d000e0953c40060004500091b1847506000939675060038090b5001b04185e5063d00043e506000963475063f0013245500600090b53c0600096353c06001b2e50013071b1850206001b24506001b2b3e5
  | 5, 1, 3 => 0x56091b1850600131b7d5066500091650600160418506001b046757c0600091b50600131b0352213091b7b50200091b185091b0d185e5063d09423e53c060009085061309680d53c0600071b5067a00090b506001639245
  | 5, 1, 4 => 0x600091b8050600091b0850009163918506091b670d56206001f1b52322131b245400600043e506001326395061339240d5066500130453c06000b04506001325395060013171b506007f090b506007e091b50600131f0b5
  | 5, 1, 5 => 0x6001b245e506000932165063f00150953c06090b0d5001304391850600261b1653c0600096f50600071b3e5061b16240d5060038093950600090b395
  | 6, 0, 0 => 0x6650013091b63c0600091b0b60600131b0418623060013091b6060013091b836000600130968506008213091b606001309396460600091b161860600091b0a3e63c500600091b67a0013091b1860600131b39246060013093918606810013091b63c400600091b6
  | 6, 0, 1 => 0x6001b1624506004e13251b686060013091b6500600091b3e6000600091b6750613091b0d18600060013392450013091b391865a060013091b63c067a00091b6007f13091b186400600091b3e640063d00130960013091b1885606001384091b60000091b185e5
  | 6, 0, 2 => 0x91b16185064f0013093960006131b240d506004113091b6000013093918562060013091b60600131b240d688060013091b6067a00091b3e6060013091b8763c0600091b3960600131b42246003c0600090b5060013091b3263c06007f091b63c0600131f1b6
  | 6, 0, 3 => 0x63d00091b166064f00131b0460013091b0d186060022091b1660600091b393e6060013091b436063d001309396003c0600093950013091b4218606008913091b60000131b0418506002213093963c0600131b24600060038091b5400013091b0a6000600091b0b5
  | 6, 0, 4 => 0x3c0600091b0d606004e131b2463c0013091b1863c0600091b426060013090a396064f13091b0d600400013090a50613091b0d466063d00131b046003c06001b045060013091b45600000600090b40600138a091b60013091b0d185060022131b0466c060013091b6
  | 6, 0, 5 => 0x63d0013045400600091b16600063d000916550067a00131b60600131b0a046064b0013091b6060013091b4c6400600130939606001309395c6063d13091b0d6003c06091b0d5000600131b2b5060013091b7b600060009393e5063d13091b4260600091b0a166
  | 6, 0, 6 => 0x6091b3e0d500063d1309425500600091b166000600090a1650600091b3e0d60613091b0a0d65d060013093960600091b423e6400600131b046004e13091b186063d0019091b65006001309396060013091b4d6230600131b2460006001b043e53c0600091b476
  | 6, 0, 7 => 0x6590013091b6063f0013091b606007f1309396068c0013091b6060013091b466500613091b0d60040060013045230013091b186067a00091b166060041091b396000013091b1853c06004e091b6001353091b186068b0013091b6067a001309396400613091b0d6
  | 6, 0, 8 => 0x60013091b8e63c06005b091b600063f00130955a3c0600091b600020600091b5060013091b6060600131b04396060013091b8d60600091b163960006004109395000600091b475067a13091b0d6233c0600091b6063d0013091b6003c0600091b53c060053091b6
  | 6, 0, 9 => 0x5d060013091b6060013171b39606001309423960006001304395623c0600091b66a060013091b600060009163953c060013090b640060013091b60600131b241860600131709396230600091b3e60613091b390d6060053091b3e606005356091b6067f13091b0d6
  | 6, 0, 10 => 0x6280013091b63c060013093960006091b160d50600131b040d60600131b4204600232213091b5060013091b9160600091b160d600061309390d506003813091b6060013091b0b60613091b0d9060600091b421668f060013091b60006001b1604506001309390d6
  | 6, 0, 11 => 0x60041091b53c0613091b0d6064f00131b24606004e1309396060013091b3960000131b2418540060013261b63c0600131b04600060013090b506007f1309686003c06001f1b500000600160440013091b184c66c3c0600091b600060013173950006131b040d5
  | 6, 0, 12 => 0x230600091b1660600131b0a246064e13091b0d64f0013091b186060053091b166066500130939606001317091b623060013093960006001309395060013530939600062800131b506004e131b046063d00131b246003c06001b2450600091b3e186060022131b246
  | 6, 0, 13 => 0x60013091b476060013091b9263c063d00091b6230613091b0d600064b00091b5063d0013071b6000613091b0d54006000e091b6061353091b0d63c064f00091b6400600131b2460006001b243e53d0013091b186003c00091b185060013091b706230600131b046
  | 6, 0, 14 => 0x63d00091b3e6500013091b186060013091b686060022091b3e6400013091b1860000091b3e185060041130939600060013171b5
  | 7, 0, 0 => 0x6007f13091b6067a0013091b650060013091b640060013091b6000600091b3e5060013091b0a6063d0013091b6003c0600091b506002213091b6064f0013091b6000013091b185000600131b245060013091b18623060013091b600060013091b506001353091b6
  | 7, 0, 1 => 0x6004e13091b63c060013091b6000613091b0d5060013091b0d6060013091b426000600131b045000600091b1650006001309395060013091b396
  | 8, 0, 0 => 0x60013091b5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x31c4283ff002452300c0241000060080000180203ff302d5600018020000ffd2a9
  | 0, 1 => 0xce73fdbafe0302d04ffc00b55800c710a0318c02450c6000010c631cc38339cff6eb
  | 0, 2 => 0xce73ddb8cc0300904300c0241000060080f83e0fc133936a4ca31be06c5000000000
  | 0, 3 => 0xc6300c10318c7f0e9318c0245000000904318da2670c6300914303e06c1000ffdbad
  | 0, 4 => 0x318000043180620c0c0318c200e738cf1ffffffdbec00000000000c02410c6c95231
  | 0, 5 => 0xc60008100e7380f16318da267318c730e0318c22470c6ffdbbdc6318c30318c730e0
  | 0, 6 => 0xc00000c6300914300c0241300c03000fffe0fd58c6060090f83e0fc1000cfd2a9
  | 0, 7 => 0x318da26701f07c0fb31bff6ef7fff83f560641f03afe0f97f25ce725d98fe6f83f14
  | 0, 8 => 0x1f02a4c6000914318da026319c770e3300da263000368088fe7e5fd9fff36adde
  | 0, 9 => 0xf83fffeb7e6febf9c000da02200036898cf83e0fc1318cf72e1ce725d98ffff83f56
  | 0, 10 => 0x318d82653c0f03904c633dcb8400068088f7bdee7f01f07c0fb318e32c77ffc734f2
  | 0, 11 => 0xce324d98000f81b04fff25d9cf39002442003e04803fffebfde31bff4ae40607c0b9
  | 0, 12 => 0x181a0260e738cf1fce7ffdbac00c95221318df26f7ffffffff300da263339002442
  | 0, 13 => 0xce720d90b3fc9f67bf83e5fc97ffff3ff6ce725d98ffffffffffffe5fddcc0360984
  | 0, 14 => 0xfe7e0fd1bf9f83f46f7bdce7d339c734e231cdb267c1e0780f8ce71cd38800c95221
  | 0, 15 => 0xfe3fcff93e1f87f07398e23c73ff06a4da00000241318fff2e9f7bc0e550e7308d1e
  | 1, 0 => 0x7c00014bfffff6fb003ff4aa7dec730f0000e32c37feffbffcfe3ffffb41f0680da
  | 1, 1 => 0xfffdef7f8e7000d1606405018fe6ffffbdf7bffeff718f7b0e8f83fafe33ff36a4da
  | 1, 2 => 0x700c01b08421180fff002452
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b5c2203ffadc000711da20014a560880739da2203ffffc800fffff2202b5ffc000
  | 0, 1 => 0xdef7dffffe0fa080052800ffff5ad70800739da2001ce248000d6b5ce382318977ff
  | 0, 2 => 0xdef7dff8dc0720800f83e820035ad70880f83e8fc008476b763fffff20014a560800
  | 0, 3 => 0xd6b5ce0035ad738fffffff2002b5adffff739da2271ca720800f83e8200000523fff
  | 0, 4 => 0xffeb700035ad70880d2b58e200a528c71ffffff0002b5adc000001482001ce24b763
  | 0, 5 => 0xd6b5c2000a528c700739da20035ad73800210820073ffffc800d6b5ce203fffff8e0
  | 0, 6 => 0x211da000084208000fd7ff20034ad63800fffff2001ce768880f83e82000000037ff
  | 0, 7 => 0xfffff22701f05c0fffffff2273ffffff000440503fff1fb7f008c625dd8feefebf00
  | 0, 8 => 0x3fd4a00089c739da00035bd778e3711da200084768000fc7edfd8fffffc89c
  | 0, 9 => 0xfd7fffc03eefebf9c739da22000052089cfd7fffc037bdf78e0ad6b7dd8feafa3f00
  | 0, 10 => 0x739da2203c0f23800d6b5cff8c0000009cf7bdee3f00a0000ff294a30073fffff8e0
  | 0, 11 => 0x8c224dd8000523f00ffeb7dd8e31894000ad7ff0003ffffff9cfffff00001f05c09c
  | 0, 12 => 0x381202700000071fad7ffdd8e31894000739da23ffffffff00739da220000003763
  | 0, 13 => 0x8c625dc023589f77ff83e8fd8fffffffe000000dd8fffffc89cffffffd8dca760880
  | 0, 14 => 0xfc7edfc03e0fa3f63f7bdee3837bdf78e073ddb227c1e0580fcd6b5cff8c00003763
  | 0, 15 => 0xfebfcff83e1fa7f03290a21c73ffadc09c00000fffffffff8e0f7bdee000a528c01c
  | 1, 0 => 0x280003fffffff8e0001480003def7b8e0000001c7ffeffbffcfffffff801f05c09c
  | 1, 1 => 0xfffffe3f00000071f04405018fffffff9cfffffe3f3def7b8e0f93fafc03ffffc000
  | 1, 2 => 0x500c01f084211c0d4a000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 34 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 34 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 147 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 147 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 147 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 147 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
  | 4 => 48
  | 5 => 232
  | 6 => 243
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfe7b9f87fe3774eefdcd74cef76df504f6646629f5593d1be1d74edfdff4c2bcd7f6b7d4cf7f7891ced09d90ccc757dec975ef79b89c0535b438bfa0b3010949a87a2496a6e52307a49d6f37a25387d79f6e50da9e0427458f625da68a39a9cd7fb16bb07d4aca9673fc88a6727861696f57509569c5aee46566ef8c57a142ad5206dc955029bfb34928a4c248b0d70d486c219044ba7f8042f66bb63fbaabfa3e7ccb0a293f3d02284832af2382bc881f2053ff1bdd99e5193bdcc40068bda5
  | 5, 0 => 0x44f886f0428aac6f3faeabd03ec5b8ce3d3e20ef3bd523203a87fc253a86e47f39ce784a3947b884392fdef53858689d3748f53f36b68c0235d7cd483527c71d33a9b2a9338667e6330ec22e32ca979531d0358a31a80ded30c6c19f2f91c9742d5cd7af2a705c4429ec5fc229de22a228a5e313253c66e624524c2423f0516d2399835121f6dcda21b3e2131f37eee91f25662d1df2cc5a1c2b91e01bc04c3f1aefca3919e35794193e2900186170d217514c741727b9ba166a718613741a2e12a67e2d10ea060d0fb50d6c0f0260ba0ec24c770c78b82e0c16d21b09db6df909be2d6e0970e87a0906c89c0658de2f048cfd1803f3e90602f577390264ab25
  | 5, 1 => 0x8504e3ef84e5d0f2826f908881e178cc8188be457fe732567f17b7687e9f380b7e83cfa67daeae6a7d7a73467d43f9b47ca9b17e79aca51d78d05f0e78623443770498b676ae970974844833724eeebe718251106ecbae436e5a87dc6c92fd326c25fa9b6bd796d86b6a66e2670c46a466ba01f86690a366641c84cb6157e18760c3122b606b6ce05fa284fe5cdbcc015c47e8245c1a56635c10f2625bafac8c5b794efd5afaa1bf5a8a9c4d58351b3156e8cac255a5bc87542e7b9c531edaa0518fca975034b3544e9e13ef4e0eed8a4c170be74c1250dc4b65d3584ae701504a64f6f64a01231a49e1eac749ce25c848ff2ff0469a832446134fc945ba8d1f
  | 5, 2 => 0xca84b48ac9f14586c975ef79c7790d20c488fe9bc4034cd6c3585213c2ee51f3c24164b4c0940acebfb7ce64bbe9a0f7bb78fa15badb6f9fb81f3f3db80fbec2b71e5a6cb6a95a4bb665e9e9b656dfa9b4448e57b3d185f7b2dd30a4b2ccb616b2a51c2db29fa06db12a749bb0c17c78b0b5f857ae877c75acea4e69aba36134ab56daf5ab4b065bab178ec1a828d88ca775189da70b8410a6f5d577a661529ba4c3af8fa44a5150a38beb87a17af5a69f58283e9e0427459d39f8319d0511299b397c4a9a815ffc9975d77498dddfa396b89fc0967fd98b95da5ee89179596a91752b199113e54390e7dbf98c3465548bdf46858ae517758a730b7f89612ee4
  | 5, 3 => 0xff2603f0fe3f8bb2fd4cf349fb64177ffa0df30bf945d06af8b4a479f89ea460f630f00ff6128320f5a88300f4e29465f0dd32cceff65784efdbb8f5ee84aa1bea9ba96dea3c5908e7942bf0e5f13f96e5cff3aee59e8dd0e4fac21be300b188e266222ddd0d473ddb5f52d2db1edcccdabd96f6da5f3ce8d97fc8e3d94cd53ed91be07fd60fe754d5bfbf6ad55e7994d2d3d01bd15eb9eccf429dbecd938a26
  | 6, 0 => 0x41a37f504174a18f3f6af7753e7591563dee5dfb3d5622633d45a29b3ce606333c55fb053aa69dd83a9ef4f83a63e2f43983e33f38c9eb16386e1284380242eb378eeb793782538634996d1433a9b2a932e1ee1c30d9886e308138b1305ed37a2da41d8f2d2ec19c2cc19fda2b11d46e2aa5a5c729e79ab82975b70c293946c127a96b3424bd8a782407673222a642ff214ab403213b33881f6545a61c69f4651c2d5a561afd6b9b1a7060ed19e3579419c45e54170178b315502880134e83c41227ae881036f8d60fb6f6d10faa640f0f87332f0f0260ba0e6d31dd0d6ebd470a625f7c0657c9850620e99a0447e24703b23b3d0387678202ba013b029e0a34
  | 6, 1 => 0x81abf49e819036ec81729c49812576f38114018c7f95e64c7ebb14a77eb9f2877cdff2217c4cd73c7bb003667a230fa4795292f678f12a1a7713062576ae970975b96b537522eb457407ca1a73f2fc8a730a829271f4eae171eaaaae70baf5a56dc3019c6daaec266cb2dc48690f83c568420393638b81de5fa284fe5f5742815f4ab62b5ebcee5f5e63dae35d0e41fb5bafac8c5b7c3a935b25c0045af908cd5a1c091958f1d00358550ce056fd873c53f56495523241d6501b71054fe008f64ee98b7b4db527d74d0b67864c2eb4744c2c264e4a7528c3494e4b3546fc9e734638bc034602f55d4446364143cbfcf34370c8e142ce3c6142ab7d4b42ab3da9
  | 6, 2 => 0xce1d5439ce10085dcdf7ec3ecdef792acc7c29d1cb4886e5cb3c9edec5700b44c5564e21c488fe9bc4261685c3c051f7c354cf67c125f06cbffd4df6bf67a6ecbe2acb1dbd59f062bc640ccdbb341e12b960281ab8ac1506b7de59b4b5f0be62b5238496b47a54fdb32afe92b2dd30a4b2a3e9edb20d95edb1857134b15e0708b0895a51af93e06eaea3e454ab97bb5daa1a58f5a967b509a5a38837a3954a7ca32e88d4a2c94220a15648f79dcf6b729d544d899d1f6fec95eb042e95df3577949eeb8493621e3d9317d488925c6e2e912c7f739113e543907948c58feb42498f97c61e8e23c4498a001e7389a9dbc0895ee1208902944a8715e09a82c025a7
  | 6, 3 => 0xffd1ac94ff8168a2ff13f26afdd207b7fd61eb87fc9147a8fba20aa8fab971d8f7eb74baf735a148f6194ea3f61500dbf461d4dff1098be0f0322c32eff65784ef6113a7ec490353ebb17d13eac8395dea9ba96dea138bedea01995be9732949e8c92918e864a89ee732c314e59d0667e5549f1fe3a77b58e17805f1df9b2bafdd329d31dceac13fdc502ae6daf47542dabd96f6da90f8f0d9ec5d2dd9518d6cd929f383d8ba77a3d88f1b14d6dc53aed57ca830d579ca03d55e7994d1cd1ad8d19287c9d0fd7416d0b1d339
  | 7, 0 => 0xff8168a2bc640ccdbb341e127a230fa4771306256cb2dc48638b81de43cbfcf33d562263
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x200028404006288080040101000000000001840400200800000e100000042000000000ca060100304402000201440040008802084090084840201408804024002880080011009000e2018010a402c5100804080710041081200001002048110080000600801000e20082182402d110080600629009000a201
  | 1 => 0x82000030440580201008008110000102202003104000005080000061000001c20200214404000108080000002
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1c140f38d1cc04b0012892010880870460050c40c1081040
  | 4, 1 => 0x413155011d328144c491301
  | 5, 0 => 0x59889b6df85271b65670781f6167df79d7176da6581d65d6
  | 5, 1 => 0x7dc7191a09a38411589206587d775d3de8db81c7656e48dc
  | 5, 2 => 0x5d66d69ea71f7a0769a1f81f5e472882371b6270a075a9e0
  | 5, 3 => 0x86112a6c75857df15b71880505f16a82069ca007255a4581
  | 5, 4 => 0x9635d67dd7851d959c7dc05985e81c6605e165b65d7dc59b
  | 5, 5 => 0x35d6567d71c77a59168da6e015b7197416c77078457a5505
  | 5, 6 => 0x6c130161b9596e07568595a05a081c7d795c8d971b61c656
  | 5, 7 => 0x71981aae180e
  | 6, 0 => 0x7e08596e06d68e37db95b7de7df6db65f8df6df81771b95f
  | 6, 1 => 0x7df7da9df69b7d685b79f65b5d67df7db7d65976e075c760
  | 6, 2 => 0x6166d67d659f7db7dba9b79659696481f6db81f59b8195a5
  | 6, 3 => 0x7dc7db6207df85b85f7d66df7df6df6db7e26db6df6df6d6
  | 6, 4 => 0x59b7dd7df7d87d67dc7e375c6e07de79b91f81b5a05a059c
  | 6, 5 => 0x6db81f62065ba1f8248db5da6e07df9206df5a059b7db860
  | 6, 6 => 0x6db81f81f76069b81b5967de6df5a381f81b61b95b7457d6
  | 6, 7 => 0x1f6db8576da5a06db7d67df6e07db
  | 7, 0 => 0x1b7df7db6df6df
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 1 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 2 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 3 => checkCutEntry dom_43 roots_43 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 78 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 78 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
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
private theorem z5_336 : ∀ i, 336 ≤ i → i < 347 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 336 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 347 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160)))) (range_split (range_split (range_split z5_176 z5_192) (range_split z5_208 (range_split z5_224 z5_240))) (range_split (range_split z5_256 (range_split z5_272 z5_288)) (range_split z5_304 (range_split z5_320 z5_336)))))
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
private theorem z6_224 : ∀ i, 224 ≤ i → i < 232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 224 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 232 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 25 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 25 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 9 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 9 := S_59.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(16, 0), (32, 0), (9, 1), (17, 1), (33, 1), (13, 5), (37, 5), (9, 8), (24, 8), (40, 8), (13, 12), (16, 20), (16, 48), (17, 21), (17, 49), (29, 21), (24, 28), (24, 56), (25, 57), (29, 28), (29, 61), (32, 36), (32, 48), (33, 49), (37, 36), (37, 53), (40, 44), (40, 56), (41, 57), (45, 44), (45, 61)]
def r1sG : List Nat := [16, 32, 9, 17, 33, 13, 37, 9, 24, 40, 13, 16, 16, 17, 17, 29, 24, 24, 25, 29, 29, 32, 32, 33, 37, 37, 40, 40, 41, 45, 45]
def r2sG : List Nat := [0, 0, 1, 1, 1, 5, 5, 8, 8, 8, 12, 20, 48, 21, 49, 21, 28, 56, 57, 28, 61, 36, 48, 49, 36, 53, 44, 56, 57, 44, 61]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [32010877796352]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 5
  | 5 => 39
  | 6 => 55
  | 7 => 12
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd308f96c8a7b19645e5d0a133e106b723db1baba
  | 5, 0 => 0xfa3ba9c5edd15c7eec9530f8e9e879f0d6d46918d0fdb945ce962d21cd167fabc1b34d2dc0110f77bfb25ebfb6b6df49a2bb1664a1f2c1eba1941133a166ae8ca107fdd49ba60e3795646c7b8e840f128d2fa73a84546dd47517cdda74b91d22490eb74237631b76365f3c862ab9d0c529d0e7162286e5ec22283534142290610defeb110d63d7b20c9b83390c85409e0a105bd4098448750140af0f
  | 6, 0 => 0xfc3f9204f908b37af71871dff6b9c127f68c5e80f62dadc8f3ab496ff34c98b7f1da522ce3e94d9de1c2782edff51e1cdf966d64d8d4ca31d7f91da1ccb48c12c41f274ab70e598cacba74caac64fa5cabd57362a5e25b97976864ab974433398f647bb78e9c273e8e1013df8b84ec7a8b2efece7d0dd7437c14e9957778d37b70235e056fdb83b86b5f37666b3e973e66096fec6496f22961c1332d5d91ecdf562b84ff4c06e7864b29f2c944099ede43bf601d438ca306437d8b7f3848117737bbfe182dbb72532c9b71eb2c3cc133236752912308a1d90f304b3f
  | 7, 0 => 0xe3c1d732e335c3d3e054aec2cc9e836fc57e2f84c50133acb9bca21d788d0285782e51cd390efd911944d73e1010b7e4
  | 8, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c003030303030300000cccccccc00000000000333300003333cccc0000cccc00022222222220022000c0c0c0c0c0c0c0c000000033333333
  | 0, 1 => 0xcc00cf333333333003300ccccc0c0ccccc0c1111111111111111cc00cc00cc00cc02222222222222222cccccccccccc0003030303030303030
  | 0, 2 => 0xcccc8888cc008801111111111001100cc00cc00cc44cc47301330133013301c0c0c0c0c0c0cccf3333333333333008888888888cc88cf333333330303030
  | 0, 3 => 0xcccccccccc88cc88000000000003333cccc8888cccc888b333333322222222ccccccccccc0ccc3300331133003311c8c8c8c8c800c800303030303030000
  | 0, 4 => 0xc0c00000c0f333333333332222ccccccccc8c8c8cb23232323232323200004444000044473333232333332320000000044444444000000003030303
  | 0, 5 => 0x404040404040407333333333333030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x20210041431c24143182414204440c20404
  | 5, 0, 0 => 0xcb301015214320253850c8454e20a10050050c205032c62805385202114e0c808054050c809450c830f51432813d4e143301514d0c8094b20c10052ca04401491432025
  | 5, 0, 1 => 0x143548294e14318a500520211000c808041432113d4520a10f538520c114e0c83005385281114e0ca040514350829450cb18c51432023d4e14308151432d329452cc0445
  | 5, 0, 2 => 0x1b14320253850c729450da20a514364829450cb29851570c8294e1432165
  | 6, 0, 0 => 0x6ce14320a67ce14320a67432c828064050cb20c61432c830061432c829e614d0cb20c61432ca04062450cb20c62450cb28167057432c867052c828467032c8280600e148284500e0c8280500e1432025
  | 6, 0, 1 => 0x7050cb28160050c828f500e14320c500e143281500b20a10053850e420a61432c82a364053432ca639014320a61620cb20a638534320a62450cb18a61432c82a161432c82a0624e14320a60050cb3015
  | 6, 0, 2 => 0xcb90828063850c828f638574320a61432c82a764052c828464032c8280614b20a10063432c828062432c8280639c14320a615d0cb2816000143202448e14320a69850cb20a69450cb20a64050cb90a6
  | 6, 0, 3 => 0x1432c82a96a050cb20a60052c830450032c830050052ca04450032ca040514b9082846
  | 7, 0, 0 => 0x50cb20c50050cb28151432e420a64050cb20a61432c8280614d0cb20a62450cb20a60052c828450032c8280515d0cb20a67050cb20a600e14320a5
  | 8, 0, 0 => 0x50cb20a5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc63108c18c620103ff001297fe006f6003ff213ce7213d0e73bdcf801ffdad
  | 0, 1 => 0xf013fffe1fdb18ffeb48c631b03f83f0f49ce7393f3ffffdade3188460
  | 0, 2 => 0xe73f0be8318c0c0be0fcfd2fc7f9fa7c63109c9ffffffff9ce7e7efff88672
  | 0, 3 => 0xffffcffc000012939cffefefffce6feffff0fedf1fe1e9b9ce427a1ce77b1b
  | 0, 4 => 0x39c0052dffffffffffe737f739ce4fc18c00405ce7ff7f40018c808007798d
  | 0, 5 => 0x6318d81ffffff7b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xce7358019ce6a003ffb2800252007ffb5bff0014a510000c6329cf8009afff
  | 0, 1 => 0x150fffffd5e03ffffe302d6b1f83f83e0f014a5381f3ffffc006739ac60
  | 0, 2 => 0xb5bea000b5ac5e03e0f87c1fc5f1783ce735ffffffffe0294a743ffffffc60
  | 0, 3 => 0xffffeff800001ffed6ffc3e7ff6f07cffffffc1f4fc1e0fbdea20018c65000
  | 0, 4 => 0x73fffffe1f3ffffe3e77bdec7c4a400f07fffff1f000487c18000039f
  | 0, 5 => 0x42109c1fffffc60
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 42 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 42 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 42 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 42 then wireAt i else 0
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
  | 4 => 11
  | 5 => 112
  | 6 => 205
  | 7 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfb2fa721cc13c2ebacba74caa16488ab87e4f9f46d2ddb272a8729f92a2879411d3c38a61cdd87ee09e59df9
  | 5, 0 => 0x8ac2cf8388f189aa88a78b8480930a837f81ee867f730a1b7f1459637d5789437d1154ff79a665c1788d0285782e51cd748c00b473388c676fa6e2df6c5b746e6a48090d653667d862a63736624feab9618636ce6127861660c8e4305f70fa2d5d9b48db5b3990b6597bb01857395e095507004654a84f8e4e486e494c7910384c1a5f8045816c3d4455b75a43b32555438510f7426b12b74265108f420269623bea28ae3b8b77f63b520a7b38a1b82a2f6a06052d75a4bc29c0034e27d8bbb4231217161dfaa2761b1e90f117308f4c14db3ea2147a7c8011defc6010e69f631010b7e40d023c760b8311020aa9e3ee0a28647d09e59df904bacbc5031b2553
  | 5, 1 => 0xfc2323b9fbb36f5af52fc72af2d541e5f20b3972ee5ff518ec8ab5a5eb3a1e25ea1bcb69e8004a91e3e339b9e3c28daee3c1d732e335c3d3e2dcb610db0e3673d8cf73ebd86beb13d7dfd7b4d6600f05d0841e41cc2ef81ccaa5cedaca19bb7bc8672bf8c784f4fac2cce36ec26e32b6c240d00fc1e21f57bbfaae96b7ade4e5b721d186b0a5b2ddae8c82fdae4c1867ad6c8295ad0dd1ddac5ce297ac5c9811a6597c81a633f72ca5538a87a4353d8fa25c65aca00122a09fa271e897e650a6
  | 6, 0 => 0x4abf1a164a9ddf6a4a751f1f499f19ae494068f648cb8ba94637ada745ab9a4844460e5c4441741443e2c35c43bc545e43008fa742e5c3df4287132741b065994149bbcb40a3b3863e64798d3b801f05399ca66b393df5b33922758b3537f89934e41ba7332976b233054d3b327939dc31a0703c3191ecb1308d27022f6d269a2f0e75e22e2278742dc3c7bc2d3836de2d299f7e2af4f3c32962e93a28938e01285a208625a9ce3521232dd11a404ce9195f74301886e88916d8fd21163e719b145db8a313fbf5f7121598db11a25b810f85a7b30b8b0e640afefb0508f8b39005cb228a04c36f2003b5e5e9023e0b87018aaa500182928b0165ceae0112603d
  | 6, 1 => 0xa3b1d4eba323d1d69ff788ff9ed5c8239dbc80f79a15e7e8996a3d3799574d219852f4fe9816f00697d046989734d2d7938a2981928b072691ef97289132a11390b5a53b8d882dad8d1646688caa87f38b14505d887aeae8857113ac856ec4e7848fb5f9837ea784817645f37dffc10e7d1812c87c5e53997c198fe07be157c17b80e0d17aa3c06379bff56a77e32820744bcd4e7445d9ac7276daf2709cc63270587f90704f405f6d7ea7976cb46a0c6c1c6f6e6a00ee9669393e0e6921a5eb67f910586711cf2a6685bbcb653667d864c593d55ee01e1c5e540abd5b9ff6d759e07bb95636ac8651b16e514e2f9c214dfe21e24cd6c34a4c65983e4c1a5f80
  | 6, 2 => 0xee343dd0ee1b43fdee19129ded448ad2ed04c123eaf3f0ade828ad6be7ad1545e72101e6e7146636e708ad03e702f0b4e6a9fc4be68852d7e5537acfe4f948cde2065f60e122cf0de0679819e02f146adff5a6efdcbc956bdb02d8fadaa42842d857ce59d614e71ed5fe33e3d5faf238d5b63666d59c4180d210ff83d1df93b0d1191397d024fb53cf0e756bce9245e3cd133ccacc003137c7d0788ec771c7d6c72d62cfc5a62dd3c57e2f84c1ca31ebc13e1e8cc0e48d2fbe2129a2b79a6cebb750cc4db67a6c83b61bbbcbb4e69fc1b2b79cd3b274eaffb0b46aecaf7648c1aeea3562ad8e852dac092051ab5134f3a7305970a6e0c42ea6821376a4d17b18
  | 6, 3 => 0xfffcab18ff343c92fdf10938fc32b63ffbdcfa7dfb7e49c5f2500e80f21735f1f204cb47f0bdfbf4f0bb3d21f09884d1efef21a6
  | 7, 0 => 0xe8865fd0dda09adcd3b21256c7ac3e4dc2be4c71c2a4578bb479dde1a323d1d6938a29818cff9f0a6921a5eb6888f6dc66c80b75653667d8433ec29136487f0130ead9672f8f293226460bbe1c168bed1acbddc7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4080c4040001840424409010000000160902404c102880982071010000e102000042020002840c14071011040a2022081c404810388080403101000000030001c2060031440c00070808000000200100208003104040060081000c910100004206c003880a0064900800021008018a40600018400000508000000000
  | 1 => 0x40880000411020018a2040021440800408818000a1020018220600008408000308100081102001822040032440800000023040620201014404020388080c051010180e202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x30c61440c2042040
  | 5, 0 => 0x61730549654051348f39114040f38000d30330b284240207
  | 5, 1 => 0x14c7007820420c055574c00070c6c36990151c031558f315
  | 5, 2 => 0x6177883a48a00008e28600628057c386021c7cc247602056
  | 5, 3 => 0x250007003a51043408a0943
  | 6, 0 => 0x6163c1a6b00c3101001d64106081ce72aa5032862799c610
  | 6, 1 => 0xb507163ccaa9aac62842c610a843a5b1830041caa9410a2c
  | 6, 2 => 0x61c3ec40c72695001c00002c72aa4c70041e70da4c01c718
  | 6, 3 => 0xc2a61c429607bee030a5c958bb0200a4898d42f95041836e
  | 6, 4 => 0x96794072ab1840e61779c940002070bdc3eaa69c277163ea
  | 6, 5 => 0xc200940a177aab176291e794e38c331b1872c402601410
  | 6, 6 => 0x25b00a2c610710300368
  | 7, 0 => 0xc70c30c00c01031c31031c40c30c310
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_52 roots_52 5 s ws hint
  | 1 => checkCutEntry dom_45 roots_45 6 s ws hint
  | 2 => checkCutEntry dom_53 roots_53 7 s ws hint
  | 3 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 4 => checkCutEntry dom_29 roots_29 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 39 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 39 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 55 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 55 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 12 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 0 = true)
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
def pairsG : List (Nat × Nat) := [(16, 0), (32, 0), (9, 1), (17, 1), (33, 1), (18, 2), (34, 2), (19, 3), (13, 5), (37, 5), (9, 8), (24, 8), (40, 8), (9, 11), (26, 10), (42, 10), (13, 12), (13, 15), (16, 20), (16, 48), (17, 21), (17, 49), (18, 22), (18, 50), (19, 23), (19, 27), (19, 51), (29, 21), (24, 28), (24, 56), (25, 27), (25, 57), (26, 27), (26, 30), (26, 58), (29, 28), (29, 31), (29, 61), (32, 36), (32, 48), (33, 35), (33, 49), (34, 35), (34, 38), (34, 50), (37, 36), (37, 39), (37, 53), (40, 44), (40, 56), (41, 43), (41, 57), (42, 43), (42, 46), (42, 58), (45, 44), (45, 47), (45, 61)]
def r1sG : List Nat := [16, 32, 9, 17, 33, 18, 34, 19, 13, 37, 9, 24, 40, 9, 26, 42, 13, 13, 16, 16, 17, 17, 18, 18, 19, 19, 19, 29, 24, 24, 25, 25, 26, 26, 26, 29, 29, 29, 32, 32, 33, 33, 34, 34, 34, 37, 37, 37, 40, 40, 41, 41, 42, 42, 42, 45, 45, 45]
def r2sG : List Nat := [0, 0, 1, 1, 1, 2, 2, 3, 5, 5, 8, 8, 8, 11, 10, 10, 12, 15, 20, 48, 21, 49, 22, 50, 23, 27, 51, 21, 28, 56, 27, 57, 27, 30, 58, 28, 31, 61, 36, 48, 35, 49, 35, 38, 50, 36, 39, 53, 44, 56, 43, 57, 43, 46, 58, 44, 47, 61]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := [32010877796352]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 25
  | 6 => 148
  | 7 => 169
  | 8 => 58
  | 9 => 10
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf66a4201e8b7834fe0b806c6e067d8c0d3d746a3bb30f46ea25bbefca14362b2a12bb58a94a8e059915cddc2757b18ef737948066628066f65ea5bd164c9f63764350ccb5770b5c140e892373ecf254b3eab00433d150f9737a37001239972de0f3f9764
  | 6, 0 => 0x6e2c36f768afab606850ce08679425e8678943f465bc40d065aaba8b64e9423c644ce0b964350ccb5fa373865cd723815a9d63fa5a43eea75753ac965677ba63560d69a25075095f4dfe12c34b80b1af4895d1fb47b02abb46e60f7b46599245463a3a0443d1866d420e0eb140e13c263b6f9c903975bb4535bd9f70358a913f34f004ea32eafe2c32df21393209c3cc31250b852c8264172ae796e7282d00c6273fe96e27390ca5249dde452475901f22ed8911206cba951fb3f3161e8d1b201c91bdd51c0861a61a59281118c9a73a17a96ecc175eed0e152faee212c3ed1911bc82c9102669d50f6b856a0a7f4ee20881e957061fda0b043665c30296bb36
  | 6, 1 => 0xd4ec442bd3f250b1d1816a85cfe22deccdaf47d9cd632a3eca3a23b8c88a6e4cc86516ebc3e0ffa5c1d71bc1bf3bed61bc601da2ba4015f4b90dd7d4b48dd4dbb406666eb27fcfc3b2124c9eaeac06f0ae4cf411add5c4baaaf95670a9adf39da6432d0aa3aa8a42a20cb5b99efbd32a9d01a2749c98848a9aec82239a882a909a2ed30f99bd0b2a98b3d94c98750ce89686fc699581e96b95535ea0953bb178947fa7cf93edfbee902792ca8fd79eeb8f8b31478f6aa0e78f01c5668ca1da528177d97e814bba307ecd52bf7d523e387c686d067c355ed5799353ac79548748786c39b47792b76776813006717be4ce715a33fc704a1b477017049c6fd7dae9
  | 6, 2 => 0xffa94659fceeb038fccb40e1fb38a271f94acfaef66a4201f3a36779f0f8a26bf04d7746ee96cd86ecba3d91ec83afdeea5557d8e9f15e54e7859c8be5089e59e42d34dce1974fb9df44b6fcdae0771b
  | 7, 0 => 0x644e88da630326076245d4795fdafcb05bb9c0fe5b212d6158ab8d10585105945741af3953b36f7452bc8da352090bb651ccfdab5199a50550fc01774fdc2ed34e53ea954b5fb76849ffafd2492cd1554887d50145b7ad344407f7c83fbcee743ca5cde93bf742e437e1825b35fccdd635bd9f70358a913f355a85df32e886163258d7bd301c9a442f3364f52d20343a2cfd4cb22a260c4a274b73702676dfec265b54772038724820135a991da213231d8a3f351b2b199d1a795ca618c0fcbb15613a26143162c813f2966411fe7cb510a1b9c30dffae9a0b6ee8fc0ae82a630a4e06c409c60a0e097f4255061ec7a90408974201dd076b01bcd51600bcc889
  | 7, 1 => 0xb641fae7b48dd4dbb369edcbb2a00218b11797b8b0d8a0a7b0b39c0bb0701990aedbeef0aec582ffad6167e4ad1dd3c2a9b9764aa4d1a43aa44718f9a3aa8a42a34690bea29ebe27a1b8a95e9e9323839cee44459c926e6c9c8f302f9aec82239a5328f89994f8869985cad895d6b18d93a3cb7a92eed31491119e6290ad385e8fa4fd5f8ed3aa658e7ef1ed8e4b49138e49b0f18e4176958e3ecefd8be58ad68991e55989376056888b0dc68820bb49865f7def83e79ad9838f5622838cae8a8232e6647e9f37be7d6e9ad67d5f803b7a0eec327603aaa771aff3b771541dde7150dfa170edda11701734246fa9bfe86dce963a6bcb00c26801395a656ee7d0
  | 7, 2 => 0xff04cf00fea21ddffd380cd7fc0d22e2fa2fd5f9f8cfc7b4f7c43d1bf5471d38f4d2a7daeff24528ef7db586ef489e5fef488b4ceef3d63deaa5f6f1ea7a3defe7bd6f55e5637c48e4966ad9e16004fedc55e846dbf4b8b4da1a3f7ed854acfdd73f0427d69eb6ddd5c17823d3ae5a7bd0b41f78ce84e14cce0a5812cdebb28ecb11b533c97b9c3fc3f229dac1d71bc1c1bf43c7bf4f0fe9bd8b982db8fe78c3b802dc33
  | 8, 0 => 0xfffdfc59ff0cdf9eff0a3806f8ec2452f6b22f67f029aa86e6527f1cdfcc1256d3ce8f10cddc3d11cd869532c9d17411c4c41b66c2d474bfbd880469ba11faf3b9a45e1db68d3f41b35f0bd7ad7136f2a8aceb64a89dd0c9a89dbdb69deb9d439ddb52d894dbd1b490dec3a2909436918d842507881c49d684fccbd17d475c447c3a52056bf5ec266afb3f026013f4555e26d6a45c5597f64f2be3f74b51ab274a026ac8409f8ab43f6fb3563d3ccd4336fa74a834bd92e333641e9c2aa950482a430c7b259565191ec41a3a1b9b06e315303b88151282020a5133e104b4e9d201dd076b01737d88
  | 9, 0 => 0xf8c4e5c0ee12c54dbc1d1430b03b1c5f4e31041e46d957713e51fe3b358f846f242a74e0196926bf
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0ffccccccccccccccccaaaaaaaaaa00aa00ffffffff00000000ffff0000ffff0000f0f0f0f0f0f0f0f0ccccccccccffccff5555555555ff55ff
  | 0, 1 => 0xaaaaaaaaaaaaaaaaccccccccccddccddfafafafafaf00000ccccccccddddddddfafafafafaf0faf0cdcdcdcdcdcfcdcf05050505050f050f0000ffff0000ffff
  | 0, 2 => 0xccccddddccccddfff0f0f0f0f0f0ffffccccccccccccccffaaaaaaaaaa55aa5500000000ffffffffccccddddccccddddff00ff00ff55ff55aaaaaaaa55555555
  | 0, 3 => 0xff55ff5555555555555555555555555555005500ffffffffffffaaaaffffffffff00ff00ffffffffffffaa00ffaaffaaff55ff55ff00ff00ff00ff00
  | 0, 4 => 0xff00ffaaaaaaaaaaffaaffffffffffffff0000ffffaaaaff00aa00ffffffffaaaaaaaaff55ff55ff55ff55dddddddddddddddd050505050f0f0f0f
  | 0, 5 => 0xaa00aa00ff00ffff00ff00ff00ff5500000000555555550000000000aa00aaff55ff55ff00ff00fffffafaf0f0f0f0aaaaaaaa000000008888888888aa88aa
  | 0, 6 => 0x5555555555555500dddddddddd00dd00fffffafafffffaf0000000000000ffffffffaaaa000000000000000000ff00aaffffffff00aa00aaffffaaaaffffaaaa
  | 0, 7 => 0xcccccccccceecceeffffffffff00ff55ff00ff55ff00ff55ddddddddddccddccddddddddddddccccddddddddcccccccc0000000000550055ffffffffffffff00
  | 0, 8 => 0x5555000055ff0000555500005555ffff0000ffff00ff5555555555550000ffffffffffaaffaaaaaaaaaaaaaaaaff0000555500ff55ffaaaaaaaaaaaaaa00
  | 0, 9 => 0xffffaaaaffffaa00ccccccccccccddddffffffaaff00ff00ffffffffffffffaa00000000000000ffff55ff55ff55ff00fffffffffaf0faf0f0f0f0f0f0f0f5f5
  | 0, 10 => 0x5555555500000000aaaaaaaaaaaaffff00000000aaaaaaaa0000000000005555ffff5555ffff0000aaaaaaaaaaaa000000000000ffffaaaa2222222233333333
  | 0, 11 => 0xffffaaaaffff0000ffaaffaaff00ff00ffffffff00005555000055550000ffffffff0000ffff5555ffff0000ffffaaaafffffafafffff0f0fafafafaf0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x161828826a101820c5141860a249a8406089055080c50512a0c8820c41420316047a8404180085080c10e0aa1018d0c15420304302a84062c5055080808510a10305122142030e182a8406080805
  | 5, 0, 1 => 0x406080855041800826a0cc820c414c020c40428330086105080c5810aa101822e1542032c182a840608a855
  | 6, 0, 0 => 0x80c1064c159284062c30563608305104d8224060831e636101870c3d918404182886440830f104d8d8304847936086030f4021800416182885080c1061e7d8203220831e636101063a218e040608305636105861e218d0406083056
  | 6, 0, 1 => 0x4611203041982035c0830f63610182183d8198041882d636101011e21820304047ac608ac1061e218198043079363610182029982030418ea76080c1013c9d822a066031e6080c5861e9d918330086296080c10f509d820316182896
  | 6, 0, 2 => 0x36101826c798235062c3056000c5860a4d4d84060870f6080c1060ad19983300832d6080c1061ec98d830418e936620c1061e9d980304182936360c5861e4d8d840608085636101860a2582030418f2f6080c8820c3d8d8406083266
  | 6, 0, 3 => 0x80c13f1e9d81820c7899f67c101820c3d82037a0890f63610182243d9183300831063610182787582033009d9e6086013a3c21800404180085080c1060ae581980448793636105860a219c0304182936361018242758d8406083376
  | 6, 0, 4 => 0x80830f10b18d840609b0f6064410652b581bd0418793608441061e218d8404193086080831e109d820316182a76080cc0218798203041932c636101820d09820304187c16361018278798203041a02764a101820c018203220860f6
  | 6, 0, 5 => 0x80c1060b19800330083105360831e104d8d8316182936080808f109d82450608305636101960c3d8d840608a8f6080cc02431181820c3c99f6080cc02763da18404182886086013a1e218d83041a013606441063c4d820304053276
  | 6, 0, 6 => 0x80e5020c79918322083296921018b0c158d8404180086080cc480c3d820304182c760418785104d8d840484f086080c1010a9d8203300860f6000c106004d4c0242784136080c1060ab58d840609e0f6080c1064c9d9c04062c3056
  | 6, 0, 7 => 0x36101211e218203300a70f6080c1011e1580020c144135860c1060a4d820304180276300908f104d920304187936080c1213c9d824d060831e636101820c758d84060809e698101820c15819104187936080c1060b2d820304182a76
  | 6, 0, 8 => 0x300832910b5800406080855080c1211e9d8004061828959e0c1060a4d9c0406083006066010c52b58d8304180136086010c1e2191020c784136360c1213c4d8d8406187896080c1063c7d82020c984276080e5020c3d8203305831e6
  | 6, 0, 9 => 0x8ac1063c2181980430f136080cc023d4182020c144276
  | 7, 0, 0 => 0x4a0cc020c789b8036101063c21801b080c5860ad0cd84060831e736101820c987b84060830f3c9dcda3080830f10e00d840608340608a980330187b9b08c01820c15c0180418f0826c00203305830f6080cc020c3e8b8406601061eb5d18406441061ee8cc020c3c4137
  | 7, 0, 1 => 0x4a101820c3c2b9c080cc020d49dc04060830f4ee6c1820c3cf137008cc020ca44323080c1061e9dc203440830f26e002020c3c28864a101980484f3b836101820c15d29b080c1063ce002033009d1e600002030418029b46101820c15c004300909e10c1180304187a77
  | 7, 0, 2 => 0x706c1820c3c9b8000101060a214203305830f68e021840608305608601061e216b8008601211e218004480c1061ec70203300831e736101820c3da384066010c1eb5cdb0060830f26e8d83306601067001019104187b0036101820c99825306601063ce002030418f276
  | 7, 0, 3 => 0xc1061e149b003610182427982180418f0826e6c24f060830f7080cc020d587b83300831e26b5d2840660b061ee001980484f136009420304182b1b080c1061ee5c2180418788aae00d830418f136080cc020c3ea3a5080cc02423dd184300831e10e0020304047a76
  | 7, 0, 4 => 0x80cc020c79a3a3066010652b5d803300831e26e6c2030418f2770010c580c3c430406083261e9dcd84060831e3ae10c020c7ab8874a101a20418f39b080830f0a21d8033008313aae8c203300860f7080cc02243e3380093c1820c15801b080c10600c002220418f086
  | 7, 0, 5 => 0x80c1061e153ba306601063c4dcd84480c1061ee0cc020c3e9137080de820c3e33803610182423d8d84060830f8ce71983300830f7361228304187b80000c1060a4d41980418793a2e6c230060831e706601061e4d6bc336101061e21c003300908f26c0cc020c3e3137
  | 7, 0, 6 => 0xd1020c789b43080c1061e9dd29b080c1060aee0d84060831e736101820c3ceb84300830fae21d28406881061ee00203041932763610182023d3ba3600cc020c4dcda3080c1063ce00d8404182886866c20304182b84600cc02243dcd84060830f5ae0022204187886
  | 7, 0, 7 => 0x361278304182b80080c1060a9d823006f41061ee0019804194ad6080cc0242789bb8080c1061e15d284060830f4ef30d84060830f7080cc020c7a239b060830f0a4dc2590662c061ee6c20304187cb7093580304187b80080830f109d8da308c01820ce00203300860f6
  | 7, 0, 8 => 0x80cc020c796b8070101820c15801b060830526c0118406083056000d1020c3c9b0406441061eb5ed03300830f26e0020330187a06000020316182a80360830f104d801b080c1063ad0cd8304187937001180304182b00361018b0c3d800406ac1063cc11983300831e7
  | 7, 0, 9 => 0x4610198041a339c06601061e4dcd8404187884ee6c2020c3cf08709141820c3d3b84060830f4eb1c01b080c1011ec711833008329736101820c993b98041879e104dc23006601065ae1019804847937706c203041a038406601061f11c00406601121ec601061e209d57
  | 7, 0, 10 => 0x6c20304182a7708c120304187b8009781061e218203440831e26e70d84060830f700101bd04187b5d080cc020c3dc203300830fb8e12d83300830f7
  | 8, 0, 0 => 0xd8404187886010cd84060830f7388c203300830f80000c020c3c41360000203316030f600101980418f577006c203041878573811803300830f80000203440831e600101980418f1370012f83300830f7008c23006601067008c203300831e7000000406083055001019804187ad708c019804187938
  | 8, 0, 1 => 0x94203300831e7000cc020c3c9d570010c020c3c41374a8c203300830f800002180418f0860000d8304187936008c218041878874a10198041879e80070203300830f70010c020c3cf087000020304187a764a1019804187d280000d84060830560094d84060830f70000203440830f6009419804187937
  | 8, 0, 2 => 0xd84060831e600e0d84060830f7006d184060830f700001980418f1363894203300830f8008c1980418793708c019804187c680000203bc0830f6006c230060830f7001019804187b4700c019804187937006c20304187a77006c203041879e7000cc020c3cf13708c1983300830f80010c020c3d4887
  | 8, 0, 3 => 0x4a1019804187b480000203300908f6001019804187c670011803300831e7080cc020c3cf1384611803300830f80001183300832960000203041878560000203300909e6461019804187ad8
  | 9, 0, 0 => 0x1b080c1061ec00198041879364a1019804187b8008601061e218203300830f52e101980418793700101980418f323080cc020c3dc23006601061ee10198041879e7
  | 10, 0, 0 => 0x203300830f6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 60
  | 9 => 53
  | 10 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0380e0200c0c00701c0707c0c0e0e338ce3200c9c53ffffc00000925200000fffff122a780e038080303001c0701c1ff303a4731cc737fcd8eb
  | 0, 1 => 0xe338ce33ccc9e70701c0707ccc0e1e338ce320000840701c0737ccc8e1e338ce3200c9c50731cc737fcd8eb1cc731cdff363afffffc00003b756
  | 0, 2 => 0x1cc731c1f03438b80e038080327041c0701c1f0303838ce338c8cf273500000fffffdb6b4731cc707c0d0e2ffc00ffe33ff4978ce30730cc4a31
  | 0, 3 => 0xffe33db494731cc730ccd8631cc731cc003610bfffffffffffffffffffffe00ffd5bfffffffffffffffff8cffe33ffcd7ff003ff803fd04
  | 0, 4 => 0x1ff002a78ce338cfff27bdffffffffff36bef8ce33ff8036f14fffffe33ccedf7bff1cfff8cffd671cc731cdf33638c731cc7f7fcfcef
  | 0, 5 => 0x38c001ff00ae7ff003ff803fd04000001cc331208400000007300088ffc73ffe00ff51b8ce33808030310e338c000000084000000007300088
  | 0, 6 => 0x1cc731cc333618c731cc73000d842e338cfffffdbef400000000032504e338c000000084000000007fc00a9fffff001cc24b6b8ce33fffff6fbd
  | 0, 7 => 0x1c0701c1fc303a3fffffff803ff56ffc73ffe00ff518731cc737c0d8e21cc731cdf33638c731cc707c0d0e2000000003300087ffffffffffffff
  | 0, 8 => 0x1cc730000024108731cc00000904200000fffff122a4731cc730ccd863ffffffffccfff7b8ce338cf33279c1cc73001ff243af8ce338cf33279c
  | 0, 9 => 0xe338cfffffdbef4701c0707c0c0e0fff8cffe00ffc53ffffffffffffff000000000000003ff1cfff8cffd67fffffe3200edd5b80e03808030300
  | 0, 10 => 0x1cc73000002410b8ce338cf33279c00000e33ccc9630000000000000001cc73fffff363af8ce338cf30029800000fffffdb6b78ce338f83f2f1d
  | 0, 11 => 0xe338cfffff12ae7ffe33ff803ff14fffff0000024948731cc00003b54600000fffff122a400003fffff6dade338cfffffd2ee78ce33808030310
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe87a1e8655c0ffd745d1747c2e0e0c731cc718888003ffffe4a4a8000092a4afffff00003a1e87a195703005d1745d3f5b8ffce338ce39dddfff
  | 0, 1 => 0xc731cc73cc88e71745d1747c6e0e3ef7bdef7dd00001745d1f57c7fce3ef7bdef7ddc8c01765d9767cafcff1084210822373fdb56d400003ffff
  | 0, 2 => 0x7d5f55d1f0fffffa1e87a1957ffff5d1745d1f0b8fff1cc731c6662063000006d6d5ffffdf57d5747c3fce3ffc00ffc91ff18f1cc72a9465dc63
  | 0, 3 => 0x6d491ff18ce338ce30cddc6338ce338c2277003fffffffffe239cfffffffdaaff003fffffffffe2000fff1cffd99ff18fff003ff203fc00
  | 0, 4 => 0x25500fff1cc731cf7623ffffffffffff000035ed7bff6aa2000fffffd7bee88e73ff38fff2cffc637ddf77ddf3ff38c4210856288fcff
  | 0, 5 => 0x31c0035d00fffff003ff203fc6300000284117718c0000000910039cffce3ffca2ff003fffffebdff0300c731c82108000011445114f12239c
  | 0, 6 => 0x38ce338c3377001f77ddf768bfc00ffffffffffc8c000000000003ffffd7b5e9292a000000000000954039cfffff92b6e00e735ed7bffffe239c
  | 0, 7 => 0x5d1745d3f4b8ff3fffffff6abfc63ffca1ffc80ff18df77ddf77cbfce07ddf77ddf3b8381f77dd767cae0e000000000110018ffffffffffffc00
  | 0, 8 => 0x284a10000077ffca128400001dc6392a4afffff00ffce338ce30cc0000ffffffffeeffe731cc731cf3223ff284a10025577fff1cc731cf322000
  | 0, 9 => 0xd7b5efffff88001745d1747c3fce3fff5effdaaff003ffffffffffff9c000000000000fffff38fff2cffc00ffffffffffc8c03a1e87a1957df63
  | 0, 10 => 0x38ce310822000031cc731cf33ffff00000452c488e700000000001dc63baeebfffff000031cc731cf300000000006d6d588e7208822898351f1f
  | 0, 11 => 0xd7b5efffff00003ffc73ff623fc00fffff9292a7718ca128400003ffff92a4afffff7718e4a92bffffe239cffffffffffc0c03bdef7a9d770300
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 58 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 58 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 96 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 96 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 96 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 96 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 92
  | 6 => 756
  | 7 => 1306
  | 8 => 509
  | 9 => 36
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x91ffea18
  | 5, 0 => 0xb78aaaa3b306d00ab1ee930cacbf5991aa581b05a9580a40a8ad2820a888889ca5b2b3789bb799049903122a8dc7e7e08d68eaed8d3bbe428ac884c089376056860fe60681e0f6257aecb88577ec9dab7731f0e5728c1b8a6c9dcb6e6b9abd5666d36826611479d760ec1a1e60d38c025ddff01658e6034b56ba437f5649780f4ead5d134dfe12c34cf240e34b5fb7684b46650445afbdd13eb228ac3a8c65c2395a47f7395259613552ab253383a2633168fd1f304a31132de8c7f428fbbf382643064222efcb821eb3f12b1d9bb42d1d8a3f351a2c808d18713c1916053c26102669d50cc4e90c0cb6ed8f0c823c1d09cdf7ce06f786ca04b4e9d204674300
  | 5, 1 => 0xff7e6c78f9160c0ef9113aa2f6088282f353429cf2728825f0f8a26befc63bfaeb24daace776916be46e96a1e0dc483dda99932bda029cb0cedf44a1cb9f90cecb4093dbc97b9c3fc8a02daec6420644c4f5dab8c095f95bbf3af8a3bbf8743bbbcbf55abb6bcbc1bb3991b4b830d994
  | 6, 0 => 0x153de22c152137ad13f2966413df0a3713d5708113cf185d13a6460d11abb01b1164226e10fb6fbd10cfe1ff10bbab1d1015513a0f90a2020f8ebb5a0f7bdc100efe64310ec3c6420e6b1e3e0e54c2180df383c20df0c8940d08962a0ce01dd50cc815770c58f8990ba441720b4aeb0a0b451e6e0ae82a630a973eb60a934cb30a1a761f0a15381409e191420943832908a714d308057fa0073f44a906b7ff0406a587e50694e74a0631466305f9dd7f05e5318a0596b9f9055db6af04b4e9d204726beb044fb56403ddfe97038781a4036642ab034a9907028e526702475b1c0215f5040207ae4701e030d701da8c2100ccd50b0092380b0080e96300598859
  | 6, 1 => 0x2ba9439a2affe15a29fb0d9529f947bf29c8603b29541abe2941b71229153b4728a8c010286c06402861244c2829719427edf33427b4469c27939e5126bf17952676dfec265ac0e12551cc032429a68723a8b099239eb01e237afe64235d45e123155f23224ace6b21f8c3e22167e0bc20d921aa20c857181ff260771fed8f0b1fab47c71f6ef8a71f380cb11eff7a931ed7b5861ec41a3a1e6da5b91de18a6b1daf03d91d8a3f351d4a39ee1ce4d6eb1ce17dde1c6c45b91c3e678d1c0861cf1bd08a351b9c92221a9f341f1a795ca6190e340c18fc58fe18d4e32618cb3b7417f2c73917387da8173522801717dbdd16fb754a16a2906316a12ab91607ac6f
  | 6, 2 => 0x41d4990f406baff93fb9c1a73f7a954a3f6fb3563f6a061b3f4c354f3f25fd303ed0e7f03e607e0d3e5892513e43cda03de1214c3d80ef473d6540ea3d606f7e3d2674863d197e6a3ce1908f3bea4bc93b5e574e3acd0be83abc373839bfb9bf392f1922391b80e139104b5f3910384c38c32193382db3183812a0e9374fcef2372b043d3684aedc3625cdaa35c1e9c035bb063534bd92e3341c088533641e9c335e9086332bc21832b312f9329bd44b3211a6153141d0153123821830bf5dbd3091b32f3030855a30006cbd2ff435a12fa162bb2f43e1072e9c61b02e4b9e562d62554f2d5d4dc92d2478102cd44b632cc7ebc72c8153972bb8d19a2bb3ab7f
  | 6, 3 => 0x541d378553fc1c0b53d84dea539f0b0e52ccafc551b439c45192f7f951924dfe51322bb550d170f950042d0c4fdc2ed34faabe0e4fa1e1334f942bb74f67f7154f2be3f74f0865f04ed09ba44e7b09984e3b60b84ce7de5e4cc9953f4c8dcd344c42c72c4c2bdac54b5fb7684b56022c4af193184aca3f6d4a23da1c4a1c268e4a026ac849681476494e5c3c492cd155490bf55848e063b14880fdd4486af5a147fe369f47510779471d1a4a471c64ba46be1d5746894df5464ac19f461f508645b7ad34459b8e2944b84c0f447ce35544780896441db72a4407f7c843f35b6243cda15443a4ce5742fee4d34299ebb0428c622042562c6b42275e52420f38b1
  | 6, 4 => 0x6b5ebddc6b43c5766ad9993669904ec96801395a67e244ad67af443467597fa866bf861a66a26428667fa097656ee7d06559ddfc6526cfcb64daa81564bf3f666496c083644ec988643269cf638c62f16379ff8a63032607628f53f36284c4a2620d6707620226b861eae90961ac1ca56190b9ee60adc75c60a6eb1d5fec201d5ebe6f615e99dabd5e26d6a45dda24d95dca09655d89594e5d3318d95caf5e745ca73b865c98449a5c8e42a95c1c64385c14c61e5baaec375b37765d5a5471025a464c2a59d0ec36594094e7591ef83258a1b0a4585105945797b04b5738c8965726857c56131e7855fba6e95577274d553695fc552475c554db780154917044
  | 6, 5 => 0x81d0360f81ba835b81a54a42816d978a80a20c5780758d5b7edb9a9e7e65c7ca7e5dc07f7dd9a53f7dcbe7e27dcaccc77d475c447d23de3d7c9848077c73d1eb7c1aa37b7bd416ef7bb8ca3a7b3ce9d87afbf5f47ab6d2f379fa3d2a79cf110c79425587792ba60a78f4301d78be8f37785ff6937723d46f766a099376067e3b760625a975e147c475926239758716137548a32b7495ecd97493958a748ec41e7430662d74297a2b7422624a73a43654736c3eab732f563372ef6dca72e83c6772b16e9f726a2bfa7260af77723ff34271860bfe715ace4d6f8fa0d76efcb4736ef5db166e0cc3ed6d96557a6d3bd5ea6d20b6cc6cfbb9a86c99ee266bcb00c2
  | 6, 6 => 0x97f831ae97b6063397a7848896e6579696053d6d95b33386957ad1e59556268594fedee494c4d1d4948bbd8893eec59593eac76692a4c2c1927530c4924d479f9239d59e920a199591c17e099194146f9182c5a29135177c91340a1f912117c290ad385e909b9b958f15c3378e94b14f8e4176958e25578a8e17b0db8d8266fc8d66e01f8d4bb7958bae56f28b95ad948acad74c8ab2c55e8aa13e2d8a0383b389fef2ad888e0f01884c4af98834770b87ffc599875ab4c6871f3f9486ddedc586c1b5ef85e809fa8528b0678523947c84fccbd184a056258415c25683c44c00838f5622837725b183733717836590688344178082b0f034824fb18482231161
  | 6, 7 => 0xad27c205ad165c6facd6aa1aacabe818ac3f7c6eabc7ba8fab9aa691aaf85fbaaa631a42aa280e3ba9ab2abea933adfca8edc349a8de4857a79a5a4ba78f7857a7434e3ba6ff57bea6c4a4e7a67d6ad6a647c9ada63adfd7a56eb312a5564fb6a5363430a4fb357aa4ed6d98a492c4c3a3e7af13a34690bea22489a7a21e100ba1dd53c5a1c90ceea1702371a0c4c8c3a067d746a034c9159fd364a59fc291f79ede16a69ed1f3d89ec8f2149e0e454e9dec7ccf9d9609859d92bdec9d8898e59ce8f44d9cdd57e49c446fd19c1b53ef9c1709d79ac3ed139a6ef5ff9a63130a9a317aa799ecb37499c2af66992c8d5599193da998fffb8898379fba98208ae3
  | 6, 8 => 0xc1b39dbac12d474dc04976eabfe91c65bf4f0fe9bf0a8fafbf05be43bcecccc7bcb3438cbc31e3a9bbfd0623bbb14e2dbb742fa5ba8666a9ba520232ba170c41ba0d07c3b9abbfddb9848703b98347cab906aba1b8e3c982b8d80a73b8d39ee2b830fc2eb76afc9ab6cbd90bb68d3f41b609ef3eb5babf9bb5aa802db54e1a4cb4fb7d5db4972e22b3de2729b3d7092bb3286e11b3061aadb2a00218b2910b1eb275ce58b26b3e78b2692c8bb249cf42b211ea6eb2080f1bb1a35726b1998466b1195e4db0b10d2ab061e50ab02cebc4b0087029afeae092afdbf148afa07c83af498da2af32773baeb22f9eae41d65dae1c5194ae195dc7ad4f37ddad4eff52
  | 6, 9 => 0xd7c4a83bd6f0e697d6d7a476d6885ae5d6753898d5c17823d46de2c6d45ea557d3ce8f10d38adc74d2febc74d2ec217fd2ab7130d276bfbed23da84cd1f9bc49d18e0737d0191fa6cf0874e7cef8c0b0ce84e14cce814fabce734483ce6487f8ce05825cce00b0f0cdad5dddcd917726cd869532cd63172bcd50f87dcce603e6ccba9725cbc760d1cb081656ca923affca88c0afca78ac89ca6ee783ca14c89fc97b9c3fc83a010cc80d889cc7c87273c7c22ba7c7c050a8c76087dec752d38fc702370dc6d02e13c6357dc6c572f019c56cec50c45de050c43e4c16c42e3ae0c4206045c39c40e0c30a1fa4c2fb3d6ac2d474bfc293ed6dc1ebe70fc1e9e7de
  | 6, 10 => 0xef7c8217ee398df8ed28386ced27d6b9ed2607fced213690ecdb2a90ecd8d4cdebf106b5eb445e38eb3d9259eb221e76eb0af9e3eaf4b274ea7a3defe98974dbe8a60864e882ee0be8235a22e77a2315e6bf764fe6527f1ce5319ea3e4e5d2e6e4dd9b67e4d700ace4a874cce43cc951e42a1367e3e2d1f2e3cf57cce39037cee2b730c2e250f1a2e1fdf27ae1bf5801e189c4e9e171b26be0a8e1fce0668351dfd75aebdfcf836bdfcc1256df57cca1ded29a59de66be9fde65bfbaddc1b2fddd6809f6dca09b02dc4c14c2dbf9bfc7dbc425bddafd3a38dae9db6bdae906f7daceff75dac446f7d9eeb2c5d9c2dd0ad9341b5dd92564f6d83eee11d824654c
  | 6, 11 => 0xffc21017ffc190ccff9cf290ff4c1ef8ff24a04aff0cdf9efef55645fead8386fe9162b6fe211fd8fe142f22fdc8e350fd5a2292fceb2106fce2389dfc1db866fbeca1d7fbaefb34fb577034fb388f5efaeb78a5fad347ddfaadf3bff9e7fd9af94fa73cf8ebae6bf8e99f62f8a167b9f83cb00af6d11c85f63eb4b4f5fb9436f59588a4f55b60c6f53fb946f42c5ba6f3e1982cf38e6866f36a2727f34bd92af2ecb99cf2af7a61f28b2a7bf26ed710f21ce844f1ef56f9f1735a4df1374114f1226086f1023d53f10016fff0e76f95
  | 7, 0 => 0xc237fa70c11c00d0ba8a9e60ba138d10b902f5d0b66943c0b1b6c470b1543f80b0b71380ab1600e0ab126a70a9cd3050a72d9290a51d1c70a4338e20a2c4ac90a2632930a01adfb09f9653009f877ff09c8d28f09baeccb09980d66098f5d2a097a53e0091a04a808fff07808c6990308c04d1d0895d519083591010825ce0e081be1f30814753607ef062507cb813407b641fb074491b0073325e006dced4306d1977a06352e830620bd3c061848aa05c7293b05810d2f0578233304fa6d9d04d7cdfe04b4e9d2049c90df04715e160446c582043d33b903e863b503afd08103ad58cf02d3c2300265ec62015f4010011892180104396600a639e300008309
  | 7, 1 => 0x18f41537187f44ab18667dc9185ae1601841fcd21830a6ee181b6ec81804d3f117f4ab0f17dc6b68178afa52172f5743171d4b2216f399751682538b165aca591601a06e1503f23a14d85306149a4ea1146907d914025c6513fd8af9138bc72e1357233a1348089f1347f58c12e7b174127da1a71246002d123727b512354ac21231c29f1182c6e91138b0dd10c7913810ad2744108dfb00107c41a710425b50101cf31010185dbd0fb89c5c0fac8e100fa403fd0f6850e20f5e8c8c0f2e5edc0f27162b0e61f0f40e6186770e5f28150ded8fec0d7874cc0d608b0b0d4b6ee40d4862570d2562560d0c54ec0cf43d780ce4df140cbb9b490c9328990c4e5fdb
  | 7, 2 => 0x22b0f35f22a3e21522670883223ec96b21f5914321e820aa21c06e8b21883b5721677a512161cccc214d3e85213b829921377717213473fe2104769e20f42c3320edd6ff20e5768320d3d93220cb0c8a20b14afe204cfb9c2014b8841fcef5c61fc8cd881fc1b3651f904b671f64e52f1eceb30c1ec41a3a1e82e74f1e4589351e3de7a11e0b09831e0943ad1d7fe65b1d7a68e61d64beba1d1a31a91d173a331cceec901cbc6c011cb8bbfe1c54452b1c0377111bc4428a1b9b06e31b96ed561b401b731afbc84c1acf13831ac426e21a76b50e1a6abccf1a0a201f1a0397ba19ed6768196c97d4196926bf1968ee0f195e4838195b0937191c880718f4e10a
  | 7, 3 => 0x307c5741307906d92ff7ac792f8e91a42f6e533c2f5bb0a52eee210f2ea676922ea3201d2e1add622de8c7f42dd5e4112d9502332d8598972d7eac952d20474d2ca651be2ca5acfa2c7c6fca2c74ec9f2c229cd72bf7c72b2be503562bc5c4bf2b6d142c2b1e05ff2afbe5a92ada82fe2aca669f2abf74ef2ab000b72aa950482a8b44242a71985b2a66b2252a35c9982a26ed702a1f8e7429d1e5ae29b3a67128e07b212841347c283206ce282ec36b2773e486276e8c7426d54f242675e93626595e752575fbcb2561caf52507f68324fd744124bc32c9248e5e5e2443f9d9242a74e0241eb847241068ab2405f5cc23e95a4623be8d0623b15ea92353dcf5
  | 7, 4 => 0x3b6fdf4c3b27d3a13b0fb5c53b0326b43b02a7df3b01a1ac3af510bc3aefec363acd0be83a9deb413a7783f23a46f6ad39f7320a39f5ae2a39a04182399fd705398636d13921e01d38df4483388804843830cd083761d0353734a7b8372ed7a9371fff31371be02136be0bec36a9e79e3664356b361f349f358f846f354c0f9d353ffe893532e67c3529495934b3dda7348ee9a3347babe73451285e340c055d33cc994c3389510b33682e18334f6f9433354d0232f354ef32efb38032e0e3de32b97fb332ac8e81328aacd0327079fb32496287322a4df631f3ad76319ed4c2317945f7316e3c87314715ed31297a583107d3ae30f18c7d30c91017308364c5
  | 7, 5 => 0x4a026ac849f0cdff49e909714983d9c3494691ea4909972049038910486af5a14860daab48558ac148443525471e1eb246e2294646d9577146d53de446cfadf846a5aa934697f60b465237e9462ac2114605170145b5059c45a249ec455cdf53452d3667450fbe9044cc7a1444b798d944aec08e43f8662a43bdd24743b78a88436960f9434d0023431abbf6431861de42f9159c42c78bf9429d147f4285b8b54231ea0340b04b79409dfa87408610543fc6f07c3f96f1e83f65fe1a3f36e8fe3ee60e733e78c6e63e51fe3b3e1a4e8b3de6cc3b3d739b503d6b71c53d65748f3d4d12c53d3ccd433d197e6a3ceaa2313cbd37783c90f9c23c0e328d3c06229e
  | 7, 6 => 0x58a6bc715874c9ef584265bd581e247e580cf400580aba2257db40a8573f27d25710d068569f4fe15679d043565642cc5615530655e7a0d655d9162255a502b355a0b5dc556c3c415539a68b54b6e70b538b78115376ea9d531f29fd52a9d6ab52996d675271f78f5270ec6c526e701352552df251da055351ae9cdc5198072c50fcb6f250f4e59f50bf5a6250b73774509e3e97503e3f225031034f4f968dac4f5a6fd74f09552f4f0865f04ebdb7684e31041e4e2ff7f04d7c1ea04d4706d64d121f5c4cd683a94cc3be474c5f62b14c2e206c4bef9b8c4b940b2a4b5abdb94b5a26174b37456f4b1d34084aee95694a764a2c4a2accaa4a058ddf4a04c698
  | 7, 7 => 0x66f8385566c18c79668c08886670ab65666617376653f889656aca3b6555e603655258d66526b9a2645e3d006459d16f63b2961b63965c28637bac956374cfd5633cbe4b63005d2862e9c1c962cc0843628d611b6272f84661a65168605c2bfe60548a28603fd0126013f455600d094a5ff7d54a5fcd3a315f9f75fc5f6eb9ca5f6459b65f605b6e5f0fe0325ed1d7c75eb355125eafa1875e88f3ec5dda24d95d9c625b5d4b8dda5d3ce17d5d3a39e55d2418025cb2738c5c85667b5c46243c5c4617e25c2e86955c0760a55be7e2d45bdb091e5bbd4f985b7342755b4d0ce75b32862f5ab8a9c85a910ab55a656b815a06035559df4b0759b8513a595f3581
  | 7, 8 => 0x7275c3b872653c3571ece1b871ebea7c71e9a12d71afb552715da1147127655870e8ab9670a843f57084376f706e4264706b86f57060cb4f703bc9406ffd81ad6fc2e2136f910afe6f830e3d6f6995266f5f21a86f0bf1e26eec8df16edf7c9c6df716036dec608c6dbdca856da0706f6d1832df6cfba4ef6cd90bcf6cb455396c8d3bdf6c873f416c7da07b6c649cd26c5f49606c0ecbaf6bdc4b156b33d05d6afb3f026ad963c86ab557686a167a2969f143b269bc1caa69b7177469b46fdc699d812669904ec96986998d69821e2e69548d2468d55af968c3f13e68a39178689ec00c67f8c41b67c3a345679b211f67767087676e9031673f52216739e711
  | 7, 9 => 0x7fa5a9827f5b88137f4a638f7f348d087ec822837e9e811e7e5db9427e151cff7ddb18c17d937e807d4d4e7a7cc05cac7c9e0aef7c85f1297c3700197c2e85b57c1ebfe47c0fc1877bac4d1a7b6f53dd7b62a7bf7b3f1a487b2c7ce27af000fe7aede9b37a7502867a111e9c79f805e879d5350479d2aaca79cb08c2799ea95479919d0f78db4aa878d8d13c789e7b0c786dfc597862d689785fc21977fc92bc779db33f776a2b5376c0ec22765fad72761777c475f001ec75950024758716137581b5ae75691d38755c3d4f7526fadc74fb6bb774d2de3f74a9319b748589497440dbf1736c3eab73609e9973603d67734283e172d87a3472a64171729b2e07
  | 7, 10 => 0x8af653848a7d11458a053d5f89eaf3ab89dd480289c7447a896e521088cd9d7788c3bb4f88b5cdd988a143d8885da75187d682158790788f87693cd5875ab4c6874a584a870c485c86e6c53d867d1cc38649d18c86453eb985f0e40385c3ded685b1d8b38592c1908574e55285721f6a8544060d84f3169584baf692848ff2d1848c56e3845d48c0844f16318421ed89841d251b841b710b83b377ea839f310e839548588369a809834c232483079e2782c9e5be82c16af282b0af5c828c74e782771924825513cd8223116181e2c5e781a5d1ce819b4b0881957b358162bb068153a394814109e7811da4dd81175e1180c6784c80bcfc647fda735e7fbcb9d8
  | 7, 11 => 0x974e13b196d72ef9964c72dd96444fef96305e1095feb81b95d908dc95cc8b0495c7433b95780f709553881e954a07bc94ed445194e8795694d4c4b1949a11839479e27a94726a869466b5f394526ca29413ab8793d647e993a98caf9340ec7093384e8a933089b492ed94c2923619c091fc78bd91f26bdb91ec9f6e91b813ea919894d39194207b918848ba90dca57990a0c47b9094369190408598902705c58fb032e18fa4ea4c8f92cb9e8ef1cae28ecc8e8d8e68b5278e6302838e5910f58e3d634f8e0f90388dc315308db72a9c8d8425078d2939978cba7faa8c569bc08c479ba88c13567c8befb9a88bd6858c8b92dab68b90331e8b5e0f9f8b4eeeb3
  | 7, 12 => 0xa3427329a2e90f99a2951ea3a26fa34ca251d24ba241a4fda235e5eea2193e41a1f2eaa6a1b636a0a1987d1aa18ed7a9a0fe9350a0eca533a0cf557fa09a8ddd9fe336669fcdc4b69f6c35d39f67cab99ecf8c939e6f30de9e33d4ec9e2dbe589deb9d439dcf7e389daa7bcd9d78660b9d4e037f9d3df8079d14bd429cee05e09ce56a389ce503cd9bea9eb89bac92f29b2df4969b2dce579b268e799b0132a19ab9bd379a977d8e9a66386d9a43ff869a1dcd2a99fe146699bbb5bb99b2b20c997f6015997eaf0099542108992c8d55990b316898fd698698f5fe4c98bc1052985f075a985d5dc9984914e39836ef2697d1cea797bbf109979d99ee9781008d
  | 7, 13 => 0xaf957413af7e5c2daf5b75a9af2bc6ccaee5b794aede2913aedd819caed398e6ae8912e2ae619d0aae45eeb5ae448bcfadcd7a96ad818e10ad211675ad16a78facf3c570acebc603ace80661ace39ad0acbf5991aca10b94ac8550d0ac40f81cabfb4cf2abf9e0bdabe05ce5abd69091abcb47fcab49c28aaaf7e2b6aacf9ddaaa19eb2ca9fe6fc9a9d75593a90b794ba8e5f55fa8ae3e74a8a72a10a89dd0c9a89dbdb6a8819eaba82101fba7ee2317a7e70519a7c6ddb5a7752a14a75d1072a7468d2ea7352dc1a73369e3a721479da716169ba67d6ad6a67b3a66a5c4070ca5b35314a555cad0a4cfed9da4addc64a492c4c3a464d27fa440ff2ba3b07871
  | 7, 14 => 0xbbecc5edbbe6e79bbbd22795bbb4f983bb2b7283bae78f97bac71bcfb9f8020cb9dde73fb9d61bcdb9ca7d3ab9b0c887b9a8cac8b9a705b5b96455b7b93a9098b8da6036b8d24840b8b4c543b87a7005b877b3cfb8635ab1b7e69520b7d88107b72f4b60b72bfc32b6a0b6fdb645a547b5fbe2fdb5e1844eb5a97b27b541d441b53d433bb52e8cbdb4bef9b9b4aca29eb4990a5db48dc1c8b4881007b47ba31ab45ebb65b440ab0fb4122ae2b3f91853b3cae623b3441074b2d6c33fb2b1b5d9b299699db2274a87b1b4e3bcb1a60c98b1a35726b13f733cb1200722b104e717b03b1c5fb0264eefb00c731faff94720afc692dbafc14a1bafa5906fafa392a4
  | 7, 15 => 0xcacf2217cabe2c2bca243338c9f3d846c9d17411c9c45eccc92b40e1c928a34fc90c165fc900de10c8e85d97c8d10e7ac87c4895c82744dbc7c050a8c75e4d5ec7082f39c69ee660c664df07c5f87b2fc5d82793c5b6146dc5a16398c532c1fdc4e571b1c4781040c46cc7abc45b15b3c3453c22c3291744c298b593c27483e6c22b236ac1fdb18ec1fd94bec1b1df49c19cda02c16eae9ec1438dfbc12f7080c10adb92c10593c9c0f7c5bac0df4715c0c3705dc0947713c07b022ec062bd7dc030751dc025e11dbfea19b4bfb0bb14bf851e63bf1f539ebe6eda42be43f634bda4e7cebd5f69aebd55ac4fbd206393bd151afebcafebb1bc4e049dbc1d1430
  | 7, 16 => 0xd7f2cde0d7899138d734ab98d6f29580d6c72cb0d636b048d60dee68d5b41e40d5a576d8d4f171c4d4767f3fd42939e3d40806fed3df7f59d3ce8f10d3cbe778d3c51035d3a8e0f7d39eec29d367c88fd33d42ded3370e3dd300a3e0d2f50777d2e4209ed2b65212d284ddbcd24d7c3ad1e84d7ad1d96166d1d4b423d1d1aeebd1d19bd8d1c97d5ad18042d5d1793065d120e435d10ff778d0aa9ba2cfed907acfd421abcf73c5f6cf12b045cf0d3626cedefb63ce8ad382ce766a17ce4da837ce43ae61cdfeaeb3cdd100f8cd87dbcfcd2585ccccc52a17ccafb531cc32a41fcc2a050dcbb2878ecb916788cb8e5836cb84be7ecb0c1544cb00e285cae24f8a
  | 7, 17 => 0xe20a11c9e1fdf27ae1f74cd8e1d8c22ce1c50dd6e1785573e1340614e0e8d0bbe0d36f7fe0addcd6e0750ed4e0528bf0e01449ffdfcc1256dfaff34bdf6e7151df6ad04adf138139df0bc77bdf0936b1df04e854def0dc9fdec966c7deba2771de9849e3de8a8201de510c9cde4dbcd2dd659b15dd4c907edd0d757edcf65b6edc92e9f9dc885626dc46d9ccdc4190f6dc335610dc15be7adbbd6267db6dff49db4ac3addb3dab48dae3d806dad3c4a1da894ae3da803c01da6a53e4da6a175ada61dd2cda176439da07e917d9fa4268d9c76370d99fed98d95e4051d957ae55d94792e1d91eb794d8f5ced4d8e46384d84929f0d83a0f55d839fc42d82ce7f0
  | 7, 18 => 0xeec43870ee91d2c2ee838cb0ee461ac9ee12c54dedfe44b3edf7f988edebcf4cedde780dedc45974ed7b3b92ed5fa32aed2d3eceecd30ed8ec99ef6dec4cabf8ec1d97a3ebf106b5ebb426e6eba52384eb94bda0eb5983d4eb406b8feaec66e5eac34fe0ea00f266e9f1eafae9c5a1ace9ae397fe9559f27e93d90ece935373ae8cf8ba4e89dba3ce80b65fce7f1941ae7deeac6e7253829e70827ede6e489dbe6b28033e67ed2fee6297dcde5ff52e7e5325c74e51c37cde50cd6afe502214fe499067ae432afe0e3ad94f3e38d9811e3764d97e3518b52e3412cc1e33cf692e32e8ce9e32ccdb0e32ad7e4e2fb4a63e2dcb27ae2a94d28e29557f5e27552ae
  | 7, 19 => 0xfb3af9c0fb2abd33fab0dfb1fa5100d3fa37ab3dfa25ad8bfa237a67fa09d96df9db42bef9c92410f96db29df94ab239f8c4e5c0f8a167b9f82e5cddf82d5c05f8261a5af821a1bdf7813a1af768559bf73653b6f6f4507cf6f0d81cf6cfb816f6ba7354f68e4a3df66671a5f657570af65743f7f590852af4b635d1f4b303e2f48e01d5f46059f2f426ae25f42694a1f41c0488f3efb15ff381ac17f378519af37209e4f32da28df30bd393f3055233f280ddebf2751edcf270b34bf23c1858f1ce1097f136cbbdf1167821f100029ef0f464fbf0ba83bff0a4ef4bf08f38a7f00d9b8aefbef722efa703a7ef57b8faef2c4c96ef270190ef0ec581ef09bee8
  | 7, 20 => 0xffff0634ff89b8c6ff86098aff635442ff46578cff0cdf9eff04bbedfef29d3ffef0c093fee319e4fedd3cb7fe7e7e7afe2a720dfdcd3b00fdb34b4efd676c26fd3ce5b2fd366cfdfd22d3befc1b9f22fc1a514bfbe8ec30fbb66d61fb88fb78fb50f6a5fb3e6e67
  | 8, 0 => 0x1d42c60e1d0c61251c91f0b51c8d2d2f1c3bd1d81ae554351a51558f1a4d160f1a3039c419b15e6819959b0d196926bf194eea6e194d07b41917953718ed5c0818b98c20189246be186b8f5c180f157b1804d3f1179ba5681773f915172f574316c885cc167ebc1d159b56a6147be17a147387c8140ddc3213b478a2133606d9131d3b5412d88d1712b53745128177ed11c9fc5910eee49c108a8de8106602d20e6b1e3e0db3a33c0d4c5b2b0d359d660cda57470cd4669f0c11c00d0af1fed60a4a180909d69a7109c8d28f0907828d08cb2a3507a3890607852a5a07540f0806940e5505c078cc05a02dba0544cdf603e5727602c7e1c60132a60a00f26ece
  | 8, 1 => 0x43cb072843a4ce57438a011541a234a6417604ab3ff1a89f3fd89f2f3fd242ec3f643da43f1911403eca17bc3d9cd9ed3d7b1e3a3d41059b3cc117773c5cd0913c05e1c63bcc4b8e3a9cdd1a3a4a87f93889bf72387f886f376a4f6935db239335a8333933833edf3354954532db8bcc3265f79931c32ec3315f0dca30bf5dbd30161e8c2ea7d59d2c9d909e2c8995d12b7a0cc62b3ed3972b384c952a9cb8fe2a5066c52a339e292990644b292c0d972900b4f728a5bcb42861244c27a4a97826c74c062563fe19248902c723937e85236bac9322f2b3902238b79e21f8c3e221d460ea21a9023c204508b51f2e01ed1ebffca51dbf2e791db36f6a1daf03d9
  | 8, 2 => 0x644d152063e020e4636f1d966285b16961fc5c7a6131850560965ffb608a602b604bbc7e60364b425ebd6c475c6c86d75bf8a09c5b8a9b545b7badac5a910ab55a44828158bcfd2357c46348567057c4563a363755fdc57d55e7a0d65514da2a53fc1e2653c6b36c5370575c5325690852d41b9452b2351451b439c451a2f1b55123e01950ba5f8b4f85907a4f5d08d54f1c75a54f01e97c4ed13bb34def43ed4cfebf194c8d80f44c42c72c4be20cd84bba97004b8b4c2a4b0d46544a93910d4a258bc549c137dd497c382f4937a4af4905654b48be36e948a30f48479295b94749554c46d95771467e6c014541e848452bb7f644aae86244333198440fed92
  | 8, 3 => 0x8077f71980067e947f2d59fd7ed5e67c7e2a903d7dd7bdf57dcd42aa7db0481d7d57e2b57b7c8fb07b4367897ac3e1087ac297f57a98c0657a5ac6337a076bf279fc07f678e4f5a278d7caf178ba6f2e7799289e76e1ad9c76b73a47767595fd7663a7c675a33707752759ff74e1c74f749a204b742c1b037414985b739f2b3971e3fb2171cfa26f71cce63971801e447082196870227bd6700149d46ff5e9676f36b6b86ef5db166ea16f056dee3cc76d42739e6ce0bd3b6cd46e566cb455396bf2d3266bee9c076be3cd786ad542766a75398c6a314b076a20792e69904ec9690b818468f8c50e67a3692b679b211f6722ad006640f86d652bc2fb64bb1a68
  | 8, 4 => 0x9c26fc249bea8a5f9bca85189b4c7f429b2df4969b0132a19a8d182a99661cd898fd6fd798a7fe439839f57d9790a9e0977c745d97181da995f9626495cb9afe956af0e494ea21509492ddb2948431fc93bf864e93080b4c92ace0bf928a057691ffdd07917f8e9791505196903af60b8f95124e8f0950aa8ed4acb68ea1b5b78e3118c78dcbb1a98d29a2818ca877188c8c40a78c27a7848c0b847c8b9a7c8c8b3625d888c8f86088c3fb858889de6888626890872633628646d6de861a5c8185cf5b4385a3bc0f85823cea857f377784135e9583b31a7d83490ab083199136825a76bf824f20f681a2fbbd816c4ed8814773118124f5e7810644fc80d29a39
  | 8, 5 => 0xbdb79b24bab4727ab981579cb93140c9b8db3bf4b800f691b6b375dab535655eb51da5ecb3ef6d88b3c7f7b0b1f1f8aeb1838f47b0bd8805b0b06ff8b0316723afe37ca7af8e44b8aee5b794ae6ff2a8ae08364cacd99b96ac6105fdaba98afbab2b8525aa6baa8ba9536d8da92e1f67a906a98fa8fc3611a8dc75baa88b9f08a77550a7a7434e3ba6ea9da8a5ef21d7a5c5513da5b35314a54f6f2aa54e664ba549f6c7a52b97c7a5095950a4c92733a451de4ea3d3d878a3bebdf8a3ac4ce7a184c90da0bdc985a08ce91fa05927dda039bc459ee8568d9df24a1a9de491ff9dd97e959d717a869cf9c3bc9cee05e09ca6bdbc9c82001a9c4dfd449c31e4e4
  | 8, 6 => 0xdb4ac3addae1e332dabcacbbdab6ff36da067d68d916e5cfd7c3a15ed7a6873cd69e5019d676da41d6494dafd6363344d60dee68d58f793dd42445edd4034cd6d3f12e28d3bfef39d35f5289d358ca24d304bc80d2b37aa2d271ba71d23eabb7d149dd79d118e234cf54f589ce276027ce16f6e3cdef810bcd578ecfcc3ce3decad7f953ca965058ca93785dca5896e9c9ad816cc972257ac92fe007c9123a57c90dcec6c87c4895c7fd48dcc77d5d96c66c1ee5c6579413c5825014c5742e9cc5547d17c52d073fc3753fb4c33bcbb0c3101f35c2157f87c18ac36bc182a07dc169a7a0c08ae272c088584ac026c9e4bfeb7902bfb0bb14bf75efa6be769f18
  | 8, 7 => 0xff89d50dff257e59fee73185fe3ef46efe09dc14fdf7bd66fdf4a2a0fd1304b1fcbe9363fc4e4806fc453af5fb1f7172fab21684f9db42bef9d0f0ddf98cef47f8037aa5f7a272fef6b00b97f6a010b9f63e7977f5b49804f4ed8e48f4c886ecf4643038f3c7c4c5f36e4cfcf1dd36eef0715766f071128beecba126ee18b783ed6973f8ece124ddecdb2a90ec663512ec361648ec01c0ebebb952bceb7d2b56eb406b8feac36ef1ea5d0618e95ac8b5e78c552be72b167be6c3db03e5685c65e5563db7e3a3bb46e3412cc1e337d007e286305de27df1c3e2182b15e183f5d5dfd75aebddf5fcc6ddce86eedd659b15dbe0235a
  | 9, 0 => 0xfe971ab2f9554771f92dd199f61649e1eab44034e5f2c308d43a869fc7c050a8c708d5a6c68acfd0c43bc065c0a94172c02871deba47a138b749d50ab40748eeb158ad0fa4234630a0e18795992c8d559437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75d017f5144efaef6448b58423ef2c9303d084ce73ba453601957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xeca000b2028060015500048c15ba2ca8084a01f050d501094012ca800b2128020006940434c0382a6a8084a009654d501094038e8b2a02128060053540424c071ac021209200f0109038124010030086824601016010903900c00a002c849818000000006102eca000b20280b0d0694042500400000000508170109038124030f0b2a02128065d6010904900f1ac021209201975804240e40300132a021a6001e6010904900582c0212092018001a501093010000000000008000000000000bb28002c80a00a558043412400
  | 1 => 0x320b2126020053540424c0c002aa1a011808011930412305000000000000c000001643480000c0212091818000000812203000000b21a4020000095400814002c82c80982800595010930300212608246060060109038c04008002c80981e05804241240300232a021a600dd6010904900e9a0d28084a0087980424124038e9b2a02128071d365404250040080a2860982f050d50109403c0b008481c807c15354042500e9a0d28084a0180000254c02040ca800b2128061e601090390043cc0212072018009543412300
  | 2 => 0xb2124060040500038c0c0060a808498080140059093010021207024606006010d048c14000d280849818000043402200000b20102460a0065109008c0c000702c8498080115450c1305003008481c6060000002038814002c82c80980800990081230100182a0212606000010900880c006ca808498180014038123050021aa02126020063509048c0c000002c601020000000012104000000b18240a0000140424804000001c091028009945002303000346082460a0026500038c140000280869000000000812205
  | 3 => 0x180208000000000001400c4a28609828001a2550030500000600244080026416304c0c006082809182801094040e303000008001c40a002550d008c04004ca28011808000052500200001b20a02460a0040540424c04000020280100001015010d30000282a02126060046002038c14000002a091028010150109303001320b2026060040016404c04008081c0918180099008123030021aa02126060053416424c040000004071018019430412305000342aa00606000005500880000002000910280059058c1305
  | 4 => 0x32a84982602000010143480000ca212609818000045002203002020b2126060030402048c0c00a0a808698280059058c1301000006a8044000003816424c0c00002020910000100059013050030084824602000000000841000848040718180181424023030000080a0040a0006416424c0c000012a091000018d42412301000b20b21a606000080e048c0c00c029a84981800594000e303000040702460a0050540424c0400a002c8698000109038123010000086a0040a000010d048800004ca00071818019442402301
  | 5 => 0x2120102460600068d5400c1400c029a84980800020381230100282a021a600000000204880000001aa8010280189450c1303000000b2024060000000000004006ca2801180801010080e303001328001c6020026402038c0c000002c80102800990590d3050021a0b2126020026416304c040084a2a609808019443402305000040b2126060063509008c0c008c982091808005905909301003028680460a000000000000c0060a1201181800000000a1040031a80a006020000055048814002c82c86980001010080e305
  | 6 => 0xa6a004000042402048c040000202011028005900812301002028001c60a0040509008c0c0084a2a60981801814240e3030032884982602000011400881400caa12609818010100812303000b28a00460a006050d008c04008c98209181800590080e305001320b202602000000000840800c6a02801818000205909301001820102460a0040500038c0400809820918280000058c12030001c0a02460a0036540424c040080804091828018d42402301000b28a0046020042402038c04000022a60102000590080e301
  | 7 => 0x24200000009540080c000002c809008000040500201000000a02440a000010903880c00000040710080000424c1203000000020020a000014042480c0000212011008000005901205002028a1826060063501400c14008081c09182800002541220400302868046060060509048c0c000012a8010000101058c13050029a0b2126060030416424c0c000c82c86982800000000e10400000808044000061514304c0c0084a1a01180800990080e301002820b2126060043402048c040000182801028005542402301
  | 8 => 0x6082440200001090388040000212809018000025402203000000000000000000d540080000002128690180000404c1205000008680440a000014043480400000aa0110280000255002010000084824406000010130480c00000aa01100800000501220300000808244020000016434814000000009082800000010d100000000702440600000004004000000000808800000015500203000008081c40a0000002048804000001c0910080000424c1201000008082440600000164248040000182091028000043412203
  | 9 => 0x8001c40600000c1008804000002c8690180000304022030000086824402000010103880c00000008088280000355002030000086a02402000014d404814000020201101800005050d20100000a0a12402000010d048814000022a609018000045002201000008a98240a0000114304814000021a01100800004340220300000a6a12402000009500880400000000108280000304122030000080a0040600000c1008814000000001080000004041220500000a6a124060000109404804000021a809000000050509203
  | 10 => 0x18220a0000000038404000000080881800000010d1030000000202202000000040040c000000007081800000000000700000a021a40a0000141434814000000086882800004000e2010000086a02406000014d404804000022a609008000043501205000006aa004020000101304804000022801100000005050d203000000b182402000014143480000000280910080000450c1203000000a0244000000101008804000000080080800005350120300000000042060000101038804000021209100800004250d201
  | 11 => 0x1091030000000212202000000030440400000000908180000000c110300000000242020000000434404000000001080800000000e105
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xb8280e0c0b05416140404c0812020342210078381a0c0102c14090401c0c050200c0401
  | 5, 1 => 0x13008421112890340211828162210808100c1007c3c0c05074380b0686c1e1a040103218
  | 5, 2 => 0x6030600a17840162c0987c5c10040b44406160281402158a852280882c4e08
  | 6, 0 => 0x259289248239188a44219082241200fc7c391e8c8783b1d0e404111c0dc6c351a0cc6431
  | 6, 1 => 0x2f978685d26808b85b2d164b0022b95804552a14ca451011409e40270e42c4d1a104064c
  | 6, 2 => 0x371b4b862191a0d86b1c008d43434904d0410999ccc65320e47263209646862309648260
  | 6, 3 => 0x3f0342c5d3e914f80d3d9e89c573c9c0f0533b94c72763a9d07c73209c8be39389c0a66f
  | 6, 4 => 0x23980261345a291288278d068871d0e4807e010d4ee40432150883411dc648101200fe3b
  | 6, 5 => 0x4905924974b2542094298f9264029a4922901a23c7c8e390091a8c28228c20d068d0266c
  | 6, 6 => 0x34234088f4ea70b8612094c08242c9e9369a329946899298d08204489f9304f449892641
  | 6, 7 => 0x53935167723298824141294085f29a35487608964200251a891aa120280ee4140a7d049e
  | 6, 8 => 0x470e52c451c9055893258451eab0390544aa5201c6840448e0f88a2c94d52293faa0b24b
  | 6, 9 => 0x361646aa6012cd0e4f0810482b235a38c0b11cac072af571387cab4b809223427ab4964d
  | 6, 10 => 0x38e57a8f0117ca66f29af0089d01aed744b5cae0deb71a0c804a25b2d4c29d5a1047c4d
  | 6, 11 => 0xd1217e575599d84c1490c87c482d83506923d30072bf29978909403904646c5f0c80e32
  | 6, 12 => 0x3ea5d8c93011051ac5620c986042797cc4672ca4c72c04500804771c1ac70954714c7247
  | 6, 13 => 0x36a25946f43840044026b24fc341cac082020b3213a041f1640432593018e34271393c39
  | 6, 14 => 0x228447441678fd9cbf1a184a63420b35984165ae82ca6298c48258010111ca629994d841
  | 6, 15 => 0x2c989245731009aad426b4d10461d0092e5823b40480236b48e4d13899c0434681a12410
  | 6, 16 => 0x4994d2686591bd2404208e4c0a2208e4a6612093580456c810be936c24dae411b21cb2d6
  | 6, 17 => 0x105964612094cde346f12068936eaa0044836b709adb3794cd8392e901268119165b441
  | 6, 18 => 0x4baa08aa147068041a1a388a488191f97a9d26809c2531a380ca0247105bedc450d09610
  | 6, 19 => 0x208e4708e631052ca21c035cce50213da01038b90a4933414db8164b38dc097558083441
  | 6, 20 => 0x1c8087257273a9023232a4c727f74ac86811630e4683e3f94c9ae84318472e71eb808402
  | 6, 21 => 0x1a37020342dbb94c6c203b420ec2b3acbe024713cfe531a0c496670215c04440884d5053
  | 6, 22 => 0x8124c66c20b80b2020892004f0779f88cdb4996ca6522c8d12c392c904ac6f20810d060
  | 6, 23 => 0x7a0352467470e07cf3241a0049d3695c72f2789b1c810
  | 7, 0 => 0x230420903813f88b0122918ca03233746d00273dc04ff7f3f5f8387dbe8e2f97c3ddecf5
  | 7, 1 => 0x88c421f0e23248043a868ea1840232e804ed4a90124f58542e14f58480ded0883c1a0a02
  | 7, 2 => 0x8d94a3440018e2191885c3217198c3da2f162413a2b081d4208c4088c5226f789bf0fd12
  | 7, 3 => 0x7e4564d25923dc6f083bc72470d7b00a0b2201162426501bea40388fc09eb1e8e918071c
  | 7, 4 => 0x274ae08ba9545df729014a090387fc84711527455f4ff92be88af91c4187127244348a92
  | 7, 5 => 0x2011a6531240092530859dd392f8a478812e80a3d4d09291000506019dd731c96c725915
  | 7, 6 => 0x7b10222827b00905115b3fcb10b933e211352344639118e43dec02943d4913492bda663a
  | 7, 7 => 0x191a552a9111870c80123ded0b5b3da0d0d5b3f2107f414a219017f918713047c948c92
  | 7, 8 => 0x2040622ff494aded277b97c1a037b43228fa2fc1e4923234d9ff025bc162a7e32c8e22f6
  | 7, 9 => 0x86ce00697834526f1b011f882b6874bc9d152f97c06fa7ac44044601c149cf8234316f35
  | 7, 10 => 0x83bf2380282ba1ec400141804108dc96190684c44700201c724e4738ce5eefc23c0a18f6
  | 7, 11 => 0x8e445eb1501c6decfb32ca5ec020142e2a039e491fcfe9dc9618fe954be7040890e2752d
  | 7, 12 => 0x7e50a834001c9622b7202dc04529f9167d01850d990027b14a29367f8e1ed282318a7b3b
  | 7, 13 => 0x89be626f601cd60c5f2948c06028e2711f117c3da59405cbda89131c0e1acf6a1c4cbe5f
  | 7, 14 => 0x82904fd478512080450113a2a47274962a659d91a23468542404463f4164ae78dbd8c545
  | 7, 15 => 0xa03e691200146a3c0d8dc6e750b014fa35299fc2271127a80a1a658ac6ccaf43280e391d
  | 7, 16 => 0x13f639090142c051e84ada111e89cca234b0829a367e1c4451efa9000c0602939029549
  | 7, 17 => 0x190637058f2ea5002201fa4915954d2012a5d3da2af6233e86e381b3d94d1a814f24125
  | 7, 18 => 0x2724a12ff32a71ecf60141df51393c9c8c038d98a5446a311a55196b00e98b98c23e2eba
  | 7, 19 => 0xa09f804457b4941a651b298b0468f116794d013e24b11018086c468c960b14193918811c
  | 7, 20 => 0x809fa71028ac21912a31406a0106ec048a0385b208f152349607298e49210469798a9f4e
  | 7, 21 => 0x904222902851025502530e9ef297b3dd4c5f7fbf212f695c1806484948e1726014962302
  | 7, 22 => 0x860d9fc368100e4cfa3280882fb87809e90085bb4be0d85be882418ed45fd0b8a91c8202
  | 7, 23 => 0x20b760d2d7cc6cbe027c97e60402310218457b2491ef68880c90717cd0c8a458600dfd05
  | 7, 24 => 0x7b42c21157f4f2550b8e4c4052d1c3f88c030148a4ea68c8088a469d44972381c470051b
  | 7, 25 => 0xa0939eca68642e064e812e6311f7a809ed2a7b009ef059914870ff1c0e2a35224249feff
  | 7, 26 => 0x8f3f88341274bdf45f27138814199c31240288ce8800d9000a26467d2489c970100ea741
  | 7, 27 => 0x10e22a92a197e54628e470210932a3e2b207d4163b137b1fa5b043100cbf3a014edf292
  | 7, 28 => 0x95bda052a3280a10417b0088e7e951186f3982a488d09209060b458580d2511a2d05fcf9
  | 7, 29 => 0x1c4963d277b46ded1b49119f8fb88008067e890ea6277aa3d806366b4288a38a042e9324
  | 7, 30 => 0x7cb59ff279e3e48b45013e49c0d6ec36587e880086cff834ca8652234aa5d0b3fc50cb3d
  | 7, 31 => 0x8e3e6513aaac165f4b7a2712f0201c04fc5f2013a540d3280a190601cfdef0b8e420072b
  | 7, 32 => 0x27405bab68ac1804020194a38fa99a5e4e038044e84389914a18a62925c04468c00a2709
  | 7, 33 => 0x41496020289c0e2665a8c3a3c038350687250149a0c037b1de4d25a899622f6ab00a6a5f
  | 7, 34 => 0x7c450811801995ed3101c2e3602813fe0e0392bda871b8e47004457b11e32f69417c9c46
  | 7, 35 => 0x889fdf248208da291d0142610ed7b3dded5793aea8d2a013d9ecf596009eb107bc9e7b14
  | 7, 36 => 0x834a9ef4192c6e03423f44dfc028600e071188918054f01cfe140292149daf8aa4367e52
  | 7, 37 => 0x7da3e39318580a3a5f7f17e0d0c5d510a45f069008a3801460cafb012dc045881bde0c52
  | 7, 38 => 0x7e4752f1c7fbd5eb3b92c08ef2332cd4712a9f034caf4013fe923631475f2ff884622e02
  | 7, 39 => 0x2fcf4051c888e2390c8e25e46f52f80a0af57b42e5e527b3fd2e0227552505f27041ed07
  | 7, 40 => 0x1fefeaa00e0d4301106871b8311680f6ac1023f1227100820220cb66349
  | 8, 0 => 0x8d80ec543b0d76bb29b0582bf5ea1d70055dadd70055b014e61b59aa80a3729aac6eb559
  | 8, 1 => 0xb25994c02b2d7ac75501d0eab4386d0ec50db1c6e376201d90050d8dd654d63b058e875c
  | 8, 2 => 0xb4576bd5d01d9e1b61b1586b55aaec36d161b1596cf5ab380acb68b2d15ef67b3d66bb65
  | 8, 3 => 0xad9fac75a01596b361b080ecb5f8dd72c00286d96ab6586d8a870d92d96cd29b350eb27e
  | 8, 4 => 0xb150ec367b0ce6cc7e01d861b5cae436c766b329ad163a1bfeab65ad596d15eb2d8c0761
  | 8, 5 => 0xb0ca6cf5fb44a6535d86d6ebf45add6ec925a1d8e52f75346c076394d92195bb257d4d09
  | 8, 6 => 0xb23de8b63a1ce6c30db2adabf43b1d76c602afd8e371bb1d5686a68dd85ee02a1adabb61
  | 8, 7 => 0xae4e6871bb2d96b5659cc6ec961b34356d39b04a68ab694ca63765b0d0ecf64a2d164b59
  | 8, 8 => 0xaad9eab5d7bd6e8759acca5ef68b42dabb298dc6eb529b0d7abb63afd82bf0dad59ac945
  | 8, 9 => 0x86d6a536101bfe860392bdd4d65ae571ef61a1d86cb459cce4fd5baf5721b09b150ecd0d
  | 8, 10 => 0xb257e372901c321964ad42a1b4586d8e37597f80ecd65add6aca7e7fd8c06ffad4a6b945
  | 8, 11 => 0x7bd86bf66a2ce6bb5c94d92c95bb19fabf1b5b57005619cc6deef7a2d0eb343a1d86150c
  | 8, 12 => 0x94d6e8b62b05964b5db280ecb29b2496c543aed76cb63b2ce6c7620146e1b0d0180e875e
  | 8, 13 => 0x1d7acaf7949f96d66b2d96b75e01d56d0028dda21b61ae00e1b5f7bc6eb568a1d0ed167
  | 8, 14 => 0xb1d0e4b5eb0a9a53683f5725325b1d0c0759b2d8805099c80e8b6284d8acb59ad5680763
  | 8, 15 => 0x164b21fabe02855654d39b1bde15600100ec960b3555ff5f7fc3687437fd72d155
  | 9, 0 => 0x532d96c7e3f2da36a65b2994c7e3f1f94ca65b2d96c7e5b2994ca6532994cb63f46cfd1b
  | 9, 1 => 0x5b2994c7e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 2 => checkCutEntry dom_52 roots_52 5 s ws hint
  | 3 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 4 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 5 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 6 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 7 => checkCutEntry dom_27 roots_27 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 25 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 25 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 148 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 148 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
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
private theorem z7_160 : ∀ i, 160 ≤ i → i < 169 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 160 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 169 → Z 7 i = true := (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160))))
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
private theorem z8_48 : ∀ i, 48 ≤ i → i < 58 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 48 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 58 → Z 8 i = true := (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 10 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 10 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (18446701024597040639 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129189__k11_aux

theorem PEqualNP.Outside.V_meta_129189__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446701024597040639 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446701024597040639 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129189__k11_aux.upper, PEqualNP.Outside.V_meta_129189__k11_aux.lower⟩
