import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129200__k11_aux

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

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0x30c0f00030c0f00030c0f00030c0f00030c0f00030c0f00030c0f00030c0f000
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x11dd11dd0000000011dd11dd0000000011dd11dd0000000011dd11dd00000000
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0x33ff33fff000f00033ff33fff000f00033ff33fff000f00033ff33fff000f000
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x10c0d00010c0d00010c0d00010c0d00010c0d00010c0d00010c0d00010c0d000
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x11dd11ddd000d00011dd11ddd000d00011dd11ddd000d00011dd11ddd000d000
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xddddddddc0c00000ddddddddc0c00000ddddddddc0c00000ddddddddc0c00000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x33ff33ff30c0f00033ff33ff30c0f00033ff33ff30c0f00033ff33ff30c0f000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x11dd11dd10c0d00011dd11dd10c0d00011dd11dd10c0d00011dd11dd10c0d000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_30
def pairsG : List (Nat × Nat) := [(4, 12), (6, 14), (6, 22), (8, 12), (10, 14), (30, 14), (18, 22), (20, 22), (20, 28), (30, 22), (24, 28), (30, 28)]
def r1sG : List Nat := [4, 6, 6, 8, 10, 30, 18, 20, 20, 30, 24, 30]
def r2sG : List Nat := [12, 14, 22, 12, 14, 14, 22, 22, 28, 22, 28, 28]
def mpG : Nat := 0xfff
def pool6G : List Nat := [33114701958156]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 2 => 1
  | 3 => 7
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x6ccbc5a
  | 3, 0 => 0xca22da83bede929eaa29f7928ace3d863ae2e3451cca6c65177ae35d
  | 4, 0 => 0xecbe9476e17a4c91bede929ead69f779586372363f66265830321bdb16db9074
  | 5, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0000111111112222000055005500a0a0a0a044455556800280040400000
  | 0, 1 => 0x5555aaaa00010101010002a802a85050505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x3593435343034583716331534323
  | 4, 0, 0 => 0xb3694b436404353b4684436c4b3164b4354b43a4
  | 5, 0, 0 => 0xb4364
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xba0a76a60e38ba759fa20a20
  | 0, 1 => 0x1ffe0a261c7458
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc42f62c4d3bfffd3bd3b2c4
  | 0, 1 => 0x3bfc42f62c4000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_30 == dom_30) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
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

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 6 := S_30.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(0, 32), (2, 34), (3, 35), (8, 40), (33, 32), (33, 35), (42, 34), (43, 35), (41, 40), (42, 40)]
def r1sG : List Nat := [0, 2, 3, 8, 33, 33, 42, 43, 41, 42]
def r2sG : List Nat := [32, 34, 35, 40, 32, 35, 34, 35, 40, 40]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [47464407113760]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 4 => 10
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xeaf21b61e6b8666dbda03d2abc0e117b9ce4e5944d45e48743cfa2973869959f36835fef2eb7e5eb
  | 5, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x50500000505a0a00000000f0000000f0000f0000000ff0f00000000f0000000000c0c00000c0ca0a00000a0a
  | 0, 1 => 0xe0e00000e0ec0c000000003030000030300000000f0fc0000000c00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x35c1435b04350a451094318043517435164351043104432104
  | 5, 0, 0 => 0x35104
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x92db0f2037fc3c0b19b4
  | 0, 1 => 0x3f6b013903ec0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6ca4c20f7fff08398a4
  | 0, 1 => 0xe639b1900000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 6 := by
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

theorem low_43 : Lower dom_43 roots_43 goal_43 6 := S_43.noCircuit

namespace S_46
def pairsG : List (Nat × Nat) := [(0, 32), (2, 34), (4, 12), (4, 36), (6, 14), (6, 38), (8, 12), (8, 40), (10, 14), (46, 14), (42, 34), (46, 38), (42, 40), (46, 44)]
def r1sG : List Nat := [0, 2, 4, 4, 6, 6, 8, 8, 10, 46, 42, 46, 42, 46]
def r2sG : List Nat := [32, 34, 12, 36, 14, 38, 12, 40, 14, 14, 34, 38, 40, 44]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [50775877230624]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 3 => 2
  | 4 => 9
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdbb9cbbe6bc612d4
  | 4, 0 => 0xd9456f18c59b7b69b609e3b77bc1298c528307634f9281363677dc1a2cf1c65317665aa4
  | 5, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa000000ab54000001540282800002828500000005000880000008801555400000002a8000002800444400004444
  | 0, 1 => 0x11110000111188880000000014140000141400000002aaad55500005050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x24332103
  | 4, 0, 0 => 0x265c426504265b4260a46509482604250742640426534
  | 5, 0, 0 => 0x26504
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffc0a8f2a00fc03e00f803f32
  | 0, 1 => 0xcdf8015c307ffe3c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x30af3d4adf23540c43cabcf50f32
  | 0, 1 => 0x30cd30894830d53fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_46 goal_46 := by
    have h0 : isConstB dom_46 goal_46 = false := by decide +kernel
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

end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 6 := S_46.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(4, 12), (6, 14), (6, 22), (7, 15), (7, 23), (8, 12), (10, 14), (11, 15), (13, 12), (13, 15), (30, 14), (31, 15), (18, 22), (19, 23), (20, 22), (20, 28), (21, 23), (30, 22), (31, 23), (24, 28), (29, 28), (30, 28)]
def r1sG : List Nat := [4, 6, 6, 7, 7, 8, 10, 11, 13, 13, 30, 31, 18, 19, 20, 20, 21, 30, 31, 24, 29, 30]
def r2sG : List Nat := [12, 14, 22, 15, 23, 12, 14, 15, 12, 15, 14, 15, 22, 23, 22, 28, 23, 22, 23, 28, 28, 28]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [34218525330444]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 9
  | 4 => 411
  | 5 => 1367
  | 6 => 564
  | 7 => 33
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb7b476a689d1af6a70b71a854b44d4404ae879954a40c141335303ed0f96727c00c87b3f
  | 4, 0 => 0x2dc66eb22dae18132d219b932bc014b22a8f243c2a1d3d5c287bd76f270ec0c3264329992621ae7925da162425a65b932599f43f24c7c5c824c3364e2433381f24177dbc240ff48722c4786322bf960a22733d58214201e01fa43b821f89a3c21e489d4d1dff4a3c1d0405771c77b5a01a6c50891a4065ca19b8cecd1744b08f16a72ea3157dc92314f895dd1494d8201400f01612a16688129be5f3121f284d11bf5c441169b6651157f59210ee185d102acc7d0fe4d21e0ee4a02a0e92ed150e7612620d74778e0cf39bdf0b8aba220b0e83820a344bb80880bfeb04c8535403ad6ee7033fbeec01e710c901b83b2b019b2def0196c9d401337d2b00f4497d
  | 4, 1 => 0x5351108851d6e976514f3d6b4fd2bc8d4f5ede5e4f1d11f24ebdd1244ddf9a2a4dc5e9194cfb65c24c0a6c7b4b487d2b4a31b8d249cbe6b549962e504964ab69487450f94782fd00474b9bb746f66ad946b44b20469aebe1465b47e3463b86384452baf144138b3e4225a3bd41e47cc241cb573741b47a5540c9172340368be04022a3953e2303d83c5721123ae752b43adb746e3aa6792039e3559d394e5d6f390d642638c2c26538aec51738acffc1387c523637f0eb1b37c05fa33775ad34373d0acd373ba1a3372d48fd363ae69a35cce1e735cbe2d33554d953344a6b64332c11353322e5de3317700332a804d8328a0e7d313955922e98caa02dd78f13
  | 4, 2 => 0x7ed137df7ea482677de685527d9aa2787d963e5d7d004e987c8e42597c43aab07be870c77a013d2579706acc78e1ea2a749229bb73b1ccb0738cba017354dbe3734f121672ff2b707221360871ba164271b3b82570bb7aee705aac24701c4dcd6e3893fe6d8530486d7a864b6b3b00896ab6b0c76ab10eb66945937468989151682777b967f5960666e54a4165c6e9d265ad85fd619c320e6119b46f60a7279060888d46602b65416003cf465fa11eee5f152e575db3116a5d7a7c4d5d5c9dd85cdd9cfd5c0865bd5ba4640d5b542ead5ada75945a83925d59fed45d59f9630e5936ca4757994084575704e4567b1d0e563f251d5636f0bc5579b0625425f0d5
  | 4, 3 => 0xa4717b83a3897dc7a38338c2a2365c77a20177d6a0a91b509f81f0d99f06dd6a9e0c14aa9d39f56e9d28cde99c8cec3f9a6c11b49a46eab999e109d799be6f7899a1ece398c4743697e8786696fcd97f962354bf960c62ea9563c485952d31ab951922c49511b84095071325949d8f099344c4779266be04921b687f920dca079161d1649134d63590944ca9905ffc719005afeb8f76574b8f6a14fc8eb862008e1a5aed8de7f6768d8fb5f18c75bbce8c18d60e8ae447378ad66bfa8a1ccf118a0478728986caae897ce5518941ce9a8872516e884bd8428761ddf287457542865f94078435f5c783e5a24b835ebd56823ea8aa81172c0c811257cc808d99cc
  | 4, 4 => 0xce540505cdceab9ccdc6dcfdcd2b36e5cc20de06cc0958bdca25f9fec9a8d80bc958475bc86cd5efc7b99428c7aac380c750b904c6262f34c595a2d9c47dd818c4227f65c2b3bfa9c1314926bf2eefcfbec17e29be78dd2fbdcf9910bd4ee8e6bc81c5a0bbf9f304bb627323bb60ea37b9edc6c3b97e00b3b87f0707b7b22c03b6fc9084b6d236bbb64fddd7b5cef182b53ec5fbb279fb3db23c8cb6b1aea38ab1845858b155a04db12e572cafa770e7af4d9b96af3459c3af2b85beae65bdf5ae2d49d5ade2179dada56a5aad91d0a8ad8d3c78ad72e2d6a96bfd17a938d2e2a7b45f19a77ff3a3a779eae8a74c4274a677925ca6274b67a50bd853a4cab158
  | 4, 5 => 0xf0a50563f09e2ed6efc801caefc35747ef019305eef21cccee2b13a7ee26afe3ed8b3694ed6634fbeceaad08eb44ccb3eb2c9ca1e8cc1c2de854900ae7b64e6fe6e5b21fe59b6406e58e1c63e55a1a89e553f839e507a29ee4cd102ae446ae81e4251acae3cc4336e387c3ace315b9cee2b5f466e2956d70e266279ce215c2f3e1aa35d5e10e8030e0ccb9e8e07c72f3df93edffddf73e0cdcf2bab4dcdc4f32dcb0f97ddc569f62dbf92981dad6e89eda3fb094d9ec9ebcd9dcada6d9c7d29cd69736b5d5e0aa23d5c6cb2bd5a8d4d0d53c3910d53583c0d31caf16d2b540afd2a79c66d2914843d1812eb4d135e835d0512623cff84880cfb2e350cf34e575
  | 4, 6 => 0xff75090efedf6901feb9efb8fe337fd9fe1e579bfda258b0fd70f643fc34b689fb7b197cf9449bd4f8126170f7d3d605f74f1805f7132e78f6fcb91df5baa1b9f5913524f5420c41f4856d20f41ad5edf37c5c2ef36da00ef2c6b193f2af51f4f10977b2f1008f83f0ffa790
  | 5, 0 => 0xa6a956f0a2521320a0d632809e50fab09b4b08609b30680095a2161092b04b7092a6a3308d8769f08bbd92b088f7dff088bed700871e9ba08669b7e08525ef4083a346407d8549507c9ad2307c2c1bc07b2cc4607885c5b0776a8b907622d6307433e02073c5caf06e5e91d06c4ba3d05bc3f2405b819630591b10205414323052daf5204f932e604f5e96304d3d09c048389a70477bec50463c0d9040cdda2040405ed03881fa2031d9c17031214e202c211f702c0158c02a72fe0028d56e2028c45e60273ed54025dc5c70237ba2201f1ecc701c9ca6f01969f9b0174bb570165b7ca015c1e97015b839f00f814f700b739ce00ac0315005db616002a5a39
  | 5, 1 => 0x17371abf171a6e40170e7b8d1703d19016babfbc16ac27f01634576416145c741610ad0d15d708f515ca7b7b15b9d05515af9964159a88af152e706214c44bce1491eb02143a59fb14392a9913b46c991321bbed130cd2d312eb204712e3835e12cedeb912a81bdc127d487912565b56120d0d3711bd14fd11847cf8114131721130987d11031c0010a60fa21098d7161072e415106fdf90106e9586104cc5ac10332667102346df0fac5deb0fa97ca70f9e18eb0ef46d2c0ec138a40ebb1d5b0eb8ff550e6c83b40e3856640e2c51fa0de7c5b40dc07dda0d74778e0d42a7d60cfc54480cd400cb0caec5ce0c8825600bdfbb5a0b257d530b183cd30ac1b009
  | 5, 2 => 0x24236c5823c7602023795f71237339742346a7b022f9b61122a1758c2286bc65226b356f21614aff20e61dbb20d64b1e20d08b5f2061284f20517ce6202a09152017afa11fdc6a4f1fb5ca211f6a2dcd1f66a2d41f6666f71f578faf1efd1eee1eb483321e7259df1e33f1491e1b75001d85073f1d72372f1d3b17f51d0d7b201ced792f1cde27281cb82c3b1caf6bb31c8876b51c7775d71c336e3b1c1f11c91bf1dc101bae10a41b8521741b4361871b3333781ae126f51aadf1911a57ff811a44c6331a1517b319fc3f5919e0f13419db30fb18fc1ca918ea7b9c187a9bc317c1a31c17ac2d6f17a54eba17a29dc5177e1079175c0590174acbc117428cee
  | 5, 3 => 0x3151bcb4311bdd293093e28f3043872a2fd44b0c2fbc1afa2f8b23d22f7dd14f2f44368d2f3eb51e2ecf8b2b2eaed8432eab00632e637db42e62cb942e4aa55a2dae18132d72d6272d6eed902d4a82aa2ccd29da2cc1c5e52c8a19b62b89aa1f2b4eb6922b034b142aeb26892a9ba3112a5ec1b72a2ae25f2a1d9abc2a16e51129ed984f290f041828febe8f28e8f26e28de7b8428a52ac7285bc18f28568412282dcdac2827574127b9bfe1276fd0972724ebc92723edbd271f89a226ff170c26d5d4e526b1e4b4268498e12649d01c2634a0a726178d9e25f844dd255c384125566b3025500662254918ad2515df9724903f0c248b05d8247cc0eb2471008b
  | 5, 4 => 0x3a78543c3a63e4013a4233ae39dd637b39d18a9a398d6b413983f252395667f3394e5d6f392b0e6a38dfb90538aa5446385ff1a238474d12380bda8738030bdb37f5029c37de507737be540737b700d337a3a632378e0982378c1b0b377141bb37562fec373ed04d373e91593719013637174e7f36872eec366c5fa3365280ab364724a536348a503613e3e9361023343606a3fc35ff071335d93f8535a2215335a0f1f13598f60b358f25e9353483bc351ce96734e42180346e918a34673ecc345fb73f3424281433f0837b3396a23a338dc3b733819b25336835f1334b84ef333377313311365a32f3ca5832dd3ee9326f0c583248e3cb31fb9cb3319dc963
  | 5, 5 => 0x469586a64653ee734616378445f698a645ec2f6445ab329e4589261b452c19bd4510386144b9308244b8906944ae6f08446e60fc4408723e43f55cf9435fc70c4347babd433bcd15432b38284325aa37431e6e8d431c535842fd3e4442ec4d2342e90c8b42d2f7a3428d989c4225a3bd42089f8241f7bea041f0a53841d7ccde41c8efa74182401c416be73841530ede40c5e33340af1fc6408624c44052ec2e3fdce8d63fbdc28e3f95ae2f3f73e6823ed64d613d97c6873d6c7c5d3d2ce1853d11f78b3cf96d553cf59b803ce90c383ca1be343c04827f3be1d03c3b97154c3b12b7d23ad271c93acd41973ac89b313abe217a3a9e1a413a98e4033a8e0deb
  | 5, 6 => 0x55b3a445554f6acd550d7fce54837cf65428ee3753f9558e53741e83530590bb5304520852efcec152c4b32552b9fb645235378651e7c38651c83e9351898335516d272a516bb42351093ee85103362d50ba090950852d6350354b0950329cd94fd7d7484f179ca74eda9d7f4ed4679b4eb590ae4eb24a024e8de08b4e613b164e4e989f4e18b1994e16ec144d7085b74d1e71504d12c90c4d103e444d0c84074cc9461e4c9edd784c72cea84c06f15e4c041a944becacf24bbfa7bc4bbf15c54b96083c4aca0c554a5391cc49a89f2449a10af34957d1ad49256d5c490b3c1e48c1ab40489028af488542c248795b6a483ced4047955fef474faee2472e25f7
  | 5, 7 => 0x6197a382616cd751615b868a6144b02e613b7748612db623611b082460bdb11c6085dbc9606b93a6604765eb5f84236f5f1872565f152e575ec811405e484d265e2e0e305e202ace5e0c49e65dff4b715dcf5ff05db1e3fe5da9aa5e5d90cacb5d7f67b65d2727315c85c7915c0346825bfda17e5be8f3495bc5d7fb5b8df9dd5b37eecf5b0da39d5aee2a895adeeb925ad72e8b5acfda375ab7a2715a5a540259ec8f2e59b5fc7e599be9b25930bc2c58f770b158f498e858bda50858bc75a658a222a7589f08bd58825c66584d6a3b57eef64457d752b657ccb1cb57b6951a57ae9770577e12ac57052446568402c25679b643563f251d563973415605a7c8
  | 5, 8 => 0x6cd11e6c6c6f13c16c3d0aee6c245d7f6c166fa26c1540406ba66eaf6ba18ece6af269be6ac8d3e26aba946b6a906cc06a4025cb6a2972986a10d5776a0382f469f3c1f6693bbad3693899bf6894eaeb689258356877543868753722684ac96e684073cb67de46d267c9f2bd6758e4556753f6bc6731870e671f8e176697742d66944abf665e36b4661a523a660f5bc4660b10e565f5b04765b0c45f652bb4b764eab29964ea357c64e4735c642eb4f4640365f563debcba633f94366322cd9c6322363c63074bf8629cfea0628ec895626e7aa962651e4d62457a76623f7186623a5b1f6208524c61f5823c61f5338161bcea3761bab38661aa9d6e61a53b47
  | 5, 9 => 0x7621147075c8d3eb75a5682475611ce6754e4cd67511576374fc4aaf74f341cd74d0fc22749441e2747540d57470e36c73fbaf1973eaa06273b0c00f737c129a7368a1d67336c10373322350733005eb731d653173137e2c72fdbff872d9e2cb72a599da727950117255ed0b723d966c7231c770722957d77225db9b7220dbda721dc5f171fe444b71f6213471cdcdb7719a6431718f003c7142df6d7127c84f70e1439270da044970d8325070b681fd7058a844704f930b6fc063d06faf7a796f4ea54c6f23e7886f1eee1e6f1ea2956efe5e576e636d966e2c03b56e13755c6e106d0b6df98a116de707e06db928d66d86c0236d5c97686d3267f56d1c736c
  | 5, 10 => 0x7fb63e8e7f9eccb67f95d5887f8d6dfe7f69f5687f5016707f3ee2277f35f7797f3220157ef5c9ea7e8f2c467e873d227e3570eb7de685527de578b17dc4bb157dbee1377d9ce27f7d963e5d7d7add8b7d5240be7d3e34177d0bd08f7cd6ad037cd46ea87cab8ace7c8069747c4706597c3e8bf47c052b8d7be870c77b7fbdbc7b7de2717b4d768b7b4024087b0a79f97ae11e407a972ef67a68b83b7a5c60407a46e8017a32e61279ec51b079ea23be79e457ac79da716879cd6bc97977217379706acc7934792378f2baf978ee2b6078991a6b785fc48078483c6f7777e737777715657757f6e176f70c6476f1f57376c59dcd76b4822a76a7e1f6762b3720
  | 5, 11 => 0x8bf12d928bef72e18b3123778b2a6a3a8b268f728b0a0cdd8afe87528ae8abff8acfdfff8acb04918a6f7a718a04787289ebadcc8918264488ee2ec388e2394a88d44a4488c0f0ca87f6375c87ca789b87808951871aba8986d50a8b86b52216868aedea8673f045865b17eb865ad590863a44c2860c84ff85a849fb854eebce853f7c028526985185262f7584d6373b84c60a3984a20bbe847e4903846033e3845673218435f5c7842e50c9842d2a0f83cf0f7983acf4d28375ea018365f8eb83511de182b2823182a52fae82a0307b829cf62f8277b8b8825e80c881d7191981b3d79c80ea467980e69f6b80a2d5e28070fc6a802081fa801559427fcfbfd0
  | 5, 12 => 0x9815145897e08ee197b8fe7d97b45eec9791ed7c978217779754cfaf9723a1f6971481d9970d5e4a966691b9966667cf964b89a0963f55ca960d98ae95debbc495c0f2b295bda07495b6fd7c956af1dd955267ba953d5416952d31ab94f19dc194b5e7e69414ec089398344b937776af9354c09793442feb92f078b092d31be092b4184b926f1883925d045b92556772922dcfdc9099ead490944ca9907a8873906efd64903955ea8f9bdc8c8f8e8a098f7434a48f6e0b358f2219c58ee365ce8edd437e8ea5022f8e6344938e565b6f8e1a5aed8df5dfbf8dbed0cd8d7121bf8d6400d68d4a64ca8d44f64d8d2179778d03cf528c34d1768c1936e08bf165c8
  | 5, 13 => 0xa2f9515ba2f268a3a2ec7852a2ce7846a2cde719a2b1593da2a6acaca2a44610a2a221aea296f38da2967726a28e8f6fa1fca871a1ddfb08a1cbf27aa1a53fbca19bacb5a0c73a51a09c79bda09b4a5ba097e4169ff28ba39fdbc5ae9fac79589f9f9e4f9f74ceec9f43ecfe9f0b54b59ee5935b9e7c4e1d9e588af89e3092269e0eb8659d77e3f59d6c43149d22b0459d05a7739cf6eb539caaa62f9c4ffcd89c28bedd9c1adc739be6833d9bc5ed9b9ad953eb9ad2e21f9acea3769a88f2d59a77148d9a5584569a092ebb99e10c6399b3e28599b1bed299a5f2cc99949fbc993f6c979932d87098f071bf98b3bfd5987ca09b987b68119861be84982f01d5
  | 5, 14 => 0xae667b6fae5f4d2eade1bd6faddb3094ad813e71acc90a31acc34811acb6f612ac92ff75ac7d9943ac6578ccac39b21fabf8db43ab74c89aab705c0eab467628ab418670ab287fcdab247934ab201519aad544b0aabcc870aaa6aefbaa7d94c2a9f9e005a9f497fda9f060e9a9d456f1a9b957dea9a49fc3a9a4543aa9840ffca91a4bfda8961eb0a8817489a80eb280a7e2490da7bf799ba7bccb1ea7a7a2e0a7680dc9a73edeb1a72ba3f5a712b4cda6fa4188a6f4c566a6d1576fa6c2bc93a6ba2748a64c996fa646d908a63a8704a5e159c3a5903e4aa57d1fdca5781b63a55e3c6ba5404610a4bae39aa40fbcf4a3fb9d97a3a4acb0a3707fc6a3290410
  | 5, 15 => 0xbba87392bb841261bb48a789bb2ad6fdbb10f805bb05a531baf301aabae140d7ba474835ba25c04fba247e5bba1b872db9d5c815b9d4f5e9b9b417c2b9636ff6b921b422b86deb6fb8638d6db85e22f5b85710c0b8414b09b831667ab81c385ab7ff5da7b7a71d22b7a3286bb728e4e7b7263a96b6fdc2d3b6fda74ab6dce9aeb6b4bc77b6b0b461b67ce724b678e94ab626e81ab60ad86ab59c7568b5213178b5140567b512d605b4abcc26b497cec7b41bdfa3b31fd91db2e59a62b2cab41eb2780afdb23f8a47b20a0b30b1aea38ab1873cb2b10af99db0b33733b05e720db02b19c9b00ac050afbc90aeafa8c772af81fc54af5da717af462f20ae8e567c
  | 5, 16 => 0xc7ee3bafc78935ddc6e00625c6bfc19bc6a45370c6726352c5d31da2c5a6aa65c595a2d9c5921b32c58fbe82c562d5cac540f07cc5316579c51bba08c48378e5c47feabfc4227f65c420531cc41e0c58c40533fec36bcc95c305114ec2b95f1dc2b3bfa9c2788b10c27603abc26a5805c2464c7dc225bcb6c1a06c2ec15454a7c13ad3bbc1314926c11440b0c10e65f5c0d32909c0cdfbd4c09236a4c089a7f5c059c654c04f223ec0377251bf94dc29bf64694dbf55ea1abf36cb96bf071468be81e122be3ec6eabe19c81dbdffe925bde1f2cabd8a3b5bbd6ea1babd467f62bd22a7d4bcc3fcd3bcc1c162bca78100bca3964bbc4fb821bc34d9f5bc253138
  | 5, 17 => 0xd405d5a4d3f9f4f4d3e09163d33acc35d32203add3182792d2fb35b0d2e77029d2d5636ed29d45add27774cfd2179f21d201ca2dd169d9f6d149a22cd147306ed122b3b8d1053a27d0dce8c6d0c743cbcfbd835ccfaaf9becf774f66cf636169cf2fa6d8ce8c0ac7ce742650ce7266cdce52c4face51110dce4c8193ce39eca0ce242e16ce1de5f0ce164907ce063bcbcde5609bcd993fcccd411603cd39c9f0ccf0f714ccd6147ccc7fcc7bcc4dc3a8cc1e6727cbfc889dcbeb4a79cbc6b609cb668c79cb582841cb44a743cb032278caf4af09caef5cd6caef1260cacb4d25ca800d0cc9f9e649c9d0813cc9a7cb6ac912ef07c9061393c826608cc81aa02c
  | 5, 18 => 0xe17a3660e12c979ae0c65612e0ba53aae0b69442e05a3cc6e00cf3ffdfc431dfdfc23dbddfa68e42df8835ffdf7dff02df562d2cdf552e18ded66912deae46bade766b04de316b3cde2a5e55de0b8bfcddf6316bddd3b6a9dd87031cdd370ae2dd1c28cbdcbeda5cdcac3123dca0bb48dc31501ddc1359c2dba6be08db72239cdb6990b6db59c1c8db506655db403163db36875ddb222b62dac2a0d7da733140da5c3dc9da351340da15dff7d9bed818d982764ad96d9faad9652b0ad8b7cce8d86df990d8656ea2d861dc90d844b106d760da58d7376358d6f63c5dd6ba86dbd6ae7082d6aae6d8d5c6cb2bd5c4548ed554551bd5346330d523cb02d4fcc632
  | 5, 19 => 0xf022270defe49328efc4d17def84ed5eef317dcbef211502eea19148ee73abf6ee58c9dfee1b6b71edfb7b70edc8513bed9cd683ecfc55ddeceaad08eccf0cfdec5d9d14ebaeef02eb54a27ceb3ec5c5eb3c72b7eb0710b5eaa1862aea902df2ea526268ea4c401eea2e7917ea15312ce9bfd725e9a4b474e9a03847e99b56ace818fc20e7bfa2fae7b257dfe7ac4f1de7647d99e7580b59e6e5b21fe6c5dad0e6992cd1e690f62fe5db76aae556f275e556e9ace4709df9e46f82d4e46cd8a6e42fc465e42ed18de3f68882e3f08755e39ffda2e3965bc3e35e440ee2ec858ae2b1784ae29c3e95e29b9303e2572bc4e238105ce2014dd4e1b1559ae17c8fd4
  | 5, 20 => 0xfb6034bbfb0519b7faf7c734fadf5c30fa5e6fdbfa530254fa4328e6f9ce4454f9b4d14ff95c07d2f8dd5c40f8a6eeddf8a65d37f8859acaf863ea77f8578d44f83a821df7e690a8f7888efff768e56ff763577ef74befc3f72765f5f7132e78f6f65b19f6cc0b0ff63ad66df62d466bf617c8c6f5bdd585f596a9aaf574f957f4dc9eb6f4d300faf489cb05f4686179f45aa78ef3dd19eff3c3d81cf3c2a8baf3bb0417f357a2a1f333b5c6f31f7995f2edf6aef2e9c67cf2aef7c6f2a1e9fff2997f87f27195f6f237802cf1eb2a91f1d36cb2f1837478f18358eff17bbc06f10c4845f100e450f0fe9aeff0d4e6fcf0d3b79af07fb61ef03d9665f0370f67
  | 5, 21 => 0xfff81154ffe134b1ffde325cffd73bafffc03c01ff464b3cff279f43ff07b99cfead6d16fea7ed1bfe568b57fe31e2dcfda258b0fd6f0053fd1d9ab0fd18a1bffd0e8560fcfbb550fcda5bcdfccb6cb4fc41aa5cfc1d6ee2fb80f257
  | 6, 0 => 0x1d3eae291ceeb5ef1c27b8bd1b578f6c1b2ce8521b184b811ab175cf1aa82a521a57ff811949af1517b54efa1708a925151f25271495c9761463a74f142c985d1419b80513f52d3d13c9711013195c251301e526129dfe451288ee2a120d0d3711bd14fd117fcf9b116b790410e6bb0410e539891070a54c105d54730fe781f90fa39d7f0ebdb6db0e6dbea10df3a9c50cb5dee50caa1e850ae759fb0adc48aa0a629bfb09c6edc50974d4bb090f6918090d6eb408669b7e079fc0ce0752e6ef07433e02073b2f430728aace0708096905cd3a89055409fa0550d33f042f0bce031214e2028c45e6019d2ee6015c1e9700dfd255008e6f8b001d64ce00030188
  | 6, 1 => 0x36c6fe85365280ab3623390135e85b88359062a934868e8733d80d65338dc3b73333773132d3405c32a17189315e8b5630b117c62f8b23d22f7dd14f2f61f2df2effdbd02eb518e42e71161b2e2fb6a02e2b57032e0794482dae18132d8b7e212d3640172d2c60c42cde55712c56ab272c50a23e2c4f21532c0e991a2a5ec1b729d57b0529bbdef929590b1528ff012d27bebc3027b9bfe1276fd097273501e1271f89a22610100d25bdec56258c480e251e67732515df9723f2038022f9b61122a1758c2216817521d187b421c6893b2199f5871fe940211f2790551e69702e1e5a47671e3bac671e2ba0b81e29e5df1e2551cb1dfa2eb11de4b22e1d84fa5e
  | 6, 2 => 0x55a50e7655822688556b85ef54cfc16d54b1cb1253b9c92352b9fb64522a38b65171b7b950ce08e54f6aa5084f6731104e9ea6914e94281c4d7085b74c8433894c67d2ee4c17dab44ad7f59e4aa0e6ac4a50859649d0c17c49a89f2449a52f424975830c48f0c50c47e1d63d47dfadaf472e25f746261df445eb01f844b9308244686d6243e3189343ccde5443b058e043932059435fc70c431deb01428d03544279bd04420845544188c1e540aced3b3fd137863f63e2d23f4a3df73f47ba243f1826db3e4f75373d11f78b3c94afaa3ac89b313a03d3b839e54d7039c2a12f39a9873238dfb905388c56a237a3a632377f2b0437730f0537481c1236fa6d04
  | 6, 3 => 0x6f1eee1e6efe5e576e636d966e312aad6e13755c6c6f13c16c3d0aee6be43cfb6b17bd386b14173a6af269be6add4a646ad94e756ad88ac66ac41f006aba946b69ec389869478eab691e276e6808ddca66bb133665d903666519ecaa650d8ca263f4caac62f7203662ecbb3b62c36fa262c15b6962446dd561b03f6d60815a696011f9b35fb0335f5f9423af5f84236f5e2e0e305da950305d9269495d0a1a1c5cc09c6d5c56672d5c34cd135bc8d58c5b37eecf5aa3dacd5a1b28fc599be9b25945dbf358e6f25c58c2679458af9784584d6a3b5809953c57f58c90579c512c57647bd9573d806456b8c264569c8b90564c93565606e48855eec41155e50f08
  | 6, 4 => 0x91c7c61d9143081d91223d35906efd648f7434a48f5b40ab8ee03dba8df8ce198d14c11b8ce78f538bf7695e8b0a0cdd8a047872887f5fa987adece687104e6186b5221686b042d186981ddb859d00c88508766b840e858a839f2b3c829cf62f81788a9180f7dc4880abcf997f95d5887f5dffb97f5cbff07f5016707f2d989a7e3a9e997de578b17ddddbc87d809bfb7d2e058d7cab4ef27c8480f57c6dced07c2690f27a9622557a66340b7a508f107a04c1c178b3a66d78a547bc788001d477f7b44a776eabe0764585d575c4b54d75294717736c0bfb7308fdf9723d966c71afabd17151443e714e9ac7712a8d6570e0ba2c6f92c96d6f89a1c16f4ea54c
  | 6, 5 => 0xabc10567aacb8ff0aa9dcc29a9e72701a9d456f1a99b710ca973f1b5a91a4bfda8cf9681a8c42078a892e44ea86bf23ea78f0814a72ba3f5a6d4f8cfa6a6e5f5a6850095a55e3c6ba53c8c18a43b2752a3a4acb0a2b1593da2967726a25fa3a0a25ede49a252f922a23928b7a20ee60fa1a761c1a18c6593a15198b3a1454acba0d53b08a09c79bda09b4a5ba096d74e9ff48b659fd341cf9f9ebb499f7c1bdc9f5f58909ee863539e13164a9dcd98c69d7cd1db9d5a4f729d4bf3ff9bc0cb719acea3769a8a2f9599c05aac992a284c98a56a4c97d8addb974979bd94f19dc194580ad7941bf3619407bc9693d58b63939e7c719398e02492b4184b91e67386
  | 6, 6 => 0xccb50bf0cc3f0898cba2ea2ccb3a316acb205272caea9644ca3a6bcec9ea7394c9b5adcec9a0fae6c965b594c57b2755c5375be9c522e6d0c4ba6a74c3e14ac6c307d8f0c27603abc203e708c1ba8ce1c13b0927c12e99ffbfe4b3a3bf55ea1abf431b9abeb7bba7bdffe925bce62531bc0693bebb551c26bb10f805baa62ab4ba91efa4b9e3b15eb9d4f5e9b9aca26cb9ac9224b982c026b7f6a156b799c159b6fdc2d3b6ad444ab65d4c10b61e7e95b61170a5b58372c9b49b635db41bdfa3b331484eb32f8d75b2b1ba1eb2452470b1ed5575b066581eb0375f2aafa8c772af58523baf19960baeb972efae7f34a8ade2fa2fadcb392cacc34811ac6dc52b
  | 6, 7 => 0xea902df2ea70d81cea4f2e78e9a3dbc4e98feb7fe7a5e338e781e6fce73aa1c6e67ee6c5e5db76aae556b8aae5514195e4e47c28e4568cdce42ed18de39fa026e366aec0e30bcc76e2ec858ae269044ae267c78ae214b9b9e20eb7c4e0ea08dee05b7550df6eb873de766b04de666465de2a5e55de17f42addad7359dd1c28cbdadb07f9d9ccd26fd96ae784d8d3f1efd858d670d8534a6bd8344ba8d7376358d6950074d64b112ad6104274d5d7a2ced55cb1a2d523cb02d4affca1d4876499d44fcaa6d36f260fd33acc35d2855e18d24e4f26d1cf2b62d1b0f7d0d080abebcf966cf8cf5f5e06ceef2316ce52c4face39eca0ce060c30cd39c9f0cd02aab6
  | 6, 8 => 0xffde325cffbd0d8eff95238aff07b99cfed8b612feb6f4a5fe96cb13fe66fc6bfdf2ee4ffdde5180fd9f3052fc4bc64afb6ff64ffb03fd2ffaf6726ffab66673fa9d9133f9e8dfe5f9818a2df93d6d4cf8172bd0f7c77553f7af5776f75a3277f68de2a9f65e095df62828bdf609668af51082ecf4e7e3c8f414322bf3515acdf2c4d105f2c3a399f27721f7f16c2f4cf1063df3f0f4f725efd72888efbbfc50ef362d54eea19148ee9983a6ee22fab7ee060605ecfb3426eca7b9d2ec4ef7f4ec16e3e1ebaeef02eba23326eb523aec
  | 7, 0 => 0xea902df2e39fa026e269044ad7376358d5d7a2ceceef2316c3e14ac6b98e8086b41bdfa3aacb8ff0a78f08149dcd98c6974979bd92b4184b922f5a4b7f5dffb97f26f0c7723d966c6f4ea54c6ad88ac662f72036599be9b2569c8b90564c9356338dc3b72c356191258c480e1f16380d1e29e5df14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0000022222222ffff0000dc00dc00c0c0c0c0ff00ff00d0c0d0c0cccc0000
  | 0, 1 => 0xaaaaaaaa22ff22ff2a2a2a2a2f2f2f2fcc00cc00f0f0f0f0eecc2200f000f000
  | 0, 2 => 0x5555555533333333eaeaeaea3f3f3f3faa00aa000f0ffffff3f33333cccccccc
  | 0, 3 => 0xfff00000aaa0aaa0f0c0f0c0a080a080fafa00005050505000ff00ff0fff0fff
  | 0, 4 => 0xf0f0f000a8a8a8a8afafafaf0000ffffeeeeeeeeccc0ccc0f0f00000e0e0e0e0
  | 0, 5 => 0xeeee0000eeaaeeaaaa80aa80aaa0aa00c000c000000fffffa0a0a0a0ff000000
  | 0, 6 => 0xfc00fc00c8c8c8c80ff00ff0fc00f000dddd111100ffff0022aa22aaa000a000
  | 0, 7 => 0xaf0faf0fcfcf0f0ffa00fa00333f333f1f1f1f1feaeaaaaaa0a0a0000c0ccccc
  | 0, 8 => 0xfe00fe00f0f03030ea00ea00eeeeaaaaee00ee00f0c0f000aaaaaa00aaaaa000
  | 0, 9 => 0x33ff33ffececececddccddcca888a888500050001515151555005500eee0eee0
  | 0, 10 => 0xafffafffffcc0000aaaaa0a0f3f30000e000e0000000f0f0ff00f000c0c0c000
  | 0, 11 => 0xaaffaaffffff0f0fff0fff0feaaaeaaafccc0000c0c0cccceccceccce0c0e0c0
  | 0, 12 => 0xffc00000f0f0c0c0efefefefdcdcdcdccc33cc33fffff000f0000000eecceecc
  | 0, 13 => 0xe0e0a0a0ffff3333fcfc0000ff0000ffeaea0000a0f0a0f0aa88aa883333ffff
  | 0, 14 => 0xeeeaeeeacccc8888cccccc00e0e00000ffff3f3fafaaafaacc000000cfcfcfcf
  | 0, 15 => 0xf0c00000aa00a000eac0eac03f3fffffaaaa22220000ccccc0c08080eeee2222
  | 1, 0 => 0xf0e0f0e0fcfcccccc3c3c3c3f0f00f0fccccc0c0ccccc0003c3c3c3c11111111
  | 1, 1 => 0x3333ccccfcccfcccaf00af00ccc000003030f0f00f0f0fff2222eeee0000c0c0
  | 1, 2 => 0xcccc333305ff05ffabababab0f0f0f0f00ffffff10101010fcf0000000ff0fff
  | 1, 3 => 0xffffccccccc0cc00f00ff00f0f3f0f3fc8c8888854545454ccc0c0c030303030
  | 1, 4 => 0xf000f0ff0cff0c1111ffff0f0ff0f033cc33ccffffc0c0a800a80003ff03ff
  | 1, 5 => 0xcfcfcccceeeee0e033337777ffccffcc0505ffff13131313f0f0fffffcfcfcfc
  | 1, 6 => 0xffc0ffc033333f3ffffff0f0eca0eca0f0f0f0c0ffffff00ccccffffffaaffaa
  | 1, 7 => 0xaaffaaaaaaeeaaeeffccff00aaaaeeeefff0ff00ff00fc00ccff000033003300
  | 1, 8 => 0xfaaafaaaf300f30037373737ffff11110c0c0c0ccfcf0000ee00aa00f000ff00
  | 1, 9 => 0xf0f0000ccccddddaaaaafafffff000fc0ccc0cceeccaa00fff0fff0eeffeeff
  | 1, 10 => 0xf0fff0ffffffaaaaf0a0f0a033333030ffff0c0cccccccff0000fcfcfcfcf0f0
  | 1, 11 => 0xcccfcccfa8a8a0a0aeaeaeae33332222fefefefe2222aaaaaafaaafaececa0a0
  | 1, 12 => 0xeeeeff00fa0011551155ff03ff03fcf0fcf0cccccfcfccccc8c8fafafafa
  | 1, 13 => 0x1111555533303330fffa0000333333ff00fc00fc0000fafaa0ffa0ff32323232
  | 1, 14 => 0xffff0f000000fff0f0f0a0a033333300eeeeeaea0f000f00eeeeeeaaffee0000
  | 1, 15 => 0xa0aaa0aaccffccff00cc00cceeeeee0055505550000f000f3333000000ff00f0
  | 2, 0 => 0xcccc0c0cffff3300f3f3f3f3afafaaaafafaaaaa1133113300003333eecc0000
  | 2, 1 => 0xcfcccfccfffc0000cc88cc88a2a2a2a2fefe0000ffff3030ff05ff05c8c80000
  | 2, 2 => 0xff00ffff0000ff0055555050ffff05050000ffcc00000f0faaafaaafffeeffee
  | 2, 3 => 0xccc8ccc8ffffcc00eeaaaaaaaa00aaaaecec0000ffff00ff00ff0000ffff0033
  | 2, 4 => 0xccccccc00033ffff0f0f0f00ffccccccaa22aa22aa0aaa0aa0a0aaaaaaaaaaff
  | 2, 5 => 0xff0fff00ffff0303fff0f0f000330033fcf0f0f01100110005050505f0ff0000
  | 2, 6 => 0x55555500ffffeeeeff00ff0fff33ff33ec00ec0011ff11ffaabbaabbf0f3f0f3
  | 2, 7 => 0xfa00fa0303ffffe0a0e0a0030303030f0c0f0c20202020f0f0f0ffff00cc00
  | 2, 8 => 0xff00aa00ffffffaaf0f0f0a0cccccc88aa88aa00cdcdcdcd000000ff55445544
  | 2, 9 => 0x550055fffcfffcfffafffaffffffccbbbbbbbbaaaafffffffffff000005555
  | 2, 10 => 0xfffffafaffaaaaaafffffcfcffaa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2808003050001c60803834c0400061814020b3010281260803818c0a0401980802003
  | 4, 0, 0 => 0x408c06244040400e0f4028204622410820401040f820201e402874161c40d820060f40280c341940280c26184040400e174040001e1440403c2c12402820280d4028202a144040402612408820200f4
  | 4, 0, 1 => 0x28745c0b4040540607402820062d40283c2818410820202c402874560f40405406244040401e2a4028205214404000440f40408c060740e82c1e244108202c0641409c4610402820062641082020254
  | 4, 0, 2 => 0x28881e18410820741040400c522441082020394040401e3840282044294028dc40104108206c0f4028401e3541a000060f40102866104050401e3240102800314010280e0d41082006304040bc40104
  | 4, 0, 3 => 0x28200640402820060f402820203f4010f8060f40280c4a1941a084200f40181c1e184028f44010402828200e4028201e3c402820203b40400c0e2940183c302440282026144108205c1041409c20294
  | 4, 0, 4 => 0x2820064a41409c2013410820204940401c560f40400c2624402820901040291c060f40282044134011181e144028208a03404110200740f820461040f820440f4028208603402908160f41082020414
  | 4, 0, 5 => 0x10820a61040400c1e52428884060f402820a00f4028741e4f4028209c034028289a0b402808061a402820064c402820064b40400c0e1341088c201840d8f4060f410820061741409c1e164028dc06264
  | 4, 0, 6 => 0x280cae184108202055404080200040f820202940403c282442d820060f4041681e2440400c1e12402820b203402820b010410820060f410820205742b020060f428884205542a0201e1640282006064
  | 4, 0, 7 => 0x28208803402820061e431184060f410820c010410820a00f410820205f42f17420254040bc060f401084061a41084052184028dc0617410820b810423020200f40f8401e1840401c1e1441082046164
  | 4, 0, 8 => 0x1409c203940400c1e68433820060f4028082c0c433020000f40f8201e1640f8202013402880201840408c2007402808ca03402808c803402828c60f4028dc060f4040881e24404000063040282808104
  | 4, 0, 9 => 0x280c601841409c2041436820060f436028200f40404060124041ac060f402840d4184050000c1941083c2c18402820066941084026184040e806074028080625410820521642f008203f40405420074
  | 4, 0, 10 => 0x1028d0064041d0200f41e884060f439820060f4028741617410820261640801c1e184028080672421040e20f4040400e29410820e00f410820202641b884060f4028204016402820de1043700814604
  | 4, 0, 11 => 0x21000160f402820f20f404000060f402820060d4028202a03401028f010402820ee2241409c060f402874160f42888420174028204603410820ec0f4088201e1640400006174010840625410820ea0f4
  | 4, 0, 12 => 0x10820200f401000061a41409ca00f402820601440400c1e7c4288401e124028084070401028007b40280c2e18428884200f4040402e124029740625401028c07a40291c460340401c1e164040400e134
  | 4, 0, 13 => 0x28081e81402820068040280c1e18410874160f42b074160f4368dc060f401028f00043f820060f4040401e1241082046034108208610402820061a4040802024428884207e402820fa0341082020404
  | 4, 0, 14 => 0x408c5e03402820443042e8f8200f4108209c10402a1c86104430200e0f410820204c4010280006410820204b4028090a0f401210200f428885060f410821040f4028080657402808063f4108202a034
  | 4, 0, 15 => 0x14108200f4041100003433820200f41082006294028dc4603410820b21040402c0e0f40f820060f437020060f402808021040400c0e304108202006410821060f40400c60244028282c0e40400c1e884
  | 4, 1, 0 => 0x10820201e41e800060f42f174e00f4028f42a0341a0400e0f41409cea0f4028f4460340100c1e8b4140401e8a4040e820074028202e14401028208941b800060f4028dc2a0341080c1e18410840ae184
  | 4, 1, 1 => 0x28204417447084560f4028dc0629402808068d4108200613404041180f40282006254028201e14404054d603402820b40f42f020060f410820881040100006254028204003401118060f40287416694
  | 4, 1, 2 => 0x1409c200f40400c1e24402820440f4108401e9040408ce81040f82020304230201e1640280834144108202069402820061c4010281e8f40400c0e1741409c20174041bc200040400c2e2440400c1e7a4
  | 4, 1, 3 => 0x100c342440405400034028d0060f42a020200f40e800160f4028080692405000164940408c00034028dc06134028205c034028207403402874460b448820200f4108201e1440400c0e0f41084060184
  | 4, 1, 4 => 0x3f820200f4108201e984108204610410820440f4010292e0f410820601640280c1e96402820fa104028080695401028000d402820064140100c0e1a4040401e7c42888446104010000c944138401e934
  | 4, 1, 5 => 0x28f41e14413984200f40000c1e184028540618402808069a404000062940e9fc160f4010280e0640f820201740288c0618402874162940282006494028dc1e144108202a1040408c2012402821320f4
  | 4, 1, 6 => 0xf820200f402808064b4028200657402820441e44f8200e0f4040400e304028213c0f4288842029402a74200f402820a60340282c1e9c4028084a144108402e1842f0080625410821360f405000165f4
  | 4, 1, 7 => 0x280c5218401028f01640280840984010289a004028741613402820b803404040521241b80c0e0f410820208040287486104108401e1841b80c1e244028200655410820201a4050200006402808200c4
  | 4, 1, 8 => 0x288841e164288842013402820401040100c0e254398201e1441e80c0e0f4028dc06a1404080e81040100c4a24402820c0034108202e16402820065f41e80c1e2440280c1ea040803c301240400006134
  | 4, 1, 9 => 0x1028c8004010401ea440291c4010402820206a404089180f4108201e164028204614402820b0034028281ea34108213c0f4510200e0f4
  | 5, 0, 0 => 0x2808147007a814ba1012a51404a90803ca4aa810820200f5028281003182814140307a9d40a02018941ea51050401e2452f174200f4a280814000583d40a083080c1ea05530401e945028083a1034a8140427080a540a020508c6ca02050401ea55
  | 5, 0, 1 => 0x33808140307a808141007aad544050400c1ea02050006c0f50280814151b2814040a082a94040a330001ea1f010281e165010282a1012287c040a0804d414100784832a6e010281e1650282806290ca80814230801d4bc020504052a6e0102820135
  | 5, 0, 2 => 0x13884101007a81404080185d5600a0002c1ea05050206c0f537008147b0b281404030ba5140a025783d28a05010295c10505020200f1228081421148594040a0a8400ea05010409294502808140f56a815580a059a54040a0183cd0a000282006304
  | 5, 0, 3 => 0x280814b408282810100383d4040a1704000a02080005294502808140334a81404b30803d4040a1d04000a0205040527a501028740303aac8501007a51442080802c1ea020511000165029c01e940ca80814b1079e940a02051d41ea0547028160f5
  | 5, 0, 4 => 0x2828201e0ca8146e0a07859414081184000a02050001eb85028dc141009a815580b07a51400080801c1e8055b828160f502828102e082814101014a5156a51108401ea08080000e0f502808140f5b2808146b0183d56a021088c20a0a178401e195
  | 5, 0, 5 => 0x2808203f4a281414105f86540a0a082f832a050102820925028841010182af414000583d4046d0500c1ea0214028ea0f50282888100ca81410100185d4040a082f0f4a050803c309455d8a0141007a815740a0803d40a0a0817d4ea02052e4200f5
  | 5, 0, 6 => 0x1028e0c207a814040a1005940a021383c2ca050109c2013501028200020a814040307a614ba1007a5048a02050403424502808146f082a7c14000786556a21040401ea051a028200f502808100307a814040307a5140a020530420a0505300200f5
  | 5, 0, 7 => 0x280814104aa81404102aa514040a0801c52a0205084e00f502808140f62ab10040a0803d4bc020503c2ca0501238060f502828101020a8147a0a0785940a0a0184c32ab210820200f52f008141009a9b8040a0b01940a080803d86a020508420265
  | 5, 0, 8 => 0x102842130b2ac8500a1184140a020e88c20acc01028200f502829960f0ca81404230b25141410079a032a0558020060f5010299410002814141007a5940ac90400c1ea0205041002450282990100cab1c42080803d40ac6050401ea05010284a165
  | 5, 0, 9 => 0x104000134a280814213a83d4040a07858f4a02680400e0f501028e81007a8081410001254040a0804cf4a05012a04010502820460307a814101007b3d40a02053381ea7301028060f502808141066a81420174a0654040a082f048a0504040060f5
  | 5, 0, 10 => 0x28202a0307a814101009a5140a02053481ea0501180209455a808421014a8141408081254040a0803da2a0556028460b502808205f4a28083a100003d40aa80183c32a02088281e165010282e16122808000f0b2514040a0000c2ea0505040d2195
  | 5, 0, 11 => 0x280814104d29b4141007865400050400c2e8ac05000160f502828be160ca814040a1180d40a020510c20a0a040400029501028427607a8143a080803d40a0a1184030a0210b54200f502808140f6a2814100f0b2515a602050401ea050502006175
  | 5, 0, 12 => 0x2974147007a814140f0a065404210400c1ea056b80c1e19501084060f4a2814040a3b88940a020800c34a0a080001e185010282017292a7c040a079a140a020520c2ea050803d2819502944140307a814040a228415ac21040401ea21040401e185
  | 5, 0, 13 => 0x294414102aa815600a218414ac02050402ea0505041b2a752f00846104a2814040a0812940a0a0414c20a0501029040f502808147907a814040a6c0414040a0785848a0205000060f52f008141012a814040a0183540a020505406a0205110000b5
  | 5, 0, 14 => 0x14100307a014040a170594040a0805c24a05010a42c9450102820002aa81410000183d5760a308401ea050102820dd502808140f6e281404db0183d4040a081a1b4a020501c1e16502828100307a814040a0812d40a0a04040aea02050400e135
  | 5, 0, 15 => 0x282020254a280814c20803d414100005c32a5e040401e9451b828200f1228141408081554040a0803ca4a0501029060f501074fe1007a808141000379442080800c1ea020508c001650288410100baac8500a080a5404100009528a050107420295
  | 5, 1, 0 => 0x2808147d01a81558080183d40a025400c4ca05010288876501028421007a81414082e04140a027008c06a0556028162952b008141007a814a2210803d56a021083c2ca05011c02e9455a808421009a814040a6f83d4040a0183cf8a050502046165
  | 5, 1, 1 => 0x280814e107a814142207865414080003c2cabd14028200f502974060f4a2814040a0186940a020803d38a0205080202450109c200f122814141007a81414080800026a05050405218501028c010002814041046a514041b0803d28a0205040005f5
  | 5, 1, 2 => 0x2809c60307a809c0000183d40a3d050d81ea0a0183c3224501028200f09281404e00a80d40a02053881ea0205084460350282810102fa8f41410078915ac02050bc20a02050848610502b241010182814040a2085940a0a07a6032a050508c20195
  | 5, 1, 3 => 0x28282a100ca80846104a0914040a0b01848a21040401e195028dc141050a884200f4a0654046d050404ca050109c203950001404030d2014ba0a0805d40a21040401ea02050404a24502808141072a815c80a0803d40a0a0418020a022d828200f5
  | 5, 1, 4 => 0x2808e00f4a2a7c040a0005d40a080803c24a0501340060f50282820e90ca814040a07ba1404000583d28a02050842a03501028200f73a81404101325140ae00400c1ea0a080001e19502808140340281404370183d414030383c32a0573028200f5
  | 5, 1, 5 => 0x40401e94122bb4040a0803d564280504026a05010742013514084101007a814040a07bb14040a1093820a050104c2c9450280814490b2814141007bad404860501c1ea05050402ea7505084100307a9b8040f0b2514040a0803dd4a5e0104052945
  | 5, 1, 6 => 0x1028060f44280814100b9a14040a118bc06af0010284610502820062b07a814040a083bd4040a000a42ca05011d41e945028dc200307a808142f2184140abb040401ea0010820060f4028087a0307a814040a07bb9564280503c2ca05010741e165
  | 5, 1, 7 => 0x2808202561a815580a0584d4040a108400ca0210820203050282810290b2808360a1184140a02050417ea050102820be502aa4101007a814040a2204140aac0510c20a0a0817c32245028084e1020a814040a000194040a10a0c1ea052e828200f5
  | 5, 1, 8 => 0x280814f308282842230806540a3d0800c1ea05050401ea75010286c0f12281414100d065404210803de4a020502c0e0f5028281e160c287c040a0183d40a025400c2ea05011d81e9450282820130c29b8040a0183d40a02053c4eaa9f01028000f5
  | 5, 1, 9 => 0x28081423382808da0a0805d40a0a0820032a02050401e68501028460005a80814440000d4360a040401ea6701028200f50102820006d2815ea080803d40a020503de8a5e010401ecf50280814c80828081423082954040a1080c52a050104006255
  | 5, 1, 10 => 0x10820200f092bdc040a0803d4040a1d0400ea05010282e1452f0081e164a28081410000994bc020804d28a0501028aa165590a04e1007a808e0c207a514040a1704048a6e010284616501028200f7b280820294a09153e21040401ea0501029960f5
  | 5, 1, 11 => 0x2828107007a81592080805d40a080803df4a0a04000160f50280814233aa81414170b06540a0a040404ca0a0408c2024501028d61007a8146e0a0183d4040a380001ea05012a0060f50280814f9032814141007be140a021285928a02109c01e945
  | 5, 1, 12 => 0x2829fc0f7ea80814750003d40a02051802ca0236828200f501028204112297414210803d40a020517c2ca0205084201e50280814fc082814040a083ed57621040401ea0a118bc2019502820060f0a28000a370183d0dc0a0403c2ca020500026165
  | 5, 1, 13 => 0x2808140f0a280814153580d4dc0a0803c32a0501028b40f569808200f4a281404d70183d4bc020500c1ea051e828060f551008140007a814040a119d940a020803d28a02050848810502974200f79281414080985940a020508006a050109c060f5
  | 5, 1, 14 => 0x28281e160ca828421007a9d4040a3040020a0501029e210502808102301a88410610803d400051e80c1e80505041fe1950280846034a281404430825140a020e84038a0205041180f50280814f341a87c14100786540a020500c4aa0505020ea0f5
  | 5, 1, 15 => 0x8410101820081400058a540a5d3803d28a02050409224501028060f3d2808140007c0540a0a041d81ea05010282e9850280814220ba82888100006540a020e82c1ea0564820200f50508420290ca8000a02018950040a1080c26a0a1082020305
  | 5, 2, 0 => 0x39808141007a808146f0800140a02051c052a3405040000f5620081423082814040a08409404080000c1ea0207859282450294414100ba80814030b891404000183d28a05010202a03501029821000280820134a0914bc020809528a050105406945
  | 5, 2, 1 => 0x28089c104a2c0c42080803d40a081184006a0501041ba94501028421034a81404272803d4ac0205040d2a0a7f0001e19501028882f08280814030385d40a080183d28a02108202017531014100307a80842100ba514041d0803c48a6e0102852165
  | 5, 2, 2 => 0x2ab0142b07a8151c080183d4bc02108401ea0228884200f502874200b07a814040a3a8a540a028283d30a020508ce810556028160f12281404c70183d40a0a0197c32a02051181e16505020202912280950210183d40a020504208a050504016495
  | 5, 2, 3 => 0x4f8081444002814a20a0803d4040a0183c48a05010400c9450282840100ca8144e100786540a027003c28a02610401e94502808140f4c2815c03d0183d40a02050881ea0808000060f5028202a1001a828200f0c0914041007a50a4a050120c1e945
  | 5, 2, 4 => 0x1028200007a816120a0803d4040a0181c1ea05050404a19502808141508280842080803d40ab70400c1ea02108401e9452f028200f0ca815580a1702d4040a1b4201ea56010401e9450106c140f0b280814108383d4c402108401eb0601028200f5
  | 5, 2, 5 => 0x2808100314a814040a8605940a02050b806a050100c5294501028205512281410030789140a02050e806a050102820e950142c141007a809220a0803d40a230825032a05050580c19585008141007a808143e0803d40b05040401ea02050841e145
  | 5, 2, 6 => 0x87008141007a8141410350654040a1180006a0208095282450294414103f28081444081a140a28138401ea020510c20005050841e160ca80810100784940a0a0404080a0505020200f502808142386a808200f09251564280504082a0a1084026195
  | 5, 2, 7 => 0x2828102301a81414082184140a02051c026a0a0805c32245080001e940ca816200a2184140a020543c1ea050100c1e18558084101007a828200f0c9e94040a0002c26a050400c0e0f564884101007a814040a1305940a5d0805d28a020508c2c245
  | 5, 2, 8 => 0x14102301a00814102f8914c428050401ea050102821115028283a0b07a80814d80800144208118401ea0501029360f55a808420307a80814150000d40a02438401ea0501028c00b502809b62301a808a80a0803d4040a004341ea6e0102826165
  | 5, 2, 9 => 0x2828108207a80814230814940a020508d06a050102806415050201e1612282810000183d40a080800c52a0a040402624502828101501ab10040a082014040a0803e26a0205180202450291c141007a8081410079f14042f0803d28a02108401f125
  | 5, 2, 10 => 0x8a008141007a814140808131400050405406805010293006502828101025a8142003078614363d050401ea0528829060f55a80842102aa809c0030789141421040402ea02051382000502808147d0828146e0a08099400050e82c1e80501028ea135
  | 5, 2, 11 => 0x1029060007a814040a329c1414100786448a027000c0e0f501028420f4c280814211184140a022204128a05050209c10501028422207a958040a1184140a02050422aa0505040165f502974101007a80010000183d00a5d0803d28a05010403c945
  | 5, 2, 12 => 0x2808149907a82810100794940a0a0420c1ead7108401e19502808141040282820070786540aac0e82c1ea0205040000654f808000f4a281404420803d4a20a108401eb1801028200f58b828200f8b2808147f0803d40a0a1b03c32a001082020174
  | 5, 2, 13 => 0x3700814100ba81420294a06540a020400c26a050100c2694502828101003281442081184140a080803d4ea0501028064950282020304a2800a2210803d00a1007a514ea05010401e8a50102888760028159208080794040a1085420a020508c20125
  | 5, 2, 14 => 0x280846704a2c68141007c6540410079a128a02050a42c24501028000314a814040a380954040a11841cea0a10820200f50508c20000caac8500a0183d40a020e80c1ea5605020200f50f80814100ba978040a3803d40a020504178a05050b820195
  | 5, 2, 15 => 0x12a0da0307a80814214d83d40a020547420a5b05020200f501028200f4428081423178414040a0847048a05630281e1655a884200f0ca82810100784940a0a0400c52a0010820200f4028084e7507a88410100003d4040a2746c20a0505020b2105
  | 5, 3, 0 => 0x4f808140707a814040a8f83d40a0a0810432a05010293c0f500020200f092014100307859400050400c5280504040061358f008140007a808e00007a5140a0a0183c30a0268000060f50282820570c2814040a2684140a02081a528af7010401e945
  | 5, 3, 1 => 0x2808140f0b2828102f0803d4ba210803d28a0205084201a502ab0140f27a8146e0a0805d400050183c308ac10820200f50f808141007a814107007a514040a080a4a4a05010290629537008141007a808360a1b03d40a5d0508c20a0501028441e5
  | 5, 3, 2 => 0x287c101007a814040f0a25140a020504240a050508c20a75010282026122978040307a5140002050000c80205110200050280814032aa9b8040a081ed4ba0a080001ea0205040001e501028200077a958040a080a553e020508c00a02368401e945
  | 5, 3, 3 => 0x1028002b07a81414082204140a0a0812432a02050405212501028e00f12280814109089140a02051ec2cae010820200f5010284210402814040f0a26140a02138402ea0505020201e50280806254a2814040a2185940a020403c28a6205184200f5
  | 5, 3, 4 => 0x29741410912a7c14080003d414080800060a0a080001ea7502874200f0ca80814fe0003d4040a079a0f4a0504080200f501340421007a8081423081a140a210404052a0507859281950282806170ca814040a2e00d4bc02050402ea050804d28195
  | 5, 3, 5 => 0x1028407408281414080184d4040a3a83c48a05011c05294502808146001a80814210b85940a020548c2ca0501028065f5028081465082808142e0002d40a020519020a05108401e1850504000290ca80814130b09140a37050401ea020500006135
  | 5, 3, 6 => 0x51008140707a8000a080184d00a020508020a050109c200f505020200f342808141007c9940a020803e4aa05010289c1650104000174a288410101583d4e6020503c28a0547028560f50102820173d281404a81180d40a080803c28a059200814235
  | 5, 3, 7 => 0x1028ec0f12280950000183d4040a0a9ac20a02050bc2080501028429e07a81414030786564802050001ea02050402652502809501501a814040a4184d4bc02050401ea05040402e9453700814100329b8040a0003d4040a08000d2a050104208945
  | 5, 3, 8 => 0x94028200f0ca958040a0804d414c00803c48a050102a4e0f502aa0100307a81404081103d40a023803d86a050103d309450280846104a2814042207a5140a0a04040d2a02368284610502adc142b07a814040a0809540a5d0504052a020503c2c525
  | 5, 3, 9 => 0x1028200f3d2978200f4a06540428138401ea0505040aa195010420e0f4a2814040307ca540a0205040d4a0205089180f502828200f482a7c040a000a54040a1083c2ca020400c1e2450280814230a2814a21007a514ac020503c2ca020183d28245
  | 5, 3, 10 => 0x10281e1609281592081103d40a02050501aa05010282a145010f8200f4a280814100984940a023800c1ea0208828200f502808141095280810030383d40a0a1185832a02080001e94502828202953a808060707a5140a1012a5032a050105420945
  | 5, 3, 11 => 0x50001e160ca814140807851414100004c32a0504040440f501028202934280814100385d40a080803d28a0505040601850280a561007a81442080785940a080580c1ea0501028ea41502884101009a9b414080803d4040a0003c28a056482046105
  | 5, 3, 12 => 0x97008141007a82020030383d4041b0500c1ea00028201e14496808421007a81404e01004140a020848928a05051802019502808e0134a29b8040a07be559208080001ea0505040be1950280a1e0f4a282020030789146e0a108401ea050502c1f2c5
  | 5, 3, 13 => 0x280814234c28f414210803d40a020508c44a052e828201355a814100307a8156e080803d40b2f050401eab501084201750102842200828084e210803d40a0205040e4a1f01028201e501028200f122815c003078654040a1783c2ca05012a006295
  | 5, 3, 14 => 0x2808143a082814040a0189940a020806928a0236828202950280814440b282810100005d40a510508c20a02050842025501028460312280814430809156428051d41ea0a1080c1e1950135c421007a80814100383d40a5d0503c2ca05010283c165
  | 5, 3, 15 => 0x1028200f1528081400079e940a02050a428a02050001e9850102846100028158e080183d4040a000881ea020508c060754f808140009a80842081184140a02329c128a1007a50322450108446104a2814040a170414040a108580cab202820060f5
  | 5, 4, 0 => 0x2808140316a81414290b06540a0a0403d30a05050204610502828102207a8081421080b140a0a040c02ca050503c2ca750280820804a2a7c0a020518140a0a0804d4ea5105040000f50142c142308281410100383d614020503d30a020505406245
  | 5, 4, 1 => 0x10820200f4a28000a081103d0040a2704048a020503cd0165140284e1007a808142f100414bc023803d28a02050402668531084101007a80814000793d40abd0502c1ea05648202029505020060f122ad404210803d4040a0a84000a020505406075
  | 5, 4, 2 => 0x2809aa0307a80050270803d014210817c32ab21402820175028083a100baad404100784940a020b85928a050121c4610500020060f122009c01b0183d41408080001ea05648401e18505020060707a81414080a84140a023809528a05014c0200f5
  | 5, 4, 3 => 0x2974141012a814040a650414bc5d050401ea0501028213250102820061228154c0a0803d40a025400c26a05238284610500020060707a23842080803d404231784128a1b050401e1952b008140b07a814040a3485940a020504262a020520c1e245
  | 5, 4, 4 => 0x11b4141009a82846100c89143e02040401ea0501028529850f808200f4a2816680a07ae140a0a0805c30a0501028442950280815330829b8041007a5140a0a0836432a052e88c2094501028423607a815580a0585d5ac050400c1ea050400c1e185
  | 5, 4, 5 => 0x108420294a2974200007a514040a0800034a05051c01e19510820200f12280814211d04140ad70803d4ea050103c2c9450280814af07a828000b0786540a510504052a020500c5224502cd4141007a8081410078e14046d0503c2ca05050404c195
  | 5, 4, 6 => 0x1108200007a8141408080695921f040401ea21040400e0f55a808428307a814040a078f1404440800128a0501028203b501028060714a9b8140f0b065404210404052a05540dc060f5590a0141007a814040a098514040a108b820a0501074200f5
  | 5, 4, 7 => 0x368dc141007a81405390803d40a0a3a83c32a0556028160f502b24100f0b280a700a0003d40ae3040401ea5e010402e94501028200040281592080804d414210408c20a023803d282450280814109bacd8040a17841404210803c30a050504c2c195
  | 5, 4, 8 => 0x280814989d29741410078914040a084201ea02050403c24501028421020a814040a0183d40a0205040aea05012a01e14502808ca104a2814040a080fd400210408c208050502020805028dc200f4a2814040a2984140a0a0803c30a052e84244945
  | 5, 4, 9 => 0x102a3a10002814040307cf14dc020503d30a0294028200f537008142308281404200825140a020510c06a0501028ee10502808200f9da829721007865552080803c48a02051102024502874100307a8141476078655640a0803d26a02050002e165
  | 5, 4, 10 => 0x280814230b282810231784140a020809528a0501028269850297420294a2814040a1104d40a080183c32a050183d281952f008200f4a28147a1007a5140a020511406a0205110200750f808142308287c040a1103d40a0a0405c2ca050102040105
  | 5, 4, 11 => 0x102842030ba808421009a5140a020500c94b06010281e16501028421024a814040a2e04140a510503c2ca020501c560f5028082c064a282820290c89140a510504026a020502c1e685010280613122814040a2404141408080c048a0a0803d4e245
  | 5, 4, 12 => 0x2808144e01a814040a0817d614020503c2ca050102a7a105010401e943d287c14080803d40b050403c2ca02050001e165010843a1007a814040a0a8594dc0a040401ea5601074200f501028060709a808420807859404210785928a021082020135
  | 5, 4, 13 => 0x502088100028095003078915580a1082c1ea020500c1e525028401e1853aab0ac0a0583d4001f040401e80a10820202950102820691228146e0a1184140a0a0403c2ca050408c4010501028200f9f2814040a2803d40a280400c1ea020805d28245
  | 5, 4, 14 => 0x28084e2308280814210183d4ac020500c1eab205184200f505020002b07a8dc14100003d404a80181c1ea05050401e19501150140f0b288410100785940a102fa5032a001082020294028081403032814141007cfd40a020400c60a0a108401e185
  | 5, 4, 15 => 0x2cbc200f4a2808145a078914040a0183c24a6e01028202950280820724a2814043607a514041007a5048a050508c061952f008142308281414430806540a3d0508c20a02050401e8b5028081458082814040a41955400210803c308050100c1ef25
  | 5, 5, 0 => 0x28282a030ca8f414100003d53e050400c1ea05040400630501020200707a808200707a5140a5d0785928a0501028341650102842102aa81442080183d40a5d0804d28a0205080200050109c200007a87c040a080a54040a0785048a0596820200f5
  | 5, 5, 1 => 0x102846103d282842100b865592080803c48a050136c40105028085c104a280814100009540a0a0408020a0513820200f5010288c1007a81414102fbf54140f0b06448a020501c1e1450102842230b2828000307865414100986448a02108404a945
  | 5, 5, 2 => 0x2808154207a8090c0a0003d40a0a2704032a02050bc060f578008141007a814cc080803d4040a0002c2ea00028204010414028200fa0a81414080809540a020505900a02108401e525028081410a0297814080803d404230800128a02050002c065
  | 5, 5, 3 => 0x280814030f2828200f0c94940a0a4183c32a051b8282029502808141046a8284208078594041007848a4a0a108202013502808154407a8081421300414dc020505c2ca0205040014350102842102fa81410230825140a0a040580ca0501028e0175
  | 5, 5, 4 => 0x5084200f0ca9581410078654040a118bc2ca050102820d950280814750ba80042080785900a020810528a0010820201340282820060ca82810100b891410100003d28a050102888035014ac200007a8281010079e9404e01080c1ea052e828060f5
  | 5, 5, 5 => 0x8140f4c091414100017c32a020508c202455e828207107a80814220789150c21040401ea0501514200f5
  | 6, 0, 0 => 0x281010078914040a10984200f602808da0a0803d804e00d828200f600014040a0985940a02a3828200f66b014040a11841a8c0501028200f6001b8040a078594000501028e00f502829fc10078658000205000160f502808141007cb19760205084200f60102962100789180a020500c1e146
  | 6, 0, 1 => 0x280814230800d80a0205020060f602808140307a518000501028ec0f56b01414080803d80a0a040401e18602809500a0785996405010282029602809500a0804d9ac0205040000f602808200f4a06580a0205354200f602b24040a0803d8000501028ea0f55a814040a080a580a02050401f486
  | 6, 0, 2 => 0x102820000183d80a0205040001760280814150800d80a02050421a0f602aa06e0a0803d80a02050401efd602af4040a0803d8000501020060f500014040307a5140a0205054200f602808140b0785980a0205040161360280814232184180b3401028200f602808501007a518050305084200f6
  | 6, 0, 3 => 0x280842080803d80a02108401e9460280814104183d80aac01028201765a814040a0785980a020500c1e2460280814230806596a0501028201360001410100183d40a0282828200f602adc040a0183d80a0a04040060f602828200f0cc6580a02050401f16601028200f0b091800020504052245
  | 6, 0, 4 => 0x14040a2184140a0a040401e1960102842230803d80a0a0803d2819602808500a1184180a02050401f3c60102820000786596405010281e1665800814210803d80a020503c2cb8602c5c040a0803d80a0205040000f64f814041007a5180a020500c0e0f659014040a0804d9920205084200f6
  | 6, 0, 5 => 0x8f014040a0803d80a02380401e9460000814210805d40a2805020200f602974040a0803d800020503c2c2450000814000183d40002050402624500014040a0a80d4042805040000f6a4814040a0803d80aac01028200f602808141007a01800050803d28195028081410018a5800050102846035
  | 6, 0, 6 => 0x280814101486580a0205042960f602828200f0c89180a0205020203060280814211184180a02050401ea76000000a080183d0040a118bc200f602b24040a080799ac05010281e16601028214a0789180a02050401ef965901404270803d804a8050401e24600014040a270414000505020060f5
  | 6, 0, 7 => 0x4f81414080803d800050508c201950280814fe0803d80a0214028202960282842080803d80a0205040560f64f80814100003d8000205084200f500158040a0803d4040a0802c1e2460102842100003d80a02050401ef26a6014040a0803d80002050401e52500014040a4183d53e050102846106
  | 6, 0, 8 => 0x2c90040a0803d8dc0501028200f600014047007a5156a02050401e246000282000078655580205084200f60280814231784180a02051c01e94656158040a0803d8000510820200f502808142e0802d80002050401e125028081403078598040a22040000f600014040a018a540a020504006136
  | 6, 0, 9 => 0x2ac0041007a5180ac901020200f60280814440800193e05010282029602b24041007a51800052e828200f50280814200803d80a020503c2c196028081421080a580a02050402619602d34040a0803d804e005084200f65900814100789180a0254040060f60287c040a0803d80002050bc200f5
  | 6, 0, 10 => 0x280814080805d80a02050402e94602828200f0b06580005050405219500014040a0184d40005050202030500014141007a9d40a02050401f19602808500a0785980a0214028201360280814100785180a02118401e9460027c040a0003d40a02050404a0f60282810610803d800050102888105
  | 6, 0, 11 => 0x2ac0040a1184180a02050842013631014040a0803d80ac9010284610602b24040a1103da6c0501028200f60001404a80183d40a0a0817c1e1962f014040a0803d80a0228828200f602809500a0183d80005010402e94559014040a081059ac02050401e246000081410079a14040a080001e686
  | 6, 0, 12 => 0x6480814100003d8040a0800c1e2460280814100b89180a02080001e94600008da0a0803d40aac0102820696028081410079e980a02050401e9860280814101103d93e05010281e1664f814040a0804d80a0205020200f602808141007a5180a02050841e16602808140b0183d80b1001028200f6
  | 6, 0, 13 => 0x2ab0041007a5196a0501028060f602adc040a0803d8000564820200f500014140f0b0654000505040261950102846100003d80ab005020200f60280814100793d80a02050b8200f602b2414080803d8040a0800c0e0f600014040a0785140a0247028200f65800814100003d80005010401e945
  | 6, 0, 14 => 0x280814230800180a0a0802c1e19602b24040a080a580005050202017502809c01007a5180a02050400e0f60000814100005d56a05010282055601028200f0c89180a02050401e24659014040a0183d80aa8050401e1965e80814100003d80a5d010401e94602808141007c4980a0a0408c200f6
  | 6, 0, 15 => 0x814030383d40005010282a1050000842080803d56a0501084200f600008421007a514000528828200f50000814030789140a020803d28f260280814b10803d8040a10820200f600014040a07a6140428050401e24602b5c14100786580005010284610501028421007a518000501028440f5
  | 6, 1, 0 => 0x2809c00a118418040a108401e246590141410078659580205040000f60280814100b8598040a0803c485265a8141410078658000505020200f56b014040a0183d80a0a04040000f602ab0040a1184180b4e01028200f60280814230820180a026d828200f60280a700a0803d8000205040000f5
  | 6, 1, 1 => 0x28081410000a5800052e8401e94500014040a0806940ab0010281e16659014500a0803d80ac9010281e16602809c60a0803d804e005040000f602b24040a0804d80a5d050401e9466487c040a0803d8040a108400e0f602808141007d3d80aac05020200f64f80814100789180a025402820266
  | 6, 1, 2 => 0x2842080803d40a0205040be0f6028087a0a0803d80aac01028202966b01414100786580b34010281e166012a414100789180005010282080502809a00a0803d80a020508c1e16602808202507a518000a0803c322450280814100785980ae005020200f60000814211184140a021b828200f6
  | 6, 1, 3 => 0x280814000785980a02050400013602808101007a518001f01028200f5001b8040a0803d40a0a0800c1e1960280814231004180a0214028060f602809500a0805d80a02828281e1662f014041007a51800020508c5e1050000042080803d00005010282e1650282810101583d80a020500c1e196
  | 6, 1, 4 => 0x146e0a0803d40a0205084060f602cb4040a0803d80aac010281e16602ab0040a0804d80a0205042940f602809500a0803d800020511020005028090c0a0803d9640501028ea0f60280814102f8658040a108401e166000081421080a540a02050401617600014040a0785940a02050402c066
  | 6, 1, 5 => 0x280814660803d8000501028401050001404270803d56405010282017602808140f0b3e580a02700281e1660280814103883da6c05010284610602809ae0a0803d96002050401e2466480814100789180a0205040160f602808200f4a09196a0501028201760280814270803d93e0501028060f6
  | 6, 1, 6 => 0x1028200007a51800050108c2094500014040a0b01940ab005040160f600014040a08095400050500c1e19500178040a0803d4040a118401e2460280814081184180a020552c1e166000147a0a0803d40a020508c2094602c40040a1184180b5001028200f6028a014100786580a02050406c0f6
  | 6, 1, 7 => 0x12a014210803d9640501028200f602808141007ae180002050402e24500008200007a514040a0803c4916602828101007a5180002050401e7a50121814210803d80a020d828200f63101414080803d9ac0501028ec0f65a814040a0803d80002050841e1650102810100003d800020508420135
  | 6, 1, 8 => 0x8b8081410078918040a080001e24659008500a0803d8040a10840160f637014040a07859aa20501028200f60280814000583d8000505040be19502b807a0a0803d93e05050401e196028081423080919440501028060f60282842100786580a8e05020200f600014101007a5140a0263828200f6
  | 6, 1, 9 => 0x5600814100789180a020803c2c94600014040a170414000501040529450280814100185d80a02050401e1865a814040a4183d80aac01028160f60000814100383d40a02050202029602808141014a5180a0a040401e2460102820000383d80b5201028200f600014040a1b03d40002050401e245
  | 6, 1, 10 => 0x28081410148918000a04040000f502ac0040a0183d80a02700286c0f60138014100789180ac901028060f602ab014100583d800b501084200f55900814210803d80a02050401ec360001414081184163405050401e1965a80814210803d80a026d82846106000081423080016a60501028200f6
  | 6, 1, 11 => 0x14041009a5140005010282049502808500a0805d80a020503c2c9860280814230805980a0205074200f60280814080785980a020503c2c9460280814080804d80a0205054060f602808141009a5180a020508c060f602808141007b3d80a020510c200f60280814100b86580a0205040060f6
  | 6, 1, 12 => 0x2809c0100183d80a02050401f41600015580a0583d40a0a040401e166000141408080a540a02540401e9460134014100003d804a836828200f60102820000785980002050400029502808141007865800b214028200f500014041d0803d5ac0205084200f600014040f0b251400050102806175
  | 6, 1, 13 => 0x2808141012a518bc02050401e9464f814040a0805d80a0a118401e1960102842100183d80a020802c1e9460280814210805d8000501028060f502808140f0b09180a0205000060f60280814100989180a0214028200f602ac014100786580005050401e18502ab0041d0803d80ac9050401e196
  | 6, 1, 14 => 0x102842100786580a0254028461060000814000785940a0205084200f60000814100004d56a05010401e94602958040a0803d80a02050401e9360001414100b86540a02050405216600014040a1185940a02050401e52600014041012a5140a0a0803c32fd602ab0040a0183d8005e010401e945
  | 6, 1, 15 => 0x1414100786540aa805020200f6010a014210803d80a0a080001e1960280814230802d8000501380060f5012a014100003d80a0205110200f60280814100784980005050201e1650001414080804d56405010401e94600014040a3004140a0270028060f600014040a0817d53e0501028200f6
  | 6, 2, 0 => 0x2ab014100786580a0a04040160f60102820003883d8dc02050401e1660280814700803d800020803d2824502809520a0803d80a02050bc200f60102820000583d8040a0803c487a60280814031583d80a02050401f29602aec040a0803d8000205084060f5010281010078918040a0803d28246
  | 6, 2, 1 => 0x4f80814210803d96a0205040000f602b8014100786580a02540282029659014040a118419440501028200f60280814f50803d93e0501028000f60280814103a83d96a0528828200f66b014041007a5196a05010284610600014040a1485940a0205184200f602808141009859a340501028200f6
  | 6, 2, 2 => 0x2b24040a0805d80a0204040060f602808141007be980a020800c1e9465901414080803d80a02050401629602808141007c0580a02050401e6860280a060a0803d9640205040000f60102842100784996a0505020200f60280814103b03d800020d828200f502828200f0ca9d80a020803d28c36
  | 6, 2, 3 => 0x814230809140a020803d28cf602b1c14080803d8000a108401e195
  | 7, 0, 0 => 0x1414080803d4000205040000f500014040a1184140a02050401e24600014041007a5140a0205020200f602808141007a518000205084200f502809c00a0803d80aac01028200f600014040a0803d40a0205040000f600014040a0805d40a020508c200f602ac0040a0803d80ac901028200f6
  | 7, 0, 1 => 0x4f814040a0803d80a0205084200f600014040a0183d40a0214028200f60280814100786580a0205040060f66b014040a0803d80002050401e24559014040a0803d96a0501028200f60280814100583d80a0254028200f600014040a0785940005010282013502808141007859800050102820295
  | 7, 0, 2 => 0x5050401e195
  | 8, 0, 0 => 0x501028200f5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 58
  | 8 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x98300110300fff00260cc098307be0fe098307a63c00
  | 0, 1 => 0x54ae611f31f448e01933e09833037cf1fd8fc0360f00
  | 0, 2 => 0xab519d9c321dcbe799f3e1502e00833ffff3c8663cde
  | 0, 3 => 0xff300150b98d83c7940b18dfb0022c40707c07c9f0ff
  | 0, 4 => 0xdf3c0152b9874efe0003ffdcff7a60cdedf300370f1e
  | 0, 5 => 0xdcf00372fd8502e6150b80983000033ff542c63e0c00
  | 0, 6 => 0xd83f0262c9e2703ff60f00bbf0841f3e0448c6140b00
  | 0, 7 => 0x70ef82e3ce0d83e019f32123c38772f98542c00030de
  | 0, 8 => 0xd83f037cf01d83e0373f98d83f0360f0054ae0152b00
  | 0, 9 => 0x67ccff73fdeb8f3f942b988810008d061a8118370fde
  | 0, 10 => 0x77efffe3c0054ac63fcc00d83c000031ff83c0260c00
  | 0, 11 => 0x57ee7fffce0f8ff8372f98d8f00260cded8ff7b60f1e
  | 0, 12 => 0xf830037cc1efcfffa6fcdf9f3307fff00d8300363fde
  | 0, 13 => 0xdc3c63fff21dff003e0c1fdcb0015cb1f50ae619c3ff
  | 0, 14 => 0xdcbf7a63c9898f30370c00ffff85d2bf8983002e3cfe
  | 0, 15 => 0xd8300140b00d83e799f3ff54ac00000de98306373f00
  | 1, 0 => 0xdc3c7b7fcdeb830fb7cce098f07a63c0047cf048c021
  | 1, 1 => 0x67037b63fde702f8260c00470c7c830ff440f780001e
  | 1, 2 => 0x98fc849f07f74aee0830e007cffc0c001df30001f0ff
  | 1, 3 => 0xfff37a60cc0d8fc009f0e198b2622d4479830791c301
  | 1, 4 => 0x7007fe3fe0230ffc8331f60ccfbffc1e502e009f03f
  | 1, 5 => 0xb8f37b73f1e670d9fe3ffe204ffc8c021df3fff7ffdf
  | 1, 6 => 0xf83ff99c3e1fffc7f70fd8df3c7bfffe098fffff2ff8
  | 1, 7 => 0x57ee6153b9ef8ff8152bdeff3f83e0fc09ff00180320
  | 1, 8 => 0xdcbe63e0f20674d87ffc2100c302e3c00d83e0360fe0
  | 1, 9 => 0x20c00263cff54afe3ffc0098f07b63f80ff3fff7ffdf
  | 1, 10 => 0xdffc7ffff98dc3c619c301fff30263cdf000f7f7ff1f
  | 1, 11 => 0x98f37952b1854ef619c300dfff7d1039857ae7f73f18
  | 1, 12 => 0xf7be0f8023409fe0fe0df3f7e63cfe98f27b7ef9f
  | 1, 13 => 0x23019d9c321ffb0019c33f07c07c0039f57ec7d1c301
  | 1, 14 => 0xfff380003ffdf3c619c320dcfe78800e0dcff63f3c00
  | 1, 15 => 0x54ac627fcdf00c07b73fc0ab119c030006700001f01f
  | 2, 0 => 0x98f303fff20ff3cfdd3b98dfbe609c021000c8763c00
  | 2, 1 => 0xb8f3fbffc0098b36150b18dff003fff01f87f8262c00
  | 2, 2 => 0xf83ffc003e0ab501fffc60000ff8000e054ee63f3ffe
  | 2, 3 => 0x98b37bffcc0dcbe6140b98dcf003ffc1f07c003ffc01
  | 2, 4 => 0x98f3781c3ff20c383e3cde542e0142b80542e6152b9f
  | 2, 5 => 0xf8ff83ffc20ff3c7c1c001df3c7c800202041837fc00
  | 2, 6 => 0xab5183fffdef83f83fcfe1d83f009f03f57ae677cf1f
  | 2, 7 => 0x7807c803ffdc3c608002020c38110300df3c7fe0cc0
  | 2, 8 => 0xf83e03ffff8df3c6263cd850ae02e3cfe00007ea1466
  | 2, 9 => 0x3401ffffffffbfffffffe77aee552bfffffffc00067
  | 2, 10 => 0xfffe7ff2f98ffff7ff2c00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1dc05000000ffc05388feb1dfb7b88febfffffc77014
  | 0, 1 => 0x14aa607701400000000000003b2bfffff1dc05388feb
  | 0, 2 => 0xeb559f881211dfb7b88121002a2000febffc4d477ede
  | 0, 3 => 0xffc05052a98fffffc52a98ffc053ad5671dc05077014
  | 0, 4 => 0xfffffc52a9814aa6000feb1dfb7877edeffc05077ede
  | 0, 5 => 0x1dc05052eda14aa6052a98003b2800feb14aa6388000
  | 0, 6 => 0xe23fac77ede1dc05388febffc4d477fff14804000a88
  | 0, 7 => 0x2a2077014e23faf88121e2048477a9c14aa6000eca
  | 0, 8 => 0xe23fafff135003b2877a9c003b2bfffff14aa6052a98
  | 0, 9 => 0xffc4d477edefffffc52a98e2158f88121e2158c77ede
  | 0, 10 => 0x1dea73ff01414aa63ff014003b2800febe23fac77ede
  | 0, 11 => 0x1dea73ff014e23fac52edaffc05077ede1dfb7877ede
  | 0, 12 => 0xffc053ffede1dfb7bfffff003b2bfffffe2000077ede
  | 0, 13 => 0x1dea73ff135ffc053880001dc05077a9c14aa6388feb
  | 0, 14 => 0x1dfb7877a9c1dfb7877014ffc4d452a9800000077ede
  | 0, 15 => 0xffc05000a881dfb7b88feb14804000eca1dea7077014
  | 1, 0 => 0xffffffffede1dfb7bff0141dfb7877edee2048788121
  | 1, 1 => 0xe23b2bfffff002a2077014e23fac00000003b2800eca
  | 1, 2 => 0x1dc4d47701414aa60000001dffff88121ffc05077014
  | 1, 3 => 0xfffb7877edee23fac000001dea73ad5671dfb7b88121
  | 1, 4 => 0x1dc05388febe23fac00febffc4d7ffede002a2077014
  | 1, 5 => 0x1dfb7877edee2158ffffff003faf88121fffffffffff
  | 1, 6 => 0xffffff88121fffffc52edafffffffffff1dffffdaffb
  | 1, 7 => 0x1dea7077a9cfffffc52edaffffff88feb1dc05388121
  | 1, 8 => 0xf6bfef88febe20487ff13500000077014002a2388feb
  | 1, 9 => 0x77fff14aa63ff0141dfb7877a9cfffffc77ede
  | 1, 10 => 0xffffffffa9cf6bfef88121ffc05077ede003faffffff
  | 1, 11 => 0x1dfb7852a9814aa6388000fffffc00a881dea7077a9c
  | 1, 12 => 0x3b2b88febeb449788febfffffc77ede1dfb7bfffff
  | 1, 13 => 0xe2158f88121ffc053881211dc05000feb1dea7388121
  | 1, 14 => 0xffc05000febffea73881211dfb78000001dfb7bff014
  | 1, 15 => 0x14aa6077ede1dc05077edeeb559c00000e2000077014
  | 2, 0 => 0x1dc053ff135fffffc52a98ffea738812100048477014
  | 2, 1 => 0x1dfb7bff01414bb6852a98ffc053ff135e23fac77014
  | 2, 2 => 0xe23fac00febeb559fff014003fac0000014aa63fffff
  | 2, 3 => 0x1dfb7bffede14aa6000a881dc053ff0141dc053ff014
  | 2, 4 => 0x1dfb7800feb000003ffede002a2000a8814aa6052a98
  | 2, 5 => 0xe23fafff014fffffc00000ffffff88121000003ff014
  | 2, 6 => 0xeb559fffedee23faf88feb003b2bff13514aa63fffff
  | 2, 7 => 0x1dc05000feb14bb680000000000000000ffffff88eca
  | 2, 8 => 0xe22a23ffffffffffc77ede14aa6077ede000003ad567
  | 2, 9 => 0x94013fffffffffffffffff6aee452ffbfffffc00563
  | 2, 10 => 0xffffffdaa98ffffffda010
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 340 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 340 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 340 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 340 then wireAt i else 0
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
  | 3 => 5
  | 4 => 58
  | 5 => 232
  | 6 => 134
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xcd06ca599eae828a8557acd245d439de2cfd450c
  | 4, 0 => 0xfd1d9ab0fad5c5fbf69873ecf0204db0ef5d8523ea366b06ea15312ce788c12fe2341941e06bdfa5d9ea524cd6869051d0c2cc9cc0be20d9bdba6318b7fa8e65b768dd1db0704d5aaf907838af0e2230a7ae679ca0c73a519b1e631d92680f5e8ed772ca8dbed0cd8815ebea85d04807837a87437fcfbfd077a77c74732fc03f73285d816c013e1b6b22d0d2652646836467c07a6197a3825da9aa5e5b127cbe5374f1bc533a17d952b7c1d14a68aae245604c3b3b1ffcb939e0ccff2dac92ce2b0e271923795f7121e4176921c927011a10c37716d95fe01450eec411575dc20b82ce5305414323
  | 5, 0 => 0x42c7317f3ffb203e3f640b0b3f47ba243dbbed3b3bf15aa33b27f24537aea2ef37481c123513018233388869319eabda312f14c2304042112ec79f5c2da2906d2c183f882c0e991a2b48ecf92a75842029590b15290cc5f127e83fc427b4859b273501e126b5479225c4897d251a9bf7249b183d2487661923b6ef71225131142149d6591f2e8eac1f16380d1cb90b841ad256f2158a8960156a6feb15524af514e17f6b14ac1c17144dd237142c985d137692ce12b861510f99d7b00df3a9c50df10bbf0c3ac9150b20eec708beeedb08b8020508417fda069d02690660b5d705cd3a89041914c603bef123033350e5027c6fe10249e171004cc024002fa81d
  | 5, 1 => 0x9216d4e691120c74905592198c96a2708c91c7df8c4efcb68baf0ab38b1dffbb887f5fa983be4527836dfe32810ccc037f26f0c77ea593707ddddbc87bdf601878ff333e762d858e6f02c2726e04627f6d9268866d0202236ad88ac66a68187f6a476c1e6a47435b6808ddca6519ecaa61e025925e2c17045da972625da950305d7e29c35b68de395b0f668c5abf057659f9989f5928d05d58f06f4458976d755879ed195689a82f55cfe0745493a5435452f5d653b759ff5193853b50be14224faf070a4f8e5b594f6731104f383b0c4c8ec1674ac220864aa0e6ac4a50859649d0c17c47b69bf2476d8a0246e1d05c45b9be5a441fe1cb4348ab95433f0970
  | 5, 2 => 0xccb50bf0cc3f0898cb6d62aec96dc0b2c7ce52e1c77fa148c5fad0b5c455e448c2e94eaec27f15ccc2235902c1e36d3bc062ab25be43f6ccbe191f31bae0a907b9cddc46b9aca26cb7d155a5b7bdc209b6ddcab8b5ddc64fb50c1998b49b635db260dc62b0b0bd70aeca8e68ad6212fead147481aa66aabba9e72701a9862d0aa9613d9ca912afb1a8f73ed3a86e819ea7c2b467a7ae679ca6a6e5f5a6084db3a53c8c18a46ad70ea45dd7f7a40cfc51a23928b79fa1fb179f9f0bf49f79acb89f5872de9f4b97519e6d2a8d9d4727709b0162029ad1dd01982546579804701597c996329747402a970c960a94584f0a93bfb64b939e7c719389e1b0922f5a4b
  | 5, 3 => 0xfe60640dfd16f1a9fc90d8dffc8a0cbefc410d16fac38aecf9e8dfe5f6a9631df5f8dfbcf4423d1cf3f1f627f2c4d105efcc2296efb42743ec1085feead5880ae8d55616e7a5e338e556b8aae4e47c28e36a1844e2bccf06e267c78ae05b7550dfcddde6df0647dfdd712a96dc94bc9bd9258961d6e5a386d4268c8ad3bb75bfd3229a7cd26f8900d24e4f26d19b1611cfd77baccf8097e0cf5f5e06cd02aab6
  | 6, 0 => 0x70682c956f841bfa6f367d346d6ab4c46d5a53076bf2120f6b6a73f669f37477656abff2648bc13a6432baff6029e0ea5c2e13b05b4f406c5ab570fb55cfe0745193853b4c6898454bb75dea4928573948d4e29647f675d247bdfd5c445b2846441fe1cb433f09703b1e5a1b3772dc31361fedb534b0cb8f34a74b003414ebf1329985ba3216e1eb319eabda2fe39c9c2ea0c3182ca7a2c42c3561912b00d0ed24daf21d2200a8ef21c99be521a8620b202fbf561f16380d1e50a10f199f3940162a946a14e17f6b0d59fc0a0c7dbc4a0c43f69f0ad3a9d80a8a4f0e0a03e2b509e2bbbd08417fda079b5dee05cda1ae03732ac503254368004cc024002ac174
  | 6, 1 => 0xf0c47005ed2257f0ecd1f6daec5232c0eba9b53be8ed5650e5c07ab4e4063d6fe2fca8e6e00db7c6dc94bc9bdc6c9a6ddb979d40d9c98d56d8f0e129d850eaa1d4201d1ed3430328cbda7c59ca5afc2cc9b67325c459b9f3c2e94eaeb98e8086b762f0afb6ae09a1b693e446b53566ecaf59c7e4ab95585aa84eabcda44cd631a2ce31689f4e83cf9eb86ca49befcb29992ad461989ce8d79546424993cd9f94922f5a4b90b3b74b8ff455568fd54a878f9570a78c461a4b894af97987d829ee87cc21bc863508a884e938ce83be452782dce69480731e487f482aa17f26f0c77f162ddf7cfbddfb7b72526d770f4e3f75ff193a74cfc06a73571db571e0cf4a
  | 6, 2 => 0xffae031bfa7f0faaf93b8d1bf6a9631df414f67ff1e8a254
  | 7, 0 => 0xb762f0af8fd54a8734b0cb8f21a8620b202fbf56
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x304c0200000000e100000000610000000c4100000000a10000000c01000000084100000000210000210c020000300062000000040100001008420000048c0200003000a2000030002200000000000000210c4200003108420000210402000034040200003008020000300402008434040300
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x310400
  | 4, 0 => 0x42905415252208521084211072204401cc429484
  | 4, 1 => 0xae22065291a560c8522ca52950420024
  | 5, 0 => 0x91cf39ce503b2b5a425163e7239e277962f3c0ef
  | 5, 1 => 0xa461178e08644e7a109581ce799c4cad4eca9ce5
  | 5, 2 => 0x7c24c9c6338c4ef8c4eca1e897ca4c830f139c87
  | 5, 3 => 0x3b2853caa57c5913d0ef39cf1b4cf39be11544f2
  | 5, 4 => 0x89e07246717c993840b189095895f0841f19cde7
  | 5, 5 => 0xa1c6f89c873c647634f3a50ef3bd8c8d5879b2b4
  | 5, 6 => 0x3858f3ce958b2076423289d87ab8f2a420c8c62c
  | 5, 7 => 0x39cf061667
  | 6, 0 => 0x89ce739cefa9ce739ea739ce739e0739e2779cf2
  | 6, 1 => 0x8b28739ce739ce7a4a873d4f3631f339ce799e67
  | 6, 2 => 0x39e9139def39ce739cf039e3191ce739cf23c211
  | 6, 3 => 0x3c99091ce7844e73b0ec39e74a9ce73d4f539df3
  | 6, 4 => 0xe739cf4
  | 7, 0 => 0x739ce7
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_30 roots_30 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 9 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 0 = true)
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
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_160 : ∀ i, 160 ≤ i → i < 176 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_176 : ∀ i, 176 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 208 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_208 : ∀ i, 208 ≤ i → i < 224 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_224 : ∀ i, 224 ≤ i → i < 240 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_240 : ∀ i, 240 ≤ i → i < 256 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_256 : ∀ i, 256 ≤ i → i < 272 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_272 : ∀ i, 272 ≤ i → i < 288 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_288 : ∀ i, 288 ≤ i → i < 304 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_304 : ∀ i, 304 ≤ i → i < 320 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_320 : ∀ i, 320 ≤ i → i < 336 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_336 : ∀ i, 336 ≤ i → i < 352 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_352 : ∀ i, 352 ≤ i → i < 368 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_368 : ∀ i, 368 ≤ i → i < 384 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_384 : ∀ i, 384 ≤ i → i < 400 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_400 : ∀ i, 400 ≤ i → i < 411 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 400 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 411 → Z 4 i = true := (range_split (range_split (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split z4_48 (range_split z4_64 z4_80))) (range_split (range_split z4_96 (range_split z4_112 z4_128)) (range_split (range_split z4_144 z4_160) (range_split z4_176 z4_192)))) (range_split (range_split (range_split z4_208 (range_split z4_224 z4_240)) (range_split z4_256 (range_split z4_272 z4_288))) (range_split (range_split z4_304 (range_split z4_320 z4_336)) (range_split (range_split z4_352 z4_368) (range_split z4_384 z4_400)))))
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
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_784 : ∀ i, 784 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_896 : ∀ i, 896 ≤ i → i < 912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_912 : ∀ i, 912 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_928 : ∀ i, 928 ≤ i → i < 944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_944 : ∀ i, 944 ≤ i → i < 960 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_960 : ∀ i, 960 ≤ i → i < 976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_976 : ∀ i, 976 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_992 : ∀ i, 992 ≤ i → i < 1008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1360 : ∀ i, 1360 ≤ i → i < 1367 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 1360 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1367 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 (range_split z5_256 z5_272)) (range_split z5_288 (range_split z5_304 z5_320))))) (range_split (range_split (range_split (range_split z5_336 z5_352) (range_split z5_368 (range_split z5_384 z5_400))) (range_split (range_split z5_416 (range_split z5_432 z5_448)) (range_split z5_464 (range_split z5_480 z5_496)))) (range_split (range_split (range_split z5_512 z5_528) (range_split z5_544 (range_split z5_560 z5_576))) (range_split (range_split z5_592 (range_split z5_608 z5_624)) (range_split z5_640 (range_split z5_656 z5_672)))))) (range_split (range_split (range_split (range_split (range_split z5_688 z5_704) (range_split z5_720 (range_split z5_736 z5_752))) (range_split (range_split z5_768 z5_784) (range_split z5_800 (range_split z5_816 z5_832)))) (range_split (range_split (range_split z5_848 z5_864) (range_split z5_880 (range_split z5_896 z5_912))) (range_split (range_split z5_928 (range_split z5_944 z5_960)) (range_split z5_976 (range_split z5_992 z5_1008))))) (range_split (range_split (range_split (range_split z5_1024 z5_1040) (range_split z5_1056 (range_split z5_1072 z5_1088))) (range_split (range_split z5_1104 (range_split z5_1120 z5_1136)) (range_split z5_1152 (range_split z5_1168 z5_1184)))) (range_split (range_split (range_split z5_1200 z5_1216) (range_split z5_1232 (range_split z5_1248 z5_1264))) (range_split (range_split z5_1280 (range_split z5_1296 z5_1312)) (range_split z5_1328 (range_split z5_1344 z5_1360)))))))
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
private theorem z6_560 : ∀ i, 560 ≤ i → i < 564 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 560 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 564 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272))))) (range_split (range_split (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416)))) (range_split (range_split (range_split z6_432 z6_448) (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 (range_split z6_544 z6_560))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 33 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 33 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 9 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 9 := S_31.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(0, 32), (2, 34), (3, 35), (4, 12), (4, 36), (6, 14), (6, 38), (7, 15), (7, 39), (8, 12), (8, 40), (10, 14), (11, 15), (13, 12), (13, 15), (46, 14), (47, 15), (33, 32), (33, 35), (42, 34), (43, 35), (37, 36), (37, 39), (46, 38), (47, 39), (41, 40), (42, 40), (45, 44), (46, 44)]
def r1sG : List Nat := [0, 2, 3, 4, 4, 6, 6, 7, 7, 8, 8, 10, 11, 13, 13, 46, 47, 33, 33, 42, 43, 37, 37, 46, 47, 41, 42, 45, 46]
def r2sG : List Nat := [32, 34, 35, 12, 36, 14, 38, 15, 39, 12, 40, 14, 15, 12, 15, 14, 15, 32, 35, 34, 35, 36, 39, 38, 39, 40, 40, 44, 44]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [51879700602912]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 87
  | 5 => 455
  | 6 => 304
  | 7 => 25
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb90361afb7d5ac81b6f290e8b542e4c8ae85463eae808b69ad51fe5da975bcaba92825c9a6b455ffa54fc5d1a41c4799a336aa00a1d0df12a08de9329f1bc25c9dcf19729744ec3a8e3dbbfb8ddb9c658dcb24578c4d26ea8bc98e2f8aee8b08892d3f60891920eb85daecd485c2f9b284f5e033808187ba7e6d9a3b7e6bb2fb7a69ed5b784750bc766b61af75cec1966f56111069c5e28368c725b266197f7964cd5df85d13087f570e1bb14b9115f748a610274439cf4040a3d79b39addc683490ef5433ca4c0a33c591353162e7d522d9076d1dad9bad1d2939e01c8bd9461527015412fd8c1912f652bc0b09e6be07dffda203b2a0070137ec7d00392fac
  | 4, 1 => 0xffda7e52ffb0da67f959f1a7f926ad2ff743abf9f5ca1401f12474a3ee54a8a7e6c44f32e6476ed5e1b17fb8df8670ecd5de608ed5425caacdeb15f3cbf2de12cb039655c9e95053c82fefd5c555c8d0c45c6e06bef4c974bddfe635
  | 5, 0 => 0x20d1a84e20d11029205ddc191fd2eb7d1fa3dbd71e8492181d5dd4131d26cede1ceb99361c8bd9461c896e441c8009fc1c2e0acd1bce423c1b57ddef19fcdcbd19639fb6195bcfec18874a9717468ce11732911e172f4eda1720678216d9959c16cf8eec16911137165fe77315aa106a14efec4d14d2ad6c14c9119e13f7efef13aecb9c12b00ecb1266fbbe1265ac1711fb318c104af8110f8615460f6bdd990f421ec80f1b44190e6d20c80e150ee20e10540d0b09e6be0afb942c0a350da9098d5987096dfb20091e23a408fee58c08f748f508ba44bd05972c6204eafea8043b0ad204048be203b2a00702c8dcf801ca2027019b27ca01810d1a001db1d6
  | 5, 1 => 0x46ec2128465417d6461e5b9b45d0645245722de14557fea744363c404360c3c242ec287840e0f7a040c31e404050c54d402c4d463fb669f93fb3f4ee3f8f8f4a3ed12ca53e56a89b3ceccf3f3cdf32003c16750c3ba04c273832562c37c021833753c199371b671f371896cc36e4258f36dcd79e369ef222365504c835a2d59335385a85353124fa3520165435117fd6343184ea30b0a52a3089ca7b305541b32f6984462f0e2d4d2de775952c77e3812c5d8a0f2b76fb012b1ca9b72a935ef928fe883828bc1549282fbf5827f4c1bd260ba99e25cff82f25b0f9f0257867b5250d39c024e59174242b9132230353b722f2dac02278a65f21cebffc2111239f
  | 5, 2 => 0x6c9e82b66c6afc2e6b6f1a7c6b6a5fa76b3fdad06ae0a6816ad909ea6985b771693590696927584f6799f1a5677316f6665f90e96651548f639e2a3d638b56366351d3b361061bd7601f379e5f40a30b5f077b285e81c4ba5e495eb15d77bd705ce9e2115cc307625c6f85395c05969a5c00a3b75b53af815ab8edb05a22a02159ba30df58b675d358771c2f5819d31857f2f869573bf7735559dca5555082df550f55b054a88dc6542ec07853b9bacc5309da0c51f22ec951a578eb50d2274a4ee66cbe4e7e3d654cfa1b324bf578e04aa0734b49feaaf549b63bc4497655b048dd25c248bdf19b48a6102748a3a525487798df487265d748383e57482e85d2
  | 5, 3 => 0x94b5efb1944afc0c93df078392c834cc916ddb2e9118fa678eda1d388d814a6b8d7e08278a02240288fec81888b5b50b87ed6a9387b1b92486d3249185d467c083e7d18183bec334839a3260837357b18258d84e814a4d797f9836f87f83cc657f1efbe57ee61ab77ec27f947eb1d6fd7e6d9a3b7e566a9d7dce8f207d3d64517c5c965c7c1ba1ea7bde9db27ab7dfad79aaad7779284dd678b5aef677e4f115777463767743238276db1d40766b61af75ed35ed75d782a174ee791c74b2041f748c9cb8747a731c7344437f72dc6d15728d54bd71f1c94e7168181e70cbfd1770695b4d70233bc16ff0b37f6e4a127d6e2337ce6e059f626e01e3476d20bcd1
  | 5, 4 => 0xbca2d123bb7c3134ba06950bb9af7d0fb99cb93cb95abca0b8eabf53b84216c2b7b9d363b70a2e66b51efc35b4d30745b28ca0fbb1ef0574b04aff0fafdefac2af63e34daee05ab2ae1ecfc7adb01f10ad91504dad675019ad4f935bacf24c17abf819f3abf649b5ab8713d2ab8006afab603923aaa492c5aa5426ccaa3fc014aa37c832a9d2c0eaa9c6b6bda9878728a94f847aa9430b93a93ff9d9a93b3f04a8446f49a839c7cca6ff5e77a6d883c8a6a3fb00a674ab1fa3b79b2ca0d396fa9f6969039e9b53f69e34b7ff9dfeeca99c1eb17c9bd617039b820baa9acc99b59aa115e79a1fd643993da50c974fea27972f58b396a168f49585933c954fc74a
  | 5, 5 => 0xe14790c3e1314232e10a6783e0ed3e26e0e3001de0d5debbe0a44089dfc2dbabdee15d4bddfd62dfdc4b5ad4db4c9e03d98186fad975ad84d82c6218d691e2cfd6509537d6413f02d62f346ed513e562d4cad255d4bd312dd33f39a5d3199558d2f2baa9d0ddbf4ecfe76057cfc742cccfa0681dceeeaa82cd738b9eccab41bdcc6a28b0cba47c9ecb17515ecafc25d8c9bad90bc971c5fec87499ccc7b32e26c7afebe2c71cc743c54f354fc51e9ac5c4682080c42f68a4c41a24a7c39af751c330abd3c314e941c2fa7688c2e798c6c2c6cc47c2c07ae9c24e8264c20ccc05c2065e6cc107a19bbef4c974bef25e72be8e4a66bda43566bd7dd406bd2303ea
  | 5, 6 => 0xfe3d76a9fe007271fcb7bee2fc23210dfbe009cdfb95fc7bfa6b8e02fa15a588f95958b3f926ad2ff924422df88a8d4af8719c36f86ce161f84ac187f84606b2f81b81dbf7c1af1af6f39cd5f6d4b4def697b0a6f3e160caf33b37f4f336fe24f2e6fb38f0e230ccf079d148ef9ccd54ef8be86aede1c2e2ed37a055ec20e92fec1c4a16eb440563eb40c924eb185a3deb1517f9eadb5605ead47a38eab9b482ea7a3f2aea53647bea0eb661e9932b91e8e13da5e8bd0804e7b08ef1e79933d4e79494bbe69f2c6ee695d7eae64cc4dde623729be620cbece5f16166e5b8f78de5921cdee56ab578e504f634e49a1c49e43552a9e36912a6e2b9b57be186cacc
  | 5, 7 => 0xffc0b616ffb0da67ff2f3ac0ff086011fed98dd8fed4d303feafb294
  | 6, 0 => 0x2d532f8b2c4a52472b6daaad2ac37c4c2a8e380129ce8d8628fe883828b930c127ff330126cd203e2512194c23f7e92423941d5b2277616a21de4b0821c360111facb8561f7033c91e8492181db20a241d9448981be856001acc804819fcdcbd19e066be17fa5bd4176629e416bb06c914bc681a14abc546140214ae12ef853512a2c9fe1255020712388476117b9b0a114bc4d2112d08c50ffda3820f49110e0e7023560e5476780e2d9bc90cda648a0c3ad85c0c13fdad0bde243f0acd1ce409e86dfb09c790d6097b22780969ab9a08e11f6c08ba44bd06a6168f06619de20641460f0628cfec05427a1e053fdb7b0514ee4f039291780352024a015a2b61
  | 6, 1 => 0x66782f3e6651548f662cdfd1661ccbc764007141607d672f60568c805f8491825f507eba5e850c2e5e2afcce5d77bd705b9782435ac8c95f58b675d358329c11578aea25573077e9542ec078532edde450d3c3544f45f8dd4f36a8fa4e33f8694cfa1b324b3c64e74986315f497af4c9497655b04970cc8e487798df482e85d24617139e461007fa45e89c5645dc8d8145812a0a4313032742ec287842c4c11240f974af40c31e403f42ac8c3c6da0a33c08d0233bb9ee623b28c1d23adc66a73aad941437639d4836b08dcd3654b14c3645a90035ad773a34c0d0303499f581348c761633ec86d532320ccf30d6ffe2302f8ce22fddb75e2fb6dcaf2ece6e81
  | 6, 2 => 0x9292661f926b8b70915af28d90824f63907824a98f6d2d8d8f21860d8eb098a68e7b60388bed52b38a2872cb89bd03a787ed6a9387659d58870a39e186e3004086a4ad4985a5f078855cdd6b81859ccc801a80117ffebd7f7fce01437f3856a27e6d9a3b7e6b2f397e0b153e7df175d97dd7502b7cf4cfdc7cb1d1a97c8fff5c7c1ba1ea7bde9db27b34c34d7b0c15be7ad601e679ab391c79284dd67649e007762305587620d9db7617f7197436c2fc735d5bff7337818971f6c46271ba3d06719924807167d63b6dfce96c6d13ab906ce020e06bf371d96b6f1a7c6b6a5fa76b4aab856affe4996ad909ea699866c66975341167cd6ed167243b1366e558d1
  | 6, 3 => 0xd2ad1fe8d243fd19d1e22b2cd08351f3cfe76057cfd813ffcf99e309cf73437fcef53eedcde7f0d8cc452e46cc1e5397cb17515ecaa52767c970225dc94947aec90b51ddc8e4772ec8331584c1d923f7c13068fdc066cd23bfbf85dbbeb3f465bdcaf761bc9aaea5bb9bf1d4ba2ed696b9fbbf80b9942c85b98a0a69b7e37ecfb751b9acb726b397b6c1e317b656a56fb610816db4931f91b37fd439b2b3e83fb0b497b9b0165ac6ac515e29ab087c5aaa5426cca835d8cba8076183a7be4e76a7a8cba9a426fadaa3ae2370a37fac28a2db35a4a2328642a145a79a9dfb7ec59db35b619d0893a99bc5e50598fa57c19812195e958f6af294d83cf5934b6f31
  | 6, 4 => 0xff34a24cfd811e5cfd31b98dfae6c8c2fa8c0fccfa629f43fa30de8bf9f16996f8ccb0aaf8a5d5fbf71d06d6f697b0a6f5a92930f4241e2af3fd437bf365579cf34f8eabf1ebed43efb05c7bec224d2aeaf55d81ea4fba2ae9475e4de8457dafe7827e65e68341e4e645f105e4de95fbe48d6bdfe4669130e36264dde1e8a0f2e1daaf64e1ccd6d3e14790c3df139509deaec489ddfd62dfdd60eb97dcbcbfbbdbed0874da976febda8bdfaeda270f2ed975ad84d8bda17ad3ae3228d37ae575
  | 7, 0 => 0xe9475e4dddfd62dfd975ad84d37ae575cec1e1d5cb56f506c859f033c8331584bcaa8a54b610816da7be4e76a2db35a4983672418151f4be7f3856a27bde9db26bca2ef067219c70578aea253f42ac8c3c6da0a33c08d0233b576e79058fe46505616d1d
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfc000000f000aaaa0000aaaaff000000ff00cccc0000c0c0ffff00000000ff000000f000cccc0000cccc555500005050
  | 0, 1 => 0xffff0000f000ff0000000000aaaa0000a000cccc0000cc00fccc0000f000cc000000cc0000ff00000fffeeee0000ecec
  | 0, 2 => 0xaaaa0000aaa0eeee0000aaaaffff0000cccccccc0000000003ff00000fffeeee0000eaeacc880000cc8800000000ffff
  | 0, 3 => 0xcc0000000000aaaa0000afafcccc0000c8c8fe000000f000cccc0000cfcf555500005555eeee0000eeee333300003333
  | 0, 4 => 0xcc880000c888ffcc0000f0c0f0f00000f0f000ff0000ff00cccc00008888eeaa0000eaaaaaaa0000a0a0000000000fff
  | 0, 5 => 0xff00000000ffeeaa0000eeaaeeee0000e0e0f0000000f000222200002222ffcc0000fccccc000000c000ff000000fa00
  | 0, 6 => 0x111100001111cc330000cc33aaaa0000aa0000ff0000ffffaaaa0000a8a8cccc0000ccc0333300003f3fcccc0000c000
  | 0, 7 => 0xffff0000f0f000ff000000ffcccc0000333333cc000033ccff000000fc00fc000000fc0033330000303033330000cccc
  | 0, 8 => 0x555500005500ffff0000eeeeeeee00000000aaaa0000eeee0f0f00000f0fff330000ff00ffcc0000ffcc33ff000033ff
  | 0, 9 => 0xf0f00000f000f0ff0000f0f0ffcc0000ccccfe000000fe00f0f30000f0f3cccc0000cc88fcfc0000fcfc000000000f0f
  | 0, 10 => 0xf0a00000f0a0ffff0000fafaffff0000f0ff3333000033ffaaaa00002222cc8800008888fcfc0000f0f0f0ff0000f0ff
  | 0, 11 => 0xfff00000f0f0ffff0000fff000000000f0f0ffaa0000ffaaee000000ee00fefe0000f0f0f0fc0000f0fcffff0000ff00
  | 0, 12 => 0xcccc0000ffff00000000ccccff000000ffffff000000ff0feeee0000ee00f3f30000f0f0337700003377fffc0000f0f0
  | 0, 13 => 0xf0f00000f00aaee0000aaee000000003333f0300000f030115500001155eeee0000eeaa33330000ffffccdd0000ccdd
  | 0, 14 => 0xf0000000f00ffaa0000f0a0ff330000ff33330000003300f0c00000f0c0eeaa0000aaaa332200003322fcfc00000000
  | 0, 15 => 0x333300003300a0a00000f0f0ffff0000fcfcffff0000aaaa33330000777700ff000000f0ff030000ff03f0f50000f0f5
  | 1, 0 => 0xcc000000ff00f0000000f0f0ffff0000333333330000000003ff000003ffffff00000f00f0e00000f0e0030300000f0f
  | 1, 1 => 0xa2a20000a2a2c8c80000c8c8ffff0000cc00fff000000000ffaa0000faaaffee0000ffeefffa0000f0f0333300002222
  | 1, 2 => 0xaa220000aa22c0c00000f0f00f0a00000f0a00fc000000fceeea0000eeeaff000000cc00ccff0000ccff00cc000000cc
  | 1, 3 => 0xffff000000ff00ff00000000fcf00000f0f0000000000f00ffcc0000ff00aaaa0000aaffcccc0000ccff003300000033
  | 1, 4 => 0xf00000f0fcccc0000dddd0000000000fffafa00000000fafa0000fafa0f0c00000f0cccc80000ccc8ff000000aa00
  | 1, 5 => 0xaaaa0000fffffcf00000fcf0aaff0000aafffefe0000fefefff00000fff000000000ff00111100005555f0f00000f0ff
  | 1, 6 => 0xffaa0000aaaafffa0000fffaf0f00000ffff000f0000000fbbbb0000bbbb005500000055fffc0000fffc000000005555
  | 1, 7 => 0xffcc00000000ffaa00000000ccc00000ccc0ffff0000ffaa030300000303050500000505f3f30000f3f3fa000000fa00
  | 1, 8 => 0xffff0000ffcc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x302011740307160141507140640301061340302120140302110640302010d40201061040f0e010d403020c064030b0a064030106094030208014030701064030504004030201004
  | 4, 0, 1 => 0x302190440302211840f0e010640e01062040f011f0640305041e40302011e403021d064031c0106402061810403021b0640306180940302011a40307061840f0e011a4030219184
  | 4, 0, 2 => 0x20406104021901104032c0a2b4032a2906403280406403040609403022706403260a06403021a184250106244030223064031901094030704064030222014030201064030719014
  | 4, 0, 3 => 0x302042140302013340f0e061840302012b40302160141502140640302300640302320640106091040302063140f0e300640302120442f250106407010610403022e01403022d014
  | 4, 0, 4 => 0x33b0406402011a104033a04064030206394031c1901402012110403011a0940307011a40525063840302013740302041a40325360640302013540301210940302061840f0106344
  | 4, 0, 5 => 0xf140a06403020406405253d0640302190140325063c40302182b40f0e19014
  | 5, 0, 0 => 0x5251601105460525450152c01063e105052501441053f01063e1053f0305061850305012b435034225010650e2c010610503412506405000307010643f0305042153f0302012153f0305013350305020121503252e013e5
  | 5, 0, 1 => 0x3f0305041a53f0302011a5030502011a503054b010650305254a0650525012b1050106433e1050305490406503052c013553f03050135503024901065032516013e5152514063e5000301060940305011a48503052501475
  | 5, 0, 2 => 0x3051b064850305255318503052552065055101061050350011a3e503054f011a5034e01063e5034d05251950305250c35503020114065034c25010650305013543503052c013750325012b3e53f0305013750305251b065
  | 5, 0, 3 => 0x560305040650305571901505250135105560302010653f050121105032506183e5550301063e50f0305010d5033a2519015000201061040f050106105030525065450f030e01065035101063e50305013743505250618105
  | 5, 0, 4 => 0x35f050106558250106345580e25013555e0302010650525013710505011a105d5030525011e5035c255b01503055019015032501353e53f0301213e50305251d06503055a1901503055901065580e25061850f0301063e5
  | 5, 0, 5 => 0x32c011a3e5030525211853f0364010653f03011a3e503052563015052c011a1053f05011a105030e2c011a5030562010653f033a010650305250661503600501065580302010653f0305063950305011e485032501373e5
  | 5, 0, 6 => 0x30525016b50305256a0c5032c2e010a5030225040651505250669503011a433e5030519015d500030201214030525190453f033b0106505011a43105030525680650525670666503652c0106503022519015150525141a5
  | 5, 0, 7 => 0x30525142b525011a3e1050305182b435034125190a5034225061850305571106505570106105030551011a53f03051901503072501065030501064853a2501061050f050e0106503052c182b503056c061853f0305182b5
  | 5, 0, 8 => 0x3f057001065030501066f5035001063e50325016e3e5030525190c53f030501005032825010653f030504065052514066d5035701063e5000302011a40f0305011a53f030201065055001061050325010609503050201065
  | 5, 0, 9 => 0x2250106105032519013e50375250674503412c0a0653f03410a065030573061850325182b3e503052519115030201060950305257201505251901105032c010640503052506715032c5b010653f0305080150525182b105
  | 5, 0, 10 => 0x3050c06435030525120450301063e5d5032504063e5032c011f06503410a06435030578010650305252e01503052c0c0653f03050c065030506187750305252d015580e2519015032c0a061850525040610503760501065
  | 5, 0, 11 => 0x3f030512015033a25011a50305251601515052514065032501067a5030525014453f0301063e5035f050618541250a061050373010a06503052c110653f030511065030525320653f0501061050305250631503792501065
  | 5, 0, 12 => 0x30550011a503054e01065030525067f50305251623503250c063e50501067e1057d0305040650f0501140657d0302010657c05254501503056206185580e2c01065583f0e0106505250c0610503051106435030525067b5
  | 5, 0, 13 => 0x58601061052501063e105030525061855503050106585052506845030551010650525110610503250106835820305010650305811901503050106805000f0e0106403052504215580e250c06503022501215580e0106435
  | 5, 0, 14 => 0x3050b010650389050106503052c191853f0305191850302010618503050618485030525068851503020106503410201065032a02010652501870610503510701065000302010643f03050117503050106205032511063e5
  | 5, 0, 15 => 0x5251918105038b020106503054f013550525012110503057319015034c2519015038a255b015035006183e503054f06185030519184353f03020618503050206185030525013750305011a5d5030525041a5030225011a5
  | 5, 1, 0 => 0x34f010a06503052506395030525842b50305252e185050618105d50307011406515052516145030201290650302010a0650305250c1a5032519183e5032501213e53f8c050106503051901775032c19010a50341250a1a5
  | 5, 1, 1 => 0x35c02010658d0525140650305256a01503752c01065030525016e5035f020106503055116015150551140650364250106503055a01065052c06181053f050618105030e2c061850341730a065035f05190153f03051b065
  | 5, 1, 2 => 0x3922c010657c030201065030525742b503640106485032c0106345050618431050f030530065032591069050305258f18503052516185032c06183e5580e25011a53f0306183e5030525198e503055001065033b2501065
  | 5, 1, 3 => 0x2506183e10503051901485050106771050305510618503250a06985037301063e52c010a0610503052597185050196061050305010695503250106945057301061053f0305011e5030618433e5030525930153f03051d065
  | 5, 1, 4 => 0x3f03021901503020104065030525019a5030502190150305253518503052599065030201061053f0305211850305040648503020106485000302061840f030506185030106773e5032c01069050305251923503052501005
  | 5, 1, 5 => 0x9f2501069e5035f01063e50341250a0650305250a2b53f0302040650305020406503052518375035019013e503054f190155f05010610503059d01065035901063e5030219010653f030519045030501069c5039b250a065
  | 5, 1, 6 => 0x51901105d5030525a1065030523064353f03010609503050106095652c010610503a02c0106503052c1a1853f03051a1850f03010a0650305250c06503052c230653f030523065585f0e0106503050701065032c195b015
  | 5, 1, 7 => 0x580e2501065052c19011053f051901105030573011a505252306105030e2c19015032501870650305251201505010610485032501063e50305a3040650302a30106503051a184350525010610503050106a253f032801065
  | 5, 1, 8 => 0x3f050406105030557061853f02010610505020106105150525191450305011a77503020e01065032c19013e53f0319013e5032523063e5032c010a1a53f05a40106505251a181050301063e485033a250618503054f0c065
  | 5, 1, 9 => 0x3f0304063e503050106a75032c01069e55001063e105054f010610503055006185030201063e5030e4f0106503052c2e0153f03052e01503752c06185030525a60653f03052d01503251a183e50e250106a5505190143105
  | 5, 1, 10 => 0x3f0301067a503052501a950305a8010652519013e10503052519185030551190153f030532065035f05011a5580e4f0106503052e014353f030506315034f01063e5032c140a0653f0305120450341252e0a5031901433e5
  | 5, 1, 11 => 0x1063e105d5030506185d50305252e115030225061850326050106505252e01105030551040650305012148565250106aa5000302190140f0305190150357010a06503052c1601515052c140653f0305160153f150514065
  | 5, 1, 12 => 0x3ab02010650003020406403052c012b53f0305012b503051601435150514064350f030201065
  | 6, 0, 0 => 0x7c05250106106035c2501063e6030525011a186030525195b0160003052c06185003f03050618515030525011a6035c05251106603410525011a6030525012306605256701061065c05250106106460305250106603052516011460305ac250106603050106105d6
  | 6, 0, 1 => 0x30501064310605250106106663f030502010666505250106106030551011406615030525140660305a0250106600030506184357c032501063e603052c19010663f030519010663f0305010406603052c01061063f0305010610603054925061863f03050106486
  | 6, 0, 2 => 0x3052501af066052519010610600032506183e503259101063e603050e2519016000305010677500032c010a065000525061810503052501066d60305ae2501066034105730106603055001063e6030519010643603052501ad06603052514061860305a32519016
  | 6, 0, 3 => 0x7d03052501066030525140a066030525194501603052501068460305250106986580305250618600035f05010650305252e0106603052501069e603750525061863f0305a30106603251901063e60305250106b0603052519013e6032501063e106030525010a1a6
  | 6, 0, 4 => 0x30525010674603ab052519016030525160106605a325010610603050e010643603b105250106603052c01063e63f030501063e6039b052501066850305250618603493a25010660305250106aa6580305250135603050e2c010663f03050e010661505250114066
  | 6, 0, 5 => 0x305251a18503054925190163f03052506186052501063e106030e2501063e60003052c19015003f0305190150003052523065050e2501061060003050106485030525010618615030525010660341052501066580325010a06603050106433e603a32501063e6
  | 6, 0, 6 => 0x30525010a0660305250106b460005251901105030525010637603052501b30669f030525010660305250106b26030525190114600035001063e5038a0525190163f03ab05010660003051901435003f030504065030525011a106003f0302010650003050201065
  | 6, 0, 7 => 0x52c0106105003f050106105035f05250106600030e2c01065580305251901603052c01140663f03050114066034d05250106603ab2501063e605b52501061067c05250114066000305252e01500050106105d5ab0525010610600032519013e53f03054901066
  | 6, 0, 8 => 0x52501140610600030106433e503492501063e603050e25011a6000501064310503053a250106600030525160150015052514065030525061884600032c01063e5003f0301063e5563f0305010660549250106106030570250106603052567010660305011406436
  | 6, 0, 9 => 0x2501063e1050003052506185030525061874603052591010668d030525010660305252e010a600030551010655803052c01066583f03050106603250114063e603052501182b6030525010666603650525010667c03052523066030525011a3e65e3f030501066
  | 6, 0, 10 => 0x3f030525040663f030225010660305022501066003f0305012153f030525190160305250104066460305251901603052501061060000030201064000f0305010650305ac25190160305250106486580305250c066150305250618658030501064360341052506186
  | 6, 0, 11 => 0x3052c011a5003f0305011a5030525b306186035f050e0106603052501064060305b8250106603b70525010660305255b01066034125010a06658032501063e603502501063e603b60525010660003052501375580525010610658030e250106603ab0525011a6
  | 6, 0, 12 => 0x35c0525061860305250106696000525011a1053f0525010610603050e250106600033a25010650305b92501066030525011106603052501141a6032501063e906030525011f066000305011a4350305250a0618603054925011a6034105250a066030525010c066
  | 6, 0, 13 => 0x32501ad063e615030525190160341052519016030551250106600030525190150305250106ba658030525011a600030525182b50305254501066038c0525010667c0305250618658050e25010660003055001065000325011a3e53f032501063e603052501063e6
  | 6, 0, 14 => 0x341052c010663f03410501066003f030501065030525190618603052501bd0660305b5250106603052506181063f03052501216052501af06106000305250406500030225010657d3f0305010660305251901186035c25010a066bc030525010660305250106bb6
  | 6, 0, 15 => 0x30501061843603052519010a6035c055701066038a052501066000305250c06515030501064363f030525011a603410501064360525010610aa6030525190137603052c01061863f03050106186000341250a065032501063e9e61503052c010663f15030501066
  | 6, 1, 0 => 0x35c0525190160305b9250618600580e250106515032501063e603412501063e600032501063e50525010618106560305250106603bf05250106600030525110651505250106106410525010610600052501061050305a3250618603be0525010660305250114066
  | 6, 1, 1 => 0x30525018e0669f032501063e60305250106a5603059225010660305010a064360305250106346580305250106603052506183e603055025010667c0305251901603750525010665e0305250106603052c010a0663f0305010a06603050e250618603250106183e6
  | 6, 1, 2 => 0x7c030501064360305a4250106603ab0525061865803054f01066035c05010643603052501069060325010a063e603052519011067c03052c010663f7c030501066c00305250106600030525191850525010a06106035c052c010663f035c05010668503052501066
  | 7, 0, 0 => 0x305251901503052501063e603050e25010660305a325010660305251901066030525010610600030525061857c03052501066035c052501066030525010a066030525010618615030525010660341052501066000305250106500030525011a53f03052501066
  | 7, 0, 1 => 0x580305250106600032501063e500052501061050305250114066000305010643503054925010660003052c01065003f03050106503ab052501066
  | 8, 0, 0 => 0x3052501065
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xeccf0002dddc613f33fc0159981e0fffc0007e678002b3333cd4888078
  | 0, 1 => 0xffff0007e6600016eec0015999800eccf000566660000cc3fffffff9e6
  | 0, 2 => 0x5bbb8c07fffc613fff33cd59980001330fffffffc792b3333080007fff
  | 0, 3 => 0xaccc0002dddfe1eb3323c9f99e000acccff3d22239efffff3cca666619
  | 0, 4 => 0xaccc8c27e6787833c3c3f00667e00accc8c27fffc6116eec3000001fff
  | 0, 5 => 0xfccc0ffffffe613fffc3c1981e00053330007e67e79ab330001f99f000
  | 0, 6 => 0x30cd7fe60656eee0000667fff5bbb8c2566667814ccfc3f5998000
  | 0, 7 => 0xffff0fc019807feb33cc32a0067e6fccfc007667e0014ccc030a6619e6
  | 0, 8 => 0xa4447007fffe79bfff0000b7779e630f0f03fffff803f33ffcca6667ff
  | 0, 9 => 0xcf0f000679f87e3f3333cdf99f800cf3f0fcd6666613bf3f3fc0001e07
  | 0, 10 => 0xcf0f0c07fffc7f3fffc3fea6667ff5bbb00056664613bf3c3f19e7e1ff
  | 0, 11 => 0xffcf0fc7fffffe0000c3f1fffff84fccfc007fff87e33c3c3fdffffe00
  | 0, 12 => 0xaccffff8000679bf33fffff99fe07ffffc006f9f87e14ccccf7ff9e1f8
  | 0, 13 => 0x30f0f002dddc798000cc339e1e018000033dffffe6114ccffff59999ff
  | 0, 14 => 0x30c0f007fff8603ffffc32a006600cc0f0f07fffc6114cccc01df98000
  | 0, 15 => 0x5333300258587e3ffff3fdffff184533373d819807e3f3ffc039e1e1fb
  | 1, 0 => 0xaccff00660787e3fffcc32a66000013303fffffe78033c3c3c02061e07
  | 1, 1 => 0x5b3b0c046464793fff3001ff98000ffff8c27fffff9bfffc3f0a666000
  | 1, 2 => 0x5bbb800460787e0c3c3c0806001feffffcf27e666002bff33fe00001e6
  | 1, 3 => 0xfffc0ff81980003bf3c3f00001e00fccff002dddc7feb3333fe0660019
  | 1, 4 => 0x30f03d6667ffc00003ffbf78000dfbf8fe1860781ab3333c9f99f000
  | 1, 5 => 0x5bbbffff7e7e7e16eee3ffffff9feffcfffc0001f8000001cf79e1e1ff
  | 1, 6 => 0xffff8c27ffffff33c3fffe00600075bbbbce800001efff3fffc0000e7b
  | 1, 7 => 0xfccc0007ffe0002b3333c1fffff8410303009020380f7cfcff3b91f000
  | 1, 8 => 0x1fffffe6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc00fd5405554613c03fd501ddd9e6fff02abf807faa03bbb3cdeaaae7b
  | 0, 1 => 0xffffffff80010002aaa3081ddd9e6ceefdf7000762803fc02ae1ddd9e6
  | 0, 2 => 0xaaa8c20775471bfffbbee1dc01463ff02ab877767982abb348001faa8
  | 0, 3 => 0x55546103bbb3cd801faa80eeecf37aaab9ec3bbb3cde222619
  | 0, 4 => 0xaaecd27f77ffbb3c3f7f01fffbff0eea8e3055766902aaa3080000000
  | 0, 5 => 0xf000200055766903bbb3cd801faa800000007f77ffb8003b141e01fea8
  | 0, 6 => 0xf11130c808f62c42aaa3081fffbff0aaa8c20777679bc444c321ddd9e6
  | 0, 7 => 0xfffffff87f8055c3b8469dfdc274ef00ff546007eaa3c444c33e23dcb1
  | 0, 8 => 0xf55573dffff77dc3b8028c155d9a430f0203f88ffae7fbbffddffe275f
  | 0, 9 => 0xcf0fdfc67ffeffffbbbbcd801faa8cf1fdfc8777679b3fbf7fc0000000
  | 0, 10 => 0xca0fdd47ffffffffffffffe2226190aa0082055546133fbf7fd9fffbff
  | 0, 11 => 0xff0fffc7ffffffc003f551f55ffac000ec5067f7effb3fbf7fdfffffff
  | 0, 12 => 0xeefdf700076283c03fd51e01fea80eeecf37f8fffe7d544cb7ffdfffe
  | 0, 13 => 0x30f0203877547180004411821fab8f55132d8777679bc47fd721ffd9f7
  | 0, 14 => 0x30002007d57feb3c47fd73e002608ce0fdf405554613c004c119fc0156
  | 0, 15 => 0xf11130c8507eea3ffffffffff55d7f11571c87f8055fc07fd539ebfbfb
  | 1, 0 => 0xfd546007eaa3ffc4ebfe2204113ff02abfff8155f383f7d06020401
  | 1, 1 => 0xa0a8c007576793fffbbeffe00550faaffd67f77ffbbfebfff9e220411
  | 1, 2 => 0xa8400707efa0c2808081fc01560eaecf2780772803ffb3ee1dc0146
  | 1, 3 => 0xfff02ab87f8055f3c3f7f00000000feefff7055546103bbb3cc0220011
  | 1, 4 => 0xf00038777efb800000019f40154cfafdfe187010183abb3c9e015480
  | 1, 5 => 0xaafdd66787efe03fea3af9fdfbfeff0fffc0007eaa3c455c739e1fbf8
  | 1, 6 => 0xfaaaac27fd7fff33c3f7f001e0007fbbbbce82a8014fffbfffc000aa28
  | 1, 7 => 0xfee02a37d501410383b3c1fffffff30102009828100ffc7fff3801faa8
  | 1, 8 => 0x1fffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 193 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 193 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 193 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 193 then wireAt i else 0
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
  | 4 => 9
  | 5 => 177
  | 6 => 175
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf5f55249c5da6b736bfe1dd165d889ea3ed3611d37c021832124f027177e69e60f499ce0
  | 5, 0 => 0x5b9782435935f2d8590f182958e0ef6a580fc5de57f498c654070b67534b352b515ca51f500522014f0665304d279fae4cf6d8ee4bfc22cd4a249663499d305f497af4c9489e738e4617139e45bf42a24313032742c4c11240ad272b409c3b023b576e79370b5b78359cf99e30ef6ff92f3507fc2f2fd85e2f16b990296e75f4254b76d322c25e281e4668611e2cc11c1e0a5f821caecf671be856001b951b0b1acc80481a720e0c19a50bc1199b945818dd5d53187d2c39183d1b92171b592b16b4c83a15c66ccc14ef6d5d145aa1f013e7837812f3181e12c405f20f49110e0d8c5e220cfd36fe0c678d7c08e11f6c05ff9bda05d8c12b058fe465030194d4
  | 5, 1 => 0xb2b3e83fb0e244fdafc4dfe2af9e0533af9b6434aac41488a835d8cba558d593a4cfe5d7a3cf3534a3ae2370a23286429ef331639e105a449cc5f8c494c31c5a93d1bcc093c45f89926b8b7091e3d4588e38ef228d7d18e68c322c8f8c0fe4ea8471ff208463ee56823f9d0e81920a2d81859ccc7e6b2f397b91cafa77d36cf377bae7897735beb9770e328a74bf80bf739aad217357f0e9722cb9067167d63b70ed37fa7026a4b66f7d0a036f130c416ed965846ce020e06bb96d1e6b70eaba6affe4996aea6b706a51b0296a11d4646813567f67d2b18067a91ca366867d1f66782f3e661ccbc763498d61616abfde6143e52f611226aa60df8e6f5f9de47a
  | 5, 2 => 0xff2cc5b5fc8a108efaa5336bf781c64af63fdfaaf55ed2bbf4c33071f4029985f367965ff17ac392ef7ae42aef1f80b3e3bda8dce261e47fe20c0fa5e1c098bee009fa89de3e5751ddb8521adcfc7bdedbd590bddb3bf1f7da976febd8d4a0b3d3d38a43d2cef8efd24569e3cec1e1d5cdbdb488ccd26376cc15b813c859f033c8331584c568528ec444ff07c2fb9e81c0e09d33c07b9e0cc0734fb0bd794338bc9aaea5bc5c9e7bbc0fc686bb9bf1d4b9844959b62cd184b625d094b610816db569fa58
  | 6, 0 => 0x5ec168625dd3d9705dacfec15cee5e055929e4ca585976c057fad7e155e94f935580c95555659c3d53e31fd3515ca51f50ae33c75014fdb04d81105f4cf6d8ee4cc7101d4c7768a74b8a6aaa49ad0c0e489c088c460f7705443e8d7143aa6ef042be05b73eeadb903d6e2c573b576e793b24bc923752c90a37397a4e3602a4dc33214405315a125c2f9f757d2f3d66202ca0dbd52c66de412ba0e59d2ac1145c26e19bf92538f3fb22c25e2822bc7a4a1bd883b61bb76bd81b8d7e721720d1bf16b4c83a14f99a1c14de6d04137fdc2e12c405f2115886ef0bf0396e0bca58cb09bd6021093cbb2d0855e9bb058fe465058847cc05616d1d04c33b8503015179
  | 6, 1 => 0xae223ad8aa0e7879a892be35a8640d78a848e060a82e3c32a71ff135a617fd35a58c2fe5a3a686d7a34b2360a1fc1bd6a1e0eebea1d54127a1ba140f9fa9b17598cbe07998c5d9dc983672419774e46f9263eed78fb2ad108f977ff88ebfa1028db76d598d9cd6c78bf6bb2a8a37eba78a25308786a94c6284db3f77823f9d0e8151f4be80538a1c80415ac07fec20777fa40e6c7df55b907dd631057b86ccb67a2ae742794e7baa78fd1a2078f553a778824b1f7855a138759fbe6d73774c1c722cb9066f37cccb6f10f21c6eef96c16dadd9d66cee0d7a6ccdcd166bca2ef06a6fe817680be3aa67219c7066d2bf90643bcb12626ee82d6199633c60e5074d
  | 6, 2 => 0xfb6b3818fb1f86a4fae0e8cefaa79ad1f69f542df4a9f5c1f3adac55ec8120f5ec19ac9ceb7fc965e99dd526e412e5d9e35cd0e7e34654cee2354b11db51547ddb303c9fdacf5d0ed7c2ee4fd628af5ad4683e24d0d157b6cfc0bdb8cf0cd2a7cec1e1d5cd6708c2cc33711ecb56f506ca851d4cc8a5e75ac859f033c6174aa0c0d914bebfeb6912bd794338bd1a7810bcaa8a54b9c6c625b942854cb8b5244fb83c4765b79f8e82b784616ab6522288b317d927b2fcac0fae962dd4
  | 7, 0 => 0xec19ac9ce2354b11db303c9fd0d157b62c66de4114f99a1c14de6d040bf0396e058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc010100014200003104040020880800c810100004202000284040007080800801000001c2000021040400010800000000100180200000184000003080800841000018a200000000010840100420c5200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x100000
  | 5, 0 => 0x80e6890f539a85a18b429220090511cc520c40
  | 5, 1 => 0x69063000a544a11419f28c12f89cb01214154110
  | 5, 2 => 0x126626404e6a6139b52270d68298526c1241cd06
  | 5, 3 => 0x4b4836ba626296a425b2540658c56d520471a189
  | 5, 4 => 0x43de75304844d0ba45089a50b4151270a093384e
  | 5, 5 => 0x8444f1009c21360452109
  | 6, 0 => 0x308422a102120492a50840848425081122242102
  | 6, 1 => 0x41062121424a50842048194484144b1204242102
  | 6, 2 => 0x12e281266812c48408d31106b6144240c5130902
  | 6, 3 => 0x4344633a281360420c62434424084e4210d44662
  | 6, 4 => 0x409027884f722624344844848421c840a737ad6e
  | 6, 5 => 0x84243c484210712102
  | 7, 0 => 0x81084810908
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_46 roots_46 6 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 87 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 80 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 87 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split z4_48 (range_split z4_64 z4_80)))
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
private theorem z5_448 : ∀ i, 448 ≤ i → i < 455 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 448 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 455 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208)))) (range_split (range_split (range_split z5_224 (range_split z5_240 z5_256)) (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320))) (range_split (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384)) (range_split (range_split z5_400 z5_416) (range_split z5_432 z5_448)))))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 304 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288)))))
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 9 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 9 := S_47.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 32), (2, 34), (3, 35), (4, 36), (6, 22), (6, 38), (7, 23), (7, 39), (16, 48), (18, 22), (18, 50), (19, 23), (19, 51), (20, 22), (20, 52), (21, 23), (33, 32), (33, 35), (37, 36), (37, 39), (49, 48), (49, 51), (53, 52), (53, 55)]
def r1sG : List Nat := [0, 2, 3, 4, 6, 6, 7, 7, 16, 18, 18, 19, 19, 20, 20, 21, 33, 33, 37, 37, 49, 49, 53, 53]
def r2sG : List Nat := [32, 34, 35, 36, 22, 38, 23, 39, 48, 22, 50, 23, 51, 22, 52, 23, 32, 35, 36, 39, 48, 51, 52, 55]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [7924551655459]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa6a84e1a
  | 5, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff0000f000f000f000f0ff00ff00000000f0000000f00000cc00cc00cc00ccaa00aa00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3b085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0ff00cce0f8ff0000c0e000001ef6ff98c4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0ff50cceaf8ff55afc0ea50aabef6aa98c4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 6 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 6 := S_55.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(0, 32), (2, 34), (4, 12), (4, 36), (6, 14), (6, 22), (6, 38), (8, 12), (8, 40), (10, 14), (30, 14), (46, 14), (16, 48), (18, 22), (18, 50), (20, 22), (20, 28), (20, 52), (30, 22), (24, 28), (24, 56), (30, 28), (42, 34), (46, 38), (42, 40), (46, 44), (58, 50), (62, 54), (58, 56), (62, 60)]
def r1sG : List Nat := [0, 2, 4, 4, 6, 6, 6, 8, 8, 10, 30, 46, 16, 18, 18, 20, 20, 20, 30, 24, 24, 30, 42, 46, 42, 46, 58, 62, 58, 62]
def r2sG : List Nat := [32, 34, 12, 36, 14, 22, 38, 12, 40, 14, 14, 14, 48, 22, 50, 22, 28, 52, 22, 28, 56, 28, 34, 38, 40, 44, 50, 54, 56, 60]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [68437051187232]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 3
  | 5 => 13
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd8f52858466f897518ff61a4
  | 5, 0 => 0xff16fbaae48dcfadcc0e6fe5bcda4e93b916002eb6cffbabac1fffb29ec9730698532ea06d34998968a0cdff3b0dd7450d4f1233
  | 6, 0 => 0xf438b0cec872f5e8b9f5ec8ea92b75249e7b792b616ad6cd5f32b75e4a8681083ee011902957f7c71a3d9d9112ad2285
  | 7, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa080a080a080a08110011001100110028002800280028004440444044404440aaaaaaaa000000015554000155540002a002a002a002a004040404040404040
  | 0, 1 => 0xaaaa2222aaaa22234141414141414142aaa8282aaaa8282d50055005500550022222222222222221414141414141416aa82aa82aa82aa84444444444444444
  | 0, 2 => 0x1551155115511551002a802a802a802ad454545454545454
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188e64188a44188204
  | 5, 0, 0 => 0x37b1cb518987428dac721462938ca3105c851890a8a8c4e5c54626400a3131c451bd8e428dac42946262d4a3124a85
  | 6, 0, 0 => 0x1898e419862931c861898e4298031310a500c4c72d4626391161892c7218626390b61899072186263900600c4e445462638a86
  | 7, 0, 0 => 0x3131c85
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xaa9031c3fe40e00aa903003fe40e70ff002003c3ff400ff903802aa40c70
  | 0, 1 => 0xf0ffd636aa78c7cf5ffde0fffc0f80006e46355587383fffe3ff3fe46e72
  | 0, 2 => 0x3ffc6ff2000fc1fffe7ee7e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaab6bbd00000e1088a43a50884ae70ff49452fc3ff02088a43a50884ae70
  | 0, 1 => 0xfcffc6b6aafaefcf5ffc48f3390f94ccec46355505103eefebff0cc4ee72
  | 0, 2 => 0x3ffdeff6331bc1aeeefeefe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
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
  | 5 => 25
  | 6 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xff015bc5fd76595ff2c65d66eed2f71fe3289260dad059f7c6330426c2756781b9436c8d93787a54833f375f7dc0ceb27c4ebb707310d2b96e8881cc69be318a5f0e35915520dbb94a70dfc02495b66f226651e71cc3027f17b655ee0c99170a0a93d601
  | 6, 0 => 0xfd6d7d12f9219bcdf15cd53eef945754e96adfeae12e7098d1229a47cd2bd370b88e7d9fb0c2758fa4e5cfaca21300479c08994085d3f3cd8159b5297d2307bf60e3fb454a759e8420b8053b1a38d8140c99170a02274ca801faf53b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x841010a1010a100061000210006101801010210100001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x6547076857430163154032100
  | 6, 0 => 0x9990000999000009090099
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 8 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 32), (2, 34), (3, 35), (4, 12), (4, 36), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 12), (8, 40), (10, 14), (11, 15), (13, 12), (13, 15), (30, 14), (46, 14), (31, 15), (47, 15), (16, 48), (18, 22), (18, 50), (19, 23), (19, 51), (20, 22), (20, 28), (20, 52), (21, 23), (30, 22), (31, 23), (24, 28), (24, 56), (29, 28), (30, 28), (33, 32), (33, 35), (42, 34), (43, 35), (37, 36), (37, 39), (46, 38), (47, 39), (41, 40), (42, 40), (45, 44), (46, 44), (49, 48), (49, 51), (58, 50), (59, 51), (53, 52), (53, 55), (62, 54), (63, 55), (57, 56), (58, 56), (61, 60), (62, 60)]
def r1sG : List Nat := [0, 2, 3, 4, 4, 6, 6, 6, 7, 7, 7, 8, 8, 10, 11, 13, 13, 30, 46, 31, 47, 16, 18, 18, 19, 19, 20, 20, 20, 21, 30, 31, 24, 24, 29, 30, 33, 33, 42, 43, 37, 37, 46, 47, 41, 42, 45, 46, 49, 49, 58, 59, 53, 53, 62, 63, 57, 58, 61, 62]
def r2sG : List Nat := [32, 34, 35, 12, 36, 14, 22, 38, 15, 23, 39, 12, 40, 14, 15, 12, 15, 14, 14, 15, 15, 48, 22, 50, 23, 51, 22, 28, 52, 23, 22, 23, 28, 56, 28, 28, 32, 35, 34, 35, 36, 39, 38, 39, 40, 40, 44, 44, 48, 51, 50, 51, 52, 55, 54, 55, 56, 56, 60, 60]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [69540874559520]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 34
  | 6 => 609
  | 7 => 885
  | 8 => 219
  | 9 => 17
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf8dccd6eedaca4a6e49ad751e1656550df0566dcdb8e0172d69b2cd9d108cac3bbf1f845b2d7d2a1ad1c74ecab8088faa8381de9a22682d79929b0f690fc0f5f83b718c38243dfc97fe4f69f7ce07e4d73f85377651e4c604bd1d8514342891e3e084db43c44e105377c4b0120c371181fd275051f4b42401843770c14d6cdf00c3dfa7309e0dbdb
  | 6, 0 => 0x154e359115045190145c897b1437a15b1401f9ec13f9c5d013d22785138c6a8d1250e60a1226ca4311e4d54611e2d42911cac38f11a84b351192a6441188fa6d116ede7b1149d8ca108fb9b3105ec353103c2c9f102c2a550fb28dd10f79bc450de1bbc50da2053a0d08cbbf0cd408630ca3b5de0c5682b70c503f4c0bc7e6bd0b5283690b0a84660aeb2e650a4a36e40a3edfed0a0c2d12097b9f41091ee9eb08e662120899d82d087ec65d084b7e3f08497536076c6b3d06ad9025063b27b3061986ce061300230576c92504a045820491abe602fcfba802fa76d502e58f2b02d6f91b02abf0640211245a0209839601b60b0f016f12db001b1c2300043a95
  | 6, 1 => 0x328b532431088d6930b6381b30b0c82b3006fe3e2fd2dc832fc342092f09c9732e2c669c2de5bc1e2d93ce0e2c32132d2c25fa262bea22bd2b84ec002b533c942a92940e29d53a0e29b9b9dd298caa25298c2afd290e566528cab777286b0a242814188027fb35fb27f1c1e227dbdffa273543ea2651d78924522498241a31e3240303c7237b1fe72336e20b22e74f4322bc3e9b2215f9ef21a84b1b2104d10d205a95701f8cc1021f5aed031f09e1bf1deef35f1d5110141cfc76771cf8dd4c1c89f3191c2dd5621bb989941b6e9d7c1b50a7241a97ec0a1a8c31c31a21f6cd195f86c5195c3283194c9c2218bb7f3d1878813d17d297e4179c12a2170b519d
  | 6, 2 => 0x4ba07d3a4a993d914a956ef24a31c49c49f1bf6949d6f93d4916abbb48e58c7a4853aa3c4802432547eb5ec246e8fe4546c5eba346c4c7b746b285a245113d34450b53d744e2a9d044e2737744cb8d4b44688707440dc6284355412643374ace4301565042648f5d4178653b413ecd4441204cd840d5f86d4039ead9401fce324000201e3f2786f23ee107283e02463c3dfb01253ce6b5373bbf824e3af777873a7af62a39b2d81e3971663138e89315384eecc0384566fd383dc639377c4b013767dc2b3754c4bc3732ca4e372dc0f03710c8193618aeca3592f8be356a1499356932d23436e14133fc033233d88edc33a83f66334a2e3c33213b9432d1d20f
  | 6, 3 => 0x659e3123658c1e2564f0602b63a625f8621bfc5c62185ed861cdb89361963c78616ac2cf6043d37d5ffb4f065fa1b2065f61d1765f36abd65f19c6fe5f035f0b5dd7d72b5d3a40115d3342865cea777a5b5b8b7b5a75082a5a3b12535a1bae145a1008f8592ee82d5906f59658ee9eb458ec8b5b588d298857f8662e57498f285744f6145650ee5a5638febf5602fb7755d7c67455b377c55525f17e54671666541aaa6853cc866453b5ca2a53573e5c535083845306388652f8353a52eaba905164ba37512a03dc50f33f1a50cc2ead50907f5c508732994fd8658c4f2b382a4f2397664ea9e0ee4e5e19f74e4eb47d4e4e5f104da7af824d9737734d31cdfd
  | 6, 4 => 0x82d62f5382a31f298273761081e111c08169c1c081414c0580b07e8d7fdf09d87f3dbb337f16dd7e7e12d9f47ddaf26c7dc0847f7d2594127c72959b7bf410a07bde86277b9f425f7b16f3107b08fb297adb0f1b7a8bf7257a383b4479eb996e79bf63cc79886b6478dfca4e784c3d107830bf1a78140fe0770a3b10770929f875bb460e75b4bc3c75300ff774f9cb1b74e917c3743a40bd7425d717740fd93f72f3ad0c72ae08b5724e324170cc5de270b2846f7039dd396f8372c46f4dc6586eaa88206e619e266e40b82e6d36bf876ab6a0986ab5fcb8693ae82c6929058e68a1aee56845b8046809487b67bb5db46746149067190d06669fd4996665aa5b
  | 6, 5 => 0x99f4951699964213995a037b988497d1985c02239852c3d29801b88e979436cb97907f7e9766ec84975f4bc0974aac1996dc4b0396c4db0596c4a0ca96b0156196a5de30965e073e963061f9961603ff9500fb33947ed5f5946c0be39436e1fb940438cd9374ef4d933f5435931624a392fccccd92c4da1892be50569285138c9217b27e91f3579690badc918edc1f058ed6ae848e953daa8e4b06a68d1507868d0741a58cd2801e8c9a8d698ba2e2238af066f98abb565889ef9d9889b41995898984eb895166798934036e891e122788347c6b871cbb82859219b284ca4e5a848abfbc8409be9b83d5bc638373aa1f83422f25833bb76a8326b12f82e58ec3
  | 6, 6 => 0xb344bb89b304ad6db219bac1b1a35b91b11aa718af77bef7af12beddaef9eb13aeeff4b1aeb1faadae62d9dcae114767adb4d547ad901c78ac607553ac03c5deabcbcee3ab915d6cab7aa5abab23472daaa3fdbbaa8715b4aa793a69aa5a19baa927efafa8f87ec4a8b6ca95a7df4cc2a7d53455a7b0e629a6e86e6ea6ce213ea6c07bd7a6a6119ca6113df7a5e581dda5b2a0a9a581f27fa5252e00a4ab72b1a3aad369a2ef9ed3a2e7fe0fa258d055a2324bd2a1698f59a0f3667f9f9fff0e9f36a4059f2cd4109ebc5f909e9777709e8126029e068be39dcfd3e29d3b07939c9064539c86a0589c4138ae9c083abe9bffb75d9ba24f159a28005299fcfa17
  | 6, 7 => 0xd125c1b8d0e9f9b0d0dd3a8ed07ac2e9d05ca56ad0338f3bcfb5b2eacda4b4eacc861b36cc0061bfcabefafcc97f0968c951cb5cc89ff666c8457d66c7e477e7c699508fc6403f8fc63c32c3c5ae3553c4fb968fc42c3441c3d92003c39deb8fc396c331c3573493c337615ec2e99638c2c7ab7fc286c594c1f3c6fec16f359ec13feae7c06b3b7bc068d010c039677cc0081c09bfe85c38bf76d6e2bed149e0be32f81abd50fe25bd059cf7bc90b0a3bbd86a63bb766683bacc42f9ba5d2ddfb9d57000b9cdcf3cb96ffa0db95ec9e6b95418c4b94c8a33b8a03c6cb881a172b80280cbb6bf4edab612a53db5e4c215b57273e1b5437567b3c41c7cb377eb82
  | 6, 8 => 0xead039e2eab31610eaa3a992ea49ea94e9743aafe9707292e936086be8afba31e87513d1e872ec00e7e18693e7d9727de7b08e58e7a02abee67fcc06e590a7fbe4ec40a1e4d4de3fe4d1cce3e45f6471e3cf8a40e3498518e2f741eae2ecff9de2db15eee2ba8174e263b4ace24836b6e1fec751e1b472e6e0f8da76e0b33483dfda47cddfd54e46df008f5fdec92f79de648a05dda97266dd580b4fdc9034c5dc00339cdb53152fdb3e5b0edace8dc7dac0c7e6da383ba1d97bbda9d9061b34d7ba5787d708d53cd62bc097d52dc902d50ae46fd4d641c3d4b70955d4931640d3e52002d36ef95dd3315ec6d2be8036d2b38051d1b0a276d18f42a4d16fb7c8
  | 6, 9 => 0xfff84177ff29aed6febe3c12fe2a6f21fa6a132ff9bd4c1ff8409bf5f832c0aaf729238ff6e175f0f6b20505f56a6c6af551e780f3d2e5eaf39f081ef36c26eaf30184faf2beae2ff2806498f165ad12f16459aaef76d5f4ef5f8db7ef2d2ef6ee05fc0ded613920ed1dade6ec31dec7ebeb83dbebb7dff0eb9cda82eb8e14c8eaf48dd4
  | 7, 0 => 0xda2053a0d8687440d843a5d0d2f75e70cd408630c2ff16d0c26e5a30c2225300c1f09b30c1cb6190c1b94cd0c0e91db0baab07b0b236e970b0a84660abbeaee0a75aa570a4cf33d0a3edfed0a0eeb5709d5655d0971ca1b09646595092d9a5f0918ed4008f88e910864153d0849753608495f220828fed707e2a022074de3a607493bb1073e633706e2e06806487f4b063edf00060d74be05ff187405dba0bf059bca5b0576a75204da22f204cd92c70451cc9a039a82b7036355ec02a85a15028e48480244bc3802042d41020343d901c8ad2701b64093016d7b82016a11250129179e01271ba701189fc600af5a5c009978f50061fd13001528ba00149251
  | 7, 1 => 0x2132c46a2125b1672111528b20e11eae2090380e1ff874121f609dec1f2f304f1ec8714f1e28bc161cb898951ca711891c7283ac1beeb5211ba9074c1b28d2581b13bb7c1acb72991aa077081a2448241a2016841a091dcb19c4d8d119b45c24195f86c5194a9f681929eff618917f94187a62a61814c18e17ec8ed517bd68531779933a1769b9701747ce401736d9ea16fe192d168e4be6166065a61645b4e0163374cb161b607615e3d4b9158ad4da14d1b9a314ce15b2142eee8913f93ccf13b13c8e13a9a34c138a9f221383ce791332ca0112f1c913128628ed1282b2471227f09d1149d8ca1117f30010deced5107eac710fd1d4910e62c7b30e359278
  | 7, 2 => 0x30ff90ea30e9ee643045a052302f8f992f76da822ed106232e79a6882dcf806a2d4f74e82d47d4242d45d8fa2d3b0a4a2ce9fef52ca016f22c32132d2c05dd8b2bfba65a2be357312b8126612b3229fa2a8e79e42a3e98622a20277c29d523c1298caa25296883742961114a293a81162935e746290c466228d4d79428d3c216281aa24227d27a5a2756ac29273c4f3c26b7a5be265652fe26144d3626099ed525c5372925b7586925651281255e76eb2534691c2513f7882507dd4b24aa4e392494ac00246a0b8a23fa7d642399309c237f82ec235fed82231034672304dae022e8d12422a97567220099e721f0ebfc21f05593219bbe33218ab09921531f07
  | 7, 3 => 0x4202747f41c3487d418491fc4184918f40bd4a3540ba3bb340811af0403e738d3f5b35893f2e71ea3e90ed513e52a27f3dccbcab3dca78633d5edcee3c83af333c79cdcc3c5fea2a3c0f738a3bd827d03b7a7d2d3b6a72233b2581ae3a99cd023a6ccc9738e3137538c5727f38b917d738b5aab53899b8e1386dc675380acf4538019ffe37f723b837e2065137c82cde375e3c9137230ebd3710c819370a73e836a7408c3661bf2536496b5d3600ca7c35e0ca4f35dc57f135d151bd35b6e27935823129350e8d4334b9efcf3403b3df3402387733e9102333be834033a2dd743387c5c432d4864e327951d132681bf432447a0d3242305531da1a7e30ffeb47
  | 7, 4 => 0x52c5b1a65250435052253c0c520b52db5200f47051e678cd513f899f50d681b750cc2ead50b5442c50a7d0d15047ce894fd685d44f87c10a4f6fc6d44f22f2e64ee29ddf4e8393474e68e09d4e3c11704d9dfc134d8a81ae4d2946794d1b0cc64d05e0e44ce69ba94ccf2af44cb8f4624c7de44c4c35488a4bfbeabe4be90cd84ba07d3a4b9779ef4afec9fb4acb11904a993d914a4cd7ba4a48324d49a5c57f4973186348f220d548b7e8114897f05848470d1747ef23c54715d3f94712418846f81aa446f506fc46e757da464f4da14646e00c462698db45d63c9845bec029459a7aba454de4cd4488eff6442d00d143a70ae542f301b84266f78e42251ab1
  | 7, 5 => 0x67a5dec4677e5f12676ae4a9672c0964670425a966d9ff57667b89e266759eef65df9c01657bce9e64cec4fa64a6aa8e646a52dd628070ac6216460961db876d61d9161e61a0d7b3615bc2d76127e50b60b23f4e60ab4f546021fb865f83829a5f16df6a5ea4404d5e7bfcba5db7a25f5dadfbca5cf0c0825cea777a5ce86aa45c4850ef5c16a3a25c0413135bef18b95ba526ea5b791fcb5b7034a45b4c7f215a757c235a389e075a2b544f5a10c59a5a0f56b159e3c8af59d8d2e559d88ff459a1e0795982dca9597460c858ec8b5b58163343578a7e9757498f2856e1366556d3c25555f262bd55ec56f3552e77ce5522f610533d603a53302d9352e515da
  | 7, 6 => 0x7860e639785ba19c77e18fb277bd297e773a3b4c76f5d15776f40757768d4857768d3e1e7639a2e075bec12075300ff774b25d3b749f6539748943c873fec153733fe63b72ab5f4f72a55639728af817728009267206812871a437ce7155f4057152b6dd7104ef8d70c9baa870be612170a7275b7062fba86fd5c76f6f4c16b66f29ed786f0dc3bb6f0ca5486efc04706ee0f9b36ea0b9a16e464c076e0d8dc26dfc673b6dabeb1f6ca5bfe46c5e9d666c1448fb6b58ac7e6b3017626aefe1a56ad768f36ac987926a2c09ed69f45ddb69d5be7169cc03c769cae70769bc6b26696e78c469273a4168e2589968a3eddf6862cb7367fcab5667ee2c5967d19928
  | 7, 7 => 0x8fbbfac08f98755c8f84de628f81b9038f7932808f12ad0e8ec5f6a58ead3fb68ea2faab8e5c42998d6272488d5a4cea8c8d4e388c0f8f5c8bd60d088aa2abe88a58178c89e47ffc89bfb9c88991ae11897ebe32895dfe5688b6d63c87c81a8887888bea86bb989c86b129c2866f30f68577d885851d36ca843f1833841cbaf9841b45668402f19e83b63187836650848356d84e82ca2daa81db8c7a81a2966481414c05810a9d7c810886ac80fcaa618032d8127ec9c7b37dd1f9c17d87996f7d4a419d7d02f3567ce9659c7cbd2ffa7ca79f477b28e4477b11ecbf7ab727927a27950d79f1f68579cbc2de79b52c9b796641d9790cff8978ecff3a789be7d6
  | 7, 8 => 0xa2abd7d4a29dcb3ca27497a3a23d3a6aa214873fa1a60776a177ed5aa15def42a13530fba10bf6fba0f3a333a0ca5129a0a58af59fde8e619f9fff0e9f846c869f6427a59f0c24059ed611319ed24d669ec9c6e39e99574a9e7a94da9e5912e49e4ff7719e31fd9a9c5e759b9ae8c2cb9ae110bf9a78a26b9a470735998e521e98f04ae1989a6e7d986826a9980254b497e6f80697e4107297a7d927979436cb97906b589754dd7a96cbff1d967c8c2e965176999603bfef95a37f2f959ee858958ffed7957a9ecf9522500394acc952948722919350940a92f9ae429274a5289242763791b18ab191a30ed0912e86b990f1fd329061903f9054ff5f90211671
  | 7, 9 => 0xb58b1f69b57ac8adb4f26a23b4abb72fb4a4ea48b44ffd55b3c24a54b398d7d8b375ce1db28f99edb25b0c10b1a2527ab19da9edb1918fb0b177d426b15de361b146c193b01ae58cafedb434af470c66af3327ccaeb1faadaea402e0ae7a07f8ae0df060adaaf930ad400959acbf819aac01e910abea86aeab7c81dcab735d3eab7128a0aad5a1f0a9d029e3a9ce7a41a9a3ddcaa93b2527a927efafa8d0e661a888922ba80cd343a7ca4bdba7c8dcf2a7c5f070a7b0e629a70d7892a66aaf8fa6375980a6195fa9a5f87e3ba5e581dda5d62380a5b89d6ba54213c6a4f41392a4ab5541a468f3e0a4484375a419d073a3a5dd34a383d1a0a3731f65a317fe4b
  | 7, 10 => 0xc5c197f6c59b687cc57ee171c4f3c18dc4b98e87c476406ac46d4402c44c184fc3f04a81c3e437a9c38bd864c3822ec6c2e7ba3dc2cf6675c2a53d12c29d9c4ec258eb7ac242ca09c23b429cc1a1f633c0d6ee8bbfd10cdfbe4f6145be31cb13bdf79f87bdf12a3abd85e65fbd858c02bd50fe25bd31a824bd1857eabcc749fcbcac7453bc9e6e98bc90b0a3bc8781c5bbfcd59abbc6c2c6bbaadf54bba3605bbb657160bb6563aabb49c479bac6d6c8bac6ac71ba2919e1b9b21282b9839c69b978f1bfb96ffa0db91232bfb8e55231b8a2641cb88558bfb84833e9b832d350b7d97460b79152dcb737b8cab732dc51b6c4937ab68b64efb6694f53b5c7e6b8
  | 7, 11 => 0xd9137c0cd8fa7db5d8a69f11d848c9e2d8018936d7f0ecd4d7bcbfb8d7794009d74e570ad6951e9fd660aba2d4eb7512d4b72b52d44455f0d436cf52d41e742ed3d3e2c2d3796d2fd36d52f2d36c2b26d357cc4ad30a6a38d2ca2b1fd2a6e32cd11949b6d10eeb0ed0b78a0bd0b2fbe9cff10b82cfaf809ccf2e0516ceff1254ceea398cce8dcdf0cdb5173bcda55937cd9720e3cd4f2080cd43454dcc669043cbfd08b6cbef02fbcafea1f5cabefafcc9fb379ac951cb5cc8d4c5a5c8b0f4d3c89ff666c861da35c7e11b4ec7c57366c794af50c785491fc76ed2b9c7468b4cc71fc81ac7183362c6f2c7afc6d9a3e1c66f499fc6478a4cc63fb68ec6315ab4
  | 7, 12 => 0xeea663e9ee05fc0dedecc577ece046c1ecda6537ec83f7cfec834d24ec761c1eec61014eebdaeb21ea9c0e9dea843ff8ea3d9d77e967877be9060583e817cb7ce7eb30e7e79d5b38e774765be69551c9e669c3c7e621aceae5e95733e59d96b3e54ed277e4ae95b3e488aa14e485855ee3b3e221e35d0570e3247725e2fd77ace2785dd5e2664f93e1e47322e1d5d790e198b62ce183fb9de15f9569e1410c7ae0b0c46fdf47a5a2deab3724de6c73e5de1706d8de0db03bdda28608dd9cd541dd78a3b9dd580b4fdd4608afdd3e64a3dd32b8c1dd2587bbdc1bb3cddbd29b3cdba8edfedaa212fcda611c01da383ba1da36c061d9c9159dd98f9349d978335a
  | 7, 13 => 0xffabd484ff6fc038ff58e3f3ff570128ff4c5aa3fefe038cfe6faf54fe2f8697fcfad091fcecae0dfce97492fcc3aa8ffcae0856fc5153adfc2af99afba0aebcfb6b568bfb53f69cfabde7d5f9552142f9008fb6f8973bb2f88f2831f8456696f80539e8f72ec109f6d0dd36f6bce05bf6b8f1b7f6b5bc52f642186cf6080778f5ed84a4f476af49f469f19ef42bd9dcf42435d0f4081177f3cb0b4ef3b02e20f2d4a8c9f2ad99d3f264db82f261a728f21fec0bf1bbfcddf1350785f12af7d5f0c49457f05e0487efae6c75ef37a9a1eeb4623a
  | 8, 0 => 0x449d41de4488eff643cfd02242a809fe41cd32dd40f62fdf40c925683eb72f933e0800243da141243ce83b323c2af9bb3b6b92a33a1aa6c2386dc675382614fb376a4f693661bf2536496b5d36209e1534bca48e3387c5c4327c9e7a301873802d2b64b72cfda1512ce9fef52c33b3742b53794829ac83962781934226f8d6fa24f1d90e244d706722b3913a21f40ce0212bd5321f28e87e1d1de2b21c1160c61c02e4e51a44266019b15e681972832318bc18ae1742223f1703b38d16ed244d14445611141f8fdd12fd05a511c9fc59116093e110af57190f1c517e0e62c7b30db6ae630801277907695452052b8f990451cc9a02fbbdeb021cff93020fff7e
  | 8, 1 => 0x92bd460992a9353792427637907613238f9730f68dbf9f568cb80d3c8c0b847c8ac1d32889bfb9c8895dd9a188a3b6dc868acfaf861a5c8185b3ccb184d0ab2d841693fa836cb1a68130b34b811277057e67abc27a51c304773a3b4c74e4160d70e422b06ee55b736ecdfb846e04382c6bf88c416bbf6b7e6bb673cc6952e2d9690b0d39684ad96a679e3ab86608c41364d6e24c63d8096f62615f4b60c081b760546a1f5db7a25f5b1760205a0f56b156cff38d555e780a5310cae851e678cd51529dc4511c8af0509f8ca35046c4424d2f3c8a4c8d80f44b36c4a049e5240849dfd61949dab08a47e5621747b0d43a47aec13b46f3721746e757da46cd9c50
  | 8, 2 => 0xd1c37e0ed175aa0ecee4c42bcdef810bcd52d7cdcc669043cb41d630cad7f953ca5b3b4dc98e47ffc8f91191c88323f1c82a4e78c63fb68ec613a061c58557c3c4cca2acc3254894c060a091bfa320febf942fc8bf75efa6bf1a8222be620e8cbe2c3e52bcc844cbbb5f66ffba8fd8e1b9c192a0b6c414e4b5e0fc76b35ff266b2a876d2b1447d4bb0b62913af0a244eaef48215ab7128a0aa70fe3da8ff6b76a8fc3611a888922ba77db8c7a64e8b36a57263d1a3bd12ada156df129dc6e8679ce2885c9c08a19f9b94a72a9b4c7f429a31aaa698e639c8989ed46797e4107297de4ccf967edfc8966e67f095a70165956af0e4956a5a7b94acc95294213f90
  | 8, 3 => 0xff123350fa359d84f8efc2edf8350b36f303c3f4f24622c7ef2e9b0feeca28f2ed6bfb6dece046c1ebc5bbfbeb8687bae6a45857e604fcffe4386609e3cc9162e2760958df8e4de3dd44ebefdb7c6105db2c04c2d982c8fbd848c9e2d7fdd228d77ae2dbd753c3f4d5053b33
  | 9, 0 => 0xf92dd199f61649e1eab44034df3078b4d43a869fc68acfd0c0a94172ba47a138b749d50ab158ad0f8f8b65ae77cbd18262a89ff744efaef63e51fe3b3d084ce73ba45360
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0cc33cc33cc33cc335555555555555555ffffffff00000000ffff0000ffff0000aaaaaaaaaaaaaaaa33cc33cc33cc33cc0f0f0f0f0f0f0f0f
  | 0, 1 => 0xf00ff00ff00ff00feeaaeeaaeeaaeeaaee11ee11ee11ee11ccccccccccccccccffff0303ffff0303ff00ff00ff00ff00c3c3c3c3c3c3c3c3eeeeeeeeeeeeeeee
  | 0, 2 => 0xcc00cc00cc00cc002222222222222222f0c0f0c0f0c0f0c000ff00ff00ff00ffffff000fffff000feeee2222eeee2222e1e1e1e1e1e1e1e111ee11ee11ee11ee
  | 0, 3 => 0xffff0033ffff0033fc00fc00fc00fc00eaea2222eaea2222f0f3f0f3f0f3f0f3f00cf00cf00cf00cf000f000f000f000ccc0ccc0ccc0ccc03333333333333333
  | 0, 4 => 0xe2e2e2e2e2e2e2e2ffff0f00ffff0f00cccc0c0ccccc0c0cffff0f0fffff0f0f0f0e0f0e0f0e0f0e3330333033303330ff03ff03ff03ff03c0c0c0c0c0c0c0c0
  | 0, 5 => 0xff33ff33ff33ff33f0f03030f0f03030f0e0f0e0f0e0f0e0ee00ee00ee00ee00ffff3737ffff3737feccfeccfeccfeccfcccfcccfcccfcccfffcfffcfffcfffc
  | 0, 6 => 0xe0e0e0e0e0e0e0e0ffccffccffccffcc000f000f000f000f22aa22aa22aa22aa0f3f0f3f0f3f0f3faa22aa22aa22aa22aaaa2222aaaa2222ffff3333ffff3333
  | 0, 7 => 0xfff3fff3fff3fff3fe00fe00fe00fe000f1f0f1f0f1f0f1f00cc00cc00cc00cc03ff03ff03ff03fffeeefeeefeeefeeeffff0c0cffff0c0cfefefefefefefefe
  | 0, 8 => 0xaaeeaaeeaaeeaaeeeeeeaeaeeeeeaeae33ff33ff33ff33ff003300330033003355115511551155113332333233323332000c000c000c000ceaeaeaeaeaeaeaea
  | 0, 9 => 0xffff030fffff030ffff0fff0fff0fff0eeeaeeeaeeeaeeeaccc8ccc8ccc8ccc81111111111111111f0f03000f0f03000ffeeffeeffeeffee1155115511551155
  | 0, 10 => 0x33003300330033000f0c0f0c0f0c0f0cffff0f0cffff0f0cffff1111ffff1111aeaeaeaeaeaeaeaeffff0011ffff0011fcfcfcfcfcfcfcfcfff03330fff03330
  | 0, 11 => 0xf0fcf0fcf0fcf0fc00f000f000f000f0ccffccffccffccffffff0505ffff0505fcf0fcf0fcf0fcf0ffffff33ffffff33ff003300ff0033000000f0ff0000f0ff
  | 0, 12 => 0xfc00fc00fc00fcffff3322ffff3322fca8fca8fca8fca8aaaaaa22aaaaaa221515151515151515eaeeeaeeeaeeeaee3333f3f33333f3f3f0a0f0a0f0a0f0a0
  | 0, 13 => 0xffff3030ffff3030f0f1f0f1f0f1f0f1fffff3f3fffff3f3ffff0005ffff00050303030303030303ffcc0f0cffcc0f0cff0cff0cff0cff0c0f000f000f000f00
  | 0, 14 => 0xcccccc00cccccc00cfcccfcccfcccfccdcdcdcdcdcdcdcdc5555111155551111ffff1515ffff1515a2a2a2a2a2a2a2a2ffff3300ffff3300c8c8c8c8c8c8c8c8
  | 0, 15 => 0xffff0f0affff0f0a0000ccff0000ccffaaffaaffaaffaaff00ee00ee00ee00eec0ccc0ccc0ccc0ccffff333fffff333f5151515151515151f3f3f3f3f3f3f3f3
  | 1, 0 => 0xffff0e0effff0e0ef1f1f1f1f1f1f1f11010101010101010eeee0e0eeeee0e0e88cc88cc88cc88ccaaeaaaeaaaeaaaeaaaaaa2a2aaaaa2a2f0f0f030f0f0f030
  | 1, 1 => 0xeee0eee0eee0eee0ffff3330ffff3330ccddccddccddccdd3030303030303030030f030f030f030fcccc0c00cccc0c00cc88cc88cc88cc88ccfcccfcccfcccfc
  | 1, 2 => 0xffff0404ffff04043737373737373737ffaaffaaffaaffaac888c888c888c888f0fff0fff0fff0fffafa3232fafa3232fefafefafefafefae0a0e0a0e0a0e0a0
  | 1, 3 => 0xfef0fef0fef0fef0cccdcccdcccdcccd333f333f333f333f1115111511151115ffff0003ffff0003ffff003fffff003f0000f3f30000f3f3ffff0101ffff0101
  | 1, 4 => 0xfe00fe00fe00feff01ff01ff01ff01ffff1010ffff1010fafafafafafafafaffcc3300ffcc3300ffff0c00ffff0c00aaa2aaa2aaa2aaa2cdcdcdcdcdcdcdcd
  | 1, 5 => 0x5500550055005522ee22ee22ee22eeffffffff0c000c00ffff1100ffff1100d1d1d1d1d1d1d1d1fac8fac8fac8fac8ff11ff11ff11ff111100110011001100
  | 1, 6 => 0x3232323232323232ffff3232ffff32320101010101010101aaaeaaaeaaaeaaaeee22ee22ee22ee223377337733773377cccc0404cccc0404fcf8fcf8fcf8fcf8
  | 1, 7 => 0x50505050505050501ff01ff01ff01ff11ff11ff11ff11ffffc8ffc8ffc8ffc8fa00fa00fa00fa0003330333033303330c0c0c0c0c0c0c0ca222a222a222a222
  | 1, 8 => 0xf0f01010f0f01010aeaaaeaaaeaaaeaaffff0333ffff03330011001100110011dd11dd11dd11dd11ddccddccddccddcc33373337333733373322332233223322
  | 1, 9 => 0xfbfbfbfbfbfbfbfbbbbbbbbbbbbbbbbbf3f0f3f0f3f0f3f0ffff000cffff000ceeffeeffeeffeeffcccc000ccccc000cffeaffeaffeaffeaea00ea00ea00ea00
  | 1, 10 => 0xfffefffefffefffeffc0ffc0ffc0ffc0ffffbbbbffffbbbbaabbaabbaabbaabbfffafffafffafffaababababababababf030f030f030f030afaaafaaafaaafaa
  | 1, 11 => 0x3000300030003bbaabbaabbaabbaa0e0e0e0e0e0e0e0ebabababababababaff05ff05ff05ff05aafaaafaaafaaafaf333f333f333f3330c000c000c000c00
  | 1, 12 => 0xaaafaaafaaafaaafc0f0c0f0c0f0c0f000fa00fa00fa00fa0f0a0f0a0f0a0f0afaaafaaafaaafaaaa0f0a0f0a0f0a0f004040404040404040044004400440044
  | 1, 13 => 0xbb00bb00bb00bb00f300f300f300f300f0f5f0f5f0f5f0f5b0b0b0b0b0b0b0b000c000c000c000c0feaafeaafeaafeaaff30ff30ff30ff30ffbbffbbffbbffbb
  | 1, 14 => 0xffe0ffe0ffe0ffe0cccfcccfcccfcccf00050005000500050555055505550555003f003f003f003f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x4030f0c05504031506025040307050150407120c14504130f0c025040a120c00504030a110c50403070c1050403070602504030f080c50403070e0650403070d0c5040b0a09025040307080150403070605504030201005
  | 5, 0, 1 => 0x403150201504030a0905504031e20165041f070602504031e09025040a071d18504031c06025040712181450403070806504031b0c02504031a191650403060200504030902145040a12180050403151716504030a08095
  | 5, 0, 2 => 0x4030f0218504032109025
  | 6, 0, 0 => 0x4302f0a0708604072e0c0214604032d2c0c026042b0a070c02604030a2a20026040321021800604032907081760403281a1902604030a07270c604260a0218006040a0c250500604240a0518006040b070c0214604130c020014604030a0c0223604030a0722166
  | 6, 0, 1 => 0x403150c023c604300a070818604030702183b604030a0e1800604130a070c02604033a072c0c604390a070c05604030a3837186040336150e17604031a080c35604030a0c3400604030c023314604031e070c0560403070c321460430070c311460430071816146
  | 6, 0, 2 => 0x403492d2c0c604030a070c48604030c4700146040a0725021860403150c05146040a460c25006040307024544604030a070c43604030a0702426041f0a070c02604031a0c0241604030a07401860004030a0902504033f1a0c02604033e080c00604030a080c3d6
  | 6, 0, 3 => 0x4030a531800604390a080c00604520a07080c604033e080c20604035120023b604500a070218604031e080c00604034e1a0c4b6044f0a070c02604030a2d0818604034e1a4d0c604030a070e4c604030a150c4b604301e070c02604240a1816006040a074a02186
  | 6, 0, 4 => 0x4035f0c025e60403075d473c604031e080c206045c0a070218604035b1a021860403361705006045a59070c026040a0c020058604030a070c47604032f0257006040336170256604550a0c0200604030a074d18604031e070c16604030c170233604540a07184b6
  | 6, 0, 5 => 0x4033e08370c604030a652002604030a51204b604300a076418604031517024460403070c631460403512005146040307620c14604033607020160403150c17056040321070c05604260a070c056040a0c026100604030a080c56604300a07120c604030a604c026
  | 6, 0, 6 => 0x4260a080c00604540a0708186046d0a2e0218604030a074c026046c0a070c02604031e20026b6046a0a070c0260403690c0268604390a070c53604300a080c006040307021867604030c02003b604660a070218600040a071218504032f07085760403081800146
  | 6, 0, 7 => 0x4300a31180060403512002676040336074017604710a070518604300a070e0c604033e077002604030c20023b604035115170260403360e17006046f0a07080c6040b0a0218006040349072c0c60403070e1814604390c020014604031e08370c604030a6e0c026
  | 6, 0, 8 => 0x4030a07754b604031e077002604240a5b0c02604300a077418604030a0c4b00604730a070c02604032f150218604300a077218604030a4d0c00604030c025614604540a0c4b00604030a20056b604131a0c0235604030a32180060403150e0c176040307080c3b6
  | 6, 0, 9 => 0x4030a07087b6040b1e070c02604300c020014604033607174b6047a0a070c026040a072e0818604030a1c0218604030a09026b604030a070c7960403281e20026040a782e0218604300a077702604030a0876006040a07080c25604240a07081860004030706025
  | 6, 0, 10 => 0x4030c160014604300a800218604030c0200676046f070c02146047f0a070c02604031a0c19056045c0a07080c604035b1a080c6040a070c027e604240a0c4b00604260c02001460403070c7d7c60403075d053c604240c050014604710a071816604032120026b6
  | 6, 0, 11 => 0x40307400c146040321070c0260403070c0201604030a0708756040b0a070c056043007080c14604030e0c0014604032f075d026040a08840c0060403170200446040338370c14604030a070883604540a080c0060403070c8214604300a070c8160403361a19026
  | 6, 0, 12 => 0x4134e1a0c026042436170200604032d080c146040336070817604030a072718604030a0c05336040307080c67604070c25021460424070218146040a070c8a02604030a0889006040a072e0c05604030788023c604030a087000604870a0c0200604030a860c856
  | 6, 0, 13 => 0x403074d0c14604030a78088c6040b21070c02604031e07051860454070c4b14604030a070e7060403073218146043007311814604030c530014604072e021814604031a0c028b604712f070257604030a2d89026041f0a150c02604030708174460403361502456
  | 6, 0, 14 => 0x40a072e0c16604240a070e0c604030a074318604030a070c536041f0a070218604031a088f0c6045c070c02146048e0a070c02604033f1a0218604240a070c16604300a070c32604030a07088d60403070c4b14604870a07080c604130a070218604030a0772186
  | 6, 0, 15 => 0x403152c0c02604031e0718166040395072c18604030a1c080c6040329071705604730a070c63604031c170244604030a070894604039302185e604032d080c176040a92070c0260403361c1702604301e070218604030a91900c60403511e2005604030a0718486
  | 6, 1, 0 => 0x4030a070c9c6049b0a070c026049a0a070c026040378028c146040b0a20026b604300a0712186040a070c0299604980a070c026045407080c146045a590702186040a07840c02604031a0c0535604970a070c02604030a074718604030a070896604030a0f0c026
  | 6, 1, 1 => 0x4030a080c23604300a0818006040b0a070c02604039f1a080c604130a0c0200604030a0c7200604390a0c0500604034e1a0818604031e0c0500604030a079e02604030a150818604031a0c029d604034e1a4c0260403070889146040307087014604030a0719166
  | 6, 1, 2 => 0x403361e20026046f0a070818604032d082c0c6040a25021800604031e0c2005604031c0c0214604030a07a1186040349072c18604033e070218604030a0708a0604710a0c02006041f0a0c0200604033602450060403071834146042407080c146040a070812186
  | 6, 1, 3 => 0x4033e512002604a30a070c02604390a07021860403952c0c006041f07170244604031e070218604030a78728c604130a07080c6041f36071702604030a07404c604a20a0c020060403383e370c604300a070e1860403150c0245604030a0c0556604030a0c48006
  | 6, 1, 4 => 0x403070c02a76040393080c5e604031502181460403a6070c02604030a077918604300a0c0500604a50a070c4b604030a184b00604030aa43718604030a0c4700604710a07080c604032f0705576041f0a07080c6040305180014604033607084560403360717486
  | 6, 1, 5 => 0x41f0a1c0c0260403070c053b6040a0702187e604033e070c4b604304e1a0c026040307061702604030a07ab0c604300a150c026046f0a070c05604302f0702576043002180014604730a07400c60403aa071702604030a074d4c60403a9070ca8604260a0c05006
  | 6, 1, 6 => 0x4300a0c1600604031e070c4b604033615081760403070c7214604034e1a0c16604030a07620c604300a078118604030a4c0200604ac0a070c4b6046a0a0c0200604030a150c1660430360a0708604032f0757166040318160014604390a0c53006046f070218146
  | 6, 1, 7 => 0x403072c0caf604030a070cae60403074018146040315170218604a50a07080c6040321070218604260a070218604030a08180060430070818146040a070c2505604240a070518604030a150e0c60403492c0c0060413070c02146ad030a0c0200604033e0c02006
  | 6, 1, 8 => 0x403070201504030a07084c604520a070c02604033e0c2002604300a5120026040a070cb10260403070c4814604300a07400c6046f0a070c16604030a2d0218604030a5109026040a072e051860403070c4314604030f0c02356041f070c0214604030ab020026
  | 6, 1, 9 => 0x4300a0732186040307184b14604030a070cb460403070c4714604031e780c026040a07460c25604030a0c7900604030a512016604030a07b30c6040a080c2500604240a081800604035b1a0c05604030a0708b26040321512002604030a6e080c604030a070e186
  | 6, 1, 10 => 0x4030a07b8186040a072e1816604030a7802b760004030f0c02504030a075318604300a070c4b604b60a070c02604390a07080c604031e07080c60430070c0514604030a510e20604030a370cb56048e0a070218604030a0c0256604240a071816604ac0a07080c6
  | 6, 1, 11 => 0x40a070c0261604240a0c02566040307170544604030a2d0c4b6040315080c146040a070c02586047f0a0c020060403070c0567604030a0708b7604032f070257604033e370c02604550a070c026040a9207021860403071702ba604031e0c02b96040a072e0c316
  | 6, 1, 12 => 0x40c2502001460424021800146040307081814604034e0f0c026040a0c8a02006043036071702604033607060260430070c1614604030a0c090260403bc07170260403074c0214604031e370c02604030a78058c60403210c020060403bb074c02604030a1589026
  | 6, 1, 13 => 0x439070c02146040315080c1760403362d1702604032107080c604032f073257604260a07080c6040336071716604300a78028c604030a370cbf604300a07080c604031a190218604030a0e0c006040307080cbe604033608170060403070602446040349070cbd6
  | 6, 1, 14 => 0x4710a021800604500a070c02604030a07c24b60403070e1744604030a788c16604030a0702c1604240a0c1600604030a074089604030c4b001460403a4370c14604870a080c006040b0a070218604030a1c0c056040351082014604030a721800604032f0702c06
  | 6, 1, 15 => 0x4540a0c0200604030a07894b604030a7602b9604031a4d0c19604a30a070218604030a07704b604030a07c30c604030a0708766040307087b146040b0a512002604030a074d0c604030a021833604540a070c4b604030a073218604031c021814604240a0e0c006
  | 6, 2, 0 => 0x4240a070c4b604035d02003c60424070c0514604300a070c64604c50a070c02604300a051800604030a08206b60403072c0cc46040a0c0200996040307088314604034e1a051860403291517026040a840c02006040a07120c18604710a070818604030a1505186
  | 6, 2, 1 => 0x40b0a0c0200604030a0cc600604130a070c05604980a07080c60403281517026040a0708840c6040307170244604304e1a02186046d0a2e0c02604032d0c02146040315082c0c604300a1502186046f0a07051860403070c0267604660a070c02604030a0708c26
  | 6, 2, 2 => 0x4031a080c19604031a8f0c02604300a0c3100604300a1816006040307721814604030a071863604710a070c05604870a070c0260403070c0602604034e1a18166041f0a070c0560403360705456040307085d3c60424080c0014604030a151816604031a0218356
  | 6, 2, 3 => 0x40b0a07080c6040307cb0c7c604032d0c17026046f0a071816604300a070c7460403070c53146040a070cca0260403c907c80c604710702181460403930c055e6041f07021814604032f150c02604300a070c726040a07c70c4b6042436071702604030a0c32006
  | 6, 2, 4 => 0x4030a070602604710a070c16604030a080c33604030a07b318604cc0a070c02604033e0708186040a072e080c604030a1c0c026040336170233604390a021800604550a0c0256604031e0218006040a782e0c026040320026b14604030a071834604300a0740186
  | 6, 2, 5 => 0x40307080ca760403a607080c604030a0708c06040a07c7080c6040a072e3118604300a07184b604b60a070218604300a800c02604031e0708186043007051814604030a0218566040336151705604031e2002186040307471814604031e78021860454070c02146
  | 6, 2, 6 => 0x403511e08206
  | 7, 0, 0 => 0x4030a0c02006b70403070c7b0214704030a070c4b85704034ebb070c02704030a070e0c89704030aa4780c02704034e1a080c027000424070c0214604030a0cce02007040336a407170270403360a170200704030acd070c02704030a070c02b5704030a07081800704030a0c17050070004300a0218006
  | 7, 0, 1 => 0x40349072c0c02704030a5b0c2002704030a07400c1470403365b07170270004030a181600604030a150c1702700046f0a07021860403210a070c0270403951e070c02704030a070c571670403360a150c057040b0a51070c02704034e070c0214704030a021800b9704030a07760c02704030a070c72187
  | 7, 0, 2 => 0x4030a0c20026b704030a5b07080c70004130a070c02604030a780c026b7040395070c0245704032f0a071702704030acf07021870403070c028314704030a075d0218704030aa4070870704030aa40c02b970004031e070c05604030a07082018704030a51200214704030a78070818704710a070c02187
  | 7, 0, 3 => 0x41f0a070c02600040336070245604030a07080c6b70403360a07051870004030a074018604030a07d1021870403360a071902704030a0cd00200704030a07080cce704030a3808370c704030a070218af70403360a070817704300a072e0218704030a070c190570004300a0708186040307170218577
  | 7, 0, 4 => 0x403930c025e604030a0e0c1700704710a07021857704030a0760021870403280a0c02007046d300a070c02704030a93070218704030a2907080c704030a0c024b0070004030a070c48604030a5108200270403511e070218704030a070c0256704030a0708400c704030a0717021870004710a070c026
  | 7, 0, 5 => 0x4030a51172002704030a0c050068704030702180014700040395072c0c604033607082c0c70430360a070218704390a070c02b9704033807080c14704030a07400c17704032f0a021800704039507021814704300a070c0518704030a07021822704030a07080c85704030a070c4b1470403490a0708187
  | 7, 0, 6 => 0x403d30a074c02704030a070c028b704030a5107190270403283607170270004030a07184b604540a07080c4b70430950a070c02704030abb0c020070004030a070c47604030a78070c05704030a070cd202700040307051814604134e0a070c02704030a07083718704030a3807700270403075d0c023c7
  | 7, 0, 7 => 0x4035b070c0214704033f0a070218704032f0a07081870403950a2d0c02700040336151702604030a070c05b9704030a91070e0c70403072002181470403780702181470403280a07080c70403360a07181670403075d0c051470004300a070c0560403950a080c00704030a51070518704300a070c02007
  | 7, 0, 8 => 0x4030a15080c60403070c026b1470403950a070e0c70403362f070c02704030a070c174b704260a0c020068704300a070c200270403070cce021470403071a0c023c704300a78070c0270403070c02146770403070c170514700043007021814604030abb0c2002704030a07088f0c704030a070c16007
  | 7, 0, 9 => 0x4030718161460403071a0c0514704240a0c020014704030a077d02187040307400c021470004034e1a080c6040393070c0514704030a5d0c0200704032f070c0244704030a07021868704030a070cd402704030a070e0c00704039507170218704300a070c1816704300a51070218704030abb07080c7
  | 7, 0, 10 => 0x4300a070c16604033607081702704030a080c00b9704030a51071816704030a1a0c1902704030a0702185e70403360a0c05007040307880c021470004030a074c026040329070c0214704030a071a0c4b704030a070c2016704030a072c0218704030a0c0200af70403360a0c0256704030a78070c167
  | 7, 0, 11 => 0x4030a07085d0c70403490a080c00704240a080c0200704034e0a021800704030a930c0200704030a070c0535704030a3a070c0270403511e0c0200700040a0c25020060004240a021800604030a070e0c20704030a072d080c70004030a070818604031e070c0218700040349072c0c60004033e070c026
  | 7, 0, 12 => 0x4030c0500146040328070c021470004390a070c0260403070c024b14704030a07080caf704030a070c02c070403d60a070218704d5300a07021870004031e070c0260403950c020014704032f0a070c05704030a070218b7704030a150c0244704030a78077218704034e361a0c02704030a070c473c7
  | 7, 0, 13 => 0x4030a070c5302704032f07021814704030a070c029d704034e0a074c02704030a930c200270403071a0c170570004030a0c4b00604030a91070c02704240a0c170200704030a070c1902704030a07080c1770004030a51082060403070c7d023c70403490a2d0c02704300a5907021870403511e0c20027
  | 7, 0, 14 => 0x403d70a07080c704030a0705188c704030a9f07080c704302f0a070c027000403150c0214604030a0760080c704034e0a070818704030a07021844704030a9307080c70403070c025e3c70403511e07080c7040329070c1702704030a781a0c02704030a510c050070403360a07021870403a90a070c027
  | 7, 0, 15 => 0x4032f0a070c16704034e1e070c0270403360a512002704030ad9070218704030a07024518704034e0a1a0c05704030a510c200570403360a07400c704030a0c0200d87040307080c0014704030a070c53b9704030a072c0c4b70403070c05145e704039507080c14704030a2a070c02704030a1e0702187
  | 7, 1, 0 => 0x424950a070c02704030a0740c80c704030a51070218704030a07dc021870403db0a070c02704030a2c0c0200700040336170200604300a0702188c704030a511e200270403070cda0214704030a78070c02704030a0c7d0200704030a07051857704030a080c1800704030c0200b91470403950c1702007
  | 7, 1, 1 => 0x40307400c14604030a070c02e1704030a070e0c187000403150c1702600040321070c02604030a070c02e070004260a070c0260004240a070c05604030a07892002704030a070c02df70403690a0c0200704030a070cde02704030a080c00dd704030aa40218007040307080c20147040336070c023c7
  | 7, 1, 2 => 0x4030ace02180070403d30a600c02704030acd070218704030a1a0c0235704030a07080c6870403360a070c4b704032f071a0218704039507080c17704300a070218577000403512002146040351070c023b70403c90a07400c704030a930c023570403383e07080c7040336070c0514704030a07188c167
  | 7, 1, 3 => 0x4034907080c147040307600c0214704030a07080c5e704034e07021814704033ea4070c0270004030a070e0c604030c02001435704030a0c0268b9700040336070817604030ae307021870403070c02e214704030a0218006b704030aa4200218704030aa4074c02704030aa4780218704030a07080c7d7
  | 7, 1, 4 => 0x4030a070c02e4704031ea4070c02704030a1e0c02007000403070c4b14604034e0a080c00704030a0c02004470004030a077218604030708370c14704030a1c070c02704030a070c053c704304e0a070c0270004240a080c0060403490a078902704030a070c7daf704030a07185716704030aa40708187
  | 7, 1, 5 => 0x4030a65070c02704034e0a070c16704030a51070c4b70004710a07021860403d60a07080c704030a86070c0270403070218143c7040336070c17057040351070c051470403070c1702af704035f070c0214704032f070c0257704030a070c0235704030a070c02e5704030c02180014704030a0708ce187
  | 7, 1, 6 => 0x4030a380702187040307600c1702704030a1e0c2002704030a070c471470424360a0c02007046d300a070218704034e0a070e0c704030a0705180070004030a20026b604035b1e070c02704033607170244704032f0a070c02704030a0c02450070403070ce6021470004030a070c53604030a3e07080c7
  | 7, 1, 7 => 0x4030a070c027c70430950a070218704030a07200518704030a07890218704030a7807051870403291e070c0270004540a070c02604030a07700218704030a070ce702704030a071502187040307080c1814704030a070218bf704030a1e07080c704030a07080c44704034907080c17704031e070c026b7
  | 7, 1, 8 => 0x4030a0708184b70403365107170270004300a070518604032f0a0702577040351070c02677040307080c147c70403a407021814704030a02180014704030a5b070c0570403e90a070218704300a07021800704030a07080c45704030a070c1748704030a070c02dd704039507082c0c70403e80a070c027
  | 7, 1, 9 => 0x403360a1c0c02704032f0a070c32704030a07181600704034e0c0200147040336070e0c17704030a07080cc4704030a07400c70704030a760c0200704240a070c0218704300aa4070c02704030a070c056b7000403075d023c60004240c020014604030a51780c0270403360a071705704030a385120027
  | 7, 1, 10 => 0x4300a070c3118704030a080218007040a072e0c021870403d6070c021470403281e070c02704030a510c02b9704030a29070c05704030a1c0c024470403362f07021870403ea1e070c02704300a072002187040307ce021814704030a070c0263704300a78070218704030aa4080c0070004031a0c19026
  | 7, 1, 11 => 0x4030c0200143c70403070c17025e704030aa4070e0c704030aa4080c207040336070c0214704030a38070c4b704030a07201816704030a7807181670403070c0214eb704030a07080cb5704030a070c7b02700040b0a070c02604030a07081814704300a070cce0270403952f070c02704030a070c32187
  | 7, 1, 12 => 0x403280a070c05704030a5b070e0c704034907082c0c704033e07080c02704030a070c0283704030a0c0200567045c0a070c02bf704030a070e021870004300a070c31604034e07080c147045a300a070c0270004300a07181660403070c021444704030a170218007040321070c026b704030ae307080c7
  | 7, 1, 13 => 0x4030a07190218704030a0708171870004030a150c05604030a0c7002007040307080c143c704034e951a0c0270403d6070c1702704030a070218c070004031e070218604390a0c0200b970403950a150c0270403070c470214704032f0a070518704030a380c020070403360a150218704034e1a0c19027
  | 7, 1, 14 => 0x403511e2002604030a071a0818704030a3807080c704302f0a070218704030a0c2002bf70403360715170270403070c170244704030a080c4b00704030aa408370c70403a40c020014704030a380c2002704030a781a021870004034e1a0c056040307cb080c14704031e07080c02704030a0c8902007
  | 7, 1, 15 => 0x4032f0a071816704030a07ec0218704030a07080c8c70403e3070c0214704300a070c0214704030a07080c897041f360a070c02704030a078d0c0270403a40c200214704030a07080c70704030a0715080c700040329071702604030a07080cbf704030a780c028c704030a0c025700704030a0c0500b97
  | 7, 2, 0 => 0x4030a070c63604030a070c026770004030a512005604030a5b070c02704030708021814704030a075d024470004031a0c023560403950a512002704030a7807021870403a407080c14704030a080c001470403950a07400c7041f0a070c0244704030a0218006870403360a070820704030a075d0c057
  | 7, 2, 1 => 0x4030a070218b9704030a07170244704300a07080c027040395070c023c70403511e070c05704030a070c026b704030a0e0c020070004030a081800604030a074d0c19704030a070c9402704030a07080c57704030a38370c02704030a07de021870403490a150c02704030a070c161470403075d0218147
  | 7, 2, 2 => 0x4390a0c0200604039307021814704030a07082c1870403e3070c1702704300a070c17027040336070e170270403950a070c4b70403490a07021870403070c05001470004031e0c0200604030a070c029670403071702181470403a90a070c4b704030aaa070c02704034e0a070518704030a93070c057
  | 7, 2, 3 => 0x4030a0c530200704030a07080e0c704030a0737021870403d34e1a0c02704030a0c05180070004033e07080c604030a070cd0027040336072c0c02704034e1a0c0235704030a0c190200704030a080c170070403071a0218147040338070c0214704030a070c4b0070004030a070e18604030a2d080c027
  | 7, 2, 4 => 0x403070c20051470004031e0c200260403070c8902147000403070c4714604030a074d0c0270403360a15080c70403070c700214704030a070c1716704300a071a0c02704540a070c024b7040307150c0214704030a3a07080c704304e0a0702187040b0a070c026b70403070c02bf1470403360a0218007
  | 7, 2, 5 => 0x4032f0a070218704030a071a0c16704034e0a071816704034e1a0c02187040307080c4b14704030a0c5300b970004031e07080c60403d30a07021870403280a070c02704030a150c0218704032f07021857704030a07021835704030a070c204b70004030a0c0256604030aea070c0270403070c028c147
  | 7, 2, 6 => 0x4030a070c055e70403071a170218700040336071705604030a07a00c02704030a780c020070004032f07025760403360717020070004030218001460403360a07081870403a90a07080c704033695071702704030a070c0568704030a07080c19704030a078f0c0270403490a2d080c704300a0c0218007
  | 7, 2, 7 => 0x403e80a070218704030aed070c0270004260a0c020060403361e070c02704030a070c4ba870004240a0c050060403077d0218147040307150c170270403490a070c4b704035d0c02001470004300a0c020060424950a0c0200704030a0c181600704030a5102180070403080c0200147046f0a070c02187
  | 7, 2, 8 => 0x4030a51200218700040307081814604030a517802187040336070c0245704030aee07021870004030a0c1600604030a080c0068704030a07400c18704030c17020014704030a07370c4b704034e0a0c0500704540a07080c0270403070218145e704033607172002704300a07080c1870403950a0708897
  | 7, 2, 9 => 0x4240a070c02147040336150c021470004030a0e0c00604030a5107081870403930c020014704030a082c0c00704030acf070c02704033e51070c02704300aa407021870004030a38370c60403490a0c0200704030a07ef021870403d60a070c05704030a7807080c704034e0a1a021870403070e0c02147
  | 7, 2, 10 => 0x4300a07ce021870403952f070218704034936071702704030a070c0544704030a07080cb97040395070e0c17704030a86070c4b704030a070c02f0704030a070e900c704300a072e0c0270403070c47143c7040307085d0c1470004300a07080c6000403070c023b604030a070c02ba704032f0a0732187
  | 7, 2, 11 => 0x403d30a0c0200704240a07080c02704030a070c184b704033607021814704030a0c020035704030a0717700270004030a2d080c604030a0c0200e470403070c05181470403930c200214704030a1e070c05700040336070e1760403070c1902147040307080c1714700040a070c250260004240a0702186
  | 7, 2, 12 => 0x4030a073218604032f0a0c020070004300a073118604030a070c054570004030a0c53006045a300a070218704030a07080ca8700040a072e0218604030702181444704030a070c0222704039307080c1470403d70a070c02704030a9f070c0270403bc0a070c0270403490a07080c704030a07400c637
  | 7, 2, 13 => 0x4030a0702183c704030a070c02f1700045c0a070c02604030a5f070c0270004035b1a0c0260430070c02181470403070245181470004030a070c4b604240a070c17027040336150c170270403360a080c0070004030a074d0c60403280a07190270004540a070c4b60430360a070c0270403071a080c147
  | 7, 2, 14 => 0x4030a0705181470403070c181614704035107021814704033f0a070c02704032f0a07080c70403360a070e0c704030ab0070c02704030a0c0200dd704030a8607080c7040378070c021470403d30a07080c704030c7d02001470403360a2d0c02704030a07080c35704030c0200681470403360a070c167
  | 7, 2, 15 => 0x4034e070c0514704034e0a074d0c704240a0c021800704030a07080c1870403071a080c17704030a070c02b270403070c02b914704030a38070818704300a51070c0270403383e070c027000403080c0014604030a070c4c02704030a070e0c487040336071702187000430070c0214604030a070c02417
  | 7, 3, 0 => 0x4030a51070c16700040307170244604030a07080c7c704030a0708188c704300a070218147040349070c021470004540a07080c60403360a1517027040307080c7d14704034e0a070c4b7000403070c16146000403070c0267604032151070c02704030a7802188c704030a02185700704030a51080c007
  | 7, 3, 1 => 0x403070c05143c704030a5b07021870403360c020014704030a070c02f2704034e0a1a080c704030a51070e0c704030a51080c207040307370c021470004030a78028c604030a07080cbd7040307080c145e7000403070e0c1460403381e070c0270403690a070c027040307082c0c14704030a07080cdd7
  | 7, 3, 2 => 0x4030a0740021870403d3070c021470403490a072c0c70403070c02143570403070c0214e5704300a07080218704d5300a070c02704030a0702186b70403d3bb070c02704030a070c02b7704030a78070c72704030a0708185770004030a070889604030a07181614704030a0717051870004030a0708706
  | 7, 3, 3 => 0x4030a070c058c70004030a1c0c0260403280a150c02704030a070c0244704033607080c14704030a07150c05704300a071702187040349070c1702704030a070c0248704030a0c02003c704030a2907021870004240a07080c604032f070c0214704034e36071702704030a071a0518704300a59070c027
  | 7, 3, 4 => 0x403950a021800704030ad9070c027045c0aa4070c0270403071a082c0c704030a07171816704300a071a0218704030aa4070c4b70403f40a07080c704030a07f30c0270403360c170200704030a5108370c704030a0c05001470403510c02001470403284e1a0c0270403360a078902704030a5120026b7
  | 7, 3, 5 => 0x4030a07cb080c704030a071a181670403510c200214704300a070c028c70403c90a070c02704030a07080c3c704030a150c0214704030a070e171870004030a05180060403280a07021870424360a070c02704030a070c0557704030a070c4702704030a38080c0070403070c02147c704030702188c147
  | 7, 3, 6 => 0x403950a07081870004034e1a0218604030a070c8c16704030a51077002704030a7802180070403360a0c0233704030abb07021870004030a150218604030a38080c20704033607080c1770403950a074c02704030702185714704035107080c14704130a070c0235704030a070cce4b704030a070c02c47
  | 7, 3, 7 => 0x4030a15080c02704032f071a0c0270403280a512002704030a5b0c0200704300a070c02577
  | 8, 0, 0 => 0x4030a071a021870004030a38070c02704030a070c02188c80004030a070c0500704030a07080c170280403360aa4070c0280403950a070c020080004030a071702187000403070c02143c70004030a07080218704034e0a51070c0280004030aa407080c70004034e070c021470004030ae3070c0270004030aa40c2002704030a07080c02148
  | 8, 0, 1 => 0x4030a080c0200704030a070c02145e8040349950a070c028000004030a02180060004030a070c0257704030a51a4070c0280004030a07080c4b7000403a4070c021470004030a0c020014704030a070c02185780004030a070c200570004030a070c890270004030a070c7002704030a071a080c0280403950a070c200280004030a070c02bf7
  | 8, 0, 2 => 0x4030a070c051870004030a070c190270004030a07080c17704030a070c02180080403950a070c02188000004031e070c0260403360a070c02148000403360a150c0270403d3950a070c0280004030a070e0c027000004030a070818604030a07082c0c0280004030a0c1702007040328360a070c02804030a51070c026b80004030a07080c147
  | 8, 0, 3 => 0x4034e0a070c190280004030a78070c027000004030702181460004030a0c02006870403360a070c1702804030a51070c021480004300a070c0218704030aa4070c7002804030a070c200218804030a78070c0218804030aa4070c02bf80004030a071a080c70403360a07080c02804030a38a4070c028000403360a07021870403280a51070c028
  | 8, 0, 4 => 0x40393070c021470004030a07082c0c7000403490a070c02704030a51070c17028000403070c17021470004034e0a070c0570004030a070c02b9704030a5107080c02804034e950a070c028000004030a080c006000403075d0c02147000004300a070c0260403360a071a0c0280004030a070c181670004030a51070218700040307080c02147
  | 8, 0, 5 => 0x403070c02145e704034e0a070c023580004030a0702188c7000403070c7d0214704030a3807080c0280004030a510c02007000403071a0c17027000004030c0200146000403360a07080c70004032f0a070c027000403d30a070c0270004030a070c0235704032f0a070c02188000403360a0c02007000403071a0c02147000004030a070e0c6
  | 8, 0, 6 => 0x4030a070e0c170280403950a070c021480004030a070c023c70403d30aa4070c02804030a511e070c0280403360a51070c02800040336070c02147000004240a070c02604034e0a070c021880004030a0702185770004030a5107080c70403360a070c024480004034e0a1a0c0270004030a510c200270000040307080c1460403d34e0a070c028
  | 8, 0, 7 => 0x403950a070c170280004030a0720021870004030a7807021870403950a070c02af804030a070cce0218804030a07080c0200804030a070c2002148000004030a07051860004030a0702180070004030a3807080c7000403950a070218704030aa4070c0218800040336070c170270004030a070c0514700040351070c0214704030a070c0200148
  | 8, 0, 8 => 0x4030a29070c02704030a070c1720028000004030a07181660004030a071a0c0570004030a07400c0270403360a07150c0280403950a071a0c0280004030a070c026b70403950a07600c0280004030a070cce027000403360a071702704030a07080c200280004030a070c17057000004300a07021860004030a5b070c02704030a070c1702008
  | 8, 0, 9 => 0x4030a07080c007000403950a07080c7000004034e1a0c0260004030abb070c027000004030a150c0260004032f0a070218704030a070c02181480004030a070e0c177000004030a0c05006000403280a070c0270004030a070c024b7000403950a0c0200704030a0708370c02804030a3851070c0280403490a07080c02804034e0aa4070c028
  | 8, 0, 10 => 0x4030a93070c027000403511e070c027000004030a512002604030a071a0c0218804034e0a070c02148000403360a070c057000004030a07400c60004030a070c02af70403360a070c02008040336950a070c0280004030a075d0c0270004030a07080c20704030a070c17021880403284e0a070c0280004030a0c0200b9704030a07080c02188
  | 8, 0, 11 => 0x40349360a070c028000403070c200214704034e0a070c170280004030a51070c0570004030a0c0218007000004030a070c4b60403950a51070c02800000403070c051460004030a0708370c7000403070c020014704030a070c02143c804034e0a07080c02800040395070c02147000403490a07080c70403360a070c200280004034e0a0702187
  | 8, 0, 12 => 0x403950a070c8902804030aa4070c17028000403d60a070c0270004030a07ce021870403360a070c021880004034e0a0c02007000004240a0c020060004030aa407021870004030a072c0c027000004033607170260004030a070c7d0270004030a07080c1870004030a070c0268700040395070c1702704030aa4070c0214804030aa4bb070c028
  | 8, 0, 13 => 0x4030a0702181470004030aa40c0200704034e360a070c02804030a07080c024b80004030a070c0245704030a51070c02188000403070c02181470004030a1e070c0270004034e0a07080c70004030a070c0244704030a5b070c17028
  | 9, 0, 0 => 0x403070c021460403360a070c0270004030a07080c60004030a0c0200604030a071a0c02704030a070c1702704030a07080c0270004030a070218604030a070c0214704030aa4070c02704034e0a070c02704030a070c0218704030a070c200270004030a070c05604030a070c020070403950a070c027
  | 9, 0, 1 => 0x4030a51070c027
  | 10, 0, 0 => 0x4030a070c026
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcf0cf0cfc1f87f8affaff8fc3e6019a44a44b5ce638fbffffff000140000fff000fffea00005bb5bb4a319c704500500703c19fe630f30f303e07807
  | 0, 1 => 0xcc3cc3cc3ff8007ffffffce31fe704fccfcccdc3fe019accacc8c3de67e6fff103fffea1801fccfccfc01ff8009c39c3bc03e1fe1ffffffce3dfe7e6
  | 0, 2 => 0xaccacc8c01e6000533533420018000cc0cc0cc01f87e003303303fe007fffff003fffea0007fff533ce3cb8000cf0cf0fe03f9fe1033033323c01fe6
  | 0, 3 => 0xfff033fffea0019eccecccc01fe000dfb533ce30b8000cf3cf3cfc3f87f9cc0cc0cc3df8006cc0cc0cc01f8000accacc8c01e67e053353373c219819
  | 0, 4 => 0xdf3df3ce01f87e0fff30cfffea7800acc20c8c3ca6006fff30ffffea780730f30f303c0780653053073c019818fcffcffc03ff8018c08c08c01e07e0
  | 0, 5 => 0xffffffffc3ff819cf0430cfc0b8018cf0cf0ce01f87e0fccfcccc01fe000fff737fffebb81bfccfcccc3dfe7e6eccecccc3dfe7e6ffcffcfffdffffe
  | 0, 6 => 0xcf0cf0ce01f87e0fccfccfc3dfffe6003003003e0000753353342301870433f33f33fe0781f5bb5bb4a019c0005bb5334a3098000fff533fffeb9819
  | 0, 7 => 0xffffffffc3ffff9fccfcccc01fe00030f30f31fe0781f000000003c007e613313333fe01fffffffffce3dfe7e6fff20cfffea6006ffffffcffdfe7fe
  | 0, 8 => 0x5bb5bb4a3d9c7e6fff7bfce3dbe70653353373fe19fff03303303c200019a44a44b5c26381953353373c019818000000003c00006dfbdfbce31fc7e4
  | 0, 9 => 0xfff103fffea1807ffcffcffc1ffff8ffffffce31fe7e4accacc8c31e67e400000031c201819cf0400cfc0b8000fffffffe3dfffe600000031ce018fb
  | 0, 10 => 0x50050070001980030c30c303c07806fff30cfffea7806fff000fffea18197bf7bf4a3d9e706fff000fffea0019efcefccffdfe7feffc530ffc0b9818
  | 0, 11 => 0xcf0cf0cffdf87fe03003003c0007f8affaff8fffe67fffff204fffea3803efcefccfc1fe7f8ffffffffffff819fcc500fc00b9800000cf30001587ff
  | 0, 12 => 0x3003003fc007fefff533fffeb9800efcefcce31fe7045bb5bb4a319c00020420431ce0381bdfbdfbce3dfc7e6533df373c359ff9cf0cf0ce01f8700
  | 0, 13 => 0xfff430fffeb8018cf0cf0cfc3f87f9fffdf3fffff9ff9fff000fffea0003103103300201801fcc30cfc3ca7806fccfccfc3dff80630c30c300007800
  | 0, 14 => 0xaccacc8c3de6000bccbccbc3de7fe6accacc8dfde67fea44000b5ce21819fff204fffea381b5b35b34a0198700fff500fffeb98008c88c88c31e47e4
  | 0, 15 => 0xfff30ffffea7804000aff0001467ff5bb5bb4bff9c7ff033033023c007e68c08c08c3de07e6fff533fffeb981f840840b5c2618f9df3df3ffc3f9ff9
  | 1, 0 => 0xfff30ffffea6006cf0cf0ffc3f9ff900000001c000018fff30fce3ca6006088088083d847e65bb5bb4a319c7e45bb5b34a3198700cf0cf0cfc1f8018
  | 1, 1 => 0xffcffcce01fe7e0fff530fffeb9818accacc8dffe67ff43043043c018018103103303e01807acc20c8c3ca6000accacc8c31e6704afcafc8ffde67fe
  | 1, 2 => 0xfff204fffea200273773773ce1b81bfffffffe31fff048c88c88c31e4704cf3cf3cffff87ffdfb533cff0b8018ffffffcff1fe7fccf0cf0ce01f8700
  | 1, 3 => 0xffcffccfc1fe7f8accacc8c3fe67e753353373fe1981f00000031ce0181bfff003fffea0001fff033fffea001f000df3000159ff9fff000fffea1801
  | 1, 4 => 0x3303303fc007fefccfccfc03ff801fff000fffea0018dfbdfbcff1fc7fcfcc500fc3cb9800fff20cfffea60005bb5bb4a019c700accaccbc3fe7fe7
  | 1, 5 => 0x1ce000fb533533423c187e6ffffff000146000fff000fffea18008c08c0bdc3e1ff9dc8dc8cc31fc7e4fccfccfdc3ff819000000300001800
  | 1, 6 => 0x53353343c018018fff533fffeb80180000003002018015bb5bb4a3d9c706ffffffce01fe00053353373ce198fbacc2048c3ca2002efcefccff1fe7fc
  | 1, 7 => 0x204204300e0380303303333fe01fff03303333fe01ffffccfccfc31fffe4dc8dc8cc01fc00013313333c20181920c20c003c060065b35b34a0198000
  | 1, 8 => 0xcf0000cfc0a00187bf7bf4a319e704fff133fffea181900000001c200019accaccbdc3e7819accaccbc3de7fe653353373ce1981b533533720019800
  | 1, 9 => 0xdfbdfbfff3fdffd5bb5bb7bf39df1ddf0df0ffc1f9ff8fff000fffea0006ffffffcffffe7ffacc0008c3ca0006fffffffe31fffe4dc8dc8cc01fc000
  | 1, 10 => 0xfffffffffdffffefccfccfc01fffe0fff5bbffffbdf1d5bb5bb4bf39c71dfffffffff1ffffc5bb5bb7a339df05cf0cf0cfc1f80187bf7bf7a319ff04
  | 1, 11 => 0x30030002000015bb5bb7a319df0430f30f003c060065bb5bb4bf19c71cfccfccfc0fff8035bb5bb4bf19c7fcdf3df3ffc3f981920c20c000006000
  | 1, 12 => 0x5bb5bb4a3f9c7078f08f08fc1e07f803303303f0007fc30f30f303007804dfbdfbce31fc7044b04b04bc1987f8204204000c02002000000000c000e2
  | 1, 13 => 0x58858878019d800dc0dc0fc01f9800cf0cf0cfcff87fb4b04b04bc1987180000000000007e0ffffffce31fe704ffcffcffc1ff818fffffffff3fff1d
  | 1, 14 => 0xffcffcfe01fffe0acfacf8c3fe67e7000000000e0000320420431ce038fb03303303fe0001f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcf0cf0dfd5feff80110110103f6131f55f55f5ce6b8fbffffff212a01497fff000fffe002400aa0aa0a3194704feefeefefc09ece30f30f202a01007
  | 0, 1 => 0xc0fc0fd0abfe92f0aa0aa0a31f67240110110103f61310ee0ee0e7df67e6fff301fffe01241f00f00f081ff9283e13e12e57f77e10ee0ee0e7df67e6
  | 0, 2 => 0x1f6120000000000000000ce0ce0ded5fefe80ff0ff0f7e006d7fff00ffffe002470ee0000e7c002403e13e12e57f77e1feefeefefc09ece
  | 0, 3 => 0xfff011fffe00251c00c00d081fe9280ea0000e7400240cf1cf1dfd7feff9c0ec0ed0a9fe92ec00c00d081fe9280e00e00e55f67e0f11f11f18209819
  | 0, 4 => 0xe00e00e55f67e0fff300fffe012400ee00e0e7c00246fff30ffffe0124730e30e202801006f10f10f18009818f01f01f083ff9290e00e00e55f67e0
  | 0, 5 => 0xf11f11f183ff939cf0c10dfd408a58ce0ce0ded5fefe80000000001f6120ffff15fffe09a5bceeceedefdfefeeceeceedefdfefeeffeffefffdffffe
  | 0, 6 => 0xe00e00e55f67e0feefeefefdfffee00f00f002a000070aa0aa0a300060431f31f212a010170000000001941000aa0000a3000200ffff11fffe09a59
  | 0, 7 => 0xff1ff1ffd7ffff9c00c00d081fe92831f31f212a010170ee0ee0e7c006c63ff3ff2f7e016d7ceeceedefdfefeefff00efffe00246cfecfedffdfeffe
  | 0, 8 => 0xee0ee0e7d947c60ee0ae0e7d94746fffffffffe09edf011011010200011f11f11f1826b839f10f10f1800981800e00e0028000060ea0ea0e75f67e4
  | 0, 9 => 0xfff30ffffe01247ff0ff0ffd5ffff80ea0ea0e75f67e40ea0ea0e75f67e4f11f11f18209819cf0c00dfd408a48feefeefefdfffeef55f55f5ce098db
  | 0, 10 => 0xf00f00f0800980830e30e202801006fff30efffe01246ffff11fffe09a590ae0ae0a3994706fff011fffe00251cfecfedffdfeffeff0f10ffd409a58
  | 0, 11 => 0xcfecfedffdfeffe0f00f00f54006d00ff0ff0f7ff67f7fff305fffe01243cf0cf0dfd5feff8ffff11ffffffb79f00f00f08009808000cff0001fedbf
  | 0, 12 => 0xfe0fe0f7c006d6ffff00fffe09a48caacaadab1fef2c0aa0000a3194300f15f15f18a0981b0ee0ee0e7df67e6f11ff1f183ffdb9ca0ca0da91fef28
  | 0, 13 => 0xfffc10fffe08a58cf1cf1dfd7feff9fffff1ffffffff9fff005fffe00243301301200201001fee30efefc01246f0ef0ef0a9ff92e300300200001000
  | 0, 14 => 0xee0000e7df63603ee3ee2e7df77e6cfecfedffdfeffef55f11f5ce09859ffff15fffe09a5b0a00a00a1194700ffff00fffe09a480ea0ea0e75f67e4
  | 0, 15 => 0xfff30afffe012440000ff0001f65b70ff0ff0f7f947d70ee0ee0e7c006c60ee0ee0e7df67e6ffff1ffffe09a5ff51f51f5c66b8f9ff1ff1ffd7ffff9
  | 1, 0 => 0xfff00efffe00246ff1ff1ffd7ffff9c10c10d180088180ee00e0e7c002460ee0ee0e7d947c60ea0ea0e75947c40aa0a00a3194700cf0c10dfd5feb78
  | 1, 1 => 0xe00e00e55f67e0ffff10fffe09a580ff0ff0f7ff67f7c10c10d1800881830f30f202a010070ee0000e7c002400aa0aa0a31f67240fe0fe0f7df67f6
  | 1, 2 => 0xfff004fffe00242f15f15f18a0981bfaafaafab1fff2c0aa0aa0a31f6724cffcffdffffefffcfac10dff408a58cfacfadff5feffc0a00a00a11f6720
  | 1, 3 => 0xcf0cf0dfd5feff80ef0ef0e7ff67e7f1ff1ff1aa0981ff15f15f18a0981bfff001fffe00241fff01ffffe00257000ff10001ffdb9fff301fffe01241
  | 1, 4 => 0xfe0fe0f7c006d6f01f01f083ff929fffc10fffe08a58cfacfadff5feffcfeef00fefc09a48fff000fffe002400a00a00a11947003ef3ef2e7ff77e7
  | 1, 5 => 0x55055054e000d30ee0ee0e7c006c6ffffff212a01497ffff00fffe09a48ff1ff1ffd7ffff9ceaceadef5fefecf11f11f183ff939f00f00f08009808
  | 1, 6 => 0xc10c10d18008818fffc10fffe08a583013012002010010ae0ae0a39947060000000001f6120f55f55f5ce098db0ee0040e7c00242cfacfadff5feffc
  | 1, 7 => 0x305305200a010033ff3ff2f7e016d7fffffffffe09edffeafeafef5fffecc00c00d081fe92831131121020101100e00e002800006000000000194100
  | 1, 8 => 0xcf0c10dfd408a580aa0aa0a3194704fff311fffe01251011011010200011f11f11f183ff939feefeefefdfffeef15f15f18a0981bf00f00f08009808
  | 1, 9 => 0xffbffbfff7ffffdfbbfbbfbb39df1dff0ff0ffd5ffff8fff00efffe002460ff0ff0f7ff67f70ee00e0e7c00246feafeafef5fffec0000000001f6120
  | 1, 10 => 0xffeffefffdffffefe0fe0fed5fffe8ffffbbffff9df5d0bb0bb0b3394715ffaffafff5ffffc3ab3ab2a3395705c10c10d181fe9383aa3aa2a3195704
  | 1, 11 => 0x1001000200001faafaafab19df0c00e00e002800006cbacbadbb19cf1cf05f05f08bff92b0fa0fa0f75947d4f11f11f183ff939000000000000000
  | 1, 12 => 0xaf0af0a3b947070f00f00f55f67f00fa0fa0f74006d430a30a202001004caacaadab1fef2c0f00f00f55947d0004004000800002044044044c000c2
  | 1, 13 => 0xf00f00f0819d908f00f00f081ff928cf5cf5dfdffeffbcb0cb0db919cf180e00e00e54006c0caacaadab1fef2cf10f10f181ff938fbbfbbfbb3fff3d
  | 1, 14 => 0xfe0fe0fed5fffe80ef0ef0e7ff67e7005005000a00003355355254e010d301f01f012a00017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 60 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 60 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 245 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 245 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 245 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 245 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 37
  | 6 => 1376
  | 7 => 2790
  | 8 => 736
  | 9 => 31
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfc467363f8ecdb87f7a1c770f1ce14c3e5e1719bd8985148d4a4a017c8b7fcefc8373744bbfec185ba0ef089b2cb51fcaad44e0d9f36a405976c6cd6949b40ff91262c628b7fc9ae834f44827e2718977d4f84c872488fa56c6b240760fda3eb607ec7fa5f5c2074534e8374525497854b10f8f839e6858036250ec82fa5bdb129b17f072651d78923c570aa23b91a89053079e1
  | 6, 0 => 0xaf08dff0ae565d80abeba000a321d590a2cfc5c09fa4f09099008e7096199ac09333f5408f76a0608de489108b1d19e084e70ec0843e23c0838a80b081dc8340815541f07edcccf07e3883207c7ff2907c4067007729bb30749d7af07411b6406f8bb5706d96439069a576606693c2d063edf0005fcea2e05fbb90705c3c28905a8ac6e056c612e0517acfc04dcde2004daa53d04da3377047eb56e042f55c904216007041737c103fe10b503e274eb03dc75ba03d6d76103b9948b037fff93033b7e39032e490f023f48f6022d581702103140016a11250169000d0145c23a013980f1013304a100d8b16700c78cfd003a36ad002ae1d7001ac7a300149251
  | 6, 1 => 0x1736d9ea173591ca170b254b16c6f213167a5c51165701d015d5cfce15a298ce158d7e83153cb61614febf1c14bcf59114b8b55314b3ba6d148bc2761476dfc51463c7eb1461d137145c078f14587fa714518e111441ee79143b5db31341eec7132e55a713115dd9129fea29129f78a7120bf53c1201b2e011dcc36e118d53641169c89210f1ab1c10ee966510ddd1a91061d4150f4ac3fc0f22fdc30eda8e100eccc9760eccb7400ea10fd80e3f7ce60e3592780e01aedb0dcea2720dc001ce0d97f7f70d8687440d353b0b0ce919930cd95db70cd27ed40ccfcdb30c7ed0960c4514960bc5f9a90bbe39700bb7f2590b4f94a40b484eb70b228d640b181198
  | 6, 2 => 0x2249f02522085e9121f40ce021f0559321cb56d221ca406f21b579182136b331211b353b210be99720e3093720c5686520988ae32090380e206e5d792068b65a205805492037153c201efaa42008aafa1fe09f1b1fd0eb6d1fb469791f97a2cb1f6aeaa51f66ace31f314fc81eef54901ea9d79d1e9f325d1e4a7dd61e34f6421dd38de41d0ff3e91d0e08481d0b79381ceeaed11c7283ac1c16ad4f1c0ba79c1c0a18e61bde232d1bddefc81b2cdbd61b1526f61a207e841a2016841a12755b1a04deec19a4c6871993c66b193396201933249e192c05b6191207ca18890a61187b38d6184f0334184b0448184337ee178754f7178654da177c24c6176f0b97
  | 6, 3 => 0x2d0ae5722cfe50a62cf434bc2ce9fef52cdc68232c8419d52c7eb5032c6ef2492c335cad2c262d8b2c05dd8b2bfba65a2b73bd092b58ee472b14ecb92b0a439c2ad82ba32acb87e12abf54072ab140392a9bd62d2a7fc5692a67f8612a65bb592a5eafb72a2651ed29e8541f29c4b9f829b5cb3829af566a29a84542294fa3b728b5286428aa1930285ed3c8281aa24227f1083e27c3a2d6275b9205273651b226e26c0a262f6140262a271226287dfa2627995d2624d3cf2517417b24fd0f5e24ec15a824e47eca24de86c12494ac0024835d1b24227592241b0c382402d8e523e69e2923a8da94237a70c82359edc22316a18f22d681eb22b8158d22b4741e
  | 6, 4 => 0x3baf50393b7a7d2d3b6884923b3d39543acb31b43a3931883a151ed139feb9dd39d82531398ffff7398a0e253974e0a7392fc15238faca7b38d706c638d273d938c2cc7738971103385f4f1137e9a2e337ab3992377e5c10371437393707e02e36e2633a36dd82943655614d3649991136423704362447b5361720f53600ca7c3585038a34bb2bd534b9efcf34b0c9a334702ab833fbd6e03387c5c43347b3653334713132fc7e7c32781a65322396a3321f6241320bcd88320b6a0a31f0c32231cace20315af5bb3093f390307cd31a300731a32fc037ea2f833ea62f6607d92f593f5d2e0cce4f2dd6a17c2db4c47b2daa66332d4f74e82d47d4242d254c88
  | 6, 5 => 0x4727b396472012d2471c73bb46e104f946bfb55f469b02f6467fd56546384078459504bb455281214535b104451a7cea447aba9b446a564443dbadf643cfd02243a16f6e4392b4d14387e7f64358d5ec42e0dfaf427ba605425c11b3424baf5a4246dfe34212d87e41fabde641d5305f41d374a941cac70241b41ea8417ae7e74166c874411a39ca4113272740f0380040d0de8940b832d4407eacec405dbbaa4044b4b0401dba1c3fec489e3fe7da2e3fdd15683fc6c1243f9a8b823f99f28f3f9054513f6cf8843ef1c8f53e3da57a3e2f9e763df270913d6e0c7a3d6089e83d3295783d21581c3d1554563d07cf433ccc59643c9a5e173c7266203c50e7d0
  | 6, 6 => 0x5392e00e538ace99537ed5f95358374d5336b8fd530e030f52de900d5297e3e3524d4cdf52378dbf5219976751e678cd519bfb2c50e906c750e44819508cbf0e5083653b4fe6de584fd7abe84f4171804ef442cc4ed60bc04ecd1a174eba3d4e4e6012484e1604ea4e1594024ddb20e94dd441e04da815884d7fc9594d5d47974d5361564d226cea4d15e7d14ce9ac964ccb22744c9b17494c6fc7604c6391d24c1725d44bc901d04b7565ca4b6882954b6005134b0de2f54acb11904a48324d4a2c5ef04a16d0bd4a1190f84a00c0a249dab08a49a5c57f4947355049339d2348efba8648e4a6b2484e9dc64843aa5e4804a54a47d9c31f47c24b7947b0d43a
  | 6, 7 => 0x5ece5c315ebab2255ea81ca65e9ec4405e8dc2c85e716ffd5e5f2e6e5e4370495e2deb885e1248a25de1a7805ddde0415ddce0445d3edab75d3a73765d0e6bb15d0db5285d091eae5ce2d9105cdea6195cdc84045c459b675bf0e2135bef18b95bda7d1f5bce51b95b953c5f5afe84825ae322265ad68dbd5aad47305aa29fd45a5c0a24592cb1105901d4f858b945d658b6b58a58a7c30f58000af757f4a66057daaac957b9b33a56e2f5e256c7765f5674131e566b57df5652c9b15627621856137ad1560206a155f2918a55b57b4655b36c1755873675552e77ce552376a754ac38c3546f0da5546dc3265453dda754418b1c543154da5430ea8c540ef3dd
  | 6, 8 => 0x6ba47b316b3f79966ade3d1f6adb84a06a4412eb6a2c09ed69dddf1469a5669b69904ec9697db510694d6c1e68b36d6d683658a568045dc667fe948a67d6629867d35725677fee30674359bb673b05a466e58bf766ad06a5662ad943660afe4c65a35e14657b26c465333af365206f0564fbd61764b2fd0e6460dca46415575463b96b5b6387a7946353893f6350db50633801d762eeea6962ba083161e3211861da81d361d3c4c661cd811161cb83e561add0f6619ea4fe60cae41a60c081b760ae891c609e2a5160922103602bb2d3600a545b5fc57b7d5fa5133b5f8223665f544d085f4cc3485f3c4d2a5f352b315f16df6a5f038a135f02a66d5ee39285
  | 6, 9 => 0x79a372937995767c798d050b78ebf91078ce72fa78b3523e78aad52e77ea519077935169777e4039776f5179775c79d3772382507720ead276c1859776a13d35766eaea57667f49375f1ffcc75b076ee7521d62474e4160d74da57b2744c6a7a741a967b73e11f9e7394cc8b73889cd872f4869f72dce0c372b0ab21728872917247586871c0fe2e719844a270edd17d70b39beb70a9504a707f2571703777bb701330a36fff57306f9c86b76f83c6b06f63d0226f5795826f4c16b66f06b67c6ed7771c6ec56fd86e9f84676dee4efd6db9bfca6d8a71ae6d51290c6d08e4c86d0120946cbec5516cbe6ca36ca8dad16c8139526c1448fb6bffb11b6bb673cc
  | 6, 10 => 0x849708d58492c07184689b4d844b26e283dd5c7483b6318783a7ab358399354f82f225d88289437e826de44582254ac381d92480816b75ac813bb90b81307eda811354ba80cae81280c34c4280b8c771803b73928038f2337ff34b5d7feb3b247fe6edec7fb9a3837f7287787f6c39c97f42d3eb7f2a30817f147bfc7eea2ef37eb988177e84cf8c7e52d54f7e215ea97e0e05c27dc0b7e47dbb95af7db32f627d7c78527d6c035d7d5724937d3cc4e77d0f0e907cb62d127cab98127ca423e57c2cfebf7bc583277b98ce3b7b8f59077b67d1b77b3832d67ae670257ac46bb37a67501c7a4d87977a40874b7a32935a7a27950d7a1037d979b52c9b79a7d77e
  | 6, 11 => 0x91b8118e91aab7529175df2691567ee791440b2791416e378f8cfaea8f35e3838f346e288ec156718e7ac4e48e348ce58def2d1f8dbc43048dae6d1d8d7ca4458d5a4cea8d59a8068d49da928ccbebba8c8c0cb28c879a7a8c810a2e8c29bc6e8c1fd62d8c0b847c8c06d7d68bf72bbb8be924b78b766b3b8b42c2b98b3f3ff38b18954f8ae4776b8ae395ff8ac155848a852a338a818ef88a7b23438a34f76c8a0e00638a0a6e1189da57cc88ec04ba88c572d588c4bdee889838548888c9e78830c1de881ae44f87cb92f987b8401e8798e6a7874611ab870da61e868ec050866bd0648650974485ec87a9859021cf852f4c8184cab65a84c9e944849fcae6
  | 6, 12 => 0x9cddb22c9cd67b9d9c8f92019c73e19c9c36d9dd9c2626279c1e36809c1bf63f9bbbe39e9bb9506e9ba5a4439b94a72a9b93eba79b726d579afb20569ac32da19abb8d909a8698709a77817f9a5db81099e06ecb999de6f8996f14ab994bf9029949047f990c531798cd6fa098914663985e83b29833b31297832a619776fc4396c139cb969dcfab9686281195dff65095cc4f4e95bf248f95af6ab995711558956a5a7b955d055e9554936494f3d6ef94d5f9fc94a5104d948f7e7b93fa0bd29391693f934c35989311a7b392f9ae4292c2284a92b808fc928ed8bc9278ec5b92628552924b4ad0922ea78692247bbe9223dc859208fdc891e74fe191c482be
  | 6, 13 => 0xaac2a4efaa9c5f51aa982c5aaa4191b8a9ff21a8a9a7f977a9940360a99125dda985c4dea97acdcda974a9e9a93db95ba924accea9225cb5a9172284a8fc3611a8e7dd50a8d9d64ca866cd71a81f95dda7ae8953a775dbc8a6e3d100a672cc17a6195fa9a5c1ad00a5b91fb6a561f49ca51de8c3a512ae92a4f5b23aa4ce7e68a4c3d7bca480fca0a464b501a4574d70a3f9f809a3d95e90a3954510a322f41ba2a30e03a276c6ada270cf02a2274967a1b72be0a1a60776a168656aa0f4fa30a0f3d190a0f03f3ea0eefae19f9758f19f6427a59f55f5239ee855429ea28d089e91f0549e8e7e0b9e31fd9a9e134e7c9df45cbe9de1fd499d7d87be9d13f618
  | 6, 14 => 0xb4a62ff0b4a112c3b44ffd55b4351023b40f2c7fb3ddd4f9b3d97076b3d0ece6b3af79ccb38abe6cb37ffab0b334ad05b3096afcb2c90e10b28b7570b286b549b26bcdddb25b0c10b248268db20b9e20b1d1eb6cb1ca4aa8b1830a76b16c7579b10d0f80b0f996a0b0f18818b0b669abb0b62913b0b489b1b088540fb07e1cdeb03e1758b02ed5acafcb546faf7f8a51af675737af582b3faf148e1aaf13ef98aef9316faef48215ae321fccae2b787cae0f20a9adda46ddad95f9ffad8b6c6cad750778ad39d1e5ad378a71ad1e85fbad17eba2ac9d18c6ac8b1d21ac2af63eac269518ac251fbdac1d76caac18b4afabeca7fbaafb9005aad8c982aac73b69
  | 6, 15 => 0xc0151c31c0082de2bffcf3b1bfb78c2ebfb4cf6cbf1a8222bf1157c1bf07e869bf05670abee75f3bbee64306bec6defbbea3a8edbde2bd91bd31a824bcd384c5bcbc9da6bc7b072cbb933e9dbb8acbeabb73460bbb698a2bbb6563aaba94eaabba834100ba484959ba0a802fba04a7adb9e0468cb97a2fd4b93c6653b92c92b9b8f88ddab8afb5ecb89cfd0db88558bfb8459233b81bcff0b80a3c48b7d83b11b7b79d9cb79ae7d1b78b5294b7827a3db75e26bbb749d50ab70820a5b6dba5d4b6db38c1b66cf3aeb64ab510b63bc650b624ce21b61b308fb5f6e44cb5ed4ae7b58cdd66b54f3547b5404bb0b53ab56db507b3fdb4f26a23b4e91c0fb4b985d4
  | 6, 16 => 0xcc669043cc3fbd20cc22a61bcc10aa7ecbdae4eacb8e7597cb276060cafbb001cad7f953cac600b8cac3a092cab5998eca60ff1dca58b31cca4c62aeca10f3ffca0f3790c9a130f8c97c0b89c92157f8c86ef1a5c7f6b07fc7ec199bc7e11b4ec7b35684c794af50c7615dbfc7468b4cc73d4577c725e34dc6fa342cc6bd5984c6aa41aac69fec57c69ef966c684b4f5c681614ac6655b7ec6645b6fc60dbea0c5886886c564a5cac5160014c4bbb931c46d4402c43e636ec3d48295c3cf742cc382622bc3822ec6c2a9d14bc2a53d12c29d9c4ec28932adc284e29fc25f196dc246a8a4c232304dc1158fb5c0ef0698c0d199eec060a091c05ce4d3c045275c
  | 6, 17 => 0xd7fb60e2d7fa7d3cd7626e0fd75c5659d7328f67d716dcbdd6e0908ed6ce2d65d6c9d6dad6bd7f6fd6ac039ad668ef51d639eb09d6324a45d5bf7a55d5b59e35d5acb028d54ea531d4aff760d436cf52d4051a80d3fbf2d7d2e8d2c2d2e87694d2df04a2d2a94899d22b0b99d222218ed1e6163ed19c6ca2d16f5539d169122dd15b4d93d1542ddcd1424602d1323f13d102e522d0fad90bd0f0515cd0e5ac1cd0c6561bd022f3becffd07cacf9ab893cf6ae6fbcf66dac7cf548207cf4d8814cf469d55cf352890cf1bb415ceda90b0cecaa8d1ce5092a5ce283c03cdac03b3cd9720e3cd20e4fccd04a804cd0101bcccf9ea18ccf984d2cc8d58eecc831fcd
  | 6, 18 => 0xe2fd77ace2f152f7e234426ae206b1a9e1c37131e1aac905e16cedfee149c532e13c3623e0cb2df4e0b5b47de0b0c46fe0718f3de069bffae034da41dffb3e3adfe24ae5df97777edf8e4de3df7197cfdf57415fdf3078b4df019820deddbc76de8e4475de6c73e5de5a7b4ade53a8f3de3f0461dd6f01dfdd2f8b49dce67953dc48b21fdc3acc6ddc34a45ddc1deb24dc1bb3cddbcd1d99dbcc05acdbb79090db75c945db403866db38ed15db2c04c2dadb3943dac098f0daaf9f8bdaa8494bda720627da611c01da4f21b6da4592f3d9f2cea6d9b5813fd9b0ee52d9a47bd8d9850334d96f0d1ed8c42e3bd8b6fc03d8985148d83bcf6bd8335397d8021e00
  | 6, 19 => 0xee869001ee691c30ee5bb3bfee31dbcfedf5c9f8edf4624aedee9cecedcce998eda0518fed999ea3ed8a7b7bed0f7b64ed0387b0eced3cb1ecc42d3fec904f73ec578f9cec2b59faec1e9ef0eb01a236eafe0066ead486ffeab8d4fdea97386dea843ff8ea821c0fe9b22694e92f85eae92bf398e8f72dffe8b83d98e850d50ce8401eb1e83107c0e803160be7e8f3aee7cb7d49e79e2fd8e75e9919e7576d39e73edcc7e6e625cce6b3010ee690ee9ae657b2e4e64acca4e612098de60fd2fae5f37178e5b045d7e5568d0ae4e6bc94e4dccb30e4be9424e4ba286fe46a1062e4373ce1e3db2bfce3c358d3e3b3e221e39955eee33be9bae3168b9fe2fee1fb
  | 6, 20 => 0xf9cfacedf9b2867bf9277eb8f91d2e0cf8ee09e8f8eb81c3f8dec4bbf8b51646f86a8a06f83346d8f83057d3f8220750f81ffbc8f80484c0f74aac1ef7489018f73f855cf7364488f7311848f71c22a4f71879cdf6a4afe8f69881caf69225a3f663da2cf5e7e92df5dcb148f5a7ad98f55cc843f524d58ef4cfa29ef4c5eb36f4a28b72f4929adff44053e6f409828ef3ce8d3af3c695d4f3b10402f3ad4233f333a86bf2a5d252f29d61bdf28e9132f28804a9f283a3bcf26433dbf2214f50f20121dcf1b05e43f116083af0ecb946f0e60845f0e113eaf0c72776f09b526cf096bf7ff088e5b0effcf153efec0d1fefd2bd45efb48639efb061c4eeae8071
  | 6, 21 => 0xfffa6237ffebe6cfffe2048cffe120e6ff9e0ec5ff59a130ff302655feae66dcfeaa0b91fe777aaafe4e5997fe37a31ffe18edeffdbbdf89fdbb0e3afd9353d2fd92fe73fd399703fce63b96fcce145bfcae0856fc4d9efefc02cecffbeba60dfba39302fb9ff99cfb6d2ecffb3e8495fb2e8db9fac729cafa5b3988fa44a362
  | 7, 0 => 0x6858b010674bcee063c79fb062c153d0620bd3c05fa841105f6b71805f4683205eae67805eac08505d2cb9505c54fb805bba8cc05b329cf05b2eac505a7c763058964c8056af0ba055450540544cdf60532d237050cdc2205053e5704fdb9ef04dbe27c04ae6c6504ad5dac048198dd047e8d150474d6a103f54c9103b7c90f0342ee7a033649f60331cac6030421e502fbbdeb02d338cd02c34906025ed6e9024c795c023e56a50229321f021dfac8021cff93020a349501ca22cc01bf50c301ad3215019520ef018e690b0181477c017f2b12013aa6770100a96400fc3bc500bd3fb500aa1886009fb694008d7bba0074f4b80068b586001c45a100112122
  | 7, 1 => 0xc3025590c0be1630bf762420bef031c0bb355150b7770420b732acf0b69d8880b619aaf0b5c410f0b14e3140b0d46330afd2f490af495bb0ad79ab60aa00b0a0a9cd3050a3a77c00a3643350a33079d0a1051a80a002cf909eae1f609d73f8709d0162a09a8b188099ff3b109917c47099008e70967085b093d71cf0936e7c8090422d808f33f2a08ea402b086df8bb086ddbd7085a866f084c0a8e080df7c0080ade8607e79afc07e5086e07cf1bbc07ce1bcb07c8d1c207b8934507a1618d0798ef0d078cc0320718ee860712cede070cd449070b6e2706ffc3e206f987aa06f318bf06c644d906be7c2e06bbf54c069871eb0694c235068d4b1306874547
  | 7, 2 => 0x120bf53c1205328f11ccceba11c9fc5911a74789118ab44a1182c6e911781a331158bc8d1142075f113c00b6113afeb7110608e310ee966510d0ce6c10cc6ea010c5091210ac20cd109959ad108dfb0010873aff10654a42103915950fd4c59b0fcf05c80fb31d490f88b3880f8655e90f7d0cdf0f7422410f4449ac0f0c332d0eedf3a90ee725f10ed51c0e0ed4fd100ed4b88e0e8ab2870e82cf3d0e499dbe0e42304c0e3d32890e2eaff00e2d6bf20e0b84730de050250dde19270dd55dce0db9bef30db6ae630daeef0b0d9915d50d74fadb0d54b8f90d41ec050d3448ba0cea93730cea84240ce919930cb2fd630c809ee40c76b2fc0c6d08f20c3207be
  | 7, 3 => 0x189eabce184b81dc182bf8cf18287b19182077a417f71b6917e67a9117e17fa417c2485d179c9ef1172babbb171ce04d1702826616fd86d616fad72516f1fadc16ed545716df86af16dd8a6816c4ecbb169ad4dc16906be21681c0691680f6c916619fab1656f99b15ead3ea15d9e63015d61f6415c20c2115bf0bfb15befc2915b2a537159b56a61583f47915653d68154ef378152b3c71149a4ea1146dd678146a44261425a526141f8fdd140984d714061e1d13feda2e13fda56313b639f413b009e0139e8f96139b6a84138eec7e134ffb8f1341fca31336475713181fe313115dd912ed65f812e220cf12a6e1471288b0461280b1f6127d3d8e1218d9d3
  | 7, 4 => 0x1d64beba1d58dc7a1d1ff9bc1d1de2b21d1dc39d1d0e08481d0839f91ceeaed11ce99b8f1cbca57c1c9476741c9385c61c9308ff1c92106b1c851cde1c6ef0421c6686f61c6199291c5f3cfa1c2458d31c166f5f1c1503291c02e4e51bf4b44a1bdb1f341bd07d241bb8628c1bb7adc21bb5a1481b95d5701b8f4bc21b7d2d141b5aa7ce1b57338b1b3cdc8f1b3609e11b249c4c1b20b7401b0c122d1b01564c1af7262a1af0de741aa762e81a939d131a34d3201a28899f1a04f12c19ed676819ecd0ff19e4b47719caaaa319c5f3be197283231954cdfe1946c6fa1933249e19324a89192f3fd618c03d9018bc18ae18b26e2218aff3f918a4e12018a064fc
  | 7, 5 => 0x22f4630822abddb322aae4ce22a39c5a229291062286dbba22272e9b222383cc21f8747b21f775aa21e3007621da66e821d6d258218a64562185dc37217de21421701c682164fee02155c6f2214b5c5a2147be4a212bd5322118d8ca2112506520e5fe2620dc7ec920d1d0a420988ae320814bc42079e68e205b2f7d202d969120171dae201343ae200bd4761ffcb5301fef25801fec7aff1fd0eb6d1fcef5c61fa9b9161f62f7711f3d2af11f04e6621ef397781ef355aa1eef54901ecad99b1eb4212a1ea89fbe1e93cd9d1e25b0711df5c4f81df400891de5ae731ddd1ece1ddcb1aa1dd9276e1dd812e41dd645d51daf8ff81daa88951da1c6791d7ea25b
  | 7, 6 => 0x28c3a7c328938c3a28741f6428708577286f8452285080302817f98f2815ebd127f2fc1927d9040827c3b72727c003a927b43dd427a100942748f334274803b2273e53972726dd472723b932271201df270504e826ffdd6726fb2ed826f8f64c26f8d6fa26eaa65f26c65b7f266d74b02658bbef265099e3264e1b39262e408226057a5825f197ff25c57f8825a2fee725a22a7f2579079a2569854e25613c15255eaa50254ce354253a10b7252f532324f9dce224d5ba0324bcee0324b6ec1e24b0138c249f87db243329f223f4b53323f07cd123efb98523e4105723b6f66e23b3751223aa133923a8da9423a8603723949de32380f572234f739922feb358
  | 7, 7 => 0x2e4f101d2e2cb24b2de9b6282dd325842dca65fb2db8ca292d998e6f2d81e1fa2d7eac952d48cd4d2d460c5f2d40691b2d1975e12d15dbf32d0b08af2d07311a2cfda1512ceec5e32ceb381e2ceadb072ce182462cd48a3e2cbfb75d2cafca952c80566b2c7d16d52c51898f2c50c6a52c4f030e2c4ce0b72c35d6762c1701f52c002f4b2bdbf03b2b9e587d2b69304b2b599fd22b32a9b92b14ecb92ae3339f2ad101ba2a9ff2af2a88612a2a81d2442a7f6c962a7126642a6bb0532a14a1692a0ae5db2a05480829f7f74b29f77cbb29df172029c4b9f829b5cb38296764912959a0af295420232942605f293089a82920d6ee28f2496d28e13c0c28ca225b
  | 7, 8 => 0x34d143a234c0832934bde41134aeaf2434647388343ca414342e87c03416c90333f8bf9833f8b6f933b2c29e33addc9633945ad2338c9ad2338b14573376f899333c97c033307d83332b6cf03316c1f932c69f3432c20687329a94e13281ed51327f6bf232792ea632674c6c3260b7ac31eb022d31ceea5331c427d731bdaf9d31af17ac31828063312ec51631226240311656bb30dd2abe30d2159f30b6d8d530b290a930a69a1b309b73133074800e3018f5cb3018738030106e572ff39f242fd985a92fd90f922fa60ebd2f956b1a2f953ec82f7e31ac2f55884f2f2f81752f15f2d72f0ad7e22ef377f32ef12fa72ee6a1a12ee11b4d2eace8832e7b65df
  | 7, 9 => 0x3b2204c23aca73853ac456db3aa5bf973aa0418d3a8e31643a8d84f13a7c283e3a7a6f103a6372fa3a1fbb533a12271c3a046aa139feb9dd39df606639ae918a39786233394c3ca83944bdf93929bb1a38f9f1d038f267cf38de45a838d6a69d38c12eb938a48b9f389e3ae43865c14c385be21d3834026d382d8f77382685c9381a470438168c5937f131a537e4209d37b5a97237b2cada37808de0377fea49376a4f69375fb7bb374100aa3738074d372aed5636f914db36d40a5d36d1397b36bba0ba36872e223664e72b3623d6333622fc1e35d968a535d7765e35c6f3cf359077123585668e3574f68835747c403549a02835389f973505732334ea9d85
  | 7, 10 => 0x40e7045440e34bb340e06b1a40d4c1ec40c9256840924f48407eacec407b21bb407b06a4406e7d374053abe33fe1dd833fe11e263faa646c3fa021c53f637f5f3f59f0913f54e9d23f124f653efbbcfe3ed146d53eb97abd3e9204e53e6fc44f3e51fe3b3e41d5433e3da57a3e2f9e763e2424c43e19f81b3e1439d73e098a5f3e0301fa3dc5aefb3da0e8c73d9bc36d3d893c783d82a7723d82a2f13d71fd593d6f2a1f3d6e98473d65b0993d4d45463d4be1123d43831d3d084ce73d06d4c03cfa499c3ce8b24c3cd54ec73ccba3f23cc98e253cc125723c7eb0e93c4b2c0a3c1fe1e43bd23dc43bbb8b303ba453603b901f663b7cf6613b6671ed3b4b5543
  | 7, 11 => 0x470552fe46f3f1d646f3721746b17d4546b04c1e469f3b9c468246c04662d7aa465c640246587c5a463fd8f045e12de845d9492045d5b36a45bd00e6459633a24592b9b045843dcf457e14fd4561370c4557a9554543327145361a9f4512459e44efaef644e3171544d5527b44cb16de44b0b53e448b5842447f5f9c447b1a1e446a5644446609b644637b7c444e189143ff470e43f8662a439cf8a6436627984346ea6b433b59b643358d154332b7524328f2a342fc4e1d42f3dc0d42e4851042a809fe429bb670426b824d425f538b423d71984222f01b41deef1b41a79db34183d824417c5d42417ae7e74168db1b41588a444156fa7441562fba4118ee33
  | 7, 12 => 0x4c9ad3b34c74d9df4c3100eb4c02746c4bfe37d34be15cf54bd65d2f4b92cec84b7565ca4b5b60724b36c4a04b2460544afefd604afc9a304af0c0044ae809a44ae74f974ae0b3c94ac22d124abb17904ab7894f4aad2e1c4aa4fd714a8f6c0d4a87e21e4a2198354a0a94454a07ce474a00c80849f66d1c49e5363749dec5c749de195449c16cfa49a8de0149a68b81499f41ff49835610497e8ab7495a2b5d494f19304926b51048ff7c7448fae86848e7cc2148c9048248c7cd29489cb0184883147e48699d504867ef6e485d290d485c142b483be76747e5621747c2970047b0d43a47a7bf18477912bf477294e6476085c9473a6d92472f49f7471c73bb
  | 7, 13 => 0x528621785271f78f5270f6e4526f04d45267f2a6525ccee85251e9bc522d1eb552267abf51fb451351db4f1a51d54e5151cea8ce51529dc4514047fd5137f1ff511c8af05101344e51004d2d50e906c750d3428850c7dfb650af34d550a37433509f8ca3507a2fe450787372505919fb505729215043763a5025993950212f18500d7a315008758d4ffe9d394fdf1f864fcc83ec4fc4320d4fbfa7b24fb750c94f69e03b4f5a6fd74f47ef4c4f467ef94edf7aca4eddb1d14ecd1a174eb804f24eabf50f4eaa84f44e7331f84e5aaf8b4e10be834dfbd1424df6d1214ddb20e94da171e74d91a8854d09a7604cfa2ad14ced57874cba213e4cacc4fc4c9d8fc8
  | 7, 14 => 0x58ec85ee58e7d52758ce695558c7437a58c2ef5958a7d3995874c9ef5841b1ea581d9ded58098ce15808912758039e4a57ff997557e0996b57a732ec5790c5c8578e790157647e195735f67a57106ce856f51c3656a45c37569515865693e45f567efa3b567c9fe4566b57df56590b9556572be5562c126855fd98a955f8209255eaa36555b109a555906d5355825803555672e1555432e2553ebd91550d954955073dee54d4d23254d245c154cc551f54bb1162548e179a546f02b954617bf9545dd35f5431b23f542a9fec54214e0b541c7a205402f60d53f6003c53e7606153aedf2953531b22534612f953272c7c530dd69552f219fd52ceb1a6528b5c3a
  | 7, 15 => 0x5ef7581a5ef204d75ecd5a0b5ecb72975eca5fea5ebb3b5d5e7afffb5e2e8c975e1f89135e053f7f5de69a595db8f5195da496675d97f1e35d6817ed5d5b1fea5d470a605d42352f5d37c7f85d186c365d091eae5d08b8ec5d0804cb5d05a0265cd1412f5ccb40665c8704475c8048ac5c7c04cf5c73eb605c47f1045c4539315c2b88eb5bfd595f5be2ef695bda7d1f5bbb23a85bba23995b9966485b7a100e5b799ad45b71fbb15b60eb4b5b4582315b2e811c5b1760205b17212d5b10def85b04eb6c5aef23a75aca5d735aad42de5a9cf1fb5a88200e5a7c05d15a624a475a5fdbb45a57271559f0e1f159e0c2105999cc6a5984cb62594545ac592a4abf
  | 7, 16 => 0x657b26c4656539966555cdc96535e878650c780064e74bbb64d9641d64b138e7649f79ed6483cd40643b37c164343a9a641557546410c46763c8b04863af2e2c6397fc72638360f56354dce7634d1597632afeaa62ddcc1362bc2e5c62b0852e62adb27b62a89ff7627c877261f8cac661ef1f5f61eb0e4b61e3211861c762736184e8be616dfee3616d5c2c61699021615159d761233947610981d060eba85360c3ea81609ba7106093a58e608f0109607ce25b605c2bfe604c64f660222eeb601d50b96016a8c9600403e25ffed7895fe3180f5fdec53c5fcac4475fc7fb7a5fae7b465f6c6cfc5f66e6445f64ffba5f4dc09b5f455d895f27a4545f13a1b0
  | 7, 17 => 0x6af0fd6a6ae8dddb6ae2f1c76ad97ffd6ad8fe906ac5e7666ab0f7fc6a8773836a3a5f1d6a38ec4f6a1eb4d06a161b426a0993c569f45c2569de091c69d0757469d06f0569c1909169a915b769a77bb769904ec9698ea82c69658b746954d60169548d246924e7e56921b280690b0d3968e1164068badc8d68ae0e9a68ad94f7689eda76689777d8686021f66855469568025c1d67e36ec267e20fe067d6a2c867d44f0c67adb0e367a33536679e3ab8677cf65c677109f5673d759c6722ad0066f87fdc66e46e6666a578df668c78806684c085667cc29c667407a56658320f661766a56608c41365fdfdb165fadd8165e5a9e965dd7ad365b9e4e565ac52a5
  | 7, 18 => 0x7043ccb7703978877036c48e7032d0ab702759d9700bae0e6ff6e0a96fd9b3c36fa224ac6f9250e46f658ee36f43ea976f2fa0bd6f2bd0b36f21cbf56ef35a186ee55b736ee13b6a6eac0e176e9f61156e9e54fe6e99d8666e7696f56e74d7686e22d0096e1abd2b6e0a48e06df1abd96df0fec26da8abc16da5f5c16da404a86da3a4906d8dd8eb6d79d8f46d51290c6d4f0de56d2eb8f96d1c7db26d1b550a6d0d50876cdf4af96cd1684b6cc833996ca6be536c6b07056c55ce416c42b8326c2962e86c08ef766bee0e686bc738476ba0ff156b9ca6a46b9c0c386b96a50f6b7a5d706b77d9276b58ddda6b504f2a6b40c6f66b408f3a6b3804a96b024b4d
  | 7, 19 => 0x758d57d0755e16317559587674f44fdf74e4160d74e27ce574d9cfda74d3fb3174b81d8a74ad0989748985367481775d7480d24774793236746f8f6a745b7d897440f11773e9181673e5a4f873d637ce73b7125c73b1119373a86ee7739d6ef273964a897394cc8b735c0974734c9f76732cb951732cad7c731813ad72dfddba72d3f55872cdf34172c7a5f272ba3b1172b3632372a089e9727f3775727e079d7263822a72579b0d724243a371fe46de71fe05ed71fcf25a71ee71f171d3a0287169f9ba7166bb017162bd45714e2424714c50567145a37d7140cf07710d58ba70f7219170cf873f7098f8c170827fab7074cb017068b0c4706563f4704ef53a
  | 7, 20 => 0x7af3b7bb7ae670257ad3f6ae7ac9b1e87ac3e1087ab555507a9eb29b7a9de3da7a831aff7a7ac71a7a39dcac7a32e6c47a32935a7a20e58d7a145c4e7a0d1e697a0b0fd07a0542d979f15f8f79c469a479b5f00179b4a839799d720a798d050b7976ef167954fd977922799578ec302a78ebb70b78e6f0d778e6661678de9bf378ddafd278d0df7878a56a647891b1e4788c2ff578740b527862d689785978f07854aa257854385f784f94fa780580e577daa4cd77cbd18277c666a777863a787760f91a77323623770af8d1770282c076e3013076c3411676b0957476abcfae76a6eed27669dadc7614105e760ed9de7608df7175f60d4275cf721275a6ff4a
  | 7, 21 => 0x812282b08119fa0280f5eefb80b8c97c806c43f7806943d180576af37fea41f47f9b6c157f89bf0c7f7cb5047f76c45c7f6c93bd7f4b21c37f3ffe917f33188f7f18940b7f020d067ef25ae07eee8de77edfd0f47ec9998c7ec491f47eb814087eb5102b7e8b9be07e878afb7e62c7897e5eb0787e296a9b7e151cff7dfebfe97d80ec7b7d6e45b67d6b8e997d347ede7d0c8cbb7cf9986b7cf438f37ce0aeae7cdbb1ee7cb55eb97ca027e27c9fbb307c9f7e7c7c9223d27c91203a7c8d3fa07c7f02d67c3f68397c3b9ef67c2d498b7bc583277b8f7e127b8acdea7b84e36e7b67d1b77b50240a7b3759e07b32e8af7b2cb6a37b2108ee7b103aa87afac6a8
  | 7, 22 => 0x87b698fb8795a4eb87957091877e346f8738fb498737715887303edc87299de48700b65a86dc2aa186d5eff686cd349d869f7617867ad04f866532fd865fd91e86453eb9861a5c818618a37a86148b2b860c2be685aad432854886208528d8d98515b8cd84f21f1b8498b90a848eec4d8488c06e846da7f1845b963e8456fc7c842d361b84135e9583cbd3c08394a9d48390af9b8382220a834ac50383324e8f831f98c68302b3d682f711c782d5c75182c8057182b78d9982b6236a828ac9e3827a096a8277261f826c80338267f8918262a97b823c975a82385aeb81f11e4c81c8c2f481b4168d819c32b281975c23817f75818170c2f18130b34b812be956
  | 7, 23 => 0x8d28b2708cbb13f68cb5433f8c8c0cb28c839dfd8c7970348c764e5c8c5fd6378c491a168c3d8abd8c3afb688c29f8e18c294a908c127d8a8be2b8358bb9cc5e8bb1328c8ba1dbf28b67488a8b414eb68b33bd8c8b19b7c88b0ab19f8b04dcb88afd75c28af2be0a8acee9438ac1d3288aa0b86d8a80b7bc8a7a9db88a6285d28a5819998a53e2428a41daa18a40f6fb8a1fe8d98a1656d289f3be1789ef8b8e89d5c30989d0fe8389c5cf1189b3c46e89ae061d8981268f8952d7948944bb8889403b998937b199892bae0588e7509e88db8b0388d9841188d4431e8878c404885bec33884fcae78833f5518826a034881a721687f329e787ddccd387bd1ad8
  | 7, 24 => 0x92a41e069297b0df92928040928c66239289c57a9270e1909244de83923f4618923924e792352ad99227ce5f9223dc85921f8ff9921287d091e1923691a566ae919b267d916040ff915985fb91588c7791248d7d911fadd9911f93a29119575791004ca190f2ef9690eb9e8f9096475790857e20908246cb902688b98ff0a8ab8fccc2048fc8b38a8f8b65ae8f8a1cfd8f6eb9328f6725d98f533e868f2f8aec8f2419468f05d7b28efac92c8ecef1528ec451bd8eb6e2ca8eb3ee738e9abc288e902fad8e8f2bde8e75568c8e567b1a8e46ca478e3337608e14fd7a8e0f6d728e0d0afe8dff31bb8d9e3fad8d9225708d81a98f8d7869e68d78543c8d596259
  | 7, 25 => 0x9865c5e99851bf22984f546e98234e979811ba8397fd6b5a97f251b897c7588697ba4e4997a05f4a97951120978c22139773f442974a5a3997086f9f96f7188d96d0132196c09406967edfc8965d3a9f965c9589964c72dd96159a6c95dce18f95c62ad995c31af89599280d958263799579e52b956a5a7b9556de689553881e9548911f95455bba9540c4689537ccb69500b1f194d1b7d494c5614294bbe1cd94ad78179493f2d89486a72a947cfc899458a6189451aaaf940baf2d9400e2b093f9df9993da0a2093c6de70939c81439395376a938b73e29382afe29353153f93384e8a9323bdfe9311a7b39301392e92fe575092e53e3792ac8b1092a93537
  | 7, 26 => 0x9dfb40999df4f9a79dd48e879da9a9399d975eaa9d8e14769d8da2f49d6a685e9d5467bf9d3f16bb9d3e8f329cff4ebc9cf729b79cf287989cebfdea9ce2885c9cd5fbe69ca61f269c869c639c6d66999c6775f19c638aca9c5d72f29c5633149c0945a09bab3d6d9ba1dd749b94a72a9b6f9ad19b5baa0a9b53791e9b5349f79b52b2589b5181319b4d323a9b3da7be9b2c44b59b2afea09afd8f8d9adf2cf29ac04df89ab180269a79e24f9a67f3379a64ab479a31aaa69a1f7da69a1c8ce89a158b9b99ed80b299c9a77399bb987e99ba43d299af0a7899aed71399a8456a99487aa8992c9f8b98c6cc9598c58d0f98a2066198914663986e46519866b45d
  | 7, 27 => 0xa4ae868da49c6728a4862226a4814538a4733e34a4626ff5a45de278a42ac53aa427599ba3f6d802a3ccdc36a3bde632a3bb3777a3b71eeaa39c9fa5a32d150fa30f43b0a307ac98a2f843d2a2e072faa2cc8025a265b29da22a221fa2066a62a1c90aaaa1c22db6a1a05936a1631c33a1492d27a14856ffa1165d18a10922f3a0bb9436a0ba2447a093d74aa0855b69a078558ea072d39fa06bbb55a068cacba03a73baa028cb9ca0230024a01eb4169fa032739f9effc39f8adce09f2debc79f2969ce9f1dec7a9f0dd7639f06ad0e9f0677629ef19c7b9ee6dbea9ed42a8b9ece90c49ea9cf699e9273589e7b41be9e6a3a109e59eb029e56811f9e33d4ec
  | 7, 28 => 0xaa82d705aa820f7faa6baa8baa68810faa63b232aa4544bbaa138dbfaa0315e7a9af98eba9925c3da99125dda985f178a9744f92a9622045a94c7334a90c2ce1a8ff9edba8ff6b76a8ff0872a8ca0453a8aa53eba87e9be2a866cfbaa84a90f6a84315e6a8417749a837e8f9a82101fba7a88ca8a78974f5a76b4f4da76199bca7533767a72b3a68a7070867a6ff37b5a6d8fe8aa6d53191a6b680a6a6ae84b7a699bdbfa6768364a65702c0a6496b33a640a41ca63de32ea62a796ea612076ea5fc6fe3a5ef21d7a5e15154a5d7242ea5cc6a95a5ae4bb6a5a3cc47a5988990a5295b17a50738fda50155e6a4fee4c5a4f30939a4e8469ca4de7bb2a4b7b929
  | 7, 29 => 0xafea3a03afe9653dafd5efccafb5dacfafae9a9dafacb969af9bb56baf7c994caf6e6e3daf6a54ceaf5effaaaf54177eaf35259baf295521af2022c0af0a244eaef48215aeefa561aee12d39aee0f9d4aedcbf88aed822e5aebc93a0aeb3d847ae49084eae44786dae43e66cae3e64cfadee40ccadc6589dadb1d04aada685f3ad9177dcad1aed5fad09eef0ad05c330acfc5c77acb391a9aca9c63aaca5b365ac91ea69ac8c31a1ac802699ac3c924dac354ed9ac203c81abfc1d0eabbf154fabae6199aba671f2ab8d8389ab7b4d7eab78be69ab63a7cbab377bdcab30a0fdab253e7aab18f239aaf860f8aab3e234aab20c35aaadf602aaab3435aa98f8b4
  | 7, 30 => 0xb5e0fc76b5df9bc7b5d76da8b5b461f1b59cf503b5902909b58cdd66b578c91ab5784485b574c2ceb57154edb4fddd0cb4d28f2cb4a62435b49aea04b495b2b5b4737421b457cd60b4432c12b426fbacb403b48eb3e1ff2eb3d1d119b3842a74b34d471eb34112b2b33dffa7b33c0441b3294063b2e61f3db2df328bb2aea4a4b2a876d2b2a359d7b29a7387b292ea5eb28bb2aab288dc37b274a0a9b26a3914b2614162b2126da6b2069b61b1ea3e9eb1ce7d6cb1b90588b1908a5bb18017d5b16c7579b158ad0fb146b474b11cca9ab115c855b1074598b0e89d2fb0c74a2eb0bd8805b08e7f29b08bd20bb0773653b0443e12b03e1077b00c2899aff0b358
  | 7, 31 => 0xbc941bc1bc94196dbc7ca571bc2a8e21bc1d4022bbecc5edbbe229d5bbd5c741bbc7133abbc3cf21bbbca07bbb72178cbb6bf353bb5f66ffbb475f2cbb1266bebb067030bae435a9bacbe1e1ba8fd8e1ba89575cba88103fba75ae73ba506113ba4d6184ba47a138ba395bbeba38a6b4ba2fc850b9ee427cb9cec865b9c6ad7bb9b91572b99bfd76b970d61fb95bf854b8fa157bb8db78a7b8d3c4d2b8c03314b8b5b5acb8afb5ecb8750d6ab83be05bb839de42b80a3c48b7fafb32b7d57de9b79ae05fb77ae203b75e26bbb758a4ccb749d50ab72f4b60b7211efcb6fb5ba3b6fad8c9b6a460f6b69d8674b67a79c0b657f013b6537e22b62d6df1b6270e3b
  | 7, 32 => 0xc232b877c1fec366c1fdc357c1f0cadec1b04b1dc1ae0f8ac18fbe0fc165695cc1499ed7c134c3bac11b76cfc10c93d2c0ad703fc0a94172c09b10d7c0324461c0151c31c011214ec00038b2bfefc0dabfd7c0cbbfccba17bfcca165bfc90f13bfc1787dbf6dea7dbf654938bf5b1032bf52f044bf37afbfbf35a437bf1a8222bf05d697beec49cebecd8a39becb0aa5bea9e84dbe87f60cbe78817dbe766b2cbe75ebccbe54e56bbe4929dbbe433933be390894be2e223cbe196fedbe159bfbbe14a030be09c73bbdfc3e16bde508e2bdbecfb7bdbb02bebd5c6ceabd3004cebd197d31bd0264adbd012136bcf1f0f0bcf03cf9bcd904bbbcd7568bbcaef79d
  | 7, 33 => 0xc7eb7b10c7e9128dc7e4a5b2c7db80e1c7cde28fc7c586aec7b9162ac7752a6bc740ca57c72a8082c6fa342cc6d23c35c6b58dfdc6b0bde5c69e7be3c68acfd0c663e146c661e568c63d24c9c61b1e54c5dbc5b7c5d118e1c5cbeea4c5ca4838c5a89f78c5a264cdc599a974c57e0254c5510c08c54b9becc53b428bc524134fc51c6308c5160014c4f17c22c4d92b42c4cf2a05c4cdd82cc4cca2acc4b1452cc491ef8bc4794af6c4774909c446f7d1c42f0338c421d5b9c4134879c406c3f6c3e22da4c3d28b09c3c40884c3b30390c3a4d847c360deafc360a1a5c35cbd48c35a0575c34cbe6cc33155b1c3254894c3213a5ac29ed245c2542d04c24e96e1
  | 7, 34 => 0xce48ed0cce2747c6ce2486d8cdfbffc3cddc2ad2cdae86e1cd8357a1cd66305ecd5604dbcd52d7cdcd359d45cd0b9721ccf8af74cce6e03ecce31d9cccc52a17ccbf29a0ccbb9347cca6b5f8cc7bd9e0cc6f3e13cc67d89bcc5e9a47cc5b0663cc334abecc30f993cc1168e4cbf755d0cbc8b130cb981474cb7a0fdfcb75e89bcb69ce5ecb5012d4cb349801ca288e20ca04774ec9f8ee7ac9e8e892c9ccce99c9cac9d7c98e47ffc98e1198c97ce336c9519f0ac92efaa9c90b667ac8e2cba9c8de0601c8c8ea72c8bad4eec89d7b8fc89243e8c88e91adc8833829c86cd335c866e722c8525effc85246a6c84d79bec826a3e8c80f6f46c80557c0c7fcf8d3
  | 7, 35 => 0xd379eceed338bdb8d30a9d9dd2ff7e6bd2e5dff6d2b65212d2af3019d28da698d28c47b6d280c460d27d8efbd2793d18d25c9cead257e8b9d24e22a8d248728ed23c8d64d222218ed209eb15d1f6bc83d1f5bff4d1ef78c8d1dfabf6d1de9714d1cce4d6d1bac628d1b1b30ed1a0f434d16ca0bed1644545d10ff778d0ff11b1d0f46623d0818bb2d07fa50ed06fa9abd06ac56ad06a875ed062548ed008a737d00843b7cfcfe420cfc51c1acfb93b24cfb6afd6cfa7a9c5cfa48226cf6ae6fbcf65523ecf548207cf2aecf3cf07a581cef74cf6cef414f6cef39fbccee27a34ced1b316cebf2f01ce9d354ace9c234ace884422ce5d270ece5092a5ce4ad0ef
  | 7, 36 => 0xd92ea3f0d9296c6ad91a05bad8ed43cdd8e1951dd8d69c0bd8c624d8d8961c4ad88ce72fd88b7d38d875daffd86150a3d841a5abd819dcfed80bf947d80bcde2d808765ed7fdd228d7f17e9ad7e5e446d7bd6d5dd7ad4458d793416cd77ae2dbd775cce2d750f878d74112a8d72af889d719f753d712a0bcd6deaf05d6b9f68bd6b13ff8d6827ea1d668ef51d6279e91d6062260d603585ed5d51448d5a42dcdd5a17583d59f0174d58d299dd53d1000d5220327d51fedbcd4f2f930d4f2818ad4f0f799d4ef98fad4e7b833d4e20f43d4b0fdb3d4ada066d48c570fd472d54bd469d280d4450c4cd43a869fd4130060d3ff0dd7d3f580b8d3b5450fd394c8ca
  | 7, 37 => 0xde62cc22de611d6ade4fcd98de004be1ddefe944ddea6151dd9004c0dd8398addd70ab49dd435f21dd29ad5edd2563a4dd22f5f6dd193586dcf7b9f8dccedae9dcc7a109dcc2d6ebdcb7a023dcb0b83ddc8e32f7dc8da6cedc851221dc7a461adc7002ecdc5b1b28dc36dd35dc29cfbcdc286154dc15be7adc0b8b92dbea5838dbbefc6fdba270bddb818df6db7c6105db77c0b8db73afb5db6fd9b3db59edf8db5796e8db134e9bdb032183dafe35ccdac5d635dab5fe11da4e3c2ada3781fdda31b7beda2fd49dd9e0ee8ed9d86c49d9d6dad7d9d46485d9d3059ed9d0e248d9c9b650d9b59298d9b52116d99fa932d997ff92d982c8fbd95b6233d95402cd
  | 7, 38 => 0xe4a9c7bfe4a7316be47a1a47e4386609e41131cbe40862a6e38f2d78e38d55f2e3609dbae34e7f0ce31c2994e3168b9fe30df211e30c55cce2f73a11e2ba3832e2b96760e2a3a791e2719236e246bba8e244b55ee23f74c0e23a18e3e23704bde219894fe1f74cd8e1ab7175e19bfc9be1842f02e16bb0c1e1631c54e1560784e15151a1e11a875be0dc783ce0cb2df4e0b7dd91e0763318e05121e7e04d6edde03bd2b0dffb3e3adffb111edff8cc59dfe154a0df99d6a4df8e4de3df86cf84df625560df4ce99ddf38302cdf3078b4df2a05d4df130c3cdef54073deeb28eddee17c73ded551a2de9849e3de97d81dde91cd35de8ede08de85660ede6ca74a
  | 7, 39 => 0xeb58a678eb49207aeb0f90d2eb00fb13eab44034eab3b4bfea8b3a97ea54cdf1ea2c176dea074306e9e1f97be9d791d3e9c4d5cfe9c148f5e987797ce9840b59e964c3aee8f74890e8e484e1e8e13f4fe89bdb0ce88b4498e85a7ff3e8336890e8336057e818e80be80761dfe7e5d496e7e36776e78ddb80e789fb4ae784250ce7750cb2e74840b9e71e5369e71705cde6ed44b6e6e3d5cfe6e0c1c0e6d3c175e6b42de3e6aaed47e6936f92e67ec32de65c8f76e65bb776e645bae1e6343ff9e61457cde60ba14fe604fcffe5d8f550e5839e4fe5728106e54da510e542f83be517557de5159907e50d394ae50a5805e505edd6e4e0bfe9e4d6e0a3e4af7aaf
  | 7, 40 => 0xf09af243f0857a5ff07b02c5f041e202f03defeff038ea50f0296f4deff68a8eefd46819efc10f78efaa390cefa703a7ef95be8def91897aef5ce72fef44e394ef3602f6ef335fc1ef2e9b0fef12d323ef110efcef06b0adeeca28f2eec0b2b9eea09446ee66253cee4dfb96ee459ecdee36c9a5ee343295ee28865dee21ebdbee216c91edf34286edf00c4cedc9d09ced8d83bded7dc820ed5ab316ed231dc0ed1776f2ed105b43ed0f7b64ecf958ccecf44026ecec3956ecdc5d87eca6a17eec9ca3e1ec75f807ec72facaec6e369fec4bf999ec2d5726ec20b13cebdd77d9ebda579eebd032e7ebaed3bfeb9cf0f0eb92801feb78f5b7eb72283ceb5b58f9
  | 7, 41 => 0xf6d62584f6d430b7f6c91ddef6c05a35f6a9cb55f6873b94f67ab570f66ee7ccf66bbaeef62f3c0af61649e1f6045146f5f16f3af5e7e92df5dbf51af5c74da0f5b82fb1f5b4f1e4f59f4fabf542c7dcf5373f08f5303f75f4e9491bf49e69cff48d59a2f4857ffdf46969daf459523df44a4d22f3dc9437f3ad4233f3a8a818f396896af3733036f367d1f7f3507208f333a86bf325ddd4f30fa0e9f303c3f4f2e2e158f2d02965f2cfac70f2a43569f26433dbf24e026ef22dc195f22cca3ff21bf636f1e406f9f1c1a297f1bc7ddcf1aba762f198f40df17526c4f174b542f16ad3a3f1468a4cf1411580f101fc6ef0d999e6f0d31038f0be3d76f0b6b375
  | 7, 42 => 0xfc02cecffbc7748afbc60337fbc38f2dfbc1bc8dfbbcb1d0fbafb367fba57992fb88fb78fb7b6c74fb77b89bfb2d2338faf702f8faf397f8fae284f3faabed5cfa72eb60fa2bdd19fa11d0d1fa0a5781fa08c538f9ffd40cf9f779d9f9c64fa0f9b38880f9ad7989f9a169d2f999aaf6f995223ff98630cef96b7c3af9668c91f9611aa0f9534468f92dd199f91f3fb8f90d2e07f90296ddf900b2f0f8e9349bf8dbc959f8da1b87f8c2cb72f8a2ddc1f89342e4f880c6d4f87e8759f8677c43f833943df82ca004f7ef4ae1f7eee761f7cd1400f7b1d95df7a99bfff78fcbd8f789ac30f7712f20f770d9f5f760f6a9f7568747f713d73ff70d5716f6f0fbb0
  | 7, 43 => 0xfffea3a6fffaafa4ffda8dd9ffaa18f5ffa3c156ff99db15ff945926ff86fb6aff703f49ff57afedff4da10aff3d1588ff1f3eceff123350ff083ac1ff0402b5fed4e621fe69f639fe236c5afe132202fdf0164bfdd8b0defdaefc54fda51dacfd99ff10fd88ea39fd6ada13fd545cb4fd536d0dfd4260a3fd23b3aafcef1659fcec303afcbd4b15fc8bca0cfc615586fc510e04fc50762a
  | 8, 0 => 0x14c25be714755aa71439cce41435991e140ddc3213b478a2133606d912a036a6128177ed126f593f126ac74e11f546a6111d5c611106cdc71101c9f510eee49c10dfc44d10bcd6ce106602d20f970d4b0f88aeee0ed133ec0ecd7e060eccb7400e532e160de1f81f0d359d660d2c2e290cf6d6570cd4669f0cd29d6b0cc27f900c9500f20c041eab0bedd9ed0b8bbf6b0b203b970a4a180909d73f8709d69a7109aaf7d8097037230907828d08b1d19e08719fb807f0d02407a389060790ca2a076d9aca07540f08059994e1058c8cb805152b6504be9b5d0499b2c1046cf47e0426a54103e572760346c6ec0327c54501c0cf2f011dc73700f26ece002f4827
  | 8, 1 => 0x27928aca276f815f26c74c0626b6092925e0085925db464a2547379b24c639ab24c4815c24ba3ed6249d63ef24923197248349f2241a19e7240356ad23d4986c22ce1c6622af2a83225227cd2238b79e220a9a9b2205790021a9023c216845b4214b27412136416c20bd10b4204508b51feab86f1f97a2cb1f96edc61f505e561eb180c41eaec2be1e21c84f1de285f71da3c2791d42c60e1d22f2e51d0c61251c7f660e1b9b06e31b54b30e1ae554351a6beff41a52295d1a51558f1a28899f19e4b47719c3701b1983ef5b196926bf1917953718ed5c081867ad141803566017c2485d17c028151741648717237154169f5cd91681b180155b070714f312d4
  | 8, 2 => 0x3f643da43f521ef63eca17bc3da3a9703d9f9c853d41059b3d0bb5b13d084ce73cc117773ca8ff913c79d3023c5cd0913c0c48d03bcc4b8e3b76d13c39dbea5039c95bf039559c2f3922a460391c69b53913ae5c3860df7e380b1a5e37f14df137a8b67b375c328c36aa157735db239335c89bc93578c84e352b3a5933c0c90033ac494933740dd13265f79931c32ec331bd3e1b31b30d7c315f0dca3138d49f313507a630a94148307f0a6530797d6f30452eee2f1583e82ee5f83b2ea7d59d2dbb214e2d7c3bfb2d6782ad2ad82ba32ad2a9b42aa950482a9b23e429e93d1729a772d92990644b29517290292e66d928f2496d27ed790927d93e0027a4a978
  | 8, 3 => 0x564fc878564cc3ef562852a05619d07f55b00d5b5516b86d5514da2a54bb116253ebb6ee53d94335538ed0be533d435d532b31af52c6dafb52b23514526f455b52652dd551e6ac325164663950c1bb7d509cfade506e3a1a4fddd8694fc5f4ae4fb0e21d4f85907a4f4e6d214f3901574f1c75a54ef1c5a04ddb20e94d2e4be94cae6cf64c50a0f34c1021324bba97004b43cfa04b0d46544a258bc54a1cb69d4a0c99e048a30f48485c142b482cc7114749554c4716cec6470ecdb246f3f1d646ce9687465f78f845d1eda1455fb1d0452bb7f643cb072843a4cbbe4307780a42ed440f417604ab414c6349411da5b740fd5c89408d44063ff1a89f3fd89f2f
  | 8, 4 => 0x6bf2d3266bd02c766b58cb236b3d020a6aeac5db6a866f276a20792e6a0e5a8069904ec96941528868c0f37f685bd80f67e36ec267d3572567af13ba67360e8c6722ad006716b47367108e526689a5d1664b1a33664a2e4d655e0be16525ac4a64ede01564bb1a68644d15206438425e6430b85d6414f72b63ff7f4763b2ef3863716914630363cc62a89ff7620d6f8d61b0ce8d619f6a456167758561318505611f6657608a602b5ff63ef25fecffb25f938c875f6ce3e65eec2d245ed2ab605e6214035e471a635d3edab75c6c86d75b92ecf35b919bb95b8a9b545a910ab55a5fb9955a24f22f58bcfd2358871ddb58845ced56a65876567ab1f456713ef9
  | 8, 5 => 0x84013fe783b31a7d8397492683490ab082fc9636824f20f6824ebd768128f3f38124f5e780cebde1801c3ae37fbb0c1d7f82a65d7f2d59fd7eed2fb77dcefbd27db0481d7d57e2b57c40e7c27c1b05047bd48b577b4367897a98c0657a7938dc7a6d1da779ff8fe978e4f5a2779b444e776f517976abcfae7663a7c676518918764d3db5763d4dee76374ac775a337077596bf2d75910ad3759045d874e1c74f749f06a7745985b37437449d742c1b0373793d2472f58c2c7278be2071e3fb21717e297e711403f870bc658b70821968706ffaba6f9675c96f36b6b86f1f7e7a6ef5715c6ebd78496e7107e06d97aec66d6ed5cb6cd46e566c96dad26c8cdfa2
  | 8, 6 => 0x99f9d8c399d4553f99ca9ecb991cda3d98c8770b97b3be8397a2ad8897941ecf9790a9e0977c745d964fc4fc960bbbd995f96264955d055e95546bd09542aab194ffe11f94ea21509492ddb29460030e93a06ffc928a05769244de83923c7675913e368f911bcb6190dec3a28faa1b9f8f95124e8f66a91b8f0950aa8ef731fc8ed4acb68ea1b5b78e349d828e3118c78d4f66ca8d44af8b8cac4f718ca877188c5ba5cf8c53b6888c29f8e18c1ee6088b9a7c8c8b607f798b1d15ca8911bc2488f2ca4188c8f86087abe572878389bf877f470c86bb277686b04c3f8646d6de861b4d8585db4289857f377784fccbd184d2c17584689b4d842625b584135e95
  | 8, 7 => 0xaf1d0a4eae9fb3e9ae08364cadf62d26adf473f8adb8d1c0ad1f9a1cacf2671bac584a90aba7945fab8e1314ab75d046ab2fae5aab2b8525aad9bca3aabb0592aa7319c3a99d0106a9536d8da906a98fa8fdcabba8f48ae1a837e8f9a7de7870a7420870a70cc526a690c6e1a61c3eeda5ef21d7a5dd0329a54e664ba549f6c7a4c9dd97a42a80b8a3d3d878a392fab3a38fee89a32013a5a304b735a2729855a26835d3a1ea2ffda185d949a14d2a6ca04f7c21a039bc459f9b20929f574e1a9f55f5239ee8568d9e34edaf9df24a1a9da1d2b89d3b975e9bed4a379bea8a5f9bca85189ba44aeb9b87d20b9a8d182a9a80d3c49a7af97c9a79e24f9a02cdee
  | 8, 8 => 0xc7abb727c6dc9e7ac66c1ee5c634e73dc5ca4838c5af49adc52d073fc5164b1ec4ed5b06c3d12e09c3827a75c2d474bfc242cba7c2157f87c18ac36bc1645d2cc1522335c11b76cfc083ac48c026c9e4c02126d4c016ba9bbfd6d0e9bebd2cbbbe769f18bd541193bc79815cbbe6ae2bbb32f41dbab4727aba322c81ba2b822db9fc0058b96ac126b9534e08b940c30cb90cbe98b8db3bf4b806c79fb7f96484b7ba7b55b7794bf6b6e02c80b6b375dab63bc650b5f481dbb5bdd37bb535655eb492f31bb41a71fab3c7f7b0b2d3f579b275c1e6b25ec8e9b19e29acb1838f47b158ad0fb14a7c74b141b29ab0b06ff8aff87daeafabcd08af99e6ccaf359018
  | 8, 9 => 0xde7c5035de2570bcddce86eeddb2f137dccedae9dc851221dc5b1b28dbff73e2db27b5cbdada05f9dab6ff36da5e734eda1f7dc7da1ba67fda067d68da025fd3d9f67adfd7c1c93cd7000549d6fd65ddd676da41d6363344d62a8a16d544585fd4c65289d4b4a79ed48d31c6d43def69d428db12d3ba0645d35f5289d358ca24d2df04a2d2c7c583d2a1a93cd277431ed20f18d0d111535ad0e21cd5d0bc3a17d0ab1f49cff609b7cf54f589cf548207cf352890cedaf033ce904c00ce63f497ce16f6e3ce0e84ffcddc4f2fcccd458fcca5cfb7cb799e5dcb78c448cb694c08cade8301cacb121cca5896e9ca1e5d15c972257ac8bac5fac7fd48dcc7b80108
  | 8, 10 => 0xf42e45c1f303e5cdf2c526abf26d989ff1de1c4af1dccc71f198da04f13196a3f05ab396f00c28baefb5a3deee9b0dd6ee18b783edacebaceda087bded03ec8becf3ebfdece124ddeccf062fec9f0221ec85e6b5ec663512ec58a0dbec4ae460ebeba476eb7d2b56eb6b0ca8eb500845eb406b8feb1c83beeaac3b0bea5d0618ea36d74aea2a9a5ce9f6ba3be9e3dfc4e9b88a37e9877a69e8a9e5dbe892c0b4e7baf5ffe76e1fb8e7311744e72b167be7125d9fe62388c3e5f93c5de576f742e50d18f3e4ee680be4bfa865e3c8fa22e25f6f8ae2182b15e1f09bdde0cb2df4e0b0bd65e042b81de010dfbadffd34dddf5c7d15df1b03fddf0b1436de9c7c68
  | 8, 11 => 0xff89d50dff33d146fee14d72febb539efe96364ffe777aaafe48ee2bfdf4a2a0fddc089cfdbbdf89fdb187fafd2dc956fc4e4806fbcfa734fbc9cfcffbadfa39fba0a51cfb6d2ecffb3c38d9faa3a2ccf9dd0963f8a2ddc1f8037aa5f7fa7a3ef7af6be0f7a272fef63e7977f542c7dcf4da989ff4c886ecf4b6683ef46969da
  | 9, 0 => 0xfe971ab2f9554771ee12c54de5f2c308c708d5a6c43bc065c02871debc1d1430b40748eeb03b1c5fa4234630a0e187959437159c9311a7b38ff96af68302b3d67d24fcc069904ec95d017f5155d974724e31041e46d95771448b58423ef2c930358f846f29b5cb38242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x30a4080c60200610c1028c04000a190031808009525041301000000501c40200650c5028c00004282803180800000080a202000000100c402000009410480800000000108280188314c4300000820301c602000000602880400000000108200158104063010000000000007d9210162150000000000000020000000000005ec9900b1928020026041100c0bb06282c62200f64c4058c5401ce0828a80c801d921016215007b26402c64a000008450085302000b20a00c603d931016315003b06282c622000018420480302
  | 1 => 0x1420a0065441038c0400c098807180800003500a201000000000a20a0010495018c04006418803180800000080a2010018a621086020031016314c04008c80c07180000060584130000030030146020000006028808006298805180800d821406300000322a01c60000620c5038c04006480c071808018835441300000040301c60000614c8038c040020a90629800000051081202000046a0146020000016314804000c00c071808001a35085301001b0428146020065085038c0400609a820980001813100a301
  | 2 => 0x322a01460200000d401880400a0a90629808000605841301000000000c20a00254c8310c040020a886098080099058c1301000b20b1826020010544204c0400c090a42180801812100e301001b04290860200000d5008808004c08207180800413240a301003106a88260200620c5310c0400609a820980800d9058853010012a4a00c60200504c5310c040064990011800018025406301000000010820a0000000000004000d2824218080099058c5301000000b08240200464d4018c0000c418a011808018831402300
  | 3 => 0x1002040000095008808002a80c0718080000214842020030a6080c60200610d5204c00002080c051808000010440202002320501c6000036484018c0400000aa01101000180180e3000012a4201c60200264c4028c0400002800310080141324c4301003280100c60200604c9320c0400209926418000181510c13010030a641886000015402038c0400c0a886498080041314c4301001b22a01c602000001401880400c01aa031808001432406301001b04290860000104d4214c04000000000001000850080a301
  | 4 => 0xa20144020025402038c04002092a62180800990180e301000828a80c6000010495038c04008c9a80518000119058c93000000000004204001040a038c04002c92803180800410180a300002320b1026000000080008808006c10a01180000c5254c4301003106281c60000000d5018808000d2824218000041324c83010010a420046000046494018c00006c9020318080059050063000012a0100c6020006841038c04006a9a820980000d8254413000012a0b0826020010548314c0400c418a03180800c8058c9300
  | 5 => 0x12a0a00c6020031416310c04006499003180800d821441301000000100c4040026454038c04000012801101000950180e30100034a0988600000000010441400c098803180001843040e301002322a0146000006841028c00000a188031808009935041301001b0428146000010485210c00006481407180800060280e301000040501c6000046416314c00006282c62180000001040a201003024200c6000000806028c04004c88205180800413200e301001aa6a08260200654c8310c00006c12a20980800000180e201
  | 6 => 0x10a4201c6000000080018808008a804051800009532006301003024201c6000036416214c00000028042901001893040a301001326201c60200314c4008c00002a81407180800d91040a301001aa6a00c600000180a038c00008c80c05180000c53100a3000010a0b0826020036085008c04006428864980800850080e3010022a0100c60000104c8310c0400209a842980000001500a201000826481c6020015454038c04006a82c20980801812144130100034208146020060484018c040040928209808004121484301
  | 7 => 0x282209886020006841038c0000c012a03180000191500e3010030a6a10a6020000806038c04004c88207180800950280e3010022a2080c60000068d4214c00000000005081000d821406301003026488260200604c4028c00006290a62180800c800806301003086480c6020000081200808004a928209800011505006300000822a81c60200604c5104c0400c0a8860980000410180e3000012a4a01c60200104c5310c00000c00c05180000c50180a301000826a9086020000041018804000d2826218080181314c4301
  | 8 => 0x1900b19260200614c9320c04006c90807180801843548130100302a21026020050441210c0400a4a906298080095320c4300003280100c6000032014018c0400c0a8864980000c535085301002320b08260000614c8310c04000008001101000c900806301003006a80c60000614c8008c04004c82c629800018045406300003108a80c6000021016214c0000c210203180800c835041301000322a0146000046416214c0000a098a621800004131406301003088a8146000045406028c0000649900118080158104c9301
  | 9 => 0x3084081460200650c5028c040020a8840980000952500630000082628146020036485210c0400c41aa03180801813100e300001880b18a6000000148018804000002c409008018131006301000000a00c404000080a038c0400ca10a07180000c50180e301001020b08260200610c9028c0400ca99062180800c90500630100190a2192600001040a038c000000100051010018532406301000824200c6020015454038c00006c902071808009810406301001aa6400c6020006944304c04000002805101000d91040e301
  | 10 => 0x3106280c6000032016104c04006ca82421808014135085301001900101c60200610c9038c0400c498a621808009931002301003026210860200018d4028c04006281407180800020180a300001320a80c6020032054038c04000a10803180800991040630100312628146020021484038c0400c49a842980800c531002301001080301c6020026541310c04008a88205180000d5350063010018a409886020025016104c0400c418203180800c90080a30100310a098a60200050c5018c040020a886098000041510c9301
  | 11 => 0x826a01460200324c8104c0400c418a20980800c5324c4301001b24200460200610c1210c04006c90a07180800952500e300000824201c6020006948314c04000002c429008018830441301000824280c6020065484018c0400a092a62180800951040e301001b0a090a60200320c4008c04006482c20980800001000a202001920101c6020036441018c04002c9a805180801842040e3010018aa21826020021016214c04004280c05180800413140e301000000b1924020035014018c040064990031800004135485301
  | 12 => 0x10a0501c60200614c8018c04006c10a40980800c50080a30100292a41826020010481018c04004290801180800d8514813010012a2080c60200620c1310c04000012803100800840080630100282429886020026416104c04006c92807180800c4350063010018a0a00c6020016494038c04004288242180800810180a301000284280c6020015441038c0400ca18203180801943040a301000824281460200264d4018c04000d0a805180800d925406301003106081c6020021406038c0400a408262980800c500806301
  | 13 => 0x1080101c60200324d4214c04004081407180800981540e3010010a0100c60200104c9018c040020a8a6418080184504c9301000002a0044040031416104c0400628040718080141204c430100192030146020000084018804000000020081000d921402301000826400c6020020441028c0400c212a071808008531484301001b24a08260200504c5210c040020a2a05180000d535085301001020301c60200164d4018c04002090a07180800c5104c43010028aa218260200324c5320c040042028031808018432402301
  | 14 => 0x649904020000016204800000002a071008000000084102000000301c40000000d4214800000001407100000000080e200000004a988400000005503880400002826210080000314c4201000004a80c400000014831480400000824210080000104c920000000609884020000041038800000012a6210080000510c9201000006400c4000000016314800000012a20900000002540e20100000628144000036495104c0400408820718080159104c830100132030146020021016104c04006400c071808009931006301
  | 15 => 0x8a81440000000810388000000000000000000025041200000000a80c4020000085018804000010a42100800001040e201000004080c40200000d420480000000826490080000058c42000000003014400000000202880000001a80310000000254412010000062804402000008400880000001a820900000000004110200000a0908402000014430480000000a8071000000032406201000000101c4020000085018800000002c609008000051081200000006a08240200000950188040000000030810000005841200
  | 16 => 0x4a08240200000c5038804000019007100800003500a200000006a9084020000141310800000018207100800002140a200000006499040000000d5214804000018203100000001500e201000006201c40200000c831080000001aa20900800003240220100000a418a40000001150188000000192051008000000006101000006298840000000852108000000082429000000021402201000004281c400000004101880000001924090080000504842000000040908400000009401880800001a8429008000000806200
  | 17 => 0x6418840200000851048040000190011000000035485200000006a80c40200000c903880400000000508080000058c4201000000b10a400000014132480400001aa4090080000514c9201000000a80c40000000c4008800000010220900000003040a200000004201c4020000014018800000019207100000003544120000000620144000000084018800000010a07100800003200620100000a099040000000c5210804000012a07100000003140a201000000010a20400000c5214804000002a05101000001040a200
  | 18 => 0x6281c40000000c9008800000018a03100800003100620100000420144040000081018800000008201101000001540e20000000209904020000145320804000008242900800002044120100000a09904020000081210804000008262100800000540e200000004a01c4020000054028800000008264100000003540620000000429884020000000204408000010205100800003044120000000a2102402000014432480000000826210000000104c5200000006200c4000000145320800000018a0310000000104c5201
  | 19 => 0x6481440000000c8008804000018a60900800002100e200000006200440200000c402880400001280310000000204c420100000428044000000081028800000008203101000002500e200000004280440400000c13108000000282629008000030406201000000b1924000000141214804000018a01100000002040e20100000420044020000144304804000002c609000000035081201000006a902400000004121080000000a8051010000032406200000006081c4000000085028804000018807100000003200e200
  | 20 => 0x8220200000000184000000192609008000021002202000004081440400000c1320804000029060900800003108420100000628824020000081018808000019242900800002040220200000a290240200000c121480400000aa0510100000314c820100000a4982402000014530480400001926290080000524c5201000004281440400000852048040000192621008000031481201000002081440400000c11048040000190209008000032441201000006a9084000000085018808000018242100800003040a201
  | 21 => 0x6288000000000851010000000102202000000000840000000000108080000000c81000000000108200000000032440000000004288000000000c410000000001022000000000038400000000060880800000000a1000000000182200000000032440400000006208080000000c51010000000108202000000010440000000000708080000000c8101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x400b0240c008090040703c050180e0040d0200c0180b0200a024060200201c060140400c0200400
  | 5, 1 => 0x110380802c09
  | 6, 0 => 0xbc2e0b42c0ac2a030290a0270982509023088210801f0781d0701b0441a0641805c160541404c12
  | 6, 1 => 0x1384d1304b12849120471184511043108411003f0f83d0f03b0e839070380dc360d4340cc320c430
  | 6, 2 => 0x1a46819c291986519063188611805f1785d1705b1680f164460505815c561545414c52144181404f
  | 6, 3 => 0x1fc7e1f4771f07b1e8791e0381dc4e0a05b1d8751d01503c521cc5a1c8711c06f1b86d1b0611ac6a
  | 6, 4 => 0x2605f25c9625417250932489103c9023c8e1bc8d2308b2288922087218462148420c821108120048
  | 6, 5 => 0x2b8ad2b0a02ac42148aa2a425088a800c4e118a7030a6294a428ca2284a027c9e2740c2709b26899
  | 6, 6 => 0x2fc0f2f8252f48f12cbc0308118c842ec780f4ba2e4b82dcb6148b52d0362cc0c13cb22c4242c0af
  | 6, 7 => 0x118c70bc132ccc61843f0682b0586631446310b61182130cc218cc10bc14164161180c118c01580d
  | 6, 8 => 0xd48e32044358d5090d434cd2344483406333c5b33812334cc32c330605b3284703c34324c80480f
  | 6, 9 => 0x1d03f13852384e02ecbb16caa3349937cde054dd058dc238db06c13050be368d1308d91f8d835cb6
  | 6, 10 => 0x3d0f33c8ee3c44d220f0058ef3b8ed08885210c63b0823acea3a4e826ca639c7a398e5390b638ce2
  | 6, 11 => 0x40d0228871405000f00f3fc8e3f8bd1a046104ac170fd030813f04f1d4fb250fa3e4f83dc0f3d8f5
  | 6, 12 => 0x4410f43833268864350c41d0b048bb4290911c3c420b3138462583810d070b0af2cd06414dd410a0
  | 6, 13 => 0x1a4473091d2811c46d1a464934603d0951725c180311623115338cb03046450821f02544c4144911
  | 6, 14 => 0x39cd20603549d26494e140c79491231e0030b902489211f04528ca12a120118961483547cbe0a11e
  | 6, 15 => 0x149314c0461c40c3b12f36861134bb264463752e3452d148464b0bb0605e060ee4ac1c4a9292ed28
  | 6, 16 => 0x4e9392ec40395383b8974dc8e300a14d846170ac0c51330d353f134264c0031333e8db16d3237474
  | 6, 17 => 0x1a0823f545510172e1431185418942505404fd3e05d3d3c84e21cbb030fc138e94f1130b93b3980c
  | 6, 18 => 0x41c49148461185b41d1c5304052c425283111d49520252b0ce03030281472304a2f45b3f81b51896
  | 6, 19 => 0x1ac134d8475414e0cca153c5b04866028bb158632fd4e16c0f1501b1584e130bb00d4d158a32850d
  | 6, 20 => 0x3655956018524cb30d572289e0901855820300784c80c5543e1b15419553000685492d1c51319951
  | 6, 21 => 0x3444f1185b2501512962585602182e2348b2055f4a8481115e308124986c0e0185755c2015b0495a
  | 6, 22 => 0x5a469598e51f48a2bc322d8e25a16719506598181d4461ccbb594461196417cdc1dc470608e03163
  | 6, 23 => 0x1856f138a71305b26c18060985b8122110c5b50b03c5b3b0911bc690c56c5acfa1a56a2d51c1e4a3
  | 6, 24 => 0x4976258c62dca5144c928046284770c08c2d81a539751183f5d0425ccb618c540bcaa5c8a95c570
  | 6, 25 => 0x1486232d7c358004485b05421300255ec1734cd203c25184225e8525e4162d80f3346c2e1785dc68
  | 6, 26 => 0x31235f80c0a05917c565f48e0fc52388a1550cb0fca01ac86320a8010340f44111c6a1202f0d82b
  | 6, 27 => 0x3d0526100c2ed830604611cf66083f235810a532350f22eca83b4d56003511d663a00f138145fce5
  | 6, 28 => 0x1303f415874d9866141c4042e030441e84f470521486310413118744305b0c83210cec278661b4d1
  | 6, 29 => 0x1845b0e0526350714d8c0349962cb53191a5380c628121198940d022e8882ed883942c47c85210ec
  | 6, 30 => 0x65917280336544f28994030f964d9264590455122998f0fc1b14ca83340f05cf82d8841183c43d8e
  | 6, 31 => 0x10c2e23cbd03c541145406c4366d9a6659803c813251f2c84b16d1c2d8422b80c65cab4602f2cc0f
  | 6, 32 => 0x1d081148324c59f0cd9e1c59d199662d84f6700c3584a4a89f0493e40c5b34cb31e5994094e18570
  | 6, 33 => 0x218524047c061a2284114c94c48138104d06488e2593718534339133d07108cb668595261a003061
  | 6, 34 => 0x694520593e14c46270f73d8db5045325cfc184144f446369a426461374be11da33a01b4f0c22ed24
  | 6, 35 => 0x2b1021644d185056a00f14814158e940d022d80a69ce62d8a0448520603b10c6203da614c7c384df
  | 6, 36 => 0x57c4543c0f10d993f5ae431ad6b03642d136ac8e238254345c6a8b66a51f3f14c058fa034ee52103
  | 6, 37 => 0x6c413050332c9b041c936bd951385b108972ad1711c0c06c7e2ec6113cf503c0f129151e4fe37513
  | 6, 38 => 0x95b716cee0d48c030526d8f4090cd11934080432d9b510c1c08cd160448030476d07f429b36c954
  | 6, 39 => 0x208184f9ba1d1b913d3111c46284031285214cfc28ca10307844db8584522a04e4701505d5f6a4a1
  | 6, 40 => 0x184911a4284ad010552d00c0c6f4ee395bc118654e1bb17d37279263643f1dcd014c47188f744ccb
  | 6, 41 => 0x2a5061c4a71485b04866055c20d9c1334477014111cc30583f169bf5313d2e06f03d32520ac6f8e7
  | 6, 42 => 0x5e047259a91dc0f0cc7843038364ec52412719c52dcba711c316c4625c5b11c2e1192b149993650c
  | 7, 0 => 0x77dde061dd770f576dda389d9761d76c5d63887f755d474dd20f1d1741cf739cd731cb729c9721c7
  | 7, 1 => 0x3d5f27c5f07bdee055ed7a5ec3b9eb7a9e97a0c8031e718461799e5791e3031e27500c784a8281e0
  | 7, 2 => 0x80861806007fdfe765fd759fc25c0f7c1fb099e17300c198527e9f911c437e1f77d9f57d1f37c461
  | 7, 3 => 0x7a2018340c3d5c87640c77cc88320b745d082a097620881e0625ca87fc618060574a04185e080c97
  | 7, 4 => 0x72047864bb06e1805a0a725f385e1618615056107ee1406deb7c61325dce84a1111a107549783e0e
  | 7, 5 => 0x754f5838387ae0679dc80fde338a2087e1e768438461d0ca0006de906c4676e0f8721b03c0c7ce1a
  | 7, 6 => 0x7ac61891f3762238200c830e27b2138886604a21838612d8f5119ce8740c10df9031db0486182dfd
  | 7, 7 => 0x4a0183dda8be2e8b62c0322b8a8f571e298a0617d5ff781d31862785e2609a25032201fc467c9d4
  | 7, 8 => 0x6d638d43c8d1d67e6337720b7e03858de105a32839957e1eb1fe1186a06281d78c5b18c0a07e0a8
  | 7, 9 => 0x79dff7cc430549788dfa7b639048f5810f58e1de8de0f8d9c81840c06dd903017119dc056063d5f8
  | 7, 10 => 0x8b8611863f1863e76a3d3d5e22a1df38843030188103c769cf8f20b86a3b7820a2d9e57e80f8e8e2
  | 7, 11 => 0x3c5291a0d9163f78e18912438be2d751f381dfd79e421fde98805e76e0006dec7b8e290640819dd
  | 7, 12 => 0x7e47f2e60b77db11fe4a7ca112da0c839e123a4103e322d80c7a1f781a49801e1032483880c91c43
  | 7, 13 => 0x938a0935db931d88aa067f5cb654977240f7540f2d9f2880437f43f031da7e1ce7e47f10df892ddd
  | 7, 14 => 0x781f89480c1980c7c1fb8c00c16dde0fe0e9385b829ff9440c7800c119e19400c10e4f8346104a01
  | 7, 15 => 0x30a894a3a281d47d61a7c9e77b9df824468f1ea1fc0f1840f1fc977661b81a53839e47708e8a20c
  | 7, 16 => 0x748e282a582a06174ca8781e08b80c76dd274a4c95e237f8437580c0f21a9585e9561c05c4695220
  | 7, 17 => 0x789f10fc152800c961f5119359663d821f609a0f8b9e6031ce28046749eb8e606720758706175046
  | 7, 18 => 0x768971865c738f585e4e05e1e76e148825b1840c7861a11e2006ca0752487f40f805f325e172da5a
  | 7, 19 => 0x838f57f64c98a63739f82824e05d11975e198a38986607ae0405c3897e5e0e20b7465d0321a7640f
  | 7, 20 => 0x7ca287c2252a1e28f5c7249c87b40f880f506dff25e2c030461e20f7f43c0fc170c9e503e042ec38
  | 7, 21 => 0x9a1ff926208321a819df119350325892a670300c98097999db805d20306679dfd8461a0fe65991d9
  | 7, 22 => 0x119dc82e1181e6d811db86c469b26b1e05b9aa690f00c03c4391c18031c7850f53d5e379ddc851f8
  | 7, 23 => 0x300c198f5750439989725e6f79c7c8a63d282559b01b9add9868527f66e8be0a955e3784618e8a8
  | 7, 24 => 0x9167119a531867016db2895f77380f031e09480f19a1f910128e40c03e1a831da0306199dd8031da
  | 7, 25 => 0x2ee7305e4103e16951df048663224c8023a748f50480f8b01b03c5e1180c78c0c8ee64932467c272
  | 7, 26 => 0x185f89988e7f4619341b881d874e747adfc0300c38a122a1ec7640c03c660c8b6764169709798e44
  | 7, 27 => 0x9e2777e4b6789fd941ff8a0b69d9f303c0f7d80c78e3090de0814a803275929f892a227380c7e618
  | 7, 28 => 0xe1f89edfb8927414a5c7867a734526c5e180614839d97c20495e407c6797c8e2975fd25df86c9dc
  | 7, 29 => 0x3e7e8324f0e0460e21774d7582a5a73a240309782ddb03c38891fb3d5d47567d389e138a471867c
  | 7, 30 => 0x10e72748f58a4661865803e7e06e0e7c623825b19fe287c1f879e2e799ce379eb8061f749ff7cdef
  | 7, 31 => 0x769ec0a24e77dd21181625e50751ff77d359f220184180fc61805d29580f8c60604a1c8a5c97527b
  | 7, 32 => 0x7a8177820e3b8527ec179845b9387c77e6b9025e9a9fd7c1ed731d89462682dfd91df897c0f73832
  | 7, 33 => 0x8680c18611032257f5ed03c0f81a2c031ff10dec11a5f25de10300c9b1ce06ca0954619764025e5a
  | 7, 34 => 0x4846185ff03c6116c5e88c1b10c5b38a8116c179fe7c980f50fde1a0012925dd365d01fe1073657
  | 7, 35 => 0x7500f2d9f3769f77b68303ca09ae5e3d61f9e83c8d2779a80f119d2a083f801d50e03f0fe33859d5
  | 7, 36 => 0x7e1fd7a4a07e5eb7884603e7911a4625df3761950f1eba0ddc3d4a88a23ba12711fddf030970321d
  | 7, 37 => 0x2a0788920b7e5b27f1d58525025df39a00c7ddb1179eb99c7f82e85061f97f60178a588ac970326f
  | 7, 38 => 0x82ca8775d683a3aa1ddb7605292a7a77e07741dba19d6728e2931ce74654199d47b163199fa149f8
  | 7, 39 => 0x31fd03e768e60b11a513206116de10485e90c6176644098617f9db7540c720e22a1da11a0e7fe0a
  | 7, 40 => 0x8ba1e11de80480f8005b80046755f325d6379df481a1e7cc613d5d284c97184f5032107261281a15
  | 7, 41 => 0x83c6172097185d179de39e443818328061183a57839ff7826e031eb9400c784437e5e7186457496c
  | 7, 42 => 0x975f003c0f730159462d80e1705e7404a1da207f0fc974a44303284031d67540f03279901db785f9
  | 7, 43 => 0x7a66d75c7f321f2756317bc0f800e27cdce7adfc9760e8a85b8921f03e76185d3794a00e06105dda
  | 7, 44 => 0x8dc38771db58ce2805fa0306103e578ce0b05de27c5cd031c88240c7d2890fe324cde18e1da85220
  | 7, 45 => 0x9263d38a278ee001841b10ce216de880e04844157c9e777e01761e877cf59c1c88d40c88ca8055d2
  | 7, 46 => 0x9000c06dff806008cc28902253881b8c6170f0f57521a90a508380f8b5ff6de192822f7526c8b80c
  | 7, 47 => 0x9fe1076c43819d50320a7e60f9de0c19a498fe131f2000ca8b78a04a28ee79dd497c1203e1f28206
  | 7, 48 => 0x984b69b1dd7648e184172da2e929eb765f3811d675a0f6c88e76e0182203a3217199fa8b1f804a62
  | 7, 49 => 0xa36300324f7b5e925c667a5e1839e27e21e3200c8be2b119f003ddb6544776a1d88e0e2a0470324a
  | 7, 50 => 0x869f27e5f883a3c7a40f16de99a9eb9a22086e6994a13780bb83c1295c61840f51180c83a439505b
  | 7, 51 => 0x7820b9543c765c8745e3931cf9a9f903e119508e7fa2e25cf5281f216c0c751f90f20d77e0c85df2
  | 7, 52 => 0x3d5d48e60f10e2e3200c8128e7aca0739b182db16c6018aa1d739d803ddd81e0172deb725d53885e
  | 7, 53 => 0x31ea1860a90e8f921f77249779217186153d40c25dfd859f22a20486a458923b78c977787806df6
  | 7, 54 => 0x879637f9d97d4a89c00f79e15989f38000c2380c8b89718691a4220030f52d80f184a07b0617cdee
  | 7, 55 => 0x791fd2a2117563b7ecbb85e082a20d8107e0e061119ce14a0a7860f93a8010e35781d4a49db755ea
  | 7, 56 => 0x8820b7ca40998b62a03f7f5f32a1f82822a86e17a4de7721d3929f17b866839f882a12a1a7687208
  | 7, 57 => 0x988971861da200c8ce0b7826c11861881fd81a3f8c9d583935721d591017119d7031d89626d06c97
  | 7, 58 => 0x7d46185826a19dd829cb755fa91c7f7fc38a366d0a2567fdce8de04765c98e655389b1850469a647
  | 7, 59 => 0x768388ae4f93e1179c61769f7868a08a62e7b9dc032018f40f14a2f2d9f5654f5819d19b20403c5b
  | 7, 60 => 0x2a1df25e338122c05df97e23925c12990120561a8181b75015895e01180f185d40f24288c7f75016
  | 7, 61 => 0x322507643f0605e05e55060467b04679dd283c9798e510480fa51ed8280f06df09fa618e00c9c1ff
  | 7, 62 => 0x8fdf303dec25d957f44603de082cb685dda7f497030288e81b281d8761ff7cdfc881cb8dc5b738ee
  | 7, 63 => 0x2da1a7c9b28f20003279771e2790a806c0f74de07f646914b623a2ba54a09d1f8a16777861179de1
  | 7, 64 => 0x9327b72c7f030b68380c6c921761f8765cd7f4f56c61f2da1e9f03fa000c8c00f8d40c906067fce2
  | 7, 65 => 0x17a2919a06999b125d750300c785ef93613985db10c527edd47820b0320c939ef031ff784a07300c
  | 7, 66 => 0x978668d64804a7e03c0f818978ea1c7fc0c838978640f9c9eb0328c782003d60106e0194df6919f8
  | 7, 67 => 0x3ca816e14839ed25e0b7f61c030467644605e1d959f8880977700f941dc7e03f8ea459520e0e00c
  | 7, 68 => 0x799ce8807c0549716dd27c01b96a62759ce74dd80300f7f4467e1da25c970a28676dfa38a488822c
  | 7, 69 => 0x869f8999e78500f7647f030127504788c97031e710e0e7cc9723a588a64983a1e184e278e1f11a2e
  | 7, 70 => 0xa5a3303c17031f09ae7004a8038a4e03043880970e06178c0c7865803c1272a7f82c0c9722018461
  | 7, 71 => 0xfc979b5ff8b8178103216dd50e00f7fc1ba0c5b9d25d85a69780388a00c2ec1298446049f997843
  | 7, 72 => 0x3200868668ae01895f0031ed2da5c8b29711e3b8000c1183f03dcd936558a1f006c0c0fe7b0fca0
  | 7, 73 => 0x9f9ca991e291ddb7867c6c66874a2577c471847f8c83c030ee772339807f8325406dc825d356c5da
  | 7, 74 => 0x98cf57507f76d75a4c0f735da6c4e2a19fd7bddf0305b71ce29ae2c1e0a888236740a89a8f5801b2
  | 7, 75 => 0xa5e4d838617f0f588c61a54437ee2f765d41180c78097838e2049fd93e1725c0c9b0a806e7b3d461
  | 7, 76 => 0x179f57ae0c83a017b5f2185e09bc6683a678e5f4321f4865f87485e98dd9881e805c469bd75869d8
  | 7, 77 => 0x784618b9fb7440c0e25605a01851b2992500ca0e7981710c0c78466931f804a7e756019de58a40bb
  | 7, 78 => 0x1180f7e1e786a128a9c9934a094e767440c83dd67462e030977ac0f76dd92a00c87e7c7b5d6911ff
  | 7, 79 => 0x8a5df9c9dd09897940476c40c7e5e17e1b174a008edef8b9ec7adda8605b185ce85c0c79497754e2
  | 7, 80 => 0x199f37f40c9d1b1871d5941ce38a808d64c8fa01896980fc1525df99e60674a0a7861a8727a981db
  | 7, 81 => 0x8b41b85e0a749ce7869a11a1175438845e003e27a6616282247b5e803e0b18603720159b07f10e01
  | 7, 82 => 0x281f27c6091844706c0f83a9b10e7e1187f9e8668eca025e0f8647c8d63103dff79c0c968f52801b
  | 7, 83 => 0x184122a00f119cc11a518121a06dd416c43929d9186687480c25e8a2d8ee881f73d5e781a1f80418
  | 7, 84 => 0x7cca88a5d48ba2e23a067625483c619740c03de20329ca18a88ce0a7301714a4a821df04a6b25c0f
  | 7, 85 => 0x25c3f834478565f389ce0e1f88ca178bdf9032432da4a905d2901e96c657785eb2a283185d883dff
  | 7, 86 => 0xe1da8045b775f377ca0031db754a0031f20566a78627981759304616e2f944bba74f5321fd11a57
  | 7, 87 => 0x9fdd590a1818610
  | 8, 0 => 0x3ea1aaea8ab2ab1860caaaa9aa29f03ea1a9ea6772a5a7ea4a8ea2a7aa092aa17f40fa7aa0a7e9e
  | 8, 1 => 0xa7aa8a7ea4aaeb1a95ec25e0c8e60ca92a9ac2afa7e0c1860c3d6aa8e46103e0ca82ab88e9fabaad
  | 8, 2 => 0xaa00cab2a003e0ca82b3a86b2a9639032a3aa00c0329f032b1a82a7031e1032a2a969f186a292a9f
  | 8, 3 => 0xa9aaf8e6aca9a9fa92a9aaaa6ab6aba9eaaac1ec832b4a8eaf25eb5aa2b303ea03d6a76c6a1ad2b3
  | 8, 4 => 0xa780fa9ab2a7ea8a92af032a1ab6a8aaea78e69eaaab5aa8468e6b2ac9e1a8aafaa00c186a7a8623
  | 8, 5 => 0x186b3a8897acea4ab239a86a2aceb2a7e9ea829f0300ca7c0ca9aaf832a68e446a8aaaa7c46ad6b4
  | 8, 6 => 0xa869eabeb4032b0acc0fa7ea1032b5a7aad8300c1feaa8e6a4ab2aeab6b3ac2b1a92a17f6aaa7ab4
  | 8, 7 => 0xa82a50329eab061ab80cad6b4aaa0c03223aa5fdaa2b2186a1aa2a5ab2b4acc61a8aa71869e186a6
  | 8, 8 => 0x8e40c832a911861a80f5a86a20300cad2a17f6b46c6a111aaea8ab0aaeb1ab046aa046abead78461
  | 8, 9 => 0xa86a4a8eae030611869f11aa8ac29f186b17869f25eb58323918461832a9aceb11860c11aae8e6a2
  | 8, 10 => 0x1869eaa6b27b00cab69fa82a8a8aaba82a7aaa0ca86b0a8c7fa95b1ad5fda7ea5a8ea5a92aba86aa
  | 8, 11 => 0x8e6390329eaaea98e639a82a5a9eb5a8c61aa2acab6aaabc97aaea5aaaa4a7c61ac63983097772a0
  | 8, 12 => 0x8e6aaab6a925e9f832ac184f58329fa8eaeaaa0cad2b2acea5aa2a1a82a2a9ea1186b103046a81e1
  | 8, 13 => 0xa7861a7ea7a9239a91fda8aa3aa6a5aa846ab8617f6b1a7a398e6b025ea988c46ac69f8e6af1869f
  | 8, 14 => 0xaaaa1ac29eabaaba8623abc0c772a6a86a8a8ea6a7ea2a9aacaaa0ca829eac87fa8e4aaa2a40300c
  | 8, 15 => 0xaba39a9e9f832a2a7aac7f6a8a780ca8ab0a929e18639831ec186b40320cad20ca8ab43d6a1a92ac
  | 8, 16 => 0xac2a8ad20cacea8a9ea6032ad7f6b5a86b3abe0ca7eacad2b0a7aa6032a8a86aaa8aa1a78f5031e1
  | 8, 17 => 0xaa2aba7ea60324aab6b4aaaa211ab2abaaaaa00cabde1aa2a7a7aa4a8861a9a0ca8ab0aa2b218461
  | 8, 18 => 0xa7eb5a8aa6aa0f5abc97a9eb4ad46111a39ad2a6ac6b0a8a39032a2a86a9a78f5a9ab3abc0cad5b1
  | 8, 19 => 0x11ab5ab60c0300c030f58e6a1aa9fdac07f186ababea1a8eb5ab6b3a8aae032a3032ac7b061aaab2
  | 8, 20 => 0xacea58e461aa6aaaaaa9aa24a7f69ea96b3186ada8461a8a9faaab325e0ca7c61a85dcaa861a7aa5
  | 8, 21 => 0xabaa3a8a0ca8e0ca89dc7f6a01869eac5e1032aba81e18e6ad032b1186a4a8461aa47fac63911861
  | 8, 22 => 0xa8c4678461abab1ad60cac239a8e39abaaaaa60c11846a963903061a86aca7a39aa40ca7db1a8cf5
  | 9, 0 => 0x1fd119fd7f5fd11846119fd118467f46111846185fd119fd7f5fd7f461119fd118461844611846
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 2 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 3 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 4 => checkCutEntry dom_46 roots_46 6 s ws hint
  | 5 => checkCutEntry dom_43 roots_43 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 34 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 34 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_608 : ∀ i, 608 ≤ i → i < 609 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 608 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 609 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 (range_split z6_352 z6_368))) (range_split (range_split z6_384 z6_400) (range_split z6_416 (range_split z6_432 z6_448)))) (range_split (range_split (range_split z6_464 z6_480) (range_split z6_496 (range_split z6_512 z6_528))) (range_split (range_split z6_544 z6_560) (range_split z6_576 (range_split z6_592 z6_608))))))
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
private theorem z7_880 : ∀ i, 880 ≤ i → i < 885 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 880 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 885 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split z7_336 (range_split z7_352 z7_368)) (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432))))) (range_split (range_split (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 z7_544))) (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656)))) (range_split (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768))) (range_split (range_split z7_784 (range_split z7_800 z7_816)) (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880))))))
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
private theorem z8_208 : ∀ i, 208 ≤ i → i < 219 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 208 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 219 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 17 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 17 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (1287204709664346112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.not, [0]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [13]⟩, ⟨.and, [11, 14]⟩, ⟨.and, [12, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129200__k11_aux

theorem PEqualNP.Outside.V_meta_129200__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1287204709664346112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1287204709664346112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129200__k11_aux.upper, PEqualNP.Outside.V_meta_129200__k11_aux.lower⟩
