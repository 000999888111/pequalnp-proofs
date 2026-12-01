import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100559__k11_aux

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

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffff0000cc000000cc00000000000000ffff0000cc000000cc00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffff0f0cc000000cc00000000000000fffff0f0cc000000cc00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffff0f0ec00a000cc00000000000000fffff0f0ec00a000cc00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_122
def pairsG : List (Nat × Nat) := [(26, 58), (26, 90), (42, 58), (48, 112), (50, 58), (50, 114), (56, 58), (56, 120), (74, 90), (80, 112), (82, 90), (82, 114), (88, 90), (88, 120), (96, 112), (98, 114), (104, 120), (106, 122)]
def r1sG : List Nat := [26, 26, 42, 48, 50, 50, 56, 56, 74, 80, 82, 82, 88, 88, 96, 98, 104, 106]
def r2sG : List Nat := [58, 90, 58, 112, 58, 114, 58, 120, 90, 112, 90, 114, 90, 120, 112, 114, 120, 122]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [90375143963248]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4d7b0e5f
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x28002800280028002800280028002804040404040404040404040404040404a0a0a0a000000000a0a0a0a0000000141400001414000014140000141400020002000200020002000200020002005050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcc71e8d37f03f03efb8041fff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcd75e9d77fabf7ffff8555fffaa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 18 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 18 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_122 goal_122 := by
    have h0 : isConstB dom_122 goal_122 = false := by decide +kernel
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

end S_122

theorem low_122 : Lower dom_122 roots_122 goal_122 6 := S_122.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(26, 58), (26, 90), (30, 62), (30, 94), (36, 100), (38, 102), (42, 58), (44, 108), (46, 62), (46, 110), (48, 112), (50, 58), (50, 114), (52, 116), (54, 62), (54, 118), (56, 58), (56, 120), (60, 62), (60, 124), (68, 100), (70, 102), (74, 90), (76, 108), (78, 94), (78, 110), (80, 112), (82, 90), (82, 114), (84, 116), (86, 94), (86, 118), (88, 90), (88, 120), (92, 94), (92, 124), (96, 100), (96, 112), (98, 102), (98, 114), (104, 108), (104, 120), (106, 110), (106, 122)]
def r1sG : List Nat := [26, 26, 30, 30, 36, 38, 42, 44, 46, 46, 48, 50, 50, 52, 54, 54, 56, 56, 60, 60, 68, 70, 74, 76, 78, 78, 80, 82, 82, 84, 86, 86, 88, 88, 92, 92, 96, 96, 98, 98, 104, 104, 106, 106]
def r2sG : List Nat := [58, 90, 62, 94, 100, 102, 58, 108, 62, 110, 112, 58, 114, 116, 62, 118, 58, 120, 62, 124, 100, 102, 90, 108, 94, 110, 112, 90, 114, 116, 94, 118, 90, 120, 94, 124, 100, 112, 102, 114, 108, 120, 110, 122]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [94790437452400, 116780936356976, 59503925683258, 94687758804058, 85959984954980, 101413277022820]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 8
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3fe958ae
  | 4, 0 => 0xe89eb44e3245f94e20ba9563
  | 5, 0 => 0xece2f56bdff304f586337dfe67526ecd4d3a85a03ed7dfc92c504aa71ec46a07
  | 6, 0 => 0xef1d8f74d37497c9afb03a3883f0f7ea521328574900c2cb313480691007ca6d
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888000088880000888800008888000155554140000000015555414000000002aaa80002aaa80002aaa80002aaa800044004400440044004400440044004400aaaaaaaaaaaaaaaa000000000000000155555554000000015555555400000002200000022000000220000002200000055555050555550500000000000000000
  | 0, 1 => 0x22aa22aa22aa22aa22aa22aa22aa22aa00000000000000015555555555555556828282828282828282828282828282800005555000055550000555500005555aa000000aa000000aa000000aa00000111111111111111111111111111111112aaaa8282aaaa8282aaaa8282aaaa82855005500550055005500550055005500
  | 0, 2 => 0x8888888888888888888888888888888d5555555000000000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8203
  | 4, 0, 0 => 0x124234120e04314834
  | 5, 0, 0 => 0x115a41c18022b5e35038456914022a14050092520d4022b4235009a460d4024ad435
  | 6, 0, 0 => 0x90d5306c01150d88d84543543838045434836000456906a0708a86a98022a1a71b00492a1436
  | 7, 0, 0 => 0x45435436
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 34
  | 6 => 39
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xd800d80f000000fffb000ffc0ffc0fc000340034fffffff00000ff0000ffff00000000000f00fffb00000
  | 0, 1 => 0x3fffcbffcb0000000fffff00ce3bce3bcff003f003f000f000f000fcc0db60db6f00fffbfffbff0f03cf03cf
  | 0, 2 => 0x33f249f2490ff000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x885d945d94fffab6bffff5aaffd4ffd4fc054b454b4fffffffab6baffab6bffff58054945494fffffffab6ba
  | 0, 1 => 0x3fab4bab4b00000005494555ce3bce3bc55002b002b0a0f494f494fcc5db65db6fffffffffffff0f4bcf4bcf
  | 0, 2 => 0x33a249a2490ffab6bab6b0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 18 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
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
  | 5 => 2
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x84fe1e3b070f7c04
  | 6, 0 => 0xc9dcc0d147cb630814e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x2008040100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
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

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 8 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(13, 77), (15, 79), (26, 58), (26, 90), (27, 59), (27, 91), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (36, 100), (37, 101), (38, 102), (39, 103), (42, 58), (43, 59), (44, 108), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 116), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 58), (56, 120), (57, 59), (57, 121), (60, 62), (60, 124), (61, 63), (61, 125), (68, 100), (69, 77), (69, 101), (70, 102), (71, 79), (71, 103), (73, 77), (74, 90), (75, 79), (75, 91), (76, 77), (76, 108), (78, 79), (78, 94), (78, 110), (80, 112), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 90), (88, 120), (89, 91), (89, 93), (89, 121), (92, 93), (92, 94), (92, 124), (96, 100), (96, 112), (97, 101), (97, 113), (98, 102), (98, 114), (99, 103), (99, 115), (104, 108), (104, 120), (105, 109), (105, 121), (106, 110), (106, 122), (107, 111), (107, 123)]
def r1sG : List Nat := [13, 15, 26, 26, 27, 27, 29, 30, 30, 31, 31, 36, 37, 38, 39, 42, 43, 44, 45, 46, 46, 47, 47, 48, 49, 50, 50, 51, 51, 52, 53, 54, 54, 55, 55, 56, 56, 57, 57, 60, 60, 61, 61, 68, 69, 69, 70, 71, 71, 73, 74, 75, 75, 76, 76, 78, 78, 78, 80, 81, 82, 82, 83, 83, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 89, 92, 92, 92, 96, 96, 97, 97, 98, 98, 99, 99, 104, 104, 105, 105, 106, 106, 107, 107]
def r2sG : List Nat := [77, 79, 58, 90, 59, 91, 93, 62, 94, 63, 95, 100, 101, 102, 103, 58, 59, 108, 109, 62, 110, 63, 111, 112, 113, 58, 114, 59, 115, 116, 117, 62, 118, 63, 119, 58, 120, 59, 121, 62, 124, 63, 125, 100, 77, 101, 102, 79, 103, 77, 90, 79, 91, 77, 108, 79, 94, 110, 112, 113, 90, 114, 91, 115, 116, 93, 117, 94, 118, 95, 119, 90, 120, 91, 93, 121, 93, 94, 124, 100, 112, 101, 113, 102, 114, 103, 115, 108, 120, 109, 121, 110, 122, 111, 123]
def mpG : Nat := 0x7fffffffffffffffffffffff
def pool6G : List Nat := [95894260824688, 115815291383908, 101289242212954, 51811505038394, 95860301653069, 97990706098266, 117910529533040, 59503943175482, 67204852379706, 30147168062810, 116884740590948, 118022720873584, 95791515070554, 95859899256164, 67205154369594, 60607748203578, 94790454295408, 93721410812493, 107019201170788, 97991477850202, 94687775650138, 85959999442276, 91478967335536, 95791582438477, 97990707329626, 118109105900900, 117884491293808, 97990706095194, 85891548400986, 118109106756196, 51811505032506, 101413293079396, 93686647634532, 109088669973104, 51879703563620]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 3 => 3
  | 4 => 12
  | 5 => 96
  | 6 => 802
  | 7 => 2696
  | 8 => 1226
  | 9 => 57
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xad501321951daea43854310d
  | 4, 0 => 0xc067c2c6be3b8509b9417585b8ecf9deadd3808097883784945098208c08e5957f55d3076e82afae510a02e9228c5570
  | 5, 0 => 0xa90fc9d6a7784744a480a68aa46a9642a3877a8da083f788a059f1519e9b3d659e67413c9a60a6c998cdbf1998c63f37966a60ee91f7599c8b208ab78afc8d8f8a7259888a5ba22e845c905481d2a391812eddeb807026337e88bc8378982cfc782a9e6277d12a40752213c47380a7e1709bd4196e70e1006b952f2966ea53285b05db3f59d8a9e258bad411579ec80e5710394f4f667e714aaec9ad47b728f346bdfcf644f9db7b44d19b2b42d376c2419dc3a53d02f43c3ce3fc613c0441823bfcc1a039a0e357338f280732c6e3e530613c25246560541f9308261ebe77491724334515f620f315048ce411a763690fb0ff540f321b680d145fd601f352b3
  | 5, 1 => 0xff578442f8212073f6445f5aefb63f4feddaff0fec124006ea906af3e93709d3e7251fc5e609f92be5eb683de3e87ea8e30c2d21dc7a5295d91d94a2d6f7546bd49aa7d7d3a66ef6d12fc465d04a2578cd656130c5ddc640c44ba819bf4c1ceaba5ab5aeb83b0f4db46845a5b3d9b6e6b212c9c7b1952044ada8b623aa9fe729
  | 6, 0 => 0x149c33f01486977c14820ea5147059701405b83b140494ed13d034a81392437d1348e38e11ecef2f11cc76e71136d57311357c5f111c354f0f99948b0f61a0130f2798db0de37d680db5221e0d40be1b0d26935f0cb597e10c70d6520be0af770b39fd0f0ae1fcbd0abdc0df0aa64aaa09fb0e2809dd5c2c098f0ad008842f720863b3ff0850552b08343d6607bf1c80079ab8d406d4c4e706a77fb0069858aa0641cbc4061ee6bc060ea40705da989605d1f97d057cd88104eb2c5504aa23610453b61d0425aabe041cb52403f1e7f203eb20ac039a8ca0020811230207ef2c01e21a6a01c6b55201219ede0120ba69011f1a86010185fd00bef651006732e2
  | 6, 1 => 0x29923ba3295829c128d7bfe928c8976828b94bd328afdb872883519d281cb3da27dcde3c27bb7230279cb6dc277e59de275e0c172727bfcb270efaa7270d9af626ebbd4a26b22e2926b1db3025ce838a25b0a5cb25a929652554cb7b251e048a24f37fcf24d2b392249ca57b23f77b7723d299f723a8b6f3232f8d6f222debe121b7d722213c20d7212a0d392114506e2101b84b1f8dc9211f6176ec1eb688061e8986441e24ed001dd1bf151d7b666a1d2844fc1d2442c21ca7590f1c3877cc1c081f9b1adf24fd1a60bf711a52eedc190401e317f6bf5a16acae38162ccdfc1616782e1612661615cf6dc515af0a03157a87e41569e6ee14eae923149dbdfb
  | 6, 2 => 0x3f7eeaf13f4d976a3ddbb5d13d89a8193d5c99593d4adaa13cc953333bbdfa3f3b82b2803b7c76223b6307fc3b5e89383afb13763ada70e63ab91ae93ab1e5793a72ea6439f16e643909b27a3908a63c38f0204f38ea579d37ea9a4a37dbcef537b555da37816f233701c37136bed7df3614c1333605044335acea16353f28723500fe17343574fc33a66656339b99e0339b1e513368e0b23297ed4f3204f04031fb4cc831cd6df231c3d7d830bd45bc305f99e93017fb3d2fe8296a2fc46e5c2f71d9be2e14d65c2e1031a52db2f07e2d1c17862d01a0e22ce4ebc92c7e27fb2c7bc1c32c6866752c5aabf92c37b41b2af90ffc2ae3a6f12ace788c2a4aaae3
  | 6, 3 => 0x58964c905835fb38582dcd59582a5edd58247690570c6b08566962e25632c31a551efd8054476f1e54414c9f535aabdf530cf17552e3e591523427785207971551637a7450b05ecc4f7e987e4f6ca7954f411bca4edc99474ed421e64eb8470f4e3ca28f4dfd2a944da5e7e34d9787324c9379434c9257644c80bafe4c1573b74ba4f6154b1a9a714a722e714a4c87d64a219f0049ad4698490631db48a18b9d4850bbb34827ced3478913e04723137f46f2ac1645c7a6c5454bd228442f1a90441c39d04410ce4543c819494320af3f43073a1942d376c2426e476742415cdd4206603e4136e4c74119a78d4118ded64071fc3e406b1781404ea1064041d8c2
  | 6, 4 => 0x6c2b1daa6c1393fc6bba07706ad7cd486a7e9fb56a22ec276a15a31a6a13f95169f010f669ed578e6911721068a6cca3682923d76807925567e7e87f67b553d067ab7a5467a0e497676bc1a26729436866c48bbf665b864d653242af64d6f5566464366b6450a70f640e400c63bce6f063b7d25963562bd4630aa0d862f88a3f62d8219e6273bf0f61a18665601e514f5fcafb845fa79f175f8c68455f4e063a5f0ad68e5ec0473e5e8aacd15e6c85cb5e4e5a3f5dbc0a4b5d90befa5cb45a425ca5c0405c8f1ed85c435e9f5bba091b5b62d6355afc7d515ac3896d5a80f0525a5d507d5a4a37395a1d800959bfa2ea5970c86b594311d4591270ca58a6d218
  | 6, 5 => 0x7f88ca3e7f058baf7dfc70c37df38ad07de191a77d50f09b7c7a740f7c2d56747bf420507b5e8ff67a976e467a7d676a7a7c996b7a78f95779cd74b17935cf6378fb8b3078be2559789afcba778bd4f676e0827276a51748765218bd760007bf75e2df4975cccc12757427f175515fb2753e4d3e7521280874ebca7574d5131b74c17b16747faecf7416b20b74067095732597f573036c76728e7bbe71fb1f4671c51bd57183a33070f074a170ebd7bb70710fbe7009635a6ff4456f6fdc21006fce0f126f6609b36f61b2c36f1c74b16f0ef87e6eebd99d6e61eaf86e28b2bd6df328b26de139446d9857e86d7af02d6d4d492d6d484e216d13cdef6cff6d9a
  | 6, 6 => 0x92ce81da9290aca592585ed191f5caf991e5d7f291b4c06d915c244d913963829122d6d390faf03990e420509097d5eb90952a709026a7a18fb196468ec4ca5f8e427e658d6c38678d133eef8cf978fa8cdb9e198c08b4d68bdb09aa8b24c0c48a8531b28a4b045b8a36234e8a19cd0989c7999089c3dcd5890e09fe88ad20b1884933dd881aec0987eaaf0787df844d8794b09587461e758725aff187110c3286bf7f79868de87f865e9a3a865e3c6786486277858214c6851d30cf84ee62b48460d42d845d822783b8c3cc836f92b4836b2d9e833d030a8298012181a71bd180f48f6b80bada8780b60a668081a4cc807bd5f58072348a8067e0377fc6f671
  | 6, 7 => 0xa6b57597a6a06b6ba623f830a61e79bda60f1480a5d79f8da5c26029a5a27076a55f79f6a542a9b4a49c612aa4416bbaa43d7566a3f1591fa3cbae2da33c3520a2e72c46a2c30008a2a2c74ca286ba18a24ca595a2289a16a188500fa16a2909a03c5d07a038174b9fa937339f506f6f9f10b2649e64a4ce9e3a1e359de25c6d9d76816d9d3b79d59cfa0e329cd84ec99c94e9359c20533b9c01c24d9bac10fa9aabe5bb9a6f30e69a584fad9a266f4799efa40699daa2e899cd5d7a99baf52299a6be2299a1eade992ded629922873197fd266c97bb6318973eefdd96baebfb96b42c87965048c59641710f95ea5bec93e321e9938c48599358e15692ed72f2
  | 6, 8 => 0xbdf8c20abd559667bd10509cbc8857c1bc2aac54bc27d564bbab6229bb533072bb519726ba0d62a4b96108cfb8cd2faeb7d2b659b7be1b69b798594bb6a18b04b63faacdb6345054b61c0f81b5dfc58db59a7deab56dde52b370e7b9b3444b07b32de9fdb2d016f4b2536edab24b42fbb1c02771b169cf96b14341cfb088981cb055d431b04f315cb04d615ab0218ae3afd66f0cadf4fb33ade12165ad74c293ad328deaacf1aac4ac78f20dac7093ecac661f1eac5284bdac05e2ccabd9a06eab2a110bab085d67aa01f204a984414da95bd4fba895137ea85350bfa8301ef9a7534d12a7436e64a730fb40a725475ea71fe5b6a716056da6f1829ba6b7986f
  | 6, 9 => 0xcdeaa078cdc23d2acd3a8d55cce24d97cc92755ccc67261ecc5064d0cbdd043fcb5e9509cb21e7e3cb1f9ddacaca242fcab14746ca7bb90bca742fc3ca132439c9bfff38c9b1555ec9439cb4c8e72834c8cf1ab8c8b345fbc8887321c85693b8c8281d50c6f4f36dc69da9a5c5f4c25bc5dab71bc5d69b55c5c75964c5b90befc4d737dbc4b16616c4a4b1b5c479bf81c4732420c4105359c405e489c3a6bc7fc3973726c3869bd2c358b69bc2f5623ac2ba794cc1ed8917c1cca1cec1b47510c18e893ec18e6182c188998fc153cc40c135b55ec11ed75ac08a20cfc067cfb8c035b65dbfd86ed2bfc207d6bf70a5f0bf557c39bf54293ebf3da5a3bf2e0c2e
  | 6, 10 => 0xe0a272b6e05d2cebe041bab4dfeb046bdfb259c7df841ef2df4548b4df23cb08def61e9cde766d77dd4f0ffadd315dcedcec24b4dcdf3466dcb4bb8fdbf21b11db16616cda425d24d9971dafd90cf553d8e4d797d7e34e68d7cb3584d77a102ad755e02bd6dc1022d68ed7c5d67c4db8d5e9a925d5e26988d5c8eb77d556020fd434528ed415d7f6d3f83582d3e78c1fd3a66ef6d36e6732d3356cd7d2c25b66d289d5cbd24490aad1ef4e40d19e90b2d148dcc0d12d9927d12d4ba0d1184709d10fc393d10f18ead0cfee2cd07fd519d07391b3d04b4050d02ac6dbcfcabaaccfb4aa64cfa1caaccf8ef8eccf8dd257cf4aff2aced18eafcec49cddce28adb5
  | 6, 11 => 0xf45666c8f40471a1f3def276f3ca61d7f3bbc866f37dade0f3284a41f2b1bfcef29b3247f23be4fcf21ebf0cf2131bb0f148b5c6f133acfdf127da62f0c0fac3f0451c09efb73d67ef63c25ceecdd997ee664bfbee31b70fedf59469edb94a8fed1656d3ed0cdd9ceca62c8eec3fe5f6ebe6640cebd80e06eb733f74ea35c3c7ea1a851ae9d0f52fe98ea022e8dffbfae8dd3df5e8c2ccabe824142ae7b6883be7ac0757e7a05775e770e490e750de15e74f12ace739c718e704dad0e6b65de0e69a245be6580941e639d85ee60e52f0e609f92be546c071e4081094e3488072e3157cc8e311e00ee2bd823fe277f46ee2581076e18c8151e17e99e5e11d200c
  | 6, 12 => 0xffe4bbf9ffde7b23ffb4eccaff79e108ff64e739feaaaf92fe236a9cfe07a393fe0460d1fdb72b8dfda77293fd913e16fd27c16efcf62553fc880381fc49f838fbd5bd69fb94399afa9a7e07f9ef8ce0f9d0851bf9c2745bf9a1cc60f91739c9f90e1b8cf8e9d0d2f860e5faf67ff995f61b145df5d78a13f595efb1f51ee0b1f4db9296f490ecd5
  | 7, 0 => 0x5f64e7405cb050505b5f86d05adbcb60593684105566afd0549c2720538722e052a474c051aee460508f76c04d04f7504cea11f04c9cdcd04c8ed3704c274a2047e33be0453a716044f8bc203bc41f303b4ae7b039d8bc8038ed979037b898703652a7203490a24032b7c5c031333420313303702f6ee5302e8661002e3c52702dd727602d6b59702c735ee02bf725f02af43b602a8b1740285c8da0279389402608f5602225ac90218019b0217f6ea01d9bbc601d2f49601c8edaf01c0a2e701adefc0019d61e40184448501701e9d016e3773014b17eb0145ee0801337034010903cc0104198300e3454100d1b71200bde8f600bd3370006f46740026efe0
  | 7, 1 => 0xc8d03de0c88061b0c7edbca0c7697f70c52c6710c451f2e0c3a54940c22cb6f0bfe21200beef12f0bda75390bb963950bb16cc90b5dff560b54e87e0b4e86960b4507a70b37ca880b3557900b2a34c60ae101ee0ac65b250ac3c2f00ac27edd0abee11f0ab1d04f0a9bb57a0a91929f0a8559900a606dbb0a44ae240a35e04f09c48322098f4acd09892a5e08ff05a508b20ca8089a90f10891d3ec087b71f0086cb65f085d631f085c46f508439c0e083dc17407f0224907dca6b807c812d807b3f6a5079798d6077b439a0758499e072f7f9a072b8fbc0703f3cf06eb86ba06e6a5af06d8467d0693111506702c4b0650a42c06477c68064302cb062a64c9
  | 7, 2 => 0x13ffcb9c13f7d32513f3707213db80c413cca60e13b644a213b0aa6913a5768b137d159a13525e14134bd769131e5e4113093ac912dfbd1b12a578e8128721a61268faa012373fbc1217d218120d0f3e11f06ad911ed677b11a581a2119b4df5118f859a11538e0b11523d8b1145213711427efe11191dab1101aadf1100ace410fa400110c2f5051090d493107ee145107118591055792e101631ce0fd5fcfa0fc21ad20f944e600f61a0130f544ec70f3ec5f50f14147b0e9ae28d0e7fe8620e5bf4300e4427690e393a150e262e370e18e35e0e150fb00e02eb100dfd8ba00dabadad0d634f9d0d1898a10d1410b50cff68d80cf472090ce1d5850ca660d8
  | 7, 3 => 0x193f4ae41939f47c192304301919e2161910df2a190ee44f190d62d6190c087619011df918e545f218e2b15618c30b6f18b8204618b7cc6718b4cf5918a01e0d18879ead1874ded01815c0da17f3691517e62cd317c643f817bf34b417b4472e179f56e0178e88c91784a5ec175808f0174f322d17498e5f173b6ac01727759e17219a4d1706d02816e0664516d9da4616d5794f16ba2c2216aed34e16a045db166030cc165ad6cc16577713161db57d1610978315f5d88b15e7beba15e1007b15c96317157a87e415670eae1545a546154096981536f5a0152fb4ee152e3375152450981521858514ec006314e9bf2214be8abf14a27132146ac20b14550642
  | 7, 4 => 0x1ec9a6f71ec773911e89ccb61e78be8a1e6fda161e4bb9171e42d59d1e22fe391e1e5e521e164d8a1e15127d1dff544b1df8bd821d8a78ed1d821bb21d74b63d1d6f7c091d207d1e1d1043301cf51ab41ceb37d71cdbee871cdae5cf1cd9d5571cd68fb91cd1546f1cbc460c1caf01861cadccc41c9de1971c9b82401c98c68b1c9097a41c8e841f1c8d0fad1c71e4881c5e9a9f1c1b4f211c0f84c21bf5e1041bb5f8361baa94c31b8667f21b71347e1b6db82a1b5a390f1aefe2661ae869901ad022891acd78dd1abab8251a8af6b41a82b8fc1a7a907b1a65eb411a5c3e861a565cc81a4307a91a3cd7d11a39ebfb19f6988819edad7f199cc2f1193fa88b
  | 7, 5 => 0x259602d125771f2b2543d5b8252993fe251ff9a024ebe08224dbb8c024d2d63e24b64aa324a7126b249ed592248f15d7246cacb82457c97324115f1d2409cb5223daaaca23d66c0123a2aace237cdf75237c2733234eb8fc234cbabb233fc4e7231f07da231151c22304fb0d2303c0fb22ee679722e906b422cbbd5722bed460227764612273fc402271615e226fc3b92262fb7b22508b89224177ba2238671a21e8668921d7fe3c21c1a0cc216f51192141864720ec656720d7c66920d44a1520b904b820ae554020a5f12120a3fdbf208cfc252086e9f0207ba2a3205b4efb201b7f3d2014f6c6200418631ff036351fd811c61fb56d7a1f60509a1f3a8181
  | 7, 6 => 0x2b57f9062b4d2cc72aeb6d2b2ae9ebb22ae907422adb17f52ada22932acd8b622abb391d2aafe87f2aaf75172a6230c02a5c92ff2a23f4e02a01efe629ffda8d29e3487529d8b8d129c92c4f299da084293cc1c1293a71f92936220b2931c029291bb89a28fb3b4428e7344628d187f028b34ca628aa420228a985ec28a5e6ce2899f5ac287a1f842879f2b5285c4dd92829122c28025eef27fd4f1127dc8a7c27db75e527b71d74279ef905278b7ca5277ca5ed2763609f2757fe68274327e327240e7a27081a182706ceb12703bee1270231cb267858ab26668a4326628f8f265d7657260a9f7f2604191425fbf88525ea264325c8bcd825ba81a225970400
  | 7, 7 => 0x30cc821c30c9ea0130c1874830be633530bb446530b353c130b1fb2c307f41a03065364c3056d5993052d7e0304a38dc30166e86300855542fefff922fce003c2fca71a22fc5c9d62f9746aa2f7b823a2f622c852f4f3ae72f4da7b62f3605002f323f7e2f30353c2f1c7a532f01fb1e2efc0c8a2eeb9d9e2ed47f692ec3067e2ebffb4f2ea3725f2ea2529b2e6d20802e36f3962e31ebd12e2d98992e2bc1752e1b1a982dd1e7c02dcef4e22dc2dfc42db7a5782d920e5c2d8fa4172d4b4a562d4a41062d3c4e342ce4ebc92cc663a72caedf972c9b14692c5edd722c46766c2c0bc31d2beec9102bbc8b712bbb73a52ba14e5f2b92157d2b895bc02b5f5dba
  | 7, 8 => 0x378487de3783701d3734ec33372e54cc370cfcf836ee023836c2c61036ae2358367e9fd2367e3a47365c1b033652973f364a8554363948c7363581d9361e670235e429ae3580e82b352a87163506e00b34fe19b334cc2cbc34c1eb7a34b1ebf234a6bbf3348b41c9347ab70e3449c641344473dd343f2e573416267d341521d8340361eb33b233f733a2557d339b81943352c396334bd9f5331534613312508032bdc41632b0d2f1328181fc327dfa05327d376f32607e9c325632be3233e70f32226dfb3204fa4d31fa49f931e7888831cb1f3231b1172131a30c97318be44e3164e7e83151dea331443710313a5c5431088aed30fe9cc530f8a76830e893b3
  | 7, 9 => 0x3dc8c2183dc114fa3db910c83daeaf7e3dab0aa53d8a41553d6d90453d6725923d459d153d3fa6333d2766423cff97f63cef233b3cd70c963cabcc2d3c97c1f93c763adf3c7613233c5ebc873c26095c3c1464d73c01a6cb3bdd40a63bbfd1513ba5b52b3b8dcaae3b801cbc3b41eb9b3b338adf3b0067963b000f0e3af7f12a3ae3a8ad3ac8ab9f3a7ddcbe3a7aec1c3a73dc373a5a8dcf3a2551873a15bdcf3a12801f3a04e49639f0f12a39c9e25339ab11f4399419c33976a0a9396d524c3969f3d6395d73d23945b0c33927368d3918c5e23887afd23878e26b386169bc382d9bbf3823a33e38229624380da3c3380bdca037ffac0337e6fc0437970a7e
  | 7, 10 => 0x4552fee7454e73a6453e4e0444f1f74244f1bd3d44e90a1544db246f446036eb445e0ad8444e344d444a0cac44390ab24434ab20441b814543d6d2d543c44e0143c02be1438d9ffd4371731e436df6ca434e2aa4428bfec1427afdc5421ddd71421a610e41e127b141dca50e41c54ad94192373f4128b8584108e50440cb0ceb40b80b07409b8bc24080d43740777f62406ff8b6406732c940615e6b404261af40241fef4019330d3ff50f153fe648123fe06fdc3fa462ac3f8ec7693f84e48c3f61959f3f20301d3f0ca2f23f0028873ed9253f3ed3e4373ec585cf3ea6761b3ea0d5ee3e9914483e43a00d3e4151ca3e2400eb3e02b9c43e0109173df1af80
  | 7, 11 => 0x4bcddd2b4ba9c4c84b96cca04b730a184b582f4a4b526d134b4d97c54b4cf95b4b467cb24af7ca634ada42f34acce9f94abd17144aa191504a77870c4a50ca294a38a5ba4a1e2fb04a128cd649dd75b749d394c249ba20b949b20cd049a2a269498c6bec497b0600496638ed494dc8ea493c1125491384b7490a59da48e36a4a48a6f855485b9b8f485aadf0484b38dc48471d16483e998a482c689d47f4ffc147bfe513478b049c47839bf64776b23b47690df2472c79c2472b46ac471f10cd46f2ac1646ec3db946eb99b4468e74ce467018b64654d3a646343317462bb23746168c2a46000fd245e9d92945c7f0564598f8e74594ea5f45901eb445553f88
  | 7, 12 => 0x522f72ed521abe4551b27c0b517d8ba05127d968510e3f3a510ba27b510786b550ffbcde50fab9ed50dcb163508cb812505c8c795033f451502950cc50163bdf4feff19d4fd59d154fd24aa64fce385c4f9ad1f84f85a9594f794c924f2f8ef04f084cb34edfaee24e50438c4e3f58294e13807c4e0b11554e04f6154deb8f024deb255e4de93e584daf738d4d9e9b624d9b1f0e4d974eeb4d8011e64d7ce0cc4d745a754d6c88044d5727714d3320ad4d1e74774d005ddb4cfd8d2e4ce3b64c4cdeec904cd1460b4cd089404cc975b84cbf4ce24cafc42b4c84b7a04c83a5fa4c37c6724c30b8a94c0247bc4bf6ce9c4be803844be2eb4c4bda97b44bd60637
  | 7, 13 => 0x56f8a74456e49f1156c64e4356bd3f8856b5173b56b3e7e056b3893556a325ad56a319c956832d6156650c9956522feb564e7ebe563cbfc7563011c7560b054655e5f96d55de241e55d5cee355d15a3455be50ef559d3ab45596417f556ef3b3555b6abc554a7fa655440f995540c7ae5504e78254ff352254ff0d6654f0ea9854c5c3a154b6764c549851f05476faa35465cdfe5463fdb55462dc165442c47554323c225428944e5410e65d53fe502253e2c52953d021ab53b74a9a53a4f4655392541d53877f18536a91e253580fea5347aaef533ce56052f0824e52e892b352d7e4e852bede4352b6f6fa52b0fb3c52ab4345529eb812529265b7525990e1
  | 7, 14 => 0x5c6f7e7f5c6f06355c5f392f5c5e381e5c3025fc5c2afb815c09abb45c03a08b5bf9ce315bf0fa2a5bc1c96e5bb8ca865bb272975ba8fc525ba47d135b4f15a35b2f385c5b2601d15b255c2c5b128f205ae63bb05ad2b60c5ac2c6eb5abff3265ab5f5015aa9b1995a9eb6445a9addfb5a82492a5a6a8b695a659f515a5679105a4a37395a3f1ea55a30249f5a25d2055a1bef285a18f8a05a04736659fde2ca59b96e7759b0721d59a76ea159775ad45973576b596e5c37594ce299593190ac5913de8958b6388d586b5a9a5821f3d6581ea6435814b2755810bbf35801c42a57bd690357bbc0105756bf365738a9f5572a366257105f8757070c4f56fc613d
  | 7, 15 => 0x6275a1f86252acaa625000bf6236c44d62270064621c3cdc62165f80620cfb8261eb1f0e61c4ca09618596be616d90ec615284dd614187b8611354e8610723526105ed1760fcf78960f9d6d760da198d60ad96c660927ba86078bfb16062c174606293f3603d677f601d7ba960171ebd601628c4600c5bfc5feaad155fe8db155fd8ab745fbf91bb5fa1511e5f77a7ea5f722f0b5f57bf115ef28c9d5ea905645e91c3d35e7a70745e77ec1a5e21f32a5e087dba5e0501665dfd2e695dfc1d035ddd22a35ddd122b5dd1ec855dbf7c615d8b50955d8657255d85382e5d813a755d448e255d378f395d2467545d2251fb5d2039a05cb9cc0e5ca815a85c7a160f
  | 7, 16 => 0x69840b4f6983752669745b96694cec21693ba1c868fdd11e68e6710468e44eaa68c9207468bb24ff68a799566884795d687ffb5a68619d0b684275cb681828b06810395f67f50e0767e462e867dfa9406770f19467479495671245e866fc8cd366e9484066e391a566b815de669d7bca667c5d7c663dce85661cab186604f7c466028f3c65f834e665e403f765a3f96a6566451d653b971b6522b22b64e7d4c564e4a61b64cfb056647651c36452ba5e643b2e7c64131d2e6401096263e67dd563d7187c63686534634a31a66349f9096348e7fa63223c7a630aa0d8630a18df6309a56b62f2ad8e62ed7c3f62ece91062d1bbfe628ff35b627dd0fd6279d816
  | 7, 17 => 0x6ee49ddb6ed9ebf36ea37a076e93a4626e86f26e6e7d7d3d6e6c0d696e6463096e295eb96e1d8ae46dff6f096dee6d9f6de910696de78ef06dd475796dbdcfcb6da50fba6d33b51a6d32df956d25bd346d01e5086cf2dada6cf2899a6ca2f2a26c90cb956c8448876c7766d76c3955c36c3342826c30ddd46c2b1daa6c269d1a6c0ef7276bfb4b7e6bd7c96d6bb3172d6b7f01cc6b72a6146b5e07266b5c883c6b47c2456b40a50a6b35485d6b34f9f16b2975c86b12ba756af45aa56af397156adc34cb6ad7cd486acca3e36ac05b686ab5e7476ab50a526a7ae5b86a7750716a5d6d8d6a38353a6a09992e69d17f0b69b6262069944ca76989a0f6698741c9
  | 7, 18 => 0x7516bf6674bbd4ba7498330c746f70fc746f14e6746eb095744c28c0744b2fc67422bf897415c86473f8dd7573f21ba573ed845973eb9fbf73dba24373b93c3b73a42ebe73a2ad4573631c917332ee947321822a7318b35072cff3df72bce2ca72b66a12728ec54f7263b16172562a0c7255488d721be5d97219f05b71f9328571ee1d6671c4e78171b9222871b5487e71afdf0e719cff2c7199e6aa718fe5f47186a607716ac3be713c407e70ff8aad70f2bb8470eaf74670abd6ca709007b3708f8134708c04e0708b22fa706079157047e444703d20ac7025bfe46fea429c6fe36aab6fe18a426fc74e8e6fbcbc376fb99b076fb0790f6f787f7d6f0d3104
  | 7, 19 => 0x79e618a279a807f879945916797f781b796f7775796f10ab795538f879473eb679332b7c792b006d7929a61479241d71792340e378fb8b3078cfeaa478c5d11c78af36c178a679a978a16cad78975718787a04a678756459786ac26e7856e101785591a8783dceec77f5cd5477d0a06477cacf2077a117ec779190027785c34e77808246776d562d775bb9297756b3d077376a227713c9a176f2570576cf6a3a76cb073e76a42ad476a07adf769aab2776981fb5768628ac7654765276501b8276497d33763e5acb7603029975e9fdec75e5f45875d861e675b65fd375ae762f75a999bc7566af277553ffb375517b82754e146e754b7675754a76b3753cd87c
  | 7, 20 => 0x7f20a91b7f16c98d7f0d5c5f7eff461e7ef8e5e47eeebb767ee2ae6c7ee1933e7ec36c387ebd748f7ea358697e1cc0b37e1641fe7e0913087ded75287deab6337d7f39fa7d58310d7d475ee27d2177ed7d1f84c27d0d2faf7d0305217cff4c067cfac94a7caee35a7c8e66227c7a88b57c674eb07c64985d7c6316e47c4a36d27c35fc257c09507f7c049b887bf5e21c7be6b32d7bd4fcb57bcf65ff7bc7bc8f7b92d5907b7562417b6994847b6057077b4e4f277b4e07a07b35e3317b303ff87b2246947b205a2c7b0f8c157ada59fa7ab75ba97aab8b4e7aa4048c7a9af9cf7a94adbc7a7d51517a4dbe1a7a33cbf27a26ad697a07cc4679f6d08479f31e18
  | 7, 21 => 0x8509b70c84e61be584a2a9738496e31e848f9194847892e4845e76be84554d6184518e9284514fa88447b5258429fe2384219e82841b1ca48411c8bc840eb8c68406884283e2b03383d8973a83c897e983b5fb2483b3d10983af9dc383abaf398395fa128391d15a836a57f883134f6282f8a7a782ee477482afd579829bc4ac8285c691828287ca826b03ba82688dbc8266625e82649a2081a40185818574418168d1ec8159c9f08135f7ea8117643681141d298110468180b06233809a223980980f6f8096d1e380761e0080722047806b993a804fcc118040ebe58031dae5801ee4e37fbbfeb07f9eb9e17f9565377f6653577f570ff07f4caa8d7f34ac6f
  | 7, 22 => 0x8a891d648a7e0f9d8a4cadd08a36db318a344baf8a2f52618a0e8f9289fc154189f3052f89d827e989c1a69789c0fb4e898c180c896d434e89553a88895177728949df0989260e2888f0527d88eb1ddf88dc4f8288db1f0e88bb8eed8850a225884a06e7883da61f883a1e28880cee8687ef607b87de59af87b4eac2878d72c1877ae398876543ae87629a46875da9ec875bae168754f2858750cffc872c744a872572fa86e9adc286d4761386a4b7d68698f625868b433b868ac88b86721e1086543c5d8647bd1d8645f255861c2e0f8612f9bc85cb047485caad4c85ad787d859b0587858695c5857f463f857a9b80856969d5856331c08550838c85120b8f
  | 7, 23 => 0x8ff2cada8fb196468fae4a8d8f9cdb348f58542e8f4c2bd98f4736618f3c76f18f203fe48f1981a38ef38f198eef412e8ed7b53c8ebddac68eb62a0d8e8f31768e756af48e6aeefe8e51afca8e4e612b8e441ff08e26bfae8e2235c08e1d882c8e112fb38e0bc07a8de4625f8dd132278dc931fe8dc0fb368db185918d906a3a8d581d288d4c72af8d44168d8d38fc838d32f1478d2a907c8d1a424e8d126c0d8cd964bb8cc4c84d8cafb00e8c8f94688c5bedf68c4661908c3351a28c1bf0918c0fcc978c0003358befe1b18bee0bd78bd8affb8bd3b9018bbf66068ba885288b6612fc8b41456d8b313f378b05909f8ac96ee18aa9e6148a98c17e8a89fb07
  | 7, 24 => 0x962dd88495d7360a95c8b3d795981966957fab2195738f3a954ffe07953a2518950e478c9506cb2f950520b694e8dc5894bff63094b4569094b35c5a94640375944781f693ff3e4593f2783893dbdd1893da54a193d1fa3b93b4f316937bc7e493577abc9347b7de933652cc9334d6a19329b4689303171f92f58e7692ed72f292cbdb9a92b8edad9274984b926ace639267466c9254013c920fd1ec920e9fe191e919b991d10b01919a97cf91945fd99172b724913f8f67913362cd9113a2ba90fe0fbe90fb7e4b90faa97290f0952e90e1406c90cb445290c20f4b90a7af9c9079741d9066cae39063591e904022009031877b9021a2cd901edd42901c17b5
  | 7, 25 => 0x9cb6c4159ca0039b9c6e63519c20533b9c1426b59bab27c59b92527f9b8fb2109b79574c9b6496b69b0e5f319b0d9c679b02a3d69abd2e659ab5ef7f9a9081629a8db0ae9a8515f49a63a1d99a5d01ff9a58843b9a552cae9a53094c9a1ae87b9a1a2efb9a1892b09a16eac299ffa31e99f9b48e99d39a8b99a96ef699a7df6a999572f6998ff080998905879964da9a995eda82993a63059939ddbc99283a1e98f6efde98f6b6c898dcbe0e98cd057098b731ef9886f9ef984822e4981f8bc497fff7a597be88cd97bb0c7997b87b5b979656a297853007977531cc97248a2996ec295d96e4dc7b96cc2a199687310e966c1a70966ae86f965daa899631d63d
  | 7, 26 => 0xa3c6529da39daa41a391dc37a378b4b9a3307e98a3120dc9a30fcab5a2da989aa2d4b0bba2c9a55ca2c6791ca28f9fb3a2842a31a2754b28a1e65742a1d567b1a1d49452a1c4a359a1bba7cca1af4b50a17419bfa147638ea1237ddaa0dff563a0d8e4b1a0c97d86a0b45952a01da0619ff356169fe74f3f9fdc26a59fd19a899f9ed0dc9f9a0f0a9f73db939f7181e09f22ad409f017de09f0120089ef5ef599ef5815a9ef135449edd66de9ecfa8da9eb668fa9e9ddfd89e85bb699e7e74ea9e6d2d9b9e6b8d929e0b91d79e0341399dede79d9dec55739dbfc3e49dbd96649db3b2ca9d94ea5e9d6834e89d56dcac9d2c109c9d1992669d16fe069d1299bd
  | 7, 27 => 0xaaf1eca6aae116caaaa6637baa9420a4aa908ed3aa7b3ef3aa5056b2aa1d5a1caa0b4670aa011079a9f54c86a9e134e3a9cc75e1a9c9db72a9c19100a9be5ca7a9979555a975b853a9430d46a93d9ef2a92d2baba92d13a9a9217e23a8dc3fafa872fa8ea84c7657a8472532a830697da7df69cca7a2c918a75f0fd6a75ba966a7501816a73e3472a71f4004a7149313a711bd3ba7020d1da6f4aca9a6eefa16a6c3aad8a6c37a86a6a8f0bfa699e0a7a67bea5ba66ecf14a6292400a626a7f1a5df2d46a56f79faa53e5d47a5151a39a4d55030a4b7ded9a4a9a228a49337c9a476667ba46037bda458f83ba450281ba447573fa40bee79a401d783a3cfa49f
  | 7, 28 => 0xb01f7f16afff8846aff6235bafdf39f1afa19440afa095e0af9c5338af7c2f46af750a15af5fa4cfaf5c0aa0af4ca8e9af2ac814af24759cae74d7b7ae725cb0ae42d19aae322b3fae25113bae1cc239ae0157b3adfccce3adf88a58ade21543adde392fadcaebecadc0bf04adbefb81ada54cd5ad89a750ad78068bad5da6dcad5428b2ad3a037dacf8b329ace65a85acd048b6acc838f7acc4bd5cacbd1471ac9d4b7eac82173dac65e7a8ac5d5acfac5bd2c7ac2ccb35ac1e029eac16f3faac137f86ac04fcddabe01b03abbc48acaba21d90ab951a5aab915a7fab8d39dcab74cbc3ab54532fab40e85fab3fa912ab392a54ab2b35feab0391bcaaf7b587
  | 7, 29 => 0xb5f4d533b5e996d6b5cf45d4b5c738d6b5c72fceb5baa69bb5b8f130b5a4d64fb58c3376b58526fbb57b861fb55bb435b5582c3eb552ebcbb54488cab5371cfab5356972b530286ab5179399b4ec0e2bb4c678f3b4b13997b4acccbbb496c0a5b41b8889b4098ec8b3f28450b3ea3733b3e0c6e7b3c86c18b3a34628b398956eb3415c51b33107d2b32dd002b30c7f63b2e33d5cb2df2d80b2d9ceb5b2cda23cb2cbb00fb2b73e45b2b0923cb2ab3aa7b2754e97b2115aa0b20a6775b1e2c690b1b2d846b1a56d88b1935d20b17be717b16a41a4b14e0abcb13fee63b11e3baab11c225ab10fec96b0eb5c7fb0e1f19db0b93c27b0728432b050b63ab044a1ab
  | 7, 30 => 0xbcf85c74bcf52ed7bce877c6bcb8b0f6bcb49530bcaeb2babc8f5deebc6486b8bc53f60abc346a2ebc21c0afbc003497bbf0f2a6bbe8989fbbe8538dbbe2090bbbda4691bbc864ccbbc3745abb89f185bb77a7e4bb3418a8bb1884c3bb144307bb0557aabace1b3bbaa2c51eba980720ba7e2584ba286b0cba0ede81ba0d184dba0ae387b9b0e6b0b966b376b94cd0e8b9375b9fb8cb82f2b8c36772b89a4bd5b85cbcd7b84bc6d0b84b57f0b846c6edb8328c42b831c61bb7f81430b7eddc70b7ae08a2b7a1f54db78e6097b777c4cfb754e947b739b4d9b72dd4fdb7103733b710088cb6d3c395b6d0dfbbb64e9fcbb62bb33ab629fb5cb6223002b6149251
  | 7, 31 => 0xc3455f8dc3418c63c33e8f23c3246cf4c313fc70c2f8ab36c2cd0c77c295c503c25eee5fc251f13ec24e5a2fc22a08b0c227ec9fc205001dc2043e02c1ef4465c1e6d52bc1dda3bfc1dcdf04c1d2ac37c1afb151c1ae50e5c18604b2c17e92afc1609695c15ab574c138de42c132c639c11c134cc10e56efc0f11e14c0c99b53c0b3447cc0ad224fc07bc80fc0773fa7c047c27ec035b65dc0116838bff94b15bfd91259bfb78c9abf96f89dbf83f7c1bf7ad17dbf40bc43bf16cc31beb062d7be66af3bbe4a9776be3befbebe3316a8be1895fcbdd7fd38bdc78934bdb1acdebdb112e4bdab94d2bda6d551bd816734bd71a336bd67066dbd440736bd34167a
  | 7, 32 => 0xcab28e00ca9d48a3ca5cb037ca468591ca3efc4eca0578e5c9f3fa85c9dbe0cfc945605bc92ddc4bc92c708fc909674cc8feee80c8f9ad78c8c84686c8c2d0b5c8bc9a67c871f6cbc86f33eac861f688c860ef47c8605c18c813aa97c7e6de3bc7d6f5bac7c61fb2c7846e85c77d6521c7560acdc74bd66fc7383d11c72e71cbc7185bc7c6f4f36dc6f2a4f0c6ebced0c6e5d93ac6e1bd74c6df67a9c6db6c58c6ac3bd8c68f7498c67ed741c627700cc61e73d1c5eadf37c5c6048cc5bbbe75c5afee9bc59b4121c577fa23c56630fac55a2346c5321e52c53154c8c4d737dbc490a242c47e3942c47709d4c4243e39c3ede37cc3e25d53c3a53f24c3931b8d
  | 7, 33 => 0xd0dc7e4fd0af28cfd0aaf3fad088a228d06dac55d0563805d04e8caed045cd86d02833bad0100f4bcffcd5c1cfdb168ecfcce651cfcca3fbcfb91ec9cf8088dccf765337cf5d67b2cf03fb04cf007eb0cefcf6b9ce860bb7ce85770ace4da72fce26e691ce26e2a9ce143b7dcde4a846cdd59e19cdd53e1bcdd1fc9ccd97494dcd886acdcd679067cd57d5f0cd3d5fe9cd2dcdf1cd203388ccfe52ceccd5d24dccbd058bccb0237dcc88d239cc669e25cc6544b9cc5064d0cc4a92edcc496e56cc478247cc32499bcc057ca9cbedf5bbcbc5e90bcbaf31f0cb82671bcb8040fecb761153cb37e1d1cb37c3b0cb308965cb214f4fcb1f9ddacb1e4658cb176c72
  | 7, 34 => 0xd5e7c505d5d34a53d5cab487d582a74bd5723b89d56132d8d5411c2fd515bb5fd4f2b33ad4e71ac7d4cce216d4c61c2dd4b8aee9d4a5e91dd46da0e1d46bfa92d43ee6d4d43b4710d42dbc0fd42d09d5d42cda16d40d082cd409145fd3e17c61d3d7d611d3c8e790d3c5372bd3bef083d39f0defd39c51fed39c40ead3984e2ad3628d8ed345fb93d2fe9e13d2f06e18d2c8d0b7d2bf91f9d28a48fcd275bea4d260198fd24ed1dcd240b5b8d2239776d2053240d202a09cd1f036bad1d9204fd1bdbd06d1b12bfdd1a91410d1833311d17678aed168923cd15c95a3d1534cfad14c61b5d140e82ed130158dd12462ecd0f9b3c2d0edb2b5d0e5cc5ed0e5aa67
  | 7, 35 => 0xda222d67da17b84ada117184d9ec8cf9d9d3ab74d9c529f5d9bf8822d9bf5e17d9bea2ced9a9e3e8d9a59e3ad98405e5d969bdaed960f761d9541a87d9521e35d92f797bd92e15f4d92b7bc2d9242fc8d8e4d797d8cbd1d6d8c49050d8c02ba6d8b3a6c1d8ab8c6dd888c4b4d881a9b8d860e58bd8540ed5d818a4a0d7eff94dd7c464a3d7c0e84fd7b888aed7b762f6d79fc674d7835ce7d75763ccd755e02bd74b9fccd739dc77d72631afd7244ef1d723b091d71006a7d70c6e5bd7081d77d6df350cd6cf9d79d6cee20ad69cd7bbd68a34d2d682427ad66adc9dd66a4724d64c5e49d63f6ad4d633f60ad6324223d63069a2d6037abbd600ba5dd5fe0f03
  | 7, 36 => 0xdfc005fcdf9b9c36df7e4a35df6f9a27df6be908df565032df358e02df2ab0c3deea97d0dee69a17ded807dddecb2c63decb254cdeaba988de8b973fde5a3219de50faa1de471fb8de1a2cf5de0c226bde096a95ddf25f6fdde397fcdda7b50cdd99ddf7dd8c6fafdd749ccbdd746627dd6512d8dd4a099fdd455094dd3e5b9cdd2554b7dd1950dedd191330dd17d239dd0b76a4dcd3cf97dca588b8dc9f5b07dc8abbcedc7f5a22dc77b289dc71d6f2dc48edbadc3e8f5edc2f9540dc198727dc185a64dc16dd87dbef145fdbdf2e83dbbbd8b2dbb49797dbb46fdbdba99926db8b9fa6db57c61adb2d59dedb20832edae8fa02dacb9f2dda78f9f4da706628
  | 7, 37 => 0xe5e99108e5d83bd8e5d3c32de5d309aae5abbc3ae5a54dede592816be552b63ce54fd431e54b256de4f89b14e4f43369e4d7559fe4d6357ee48f85b7e48cc53ee485ba91e47c4251e44b8c35e43e99c8e42b306ce4205b86e41beb4ae3fe676ce3d9d697e3aa4360e3a2571ce37f4679e37b7936e36d6b55e36cade1e2dd48abe2dbfd61e2aa5bc4e2a5312be294820be293de15e2446f84e22c6feae2225662e1e899f6e1db0a1ce1a96f2de19c86b9e18d4dece13de105e13b2f97e11b01c6e0f8803fe0e9f8b1e0dd078ce0cbc117e08f4111e08e32fbe06c77bfe062fcdbe02fe6a6e02ea024e01c9ac7dff0c459dfe41a30dfdf8bdfdfdd4bbcdfc13122
  | 7, 38 => 0xebedfa60ebea2dceeb935a2deb7388ebeb693e5beb50b2f4eb4ed34ceb477ce2eb31f22aeb1ba777eb175827eb0c1bf8eafbe6e4eaf3ab7deae39d92ead661acead446bdeab89a10eab87239eab46117ea9f905bea7269cbea5ac554ea4dbb54e9f35729e9d6bf0ce9d2a346e9c8c069e99d712be977ecd2e973ebefe96eb876e969a5c0e95de944e92f0392e8eb90d0e8bdf12de8b96856e89db55be83f33b2e824142ae81b4a50e811a6d8e7e545a2e7e1bd1ee7d97a98e7d186bee7cf96f2e7ab016fe7a703b6e7962871e776ca17e776c717e772088ce74bdd42e744fa7de73c13c8e6d0fdd1e693c195e685ffaae668c321e603d098e602ac70e5fdd998
  | 7, 39 => 0xf23ecf1cf23d4da3f2366f09f1ee5b8bf19ff405f180fe26f16413b5f14c2303f12a388cf116c312f1116d86f0ca90eaf0c425b5f0b490b9f0b3f493f0b138d6f0a4b23ff0a226bdf09c7637f0980234f0806e1df06eead0f05a6807f040f900f024e4b7f008d9a9f007c874effb7a38efe5ee33efd70c9eefd50b66efc020d8ef6f7f02ef4a4cd2ef1f004ceee2d643eecdd997eec8eb38eec41471eeb3e26fee9f484bee6744aaee5ea42fee587d50ee543b65ee232b98ee0f2c2aee090cfeedb5ee6dedb54efbedb4ffc6edb1d2a7eda63b9ded8889f2ed8598dfed853575ed784389ed36b700ed0991efecc82698eca9b022ec953893ec8dda0aec1a5c24
  | 7, 40 => 0xf870220ef86ff6def8633169f85763bff8534844f838a23cf827f406f81cba4ef7fd7f57f7bb82e7f7aedcd5f7ae3510f7a652a3f78595cbf780c77cf77d9447f771dbe4f766e720f75ce064f72cb833f727ae49f6be1b59f6ba9977f6b5523af6336cf1f61b22a4f5ef83e5f5ef30d3f5c63c0bf5aa601df59c2682f590d538f54c801ef53ae9b1f5353541f51b9b1bf5100085f4f61812f4c4b163f4bd442bf4ba130ef4b52652f49da2f7f494a606f48dc47df486e4a0f47c8197f47904aaf47418e3f44badfaf417d57ff3f424f1f3c522d2f3a93316f31cbe89f2c0dff5f29d48ebf2840f3ff270447af264f621f254bf74f2536c16f25253aef25056e8
  | 7, 41 => 0xfef49eacfed01455fe8e9fb3fe8323fafe445f51fe3e28e3fe2f1eb1fdb3b671fd9c6aa0fd97ee0efd90dc53fd701dd3fd5d2f32fd3b8b21fce8a4d4fcb48e90fc792c06fc67ec09fc5b1017fc5978d2fc1a024efc098cb2fc09642efbd5bd69fbc92630fbb19da8fb9fd784fb5e3d05fb48fb2efb44f4a7fb3c0fc5fb10c087fb0291e7faab7d3ffaa06856fa88a085fa6d2ca9fa6b5027fa0eb0fffa06cc4ffa0434e2f9e8ef85f9deadd5f9ceb346f9bdfba6f9bce6f2f9b12052f9a9375ef992519bf96935f7f9573119f928661ef926833ff91739c9f90c514cf8f912c3f8e9d0d2f8e60afef8d54773f8c94348f8c43025f8b26794f884a177f88171ba
  | 7, 42 => 0xffb4eccaff8fa5b0ff8e5b83ff68985bff3d0c90ff3a73d5ff3887e2feff169f
  | 8, 0 => 0xca67d530c96cc030c8c6ab90c5d09e50c51f0e90c3965cf0c0d30c80bfe0a830bec28f30b907baf0b0609310abeb7b10ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a4627ff0a39349c0a332f510a2c15650a1fa6d609de22d109b19a350958a75709362f25091c8009090539cd089092cb0833f08107d6e69c078e7200074f616d072f7f9a072b44210703f3cf06f8520306eb5efe068504fc0542e9eb05133d1404d92638048b09aa04782a160455b239039fa6b5034fb32f0335e21d030b9f2e02c61e3b02b2e7c0029f3d0302364b0c021425eb0207384501dbcf0801701e9d0163536b01203cb5011ae94c006724390028e6e600274461
  | 8, 1 => 0x1acd78dd1ac0a6871a8a871e1a80a4a91a69146e19d9378519cec22119adf71319532120194af0fa191da051190c087619056fde18f6971718d249fc17beeb92179e92531795e8971783eafc168f19c115ecdf7b15c9f8f41566e6f21526407d14e4c6381472a59a144d75e4143b447a13e03d4013d5d67113b9b29913b0aa691398ef5013741cbf136e7e0313525e14133beb4813172ba71306919e12afea6012859ef0127e084312125046120d0f3e12034bf411f56dd811f2fca411aa665d11a74fbc1134d98b1133706110fb98ac10cf47f7100673930ff72b020fd78a7a0f8b0a810f3fa5900ebf39420ebc67fb0dcb36fc0dadfa5a0d1f0d050ce1d585
  | 8, 2 => 0x286ba29d283e128927dc96a027b71d74279ef9052770017727335ae82651bd6226516308264ef7d7263c19f42629e4ba2617efd52603f20d25cf8ed22592bbe8252c39f925050bbd24bbdf5924adcced24582c842433e4f423d66c0123d4433c23c8f7f12386ef39237cdf752337f35b22cbe4a522643afd224ab559224177ba21b113402192b39b21746136216a7a5e211ed87820fe59dd20e76f1520d7c66920d53b2f20d44a15209f6777207f55312073dbac20413c611f8b13d91f6c42e51f598dcd1f233dd11f1de2f31e7a9e281e4a28f41e1e5e521e0615001d6cc1251d29cf891cf51ab41ceb37d71c21cf931bfa5e071b7a5e6c1b5611741afe2ed5
  | 8, 3 => 0x327bf0533271372f326090e23242a89b321af5983209bee431e4c1ee31caa44b31b1172131a90883316461b0315b8c383158e5f731579351313616a930f8a76830ef0df930be633530ba657c2f407caf2efd20052efb36e42efa42272eeb9d9e2ee480802ed6cecf2ecb0af82e8161812e5e87332e5ad0f42de250752dc2dfc42d8fa4172d85324f2d137bb42d0125432c76797b2c6412602c54b4db2c15bd4a2c07c3d52b7606152b6edaf12b61d0852b57d14a2b1fd4852ae1f8ba2adb030f2a92cbe42a7f57d22a4383fa2a23fcd82a134ad92a03bd0c29cf964b299e18fb2993b03c292cd5a028f77bf628e43b1e28d33cda28c93b4a28b34ca628775138
  | 8, 4 => 0x3e8e344a3e70b6583dc259163d6e44253d6725923d4653de3d421e443cecc7523ceb48163cd658e83c82caf53c72e43a3c5548163c47a3c83c1a0eb13bef7fd43b860e3b3b833cf43b6409d33b6203c23b20111c3ac240543ac0c3fa3ab903833a3de66b39def1f939b9f0063969f3d63958a0f3394fb8b4392c4c5d3918c5e238b598033878e26b38066d9637db8c59379bce51378e462f37839df337599ab23758d8c13740a3f836c21e2336b8da2f36703f8936650291360b263135d682b235c8138a357b3705351f4ba5351f28e73517af4534f2412834a6bbf3348ca959343d60ba3415ef49340a2dc333fa8a6f33c660013380ffa732d3b47832b0d2f1
  | 8, 5 => 0x4beff0934bda97b44b7de2204b68370a4a3e124249d14abc4982a83a493fdda948c49ed048812873485d335648262bfc4824f9f147aa8650479eb2bf4747e7a84732c7a147311ff74729fcca4719203d46a00c7e467d24f346710d20465f8381462e36a1460f732745c7f05645c4a49d454ab35b451c491b451304ac44cc331244a1f9124464ac9d443d19be4424224d43ef3faf4340ea8c4328eb01431145a44273a13c426ce24242315488422334834210a9cf41dca50e41bedf3841a5e610416b83fa41579f7d4129e34b4127055140bb7374404bf199403b100f3fb6052e3f6bf1183f4c73e93f3c68383f236fb03f2081f13ed3e4373eb9d19d3ea9d638
  | 8, 6 => 0x5c5f392f5c09abb45bc117205b75e7395b104e755b03cc9f5abc8ed05ab1743c5aa50f235a85d80d5a659f515a5db14f5a3189ca59ae2624595bcad858d9d41758afec955843cc1457fe302e57897d185759a0dd57273c375709eed657071c3856d70d6f56cab36256bc14ea5628883b5627727b55b0691a555817c954faa4b654b439e85464510053af9a6d536d36bc53580fea52f4ce4052d9dbb352d7e4e852c743405288adbf528778155259d3f651e8ca4851b693ab5193eedc5148bef54fd860234fb656414f47666b4f402cf04f3dc68f4f23b3f54ef8d9b44d8b8bdc4d654bd94d625a1e4d2c78994d1f0d0a4c976bcf4c5c6bea4c3413564c197ce3
  | 8, 7 => 0x668492776633c4bb661c891c65c297b665a9e55465a3f96a65a071736589e6d0657e3cb165386bc5650d0185648b31c764551b28640b0b2163c0dad36388f31c637cf86f63794d0762ece91062e4a824629d57ab6256236e6252acaa623d59bb61ea5a3f61c4ca0961ba2ea661aab76f619d587e61705634615fcb7161437d3a6119ebcc610435b360de9ed7607c14dc600ff45b5ffebdc45fe8db155fdbcaf95fd157055f9c88fb5f42f66a5efb95e65ed814615ec4e5225e9179445e7a70745e76f40d5e6fdd7c5e46c38d5e10b92b5dfdfb1f5df314645dd1ec855d85382e5d5a6afc5d2251fb5d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c84385a
  | 8, 8 => 0x744b2fc67433b9e77432ac4a742490e174202eff73f5bfea73f2d57473ed845973d6544573c806ee739aba4d731551ac72f0848b723112c2716e180b712eded371246430709f29e0709007b3706ee542702538916ffb47d66fefbffa6fed42076fc605806efb5b9c6ecdba586e9f6f316e99fac66e6463096def1a866ddf9bf86ddf391b6dc9ac696db13d6a6d7021b16ce1db266ccba2d86c7230226c6fb5386c3fb0cc6c2af9786c21c35c6be756ea6be59fe46bd100ab6ba28d866b6945db6ab65cf36aad1ab56a9ca6ba6a08f33d69f7689d69a020e96990f250698745fb6905f1de68cac957689a8b9367e462e867c38335679d2e7c66a00faf66963696
  | 8, 9 => 0x7f4caa8d7ee8f9c37eb1fcf27e66cd0b7e439ce07e29b6107e29734e7e22d36f7dbe67387d7af2fe7caee35a7cacc4a47c5cd0ed7c5b23ec7c5139427c35fc257c29ac4f7bf5a68f7be7163e7be224367be06ce07b71e4607b6994847b560a617b4f81ea7b34b1e67b0410d47a915ed17a7d51517a72d5957a5260d57a4dbe1a7a4a86af79eed83c79eac4a479e4cdcf796de2c779413ee278bbf1df789c2ad678684b4e781bbe88781b5a2d77f911f87780824677666fac7761408c775fe21d771805597703944876f5200b769239d876808453767fbeac7656ba3b7610422375ae762f75a33844757993917546e97a7506df3b75001a6b74b531aa749a9120
  | 8, 10 => 0x8bf9ac1f8bd8affb8bd5dd3d8b44b64e8b411db18b313f378af104c38addefd28abc432d8a80765f8a59084f8a4cadd08a31c075897f98c8896c6154891d8b7389162207890870db88f3d1a288e0c85d88d9bf08887fc317887d9a7e8836d17687d44ae6878f7c00878bfb778754b390873abcfc873a7812869920c3867a87588679d8ee863e8dca8612f9bc85e9baae85a5fba685618e7784a4eb0984554d618429fe2383f51b858379858d8338b34d8335bccb82af41db82912c538245fc6c81a96b4a81825f1681609163815e91d781544ac58135f7ea80f8674380bf2f298096d1e3808328c380761e00805cdfa18059a2528040ebe57fdacc907f4e6f71
  | 8, 11 => 0x999d40fd99563c299953801d98a02c339856c76d980b978697a08bf0977531cc976cea5a973ed5bb973e1753971b78fa971576b396bfd52d96598bf09631d63d95f6170295b644f095a5e402959819669575775e94c2039894ba15be946db52f943c37c093ef512a93ed392e93b4f316936e5d7d9354b5ac92e0a5cc92b76c1d925f47ca924c0e4492251e7691b43b41916cbbed913ca0a890f3b9b090e1f93d90bff9e990bb5efa90a7af9c904481bd9016997d90063eec8fd5b8278f9c8d7d8f7e85b78f1371988ed83cbc8ebfc4d98e51afca8dbb17a38d8d8c8c8d7050208d3fc2168cf9d90f8cf5db518ca08ee28c39ef2c8c2c63ac8c11d1b58bfe1f15
  | 8, 12 => 0xa8836763a87d0737a7b45779a7a52599a7451c10a7325707a7149313a69ea38aa6132c8fa5e1048ba5979a20a54897d8a53e5d47a51d260fa4df6420a4df4548a4bc5e18a4b1058ea493f4f9a3bc95ada390573ea34944c9a2dc573ea2bcd0bba2b5914ca2856c09a2801d8da250b03aa22ad984a1f93924a1798e48a1227608a0cdf1f5a0580e3aa01ea3699fe86e8d9fdffdca9fb759849f7083209ea809f79e80c2f39e7fde839e57715f9ddc40279d99e6009d88b8ae9d7dd3be9d74f3089d5b548d9d4346a79c8471599c702a6a9c35912b9c2db8489b2729919af4a6149ac5a49b9a6fb1559a24df759a1f04419a1ae87b99f3538199e605dd99b0d3c2
  | 8, 13 => 0xb54ee1f2b4c678f3b428e0a8b3a73663b398956eb36f1e86b359fd8cb3491b5db3415c51b3294770b2fefee4b2eae545b2de2e72b2b08fa7b29d1a79b270e6dfb21132e4b1c7f7b8b1b9b89cb1935d20b1835a13b12b8a76b0e519a9b0ba412eb074c118afe6373aafb0dd90afb0ccd5af22ab5caed3962eae97cbcaae42d19aae320383adeac070addf54d6adb40031ada8e087acfa78fdac857047ac6a2aeaac1e029eac0707d9abd6dc81abd1ae2faba938e9aba72f48ab8d39dcab8343f3ab5143c1ab24231eaaf8f363aaab0016aa913bfaaa8f5ebaaa83b7faaa2928b5aa179779a9dcb0daa9167427a90c755aa8b166afa8adeb37a8a06769a89c5e09
  | 8, 14 => 0xc4c3a943c4724e40c3edbbc0c397ce49c35c2706c33e8f23c31a71ffc2f82f95c267a10bc25eee5fc25b793ec24a4dcbc23db30dc2054b3fc1c7c6d9c18d666cc1666d39c1162fb5c0b1d38bc0847af0c01f313fc007f3c7bf932072bf344d4bbe91cc00be9151c1be3cff8dbdadf2e6bdab94d2bda79e73bd919daabd29a123bd0b56b6bcfc50b1bceb6dddbca76cc7bc61b383bc2f8825bbec2fc5bb73ec4ebb57e24fbb314856baf6b536bac7e909ba7e2584ba6412eaba5dd02cba193071ba0fad65b94a71c2b917cd8fb91526ddb8a6039ab88be143b87c35b6b7f3667ab77b7096b777c4cfb7687b7fb7304f88b6e81122b6b87180b6ad522db6074455
  | 8, 15 => 0xd3261dd9d303e22ad2ef3c3dd2e7ae7fd2cc32a8d2239776d220727dd2093797d18f0176d170931fd134612bd0c5d5bfd0a58c92d0198869cfe6e6c3cfe6bf07cf7e006acf56029bcf2a06eacee4c0d7ce88a557cdfdc547cdd866edcd94c6eecd8669b3cd75390ecd3d5fe9cd1d64afcd087d4bccc3229fccb1442ecbf8a2e1cb9ed109cb56f0a8cb0bf4d2caada87dcaa8a944ca6f605dca247a61c9a9074bc9723d2ac95ae30ec9544dabc93813c2c8f9ad78c8df9adec88e04d1c8200e9bc8056c20c7d6cdfec7b2b977c7a1eb60c78ef939c74fc98cc749d4ecc665ab70c5abd77cc5abd254c57e8c6bc577fa23c57678aac56e85b2c541960cc4fea445
  | 8, 16 => 0xe17f6a1ee15a8946e11b01c6e0ad28e6e02ff8c6dffc3c88dff6d8e6dfdf8bdfdfdc66f4df7e4a35df632782df4c7c1bdf333469df3041e7deea97d0ded08536dec9a6b6de635fcdde2301cdde1a2cf5ddcd7784dd836026dd4e61d9dd2676c2dcdb46dbdcae7700dbced63cdb9cc1d4db9571fcdb22e5a3db1011a3da67937eda3bba91da117184d980a4dad965f631d96314cbd9572f2ed92f797bd909a4cbd8bf007fd8a058a1d866e599d76b586dd7575791d74a8cf3d744e4e4d7244ef1d702bf77d64c5e49d6324223d6069045d5a17579d57b2f68d56e1b5dd54d50f2d513ef94d4f48d21d4e71ac7d4950c5cd46d5c29d4289873d4029aa7d3803890
  | 8, 17 => 0xefbf048eefa22a00ef8f5aa1ef83ac5cef56e089ef463ff4ee9ef714ee7ae469ee5c5056ee43f5cfedaebc5ded4cb68ced407379ed235708ec4d3744ec49cb77ec02065cebedfa60eb9a0147eb937f53eb6e52dfeb693e5beb5d2db6eada512aea5ac554e9f35729e9ece1f0e9b0e5b2e98d012ee955a311e90c618ae8b74285e87f2d23e857eb01e8083267e7c3012de7b46f4be7ab016fe7a23e5ee7919837e7484ecae6c9add1e6b6c017e682d354e646e807e60659a2e5e6e061e5d309aae5b3348ae59bb07ae591dc4ae548998ee5439b84e4fa4eb6e4ee52bee48cb912e48b24f7e43e99c8e3e7eb29e3db6be9e39c45fae2699555e24d3f82e1b418c1
  | 8, 18 => 0xfdf36a02fdcbb131fdae81a5fd7c02acfcfd74c7fcd07d12fc481500fbdf11d5fbd7cab9fbb7c077fba678c4fb8c9ad2faea3f8cfa8ae9a3fa3b72c5fa15893bfa0434e2f9cf5244f98822def9305a69f889789af8213c27f7e6fda7f7e6f7f4f7705476f6ba45b7f65a6128f61b22a4f60d202bf5fca222f5d284e5f5b7f4c5f589f083f54c801ef52ca743f518ded3f50052a3f4ea3e47f4e5aef1f4c26ffbf4a87c20f43ab31cf42ebc7ef42190f3f412b20ef3481209f2d80fa1f2cdd8a2f2b86089f29d48ebf2806609f2355aabf2301733f1c13b9ff1b3c92ff16dda4df1585dc2f1551f9cf0fa02bdf0ca0198f0c94cbff09436cef02010b5efd70c9e
  | 8, 19 => 0xffdc5800ff59cf87ff4ee851ff42f187ff27f417fea82cddfe9888c1fe4a5a22fe1aa226fe02d276
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c9544dabc56e85b2c2f82f95be137c31b777c4cfb398956eac905a35aa83b7faaa179779a11191f490a7af9c904481bd867a875885e9baae7be7163e6aa615616992b6f763e0daa35e7a48b85c4f4d0e5c19f3644d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f71acd78dd19d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00ff00ff00ff00ff00ececa0a0ececa0a0cccc0000cccc0000fffff0f000000000ffff000000000000ffffffff00000000ffffffff00000000fffff0f0fffff0f00000000000000000fffff0f000000000fffff0f000000000ec00a000ec00a000cc000000cc000000ffffffffffffffff0000000000000000
  | 0, 1 => 0xffff0000ffff00000000000000000000f0f0f0f0f0f0f0f00000000000000000ffff000000000000ffff000000000000f0f0f0f0a000a000f0f0f0f0a000a000cc000000cc000000cc000000cc000000fffff0f0fffff0f0ffff0000ffff0000ec00a000ec00a000ec00a000ec00a000cccc0000cccc0000cccc0000cccc0000
  | 0, 2 => 0xffff0000ffff0000ffff0000ffff0000f0f0f0f0a080a080f0f0f0f0a080a080cc00cc00cc00cc00cc00cc00cc00cc00fffff0f0fffff0f0fffff0f0fffff0f0fcfcf0f0ececa0a0cccc0000cccc0000a000a000a000a000a000a000a000a000ee00aa00ee00aa00ee00aa00ee00aa00fcfcf0f0fcfcf0f0cccc0000cccc0000
  | 0, 3 => 0xaa00aa00aa00aa00aa00aa00aa00aa00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a000000000ffffffff00000000ffffffffffffffff00000000ff00ff0000000000ccccccccccccccccccccccccccccccccff00ff00ff00ff000000000000000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffffff00ff000000000000000000
  | 0, 4 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000f0f0f0f0a000a000f0f0f0f000000000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffffffa000a000ffffffff00000000ececa0a0ececa0a0ececa0a0ececa0a0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 5 => 0xfffffffffffffffffcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ee00aa00ee00aa00cc000000cc000000ffffffffa0a0a0a0ffffffffa0a0a0a000ff00ff00ff00ff00ff00ff00ff00fffffff0f0a0a0a0a0fffff0f0a0a0a0a0ff00ff0000000000ff00ff0000000000fc00f000fc00f000fc00f000fc00f000
  | 0, 6 => 0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaff00f000ff00f000ff00f000ff00f0003333ffff3333ffff3333ffff3333ffffe0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a0a8a8a0a0a8a8a0a0a8a8a0a0a8a8a0a0ffff0000cc000000cc000000cc000000f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0f000f000f000f000f000f000f000f000
  | 0, 7 => 0x33ff33ff33ff33ff33ff33ff33ff33ffa0a0a0a0a0a0a0a000000000000000000000ffff0000ffff0000ffff0000ffffff000000ff000000ff000000ff000000ffffffffaa00aa00ffffffffaa00aa00ff00aa00ee00aa00ee00aa00ee00aa00ffff0000cccc0000cccc0000cccc0000fffff0f0fcfcf0f00000000000000000
  | 0, 8 => 0xf0fffffffff00000f0ffffffffffc00fc00fc00fc00fc00fc00fc00fc00ffffffffa000a0000000000000000000fffff0f0ffffa0a00000000000000000f0f0f0f0a0a0a0a0f0a0f0a0a0a0a0a0f0f0f0f0a000a000a000a000a000a000fffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0a0a0a0a00000000000000000
  | 0, 9 => 0xcc00cc00cc00cc00cc00cc0000000000aa00aa00aa00aa00aa00aa0000000000ffffa0a0a0a0a0a0ffffa0a0a0a0a0a0f0f0f0f000000000f0f0f0f00000000000000f0f00000f0ffffffffffffffffff0f0f0f0a000a0000000000000000000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8aaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0
  | 0, 10 => 0xffffffffffff00000000000000000000aaaaaaaaaaaaaaaa0000000000000000ffff0000ffff0000ffff000000000000ffffffffaaaaaaaaff00ff00aa00aa00aa88aa88aa88aa880000000000000000eecceeccaa00aa00eecceeccaa00aa00ff00ff00aa00aa00ff00ff00aa00aa00cc88cc88cc88cc88cc88cc88cc88cc88
  | 0, 11 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffeeeeaaaa0000000000000000ff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f00000f0f00000cc33cc33cc33cc33cc33cc33cc33cc33ffffffffffffffffffffffff0000000055555555555555555555555555555555
  | 0, 12 => 0xffff0000ffff0000ff000000ff00000033333333cccccccc33333333ccccccccfffff0f0fffff0f0f0f0f0f0f0f0f0f0af00af00af00af00af00af00af00af00fcfcf0f0a8a8a0a0fcfcf0f0a8a8a0a0cccccccccccccccccccccccc00000000ffff0000ff000000ff000000ff000000f0f0f0f0f000f000f0f0f0f0f000f000
  | 0, 13 => 0xeeeeaaaaeeeeaaaacccc0000cccc0000aaaaaaaaaa00aa00aaaaaaaa00000000ffff0000f0f00000ffff0000f0f00000aa88aa88aa00aa00aa88aa88aa00aa00ffffffffffffffffffff0000ffff0000ffffffffaaaaaaaaffffffffaaaaaaaaffffcc00ffffcc00ffffcc00ffffcc00cc00ff00cc00ff00cc00ff00cc00ff00
  | 0, 14 => 0xf0f0f0f0fff0fff0f0f0f0f0fff0ffff0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0ffff0000aaaa0000ffff0000aaaa0000ffffffffffffaaaa0000000000000000cccccccc88888888cccccccc88888888ffffffffeeeeeeee0000000000000000f0f0f0f0f0f0f0f0f0f0f0f000000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
  | 0, 15 => 0x33333333333333333333333333333333ffffffff00000000ffff000000000000ff00ff00ff00aa00ff00ff00ff00aa00ffffffff00000000cccccccc00000000cccccccccccccccc0000000000000000f0f0f0f0f0f0f0f0ffffffffffffffffaaaaaaaaaa00aa000000000000000000ffff0000ffaa0000ffff0000ffaa0000
  | 1, 0 => 0x33330000333300003333000033330000f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0f000000000ffffffffffffffffffffffffffffffffffaaffaa0000000000000000ee00ee00ee00ee00ee00ee00ee00ee00cccc8888cccc8888cccc8888cccc8888fcfcf0f0fcfcf0f00000000000000000ff00ff0000ff00ffff00ff0000ff00ff
  | 1, 1 => 0xffffccccffffcccc0000000000000000cccccccccc00cc00cc00cc00cc00cc00aaaaaaaaaa00aa00aa00aa00aa00aa00cc00c000cc00c000cc00c000cc00c000ccccc0c0ccccc0c0ccccc0c0ccccc0c0aaaaaaaaaaaaaaaaaaaaaaaa00000000aa00aa00aa00aa000000000000000000ff00ff00ff00ff00ff00ff00aa00aa00
  | 1, 2 => 0xcccccccccccccccccc00cc00cc00cc00ffff0000ff000000ffff0000ff00000033ff000033ff000033ff000033ff0000cc00cccccc00cccccc00cccccc00ccccff00ff00ff00ff00cc00cc00cc00cc00aa00aa00aa00aa00ff00ff00ff00ff00cc00ffffcc00ffffcc00ffffcc00ffff0f0f0f0f0f0f0f0fffffffffffffffff
  | 1, 3 => 0xaa88aa00aa88aa00aa88aa00aa88aa00cc00cc00cc00cc00cc000000cc000000ffff0000ffff0000f0f00000f0f00000ccffccffccffccffccffccffccffccff3333cccc3333cccc3333cccc3333cccceeeeaaaaeeeeaaaa0000000000000000ffffffff00000000cc00cc0000000000f0f0f0f0f000f000f000f000f000f000
  | 1, 4 => 0xffff0000cccc0000ffff0000cccc0000aaaaaa00aa00aa00aaaaaa00aa00aa00ff00aa00ee00aa00ff00aa00ee00aa00fffff0f0f0f0f0f00000000000000000ff00ff00aa00aa00aa00aa00aa00aa00fffff0f0fcfcf0f0fffff0f0fcfcf0f0f0f0f0f0f000f0000000000000000000fffff0f0f0f0f0f0ffff000000000000
  | 1, 5 => 0xcccccccc00000000cccccccc00000000ffffffffcccccccc0000000000000000cccccccccc00cc00cccccccccc00cc00ff00ff00ee00ee00ff00ff00ee00ee00ffaaffaaaaaaaaaaffaaffaaaaaaaaaaf0f0f0f0a0a0a0a0ffffffffaaaaaaaaaa00aa00aa00aa00ffffffffffffffffffff0000ffff00000000ffff0000ffff
  | 1, 6 => 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffffffff00ff00ff00ff00ff00ff00fffffcfcfffffcfc0000000000000000f0f0f0f0a0a0a0a0f0f0f0f000000000ff00aa00ff00aa00ff00aa00ff00aa00ff00ff00ee00aa00ff00ff00ee00aa00ffffffffaa00aa00aa00aa00aa00aa0000ff00ff55ff55ff00ff00ff55ff55ff
  | 1, 7 => 0xaaaaaaaaaa88aa88aaaaaaaaaa88aa88ffffffffccccccccccccccccccccccccee00ee00ee00aa00ee00ee00ee00aa00fffff0f0ffffa0a0fffff0f0ffffa0a0ffffffffaaaaaaaa00000000000000000f0f0f0f0f0f0f0f0000000000000000cccccccccccc8888cccccccccccc888800ff00ff00ff00ffff00ff00ff00ff00
  | 1, 8 => 0xf00ff00ff00ff00ff00ff00ff00ff00ff0f0f0f0e0e0a0a0f0f0f0f0e0e0a0a000000f0f00000f0f00000f0f00000f0feeccaa00eeccaa00eeccaa00eeccaa00f0f0f0f0a0a0a0a0ffffffffffffffff0f0f0f0f5f5f5f5f0000000000000000ffff0000ffff0000cccc0000cccc0000ffffffffcc000000ffffffffcc000000
  | 1, 9 => 0xcccccccccccccccccccc0000cccc00000f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5fffffffffffff0000ffffffffffff0000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0aa00aa00a000a000aa00aa00a000a000aa00aa00aa00aa00aaaaaaaaaaaaaaaafffffffff0f0f0f0fffffffff0f0f0f000000000ffffffffffffffff00000000
  | 1, 10 => 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cccccccccccc0000cccccccccccc0000ccccc0c0ccccc0c0cccc0000cccc0000fcfc0000fcfc0000fcfc0000fcfc0000aa88aa88aa88aa88aa88aa88aa88aa88f0f0f0f0a0a0a0a0f0f0a0a0a0a0a0a0ffff000000000000cccc000000000000ffffff00ffffff000000000000000000
  | 1, 11 => 0xff00f000ff00a000ff00f000ff00a000f0f00000f0f00000f0f00000f0f000000000ffffffff00000000ffffffff0000ffffccccffffccccffffccccffffccccfc00fc00ec00ec00fc00fc00ec00ec00f0f0f0f0f0f0f0f0c0c00000c0c00000ffff0000ffff0000ffff0000aaaa000011ff55ff11ff55ff11ff55ff11ff55ff
  | 1, 12 => 0xffffffff00ff00ffffffffffcccc3333cccc3333cccc3333cccc3333cccccccccccccccccccccccc88888888f0f0f0f0f000f000f0f0f0f000000000ffffffffffffffffccccccccccccccccffffffff00000000ff00000000000000aa00a000aa00a000aa00a000aa00a000ffffffffaaaaaaaacccccccc88888888
  | 1, 13 => 0xfffff0f0ffff0000fffff0f0ffff00000000000000ff00ffffffffffffffffffccc0ccc0cc80cc80ccc0ccc0cc80cc80ccccffffccccffffccccffffccccffffffffffffaaaaaaaaffaaffaaaaaaaaaaffffffffaa00aa000000000000000000aa00aa00aa00aa00aa000000aa000000a000a000a000a0000000000000000000
  | 1, 14 => 0xffffffffa000a000ffffffffa000a000ff00ff00aa00aa000000000000000000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffa0a0a0a0a000a000a0a0a0a0a000a000cccccccccc88cc88cccccccccc88cc88fffffcfc00000000fffffcfc00000000ffffffffaaaaaaaaaaaaaaaaaaaaaaaa
  | 1, 15 => 0xffff3333ffff3333ffff3333ffff00000f0f0f0f0f0f00000f0f0f0f0f0faaaaaaaaaaaaaaaa8888888888888888ffffff00aaaaaa00ffffff00aaaaaa00ffffffffffffffffcc00cc00cc00cc00cc00cc00cc00cc000000000000000000aaaaa0a0aaaaa0a00000000000000000f0f0f0f0f0f0f0f0f000f000f000f000
  | 2, 0 => 0xf0f0f0f0f0f0f0f0c000c000c000c000cccccc00cccccc00cccccc00cccccc00ffffaaaaeeeeaaaaeeeeaaaaeeeeaaaaff00ff00aa00aa00ff00ff0000000000ffffffffffffffffff00ff00ff00ff00fcf0f0f0fcf0f0f0fcf0f0f0fcf0f0f0ffffffffaaaaaaaaffff0000aaaa000000ff00ff00ff00ff00ff00ffffffffff
  | 2, 1 => 0xff00aa00aa00aa00ff00aa00aa00aa00ffffffffa0a0a0a00000000000000000ffff0000eeee0000ffff0000eeee0000ffffffffff00ff00ffffffffff00ff00c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffffffffcccc0000cccc0000cccc0000ee00ee00aa00aa00ee00ee00aa00aa0000000000aa00aa0000000000aa00aa00
  | 2, 2 => 0xfffff0f0f0f0f0f0f0f0f0f0f0f0f0f0ff00f000ff00f000ff000000ff000000000000005f5f5f5f000000005f5f5f5ffffffafaaaaaaaaafffffafaaaaaaaaaff00ff00ff00ff00cc00cc0000000000cccccccccccccccc333333333333333300ff00ffffffffff00ff00ffffffffffff00ff00ff00ff00ff00000000000000
  | 2, 3 => 0x3333333333333333ccccccccccccccccffccffccaa88aa88ffccffccaa88aa88cc008800cc008800cc008800cc0088000000ffff0000ffffffffffffffffffffffccffccffccffccffccffccffccffccffffffffaa88aa88ffffffffaa88aa88ff00ff00ff00ff0000ff00ff00ff00ffffffff00ffffff00ffffff00ffffff00
  | 2, 4 => 0xcc00cc0000000000cc00cc000000000000ffff0000ffff0000ffff0000ffff00fcfcf0f0ececa0a0fcfcf0f0ececa0a0ff00ff00a000a000ff00ff00a000a000cccccccc33333333cccccccc33333333fffff0f0fcfcf0f0fcfcf0f0fcfcf0f0ffffffffccccccccffffffffccccccccccccc0c0cccc8080ccccc0c0cccc8080
  | 2, 5 => 0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fa0a0a0a0a0a0a0a0ffffffffffffffffffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff0000cc000000ffff0000cc000000ffffffffcc00cc00cc00cc00cc00cc0033cc33cc33cc33cc33cc33cc33cc33ccffffffffff00ff00ffffffff00000000ffffffffcc00cc00ffffffffcc00cc00
  | 2, 6 => 0xaa88aa88aa88aa88aa00aa00aa00aa00cc00cc00cc000000cc00cc00cc000000ffffffff0000000000000000ffffffffffffaa00aa00aa00ffffaa00aa00aa00ff00ff00cc00cc00cc00cc00cc00cc0033003300330033003300330033003300f0f0f0f0a0a0a0a0f0f0f0f0f0f0f0f0a0a0f0f0a0a0a0a0a0a0f0f0a0a0a0a0
  | 2, 7 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa0000aa88aa88aa88aa88888888888888888800ff00ffff00ff0000ff00ffff00ff00ffffffffff00ff00ff00ff0000000000ff0000ffff0000ffff0000ffff0000ff0000000055ff55ff0000000055ff55ffaaaaaaaaaaaaaaaaaa00aa00aa00aa00f0f0f0f0a0a0a0a0e0e0e0e0a0a0a0a0
  | 2, 8 => 0xffff0000ffffffff0000ffff0000ffffffffaa00aa00ffffffff00000000fffff0f0aaaaa0a0fffff0f0aaaaa0a000ff00ff00ff00fffffffffffffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffff0000ffff0000cc000000cc00000033ffffff33ffffff33ffffff33ffffffffffaaaa00000000ffffaaaa00000000
  | 2, 9 => 0xffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffff0000cccc0000ffff000000000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaafffffffffffffffff0f0f0f0f0f0f0f0fafafafaaaaaaaaafafafafaaaaaaaaaf0f0f0f0f0f0f0f0fff0fff0fff0fff0ffffffffffccffcc0000000000000000
  | 2, 10 => 0xafafafafafafafafafafafafafafafaf00000000550055000000000055005500cccccccccccccccccccc0000000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a55005500550055000000000000000000cccccccccccccccccccccc00cccccc0011ff11ff11ff11ff11ff11ff11ff11ffa0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0
  | 2, 11 => 0xffffffff00000000ffffffff0000fffffff0fff0fff0fff0fff0fff0fff0fff0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffaaffaaffffffffffaaffaaffccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccff0000ccff0000ccff0000ccff0000333333333333333333ff33ff33ff33ffafaaafaaafaaafaaafaaafaaafaaafaa
  | 2, 12 => 0x555555550000000055555555eeaaeeaaaaaaaaaaeeaaeeaaaaaaaaaa33333333333300003333333333330000aaaaaaaaafafafafaaaaaaaaafafafafffffffffaaaaaaaaffffffff00000000ccccffccccccffccccccffccccccffcceeeeeeeeaaaaaaaa0000000000000000a0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa
  | 2, 13 => 0xffff0000ffff0000ffffffffffffffff555055505550555055505550555055500000ffff0000cccc0000ffff0000cccc11115555111155551111555511115555ccccccccccccccccccccccccffffffff55005500550055005500550055005500aaffaaffaaffaaffaaffaaffaaffaaffcccccccccccccccccc000000cc000000
  | 2, 14 => 0xaaaaaaaa00000000aaaaaaaaff00ff00cc00cc00ff00ff00cc00cc0050505050505050505050505050505050eeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaa0000000055555555fffffffffffffffff0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0cc888888cc888888cc888888cc888888ffffffffffffffffcccccccc00000000
  | 2, 15 => 0xafafafafafafafaf0000000000000000aaaaaaaaaaaaaaaaffffffffffffffffcc00cc00ff00ff00cc00cc00ff00ff00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0333333333333333333333333ffffffffeeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaffffaaaaffffaaaaffffaaaaffffaaaaeeee0000eeee0000eeee0000eeee0000
  | 3, 0 => 0xc000c000c000c000c000c000c000c0000000cccc0000cccc0000cccc0000cccc00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f000000000f0f00000f0f00000f0f00000f0f0000f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0
  | 3, 1 => 0xfffffffffffffffff0f0f0f0a0a0a0a0ffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0fccc0cc00ccc0cc00ccc0cc00ccc0cc0033000000330000003300000033000000aaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeecccccccccccccccccccc8888cccc8888fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
  | 3, 2 => 0xaaffaaffaaffaaffaaaaaaaaaaaaaaaa00ff0fff00ff0fff00ff0fff00ff0fffffffffffffffffffaaaaaaaaaaaaaaaafffffffffffff0f00000000000000000cccc00cccccc00cccccc00cccccc00cccccc0000cc000000cccc0000cc00000000ffffff00ffffff00ffffff00ffffffffffffffa0a0a0a0ffffffff00000000
  | 3, 3 => 0xffff00ffffff0000ffff00ffffffaaffaaffaaffaaff00ff00ff00ff00fff0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0fcfcfcfca8a8a8a8fcfcfcfca8a8a8a8fff0f0f0fff0f0f0fff0f0f0fff0f0f033333333333333333333ffff3333fffff0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0ffff0000ffff00ffffff0000ffff00ff
  | 3, 4 => 0xf0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffffaaaaaaaaaaaa0000000000000000ffaaffaaaaaaaaaaff00ff0000000000ff00ff00ff00ff00ff00cc00ff00cc00f0f0f0f0f0f0f0f0fffff0f0fffff0f0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffffff00000000ffffff0000000000
  | 3, 5 => 0xffff0000ff000000ffff0000ff00ffff0000ffff0000ff000000000000000000000000000000f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaa2222222222222222aaaaaaaaaaaaaaaaffffffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaa00000000ffffffff00000000ccccccccffffffff00000000cccc000000000000
  | 3, 6 => 0xccccccccccccccccccc0ccc0ccc0ccc0fe00fe00fe00fe00fe00fe00fe00fe00aaaaaa00aaaaaa00aaaaaa00aaaaaa000f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff0000003333303033333030333330303333303000000000ff00ff0000000000ff00ff00
  | 3, 7 => 0xcccc0000cccc00000000000000000000cccccccccccccccccc00cc0000000000000000000000000000ff00ff00ff00ffffff0000ffffffffffff0000ffffffffccccccc0ccccccc0ccccccc0ccccccc02222aaaa2222aaaa2222aaaa2222aaaa55555555505050505555555550505050ff33ff33ff33ff33ff33ff33ff33ff33
  | 3, 8 => 0x5555555555005500555555555500550000000000ffffffff0000ffffffffffffffffffff333333333333333333333333f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030aaffaaaaaaffaaaaaaffaaaaaaffaaaaccccccccccccccccccccccccc0c0c0c0ffffffffffffffffcccc0000cccc0000
  | 3, 9 => 0xccccccccccccccccccccffffccccffffccccc000ccccc000ccccc000ccccc000ffffffff00000000aaaaaaaa00000000aaaaaaaaaaaaaaaa0000aaaa0000aaaa0000ffff0000ffff0000000000000000aaaaaaaaaaaaaaaa888800008888000055555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaa
  | 3, 10 => 0xffaaffaaffaaffaaffaaffaaffaaffaafffffafa00000000fffffafa00000000ffffaaaaeeeeaaaaffffaaaaeeeeaaaa00ff00f000ff00f000ff00f000ff00f003030303030303030303030303030303aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ff00fa00ff00fa00ff00fa00ff00fa00fcccfcccfcccfcccfcccfcccfcccfccc
  | 3, 11 => 0xccccccccccccc0c0ccccccccccccc0c0aaaaaaaaaaaaaaaaaaffaaffaaffaaffffccffccccccccccccccccccccccccccff000000ff00ff00ff000000ff00ff0000000000ffffffff00000000ffff0000a8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a03333333333ff33ff3333333333ff33ffffffffffaaaaaaaaf0f0f0f0a0a0a0a0
  | 3, 12 => 0xcccccfcfcccccfcfcccccfcfcccccfcfcccc0000cccc0000cccc000000000000ffccffccffccffcc0000000000000000ffffffaaaaaaaaaaffffffaaaaaaaaaa00000000ffff000000000000ffff0000eeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaaffffffff50505050ffffffff50505050a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa
  | 3, 13 => 0xffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff000000003030f0f03030f0f03030f0f03030f0f0ccccccccccffccffccccccccccffccffaaffaaffaaffaaff0000000000000000ffff0000fff00000ffff0000fff00000aaffaaffaaffaaffffffffffffffffffffffffff55005500ffffffff55005500
  | 3, 14 => 0xfffffff000000000fffffff000000000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0aaaaaaaaaaaaaaaaffaaffaaffaaffaaffccffccff00ff00ffccffccff00ff00ffff0000ffff0000fcfc0000fcfc0000ccffccffccffccffcccccccccccccccc0000000055555555555555555555555500000000ff00ff00ff00ff00ff00ff00
  | 3, 15 => 0xff00ff00ff00f000ff00ff00ff00f000ffffffffffaaffaaffffffffffaaffaa0000000000ff00ff00ff00ff00ff00ffffffffffaaaaaaaaffffffffffffffffffffffffaaaaaaaafafafafaaaaaaaaaffaaffaa00000000ffaaffaa0000000000003333000033330000333300003333ccccffffccccffffcccccccccccccccc
  | 4, 0 => 0xffff0000ffff3333ffff3333ffffccccffffccccccccccccffffcccccccca0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa3333333333333333fffffffffffffffffcfcf0f0f0f0f0f0fcfcf0f0f0f0f0f0fcfcfcfcececececfcfcfcfcececececcccccccccccccccccc88cc88cc88cc88ffff0000ffff0000ffff0000f0f00000
  | 4, 1 => 0xccffccffccccccccccffccffccccccccaaaaafafaaaaafafaaaaafafaaaaafaf555555555555555500000000000000003333330033333300333333003333330000fc00fc00fc00fc00fc00fc00fc00fcaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeff00ff00fc00fc00ff00ff00fc00fc00cc880000cc880000cc880000cc880000
  | 4, 2 => 0xffffffffeeeeeeeeffffffffeeeeeeeea0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffcc00cc00cc00cc00ccccccccccccccccffff0000ffff0000ffff0000cccc0000ccffffffccffffffccffffffccffffffff00ff00ff000000ff00ff00ff000000ccccfcfcccccfcfcccccfcfcccccfcfcafafafafafafafafaaaaaaaaaaaaaaaa
  | 4, 3 => 0xffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaffeeffeeaaaaaaaaffeeffeeaaaaaaaa333333333333ffff333333333333ffffff00ff00ff00ff00ee00ee00ee00ee0000000000000000003333333333333333ffffffffaaaaaaaaffffaaaaaaaaaaaaffff0000ffff0000cccc000000000000aaaaaaaaaaaaaaaaffffaaaaffffaaaa
  | 4, 4 => 0xcccccccccccccc00cccccccccccccc003300ff003300ff003300ff003300ff0055555555555555554444444444444444afafafafaaaaaaaaafafafafaaaaaaaaeeeeeeee00000000eeeeeeee00000000ffff3333ffff3333ffff3333ffff3333ffffffff00000000ffccffcc00000000fc00fc00fc00fc00cc00cc00cc00cc00
  | 4, 5 => 0xffffffffa0a0a0a0a0a0a0a0a0a0a0a0cc00cc00cccccccccc00cc00ccccccccffffffffffffffff0000ffff0000ffffcccc0000cccccccccccc0000ccccccccff11ff11ff11ff11ff11ff11ff11ff11eeeeeeeeeeeeaaaaeeeeeeeeeeeeaaaaffff3030ffff3030ffff3030ffff3030f0f0f0f0f0f0f0f0fffffffff0f0f0f0
  | 4, 6 => 0xcccccc00cccc0000cccccc00cccc0000ffff0000ffff0000ffff0000ff000000ff33ff33ff00ff00ff33ff33ff00ff00ff00ff55ff00ff55ff00ff55ff00ff55ccccccccccccccccccffccffccffccffff00ff00ff00ff00aa00aa00aa00aa00ff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00
  | 4, 7 => 0xff00cc00ff00cc00ff00cc00ff00cc00cccc0000cccc0000ccccccccccccccccff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffff0000000000000000ffff0000ffff0000fffff000fffff000fffff000fffff000bbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaaaaaaaaaaaaaaaaa00aa00aa00aa00aa
  | 4, 8 => 0xffff3333ffff0000ffff3333ffff0f0f0f0f0f0f0f0f0f000f000f000f0000ff00aa00ff00aa00ff00aa00ff00aa00ff00ff00ff00ff00000000000000000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaafffff0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ccccccffccccccffccccccffccccccff
  | 4, 9 => 0xffffffff00000000ffffaaaa00000000f000f000f000f0000000000000000000ffffccccccccccccffffccccccccccccffffffffffccffccffffffffffccffccccfcccfcccfcccfcccfcccfcccfcccfcffffccccffffccccccccccccccccccccffffaaaaaaaaaaaaffff000000000000aaaaaaffaaaaaaffaaaaaaffaaaaaaff
  | 4, 10 => 0x33332222333322223333222233332222eaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaafff0f0f0f0f0f0f0fff0f0f0f0f0f0f0fffafffaaaaaaaaafffafffaaaaaaaaa11111111555555551111111155555555ffffffffffffffff0000000000ff00ff33333333333333333333000033330000ffff00f0ffff00f0ffff00f0ffff00f0
  | 4, 11 => 0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffaaffaaaaaaaaaa0000000000000000ffffffff33333333ffffffff333333333333333300000000333333330000000033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0fff0fff0f0f0f0f0fff0ffff00ff00ff00ff00ffffffffffffffff
  | 4, 12 => 0xffccffccff00ff00ff00ff00ff00ff00cccccccccccccccccccccccccc00cc00f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcff00ff00ff00ff00ff33ff33ff33ff33f0f0f0f0fffffffff0f0f0f0ffffffffffffffffffffffffff00ff0000000000ffff0000ffff3333ffff0000ffff3333ff00ee00ff00ee00ff00ee00ff00ee00
  | 4, 13 => 0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0ccccc8c8ccccc8c8ccccc8c8ccccc8c800cc00cc00cc00cc00cc00cc00cc00cccccccc00cc00cc00cccccc00cc00cc00fcfcf0f0fcfcf0f0f0f0f0f0f0f0f0f0ffffffff00ff00ff00ff00ff00ff00ffccc0ccc0ccc0ccc0cc00cc00cc00cc00cccccccccccc0000cccc0000cccc0000
  | 4, 14 => 0xffff0000ffff0000ffff00ffffff00ffffff0000ff000000ffff000000000000aaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffeeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaaffffffffffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0303030303030303033223322332233223322332233223322
  | 4, 15 => 0xf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ff00fc00ff00fc00ff00fc00ff00fc00ffff0000ffff0000ffaa0000ffaa00000f0f0f0f0f000f000f0f0f0f0f000f00aa22aa22aa22aa22aa22aa22aa22aa22ccffccccccffccccccffccccccffccccfff0fff0ffa0ffa0fff0fff0ffa0ffa0f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3
  | 5, 0 => 0xf0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff333300000000a0a0a0a000000000a0a0a0a0ffffccccffffccccffff0000ffff0000ffffffffcccc0000ffffffffcccc0000cccccc00cccccc00cccc0000cccc0000aaaaaaaaaaaaaaaafafafafafafafafaff00ffffff00ff00ff00ffffff00ff00
  | 5, 1 => 0x33337777333377773333777733337777f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f503030f0f03030f0f03030f0f03030f0f0000ffff0000ffff0000ffffffffffffffff0000ffff0000eeee0000eeee0000ffffffffaaaaaaaaeeeeeeeeaaaaaaaaffff0000ffff0000ffff0000ffffffffffff0000fcfc0000ffff0000fcfc0000
  | 5, 2 => 0xff00ff00ff00ff00ff00ff00cc00cc00a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa00000000ffffffff00000000ff00ff00a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f033333333330033003333333333003300fffffffffff0fff00000000000000000ccff00ffccff00ffccff00ffccff00ffcccc000000000000cccc000000000000
  | 5, 3 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f000000000aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaecccccc88cccccc88cccccc88cccccc8800000000aaaaaaaa000000000000000033773377337733773377337733773377aaaaaaaaaaaaaaaa880088008800880000330033003300330033003300330033
  | 5, 4 => 0xcccccccccccc0000cccccccc00000000ccccccccccc0ccc0ccccccccccc0ccc0ffffeeeeaaaaaaaaffffeeeeaaaaaaaaffffffffffffaaaaffffffffffffaaaa00000000555555550000000000000000ffffff00ffffff00ff00ff00ff00ff000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0afefefefeaaaaaaaafefefefeaaaaaaaa
  | 5, 5 => 0xff000000ff000000ff000000ffffffffffffffffffffffffffaaaaaaaaffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000a800a800a800a800a800a800a800a800aaaaffffaaaaaaaaaaaaffffaaaaaaaaffffffffeeeeaaaaffffffffeeeeaaaa00000000cccccccccccccccccccccccc
  | 5, 6 => 0xff00ff00ff00ff00cc000000cc000000ccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c05544554455445544554455445544554455555555555555555050505050505050ccccddddccccddddccccddddccccddddffa0ffa0a0a0a0a0ffa0ffa0a0a0a0a0aa00aa00aa00aa008800880088008800cccccccccc000000cccccccccc000000
  | 5, 7 => 0xa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0fffffff0fffffff00000000000000000ccccc0c0cccc0000ccccc0c0cccc0000ffccffccffccffccff00ff00ff00ff00ffffffffffffffff00ff00ff00ff00fffffffcfcfffffcfcfffffcfcfffffcfccccccc00cccccc00cc00cc00cc00cc00ffffffff00000000eeeeeeee00000000
  | 5, 8 => 0xeeeeeeeeaaaaaaaacccccccc00000000f0f0f0f0f0f0f0f000000000f0f0f0f0ffffffff00000000ffffcccc000000000000000000000000ff00ff00ff00ff00fff0fff0aaa0aaa0fff0fff0aaa0aaa0ff00ff00ff00ff00ff00ffffff00ffffffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000
  | 5, 9 => 0xf000f000f000f000f000f000f000ffffffffff000f000fffffffff000f0000000000000ff00ff0000000000ff00ffccccccccccccccccccccc0c0ccccc0c0ff00ff00ff00ff00ff00ff00ffffffff88888888aaaaaaaa88888888aaaaaaaaffffffff00000000ffaaffaa00000000fffffffffafafafafffffffffafafafa
  | 5, 10 => 0xffffffff00000000fff0fff000000000ffffffff00000000fcfcfcfc00000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffccffccffccffcccccccccccccccccc00005555555555550000555555555555aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb00000000ffffffff33333333ffffffff0000ffffffffffff0000ffffffffffff
  | 5, 11 => 0x550055555555550055005555555555ffffcccc00000000ffffcccc00000000cccc0000cccc0000cc000000cc000000ffffffff00ff00ffffffffff00ff00ffaaaa0000aaaaaaaaaaaa0000aaaaaaaaccccccccffffffffccccccccffffffff00000000cccccccc00000000cccccccc000000005555555500000000ffffffff
  | 5, 12 => 0xfffffffffcfcfcfc0000000000000000aabbaabbaabbaabbaabbaabbaabbaabbececececa0a0a0a0ececececa0a0a0a0ffff0000ffff0000ffcc0000ffcc0000f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff00000f0fffffffff00000f0f55555555555555555555555500000000ffffffffffffffff00000f0f00000f0f
  | 5, 13 => 0xf000f0f0f000f0f0f000f0f0f000f0f0ccddccddccddccddccddccddccddccddffffffffffffff000000000000000000ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa00ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffffffccff00ffccff00ffccff00ffccff00ffff0000ffcc0000ffff0000ffcc0000
  | 5, 14 => 0xff00ff00ff00ff00ff00ff00ff00000000000000000000000f0f0f0f0f0f0f0f33333f3f33333f3f33333f3f33333f3fffffffff55555555ffffffff00000000ffffff00ffffff00ffff0000ffff000000ff00ff00ff00ff00cc00cc00cc00ccffffffffff000000ffffffffff000000f0f0f0f0f0f0f0f000f000f000f000f0
  | 5, 15 => 0xf0f0f0f0f0f0f0f0f0f0fffff0f0ffffaa00aaaaaa00aaaaaa00aaaaaa00aaaafffffafafffffafa0000000000000000ff00ff00f000f000ff00ff00f000f000ffffc0c0ffffc0c0ffffc0c0ffffc0c054545454545454545454545454545454cccccccccc00cc00cccccccc0000000033333333333333333333333300000000
  | 6, 0 => 0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a200000000333333330000000033333333ccccccccccccccccffffffffffffffff0000000000000000cccccccccccccccc00000000f0f0f0f000000000f0f0f0f0ffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050
  | 6, 1 => 0xffffffffccccccccffffffff0000000000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafffffff00ff00ff00ffffff00ff00ff00cfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fabababababababababababababababab00ee00ee00ee00ee00ee00ee00ee00ee0000ffff0000ffff00ffffff00ffffff
  | 6, 2 => 0xff00ff00ff00ff00ff00ff00000000cccccccccccccccccccccccccccc0000c0c00000c0c00000c0c00000c0c00000f0f0f0f0f0f0f0f00000f0f00000f0f000000000333333333333333333333333fff0fff0ff00ff00fff0fff0ff00ff00333333ff333333ff333333ff333333ffffffaaaaffffaaaa0000000000000000
  | 6, 3 => 0x333f333f333f333f333f333f333f333f0000ffff0000ffff0000cccc0000cccc33303330333033303330333033303330ffffffff00000000ffffffff33333333aa00aa00aaaaaaaaaa00aa00aaaaaaaaff00ff00ff00ff00f000f000f000f0000000000000000000ffffffffff00ff000000ffff0000ffff0000ffff00000000
  | 6, 4 => 0xffffff00ff00ff00ff00ff00ff00ff00cccfcccfcccfcccfcccfcccfcccfcccf03ff03ff03ff03ff03ff03ff03ff03ff00ff55ff00ff55ff00ff55ff00ff55ffccc00000ccc00000ccc00000ccc00000ff00ff00ff00ff00ff00ff00f000f000aaaaaaaaaaaaaaaa00000000aaaaaaaa00ff00ff0000000000ff00ff00000000
  | 6, 5 => 0xffffffffffffffff3333333333333333333333333333333300000000000000000f0f0f0f000000000f0f0f0f0000000033333333ffffffff33333333ffffffffffffccccffff0000ffffccccffff0000ffff0000000000000000000000000000ff03ff03ff03ff03ff03ff03ff03ff03ffffcccccccccccccccccccccccccccc
  | 6, 6 => 0xffff000000000000ffff555555555555555555550000555500005555550055555500555555005555550000000000fffff0f000000000fffff0f0aafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaffaaffaaaaaaaaaaffaaffff00ff00ffffffffff00ff00ffffffff0000000000000000fffff0f0fffff0f0
  | 6, 7 => 0xfcfcfcfcfcfcfcfcccccccccccccccccffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaaaffffaaaaffffaaaaffffaaaaffffffff0000ffff0000aaaa0000aaaa000000ff00ff00ff00ff33ff33ff33ff33ffccc0ccc0cc00cc00ccc0ccc0cc00cc00ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000
  | 6, 8 => 0xffaaffaaffaaffaa0000000000000000ccccccccc0c0c0c0ccccccccc0c0c0c000000000000000005555555555555555ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fffcfffcfffcfffcfffcfffcfffcfffcfafafafafafafafafafafafafafafafabbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb
  | 6, 9 => 0xffaa0000ffaa0000ffaa0000ffaa0000ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaff000000ff0000000000000000000000ffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffffffffffffffc0c0c0c0c0c0c0c0aaaaaaaaffffffffaaaaaaaaffffffff
  | 6, 10 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaafffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff000f000f000f000f000f000f000f000f00ffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffeefff0fff0f0f0f0f0fff0fff0f0f0f0f0
  | 6, 11 => 0xfffffffff0f0f0f0ffffffff00000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefe0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ceeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafa
  | 6, 12 => 0x550055005500550055005500550055ffffffffffffffffffaaffaaffaaffaafff0fff000000000fff0fff000000000eeeeeeeeeeeeeeee0000000000000000fcfcccccfcfcccccfcfcccccfcfcccccffffffff00000000f0f0f0f000000000ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfccccccccc
  | 6, 13 => 0x5555000055550000555500005555fcfcfcfc00000000fcfcfcfc00000000fff00000fff00000fff00000fff00000fffffafafffffafafffffafafffffafaffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000ffccffcc00000000ffccffcc00000000
  | 6, 14 => 0x11111111111111111111111111111111fff0fff0fff0fff0f0f0f0f0f0f0f0f0fffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff00000000000000000ccccccccccccccccc0c0c0c0c0c0c0c0fffffffff0f00000fffffffff0f00000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00
  | 6, 15 => 0xcccccccccccccccc8888888888888888fffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000fffffffff0f0f0f00000000000000000ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeefffffffffffffffffffff0f0fffff0f0
  | 7, 0 => 0xff00ff00000000000000000000000000ffccffccccccccccffccffccccccccccfffffffffffffffff000f000f000f000cccccccc000000000000000000000000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfc0000000000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | 7, 1 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffffffffc0c0c0c0ffffffffc0c0c0c0fff0ff00fff0ff00fff0ff00fff0ff00ffcc0000ffcc0000ffcc0000ffcc0000fffafffafffafffafffafffafffafffa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x50040030100100cc02004003
  | 4, 0, 0 => 0x10140040040100704c0f40100b048034010110400f401009020034014070180040100103c0e40340c02c004010070180340100a0040040080902000400807018004
  | 5, 0, 0 => 0x2c00807020005000020201e0ac005000040440803c0e50002a00807020005000170a41906c185000020a00809c005000170981906c2550000405c240540050000401c0808c0350002205c200540050000401c21020035000020800b07c005000070201e074035000170701906c1a50000405c190541850000405c16054005
  | 5, 0, 1 => 0x501c080780050000405c2000400500004028070180050000201c19020005000020d8080780050002f008070201e50000201c1e0d40050000201c340200050000201c080cc005000040803207c005000170981b0c42550000401c08078035000020c00b09c0050002f010170301550000405c2e0b40050000205c15048005
  | 5, 0, 2 => 0x501c1b03c3e50000201c080003e50000d01c0c02000500004030150f4005000040a00809c0350000d0f00c06c0050000401c0603c0e50003b0342002c005000040803a0e400500002080110200050000401c190e40050000201c0b0780050000401c0809c385000040800b07c035000170340c0540050000401c370400f5
  | 5, 0, 3 => 0x170704306c1a50000401c1e0d40350000401c340200350000201c080780350000401c080cc0350001703015074005000260803909c2550000405c15108005000040c00b09c0350000401c390c40050000405c150480350002c01007020035000040201e0ac035000041040b07c0050000401c0803c4050000405c0c0fc005
  | 5, 0, 4 => 0x4080110200350000405c0c054005000040a8070200050000401c0b0780350000402c1f03c0e5000041180809c03501017080150004560000405c010000e50000201c0808c0050000201c210200050000401c19020035000040d8080780350000401c190204450000401c08048035000040f01b0480350000405007018005
  | 5, 0, 5 => 0x501c080003e50000410411020005000170804f1382550000401c3909c3850004d01c4c0200050004b010070201e50000405c150004a50000405c0704c0050000401c0800c3e50000201c080780050000401c081240350000405c110400050000201c08120005000070201e11c00500004050090200050000405c0c02c005
  | 6, 0, 0 => 0x41705b06c2703d80005c1c0801b1601a600017098200202709580405c2606c270940e70000405c20168270018000104101c081200060005905c200541f09580001017080151601860000d01c2006c57159800154260801b09c2560000405c540801b06980001017080150005360000405c201481500180001017144201400060000405c2013c1f0018000b0171301b0ac006
  | 6, 0, 1 => 0x1701c2009c66001800010070205803c0e60000401c650201e00180001017054641780060000201c20020001598000101701c6306c0060101701c6209c25039c000104101c08078006000041842006c1f001800010171801517c006000020f02006c1f001800010070201e000036000070800809c470018000bc0205c0706c1e6000170541f1781d0018000101701c200205d6
  | 6, 0, 2 => 0x40342002c1f0018000101701c2e1bc0060000205c070641b00180001017080151b80060000205c3606c1e0018000106d01c1b09c0360000405c200546c0018000bc0405c070301b6000041ac200541f03d8000081701c1b0480060006a05c290801b0618000801507c3d0740060000201c200201f001800010690800b07c006000040806807c3d001800010670801b09c186
  | 6, 0, 3 => 0x401c0809c5e00d80005c260801b1602560001701c7118827095800010781442006c0060000405c1509c77001800010171d81509c006000170801f0fc1d0018000107501c2006c7460000405c1517c5e0018000101701c201cc726000170987106c2709580001007064150f400600004050070204900180005c0501c1b0780060000401c200207000d800008070800809c006
  | 6, 0, 4 => 0x405c200447f00180001017080832080060000405c070643f001800010070202703c816000040801517c3d00180005c800801b09c006000170702009c7f0698000bc2c05c071301b6000171f8200541f001800010171f41906c0060001701c7c09c0e1ed8001e82f010170541f60002f0101701c1906d80012c0401c20020276000170a420020270618000101708015060796
  | 6, 0, 5 => 0x17098201882709580005c1c0801b0688960000205c30054270018000101701c311fc0060000405c880641b0018001540706c270940e60000405c07064870018000100809c2b03c0e60005905c070641b0958000107501c190200060000405c8606c2b001800214170982006c276000041040702c27001800010170d81906c0060000405c510801b2118000100a01c08078006
  | 6, 0, 6 => 0x405c202388d0018000101701c1b09c3860000405c202301f00180000807080370200060000405c070201e00d8000ec0405c150000e6000170a42006c5806180001007080390005660000405c1b0c42b0018001f80706c2703c0e60000405c2006c2d00180005c070704306c0060000405c1920c1b0018000081701c8b0780060005501c2006c8a095800010170805f0fc006
  | 6, 0, 7 => 0x2f0ec0405c200558000101701c1925c00600004080150483d001800010961801509c0060000405c2007c95001800010170809407c0060000405c6005400159800010170641b24c0060000405c92080150018000106b01c1906c0f60000405c202441f001800010070803907c00600090010070202703d80001c1906c3d0740060000401c0809c8f03980005c26080271fc256
  | 6, 0, 8 => 0x405c202781f001800010072740809c0e60000405c070649c001800010070802726c0060100d01c2002000269c0005c200549907c0060000401c200e4270018000101401c080780360000405c190202b00180005c1c06c270680e6000170807c24c271ed800010172608e09c006000040800b07c0003d800010171801507c0060000405c2e0440800180001017054270600e6
  | 6, 0, 9 => 0x100d01c0809c00291c00010170801528c0060000405c070648b0018000101701c630200060000405c6002c27001800010170800b27c006000171f8070641b001800010a201c0809c0060006a00807080080018000101705427000a160000405c1106c00039800010a001c1b09c0f600004258510801b001800010170801527c0060001701c190541d0018000100709c3503c0e6
  | 6, 0, 10 => 0x17034070301b001800008070c00809c006000172ac290801b06180001c2002027074036000aa0101701c1b0018002a42f01017080156000170a42006c181e580005c29080271fc186000170801517c1d0018000100706c3d0004060000401c2006c272a1800010a701c1b09c3860000405c20054a60018000083c0c01b09c0060002f010170801106d800010172942006c006
  | 6, 0, 11 => 0x1701c6209c2503980405c0706c00094407000170702006c1e0698000101701c190d40060000405c20054b100180005c200549909c1a6000170981b09c2503980001017080150781860000405c20054b0001800010610801b09c1860001701caf09cae0398000101702c1f1780060001401c080781d0018000101701c192b40060002f0101701c1b0c5800010172b0201cc006
  | 6, 0, 12 => 0x405cb30641b0018000101701c200180060005905c0706c3109580005c07080622282560000405cb20801b0018000000401c080780350000405007020230018000bc0405c070640860000401c080780f0398000101701c1b03c406000040800b07c3d001800008070b80809c0060000205c0706c000f980005c260801b2282560000405007084080018000101701c15000406
  | 6, 0, 13 => 0x40280706c0f0f98000101701c192e40060000405cb80801b09d8000080706c1e0f40060001701cb706c27001800010172d81906c0060000419c1b09c1a0398000101701c1e1fc036010070e42700025039c00010070800809cb5600017080150481d0018000101701cb40200060000405c2007c3f001800010170800906c0060000429ca50801b00180005c1c0809709c1a6
  | 6, 0, 14 => 0x405c200202d001800010070301b0f40060006a0100708039001800010170647f0ac0060000405c07064be0018000b00405c0706c0360000405c202f41b001800010bc01c19020006000170982006c1e095800010170801507c0360000401c20020bb03d80005c2906c270600e60000405c1507c002e980000807080081600060000405c1b0782b00d800258291801b09c006
  | 6, 0, 15 => 0x401c0b09c0f0398000101701cc60200060000401c08078c50018000bc0405c510801560003b05c0d0801500180001017080c4054006000c30bc0405c0706d80005c0706c1d0004060000403407064080018000101701c1b000c260000405c5105400039800010203041507c0060000205c070541e0018001a80405c600540063000405c2002c1f001c0001017080152fc006
  | 6, 1, 0 => 0x401cc1330271ed80010407020270740060000401c1b0201e00d800010751f42006c0060000405c201a01f0018000b0071301b0f40060000405c20054cb0018000081701c1b0780360000405c203100b001800010070641b0f40060002f01017080153298003240401c0809c0360000405c07030150018003201701c2006c2760000405cc706c270018000bc0405c20054896
  | 6, 1, 1 => 0x40f02006c1f00d8000bc0405c200440860000405c1509c18285800010171801509c186000170800b07c1d00180005c7e01cd206c00601c200e4d109c00095c000101708015190006000170a42006c1e0618000103c06c273400e60000405c11020000398000bc0405c1507c0e60000401ccf09c0f03980001017080110d40060000405c07020ce0018003340d0801507c006
  | 6, 1, 2 => 0x405c0706c1200d8000bc0405c20054d360000401c5b0202703d80001017080bd3580060000401c200201f00d8000101701c1902c0060002f0101701c191fd800010610801b2340060000401c2002003159800010073542703c0e60000401cd406c2700d8000b01701c4c0540060000405c1534c00039800010960801517c0060000405c070641500180000820020270ac006
  | 6, 1, 3 => 0x401c200202700d8000101701c1933c0060000405c07064d7001800010170801517c0060000405c070641b00d800010612601b09c0060000401c200e4580018000101701cb41fc0060000405c3606c1e00d8000100706c1009c0f60002f010170641b0ad8000ec0405c151780060000405c070641b1118000105c06c2703c0e60000201c3c06c1e001800010171442006c186
  | 6, 1, 4 => 0x405cb20800800180005c1c06c271781a60001701c0c06c1d0018000340706c2715c0e60000405cdb0641b001800010172d81b0c40060003b010200543d001800010170800b17c0060000405cb406c2b00180001007020da09c0f600017070200541f001800010171801516000600004364070801b2ed80001017054271781860000405c2006cd80018000ec0d0f02006c006
  | 6, 1, 5 => 0x405c1106c5e0018000101701cbe0c40060000405c07080e01ed80000807080270d40060000405cdf0641b00180001020054270f41860000405c2002408001800008363781b09c0060000413407080080018000104105c1507c0060000401c190200003d8000ec0d01c200200060000205c0706c2300180001c2006c27374006000043700706408001800010070641b304006
  | 6, 1, 6 => 0x1701c1906c1d0018000bc0201c200202760000401c20398270018000ec0405c200fc006000170a4202b4270618000101701c20394bb60000405ce4054270018000101701c1938c7b6000173882006c27069800010171701906c0060000405c20230e10018000100d080110200060000405c07064500018000702006c270f41a60000501c1b09c0f03980000807020270000e6
  | 6, 1, 7 => 0x401c1b0c43d00180d01c2006c2503c5670000405c2002c12001800010170c01509c03600017070200542706980005ceb0702006c1a60000405c20054003a980001017080270fc1860000405c4606c2700d800010170809e3a4006000070807c0e4270018000101708015000e86000040801106c3d00180005c26080be09c256000170801b09ce70698003340d01c1906c006
  | 6, 1, 8 => 0x405c1b3382b001800014070800809c0060002f0101701cb406d800010170809309cae6000170a46006c2706180001017080110540060000401c200dc0800d800010170649c0ac006000ee010170801509d8000101701c193b40060000401c193b03d0018000101701c7f338006000040803909c2b0018000101701c8b078036000020d8200202700180005c2606c27178256
  | 6, 1, 9 => 0x405c0705431001800010960801507c00600004104070200015980001017080152ec1a6000f101c20020270018000102a05c0706c006000170982006cf009580001007064080f40060100d0801507c0003dc00010170801102c006000041043c06c1f00180005c2006c9909c1a60000201c200201e0018000982006c270f4256000043bc070201e00180005c2906c27060a16
  | 6, 1, 10 => 0x17098200542709580001017080831cc0060003b05c200541d001800010073d41b09c006000f401c2006c2700180001017180153cc0060000401cc109c0e1ed800010170809709c1860000401cde0202700d8000104101c0807c0060000419c200541f00180005c070701906c0060000405c51080f2001800010752cc2006c0060007e1702006c2703d8000107801c1906c006
  | 6, 1, 11 => 0x40f03006c2700d80005c0706c1e11c0060000401c3909c000398003dc0405c200540060000405c070dc1000180005c20054270741860000405c5b0541f0018000bc0405c9208015600004080110200003d8000101708015000f660000405c070641b211800010d901c1906c006000170a41b09c5e061800010dc080110200060000410407020270018001a80401c20020036
  | 6, 1, 12 => 0x2f010171801509d80001017080fb07cfa6000170801106c1d0018000081701c1b12000600007020270740f039800010170545e0008960000405c510545e001800010070c00809c0360000401c100202703d8000a42006c270f41860002f010070803909d80405c2006c15000ea70ec0405c200540b001c00010070800800cf960000405cf80541f001800010170800b07c006
  | 6, 1, 13 => 0x4080150f4002258000101701c1b00c3e600004144200543d001800008070800b09c0060000401c0809cfe0018000081701c1b0780060000405c0706c4900d80005c260801b1382560000405c200545f0618000ec170a4200540060001701c201f0fd1ed8000bc0405c0706cce60000405c07064e50018000101708008360006000043f03c0801b001800010140800b07c006
  | 6, 1, 14 => 0x405d04080150018000101701c192080060000405d030641b069800010174081507c0060002f2a80405c0706d80012c0405c0706c1e60000405c110205e0018000bc0405c1507c5e600004404070801b03d80005c2006c274002560000429c200541f001800164070803909c256000170a4200542706180001007080273fc0060001701c1b0c41d001800010070b80809c036
  | 6, 1, 15 => 0x405c1534c5e001800010170803f0008960000405c510803f0018000104101c370200060000405c460641b001800010174080b07c0060001701c190201d001800010a001c0809c0060000405c070650600180405c200540009489700004258070641b0018003b8170a42006c2760000401c20414390018001341701c4c06c0060000401c200e41e0018000101507c3d0000e6
  | 6, 2, 0 => 0x405c190540006980405c1507c000940e70000401c191fc3d0018000101701c060000e60000401c200205800d80005c070807c1ec5660000405c070641b1c980029c070807c09c006000040280706c1e03d80001020044080f40060000405c600541e0018000bc040801507c3d60001708015075080018000100706c1e0f40360000405c1541c1f0018000100719c1906c006
  | 6, 2, 1 => 0x101701c2005400439c000bc0405c2007c3f600004434070641b0018004300405c190540060000405c070541e00d8000101701d0b09c006000040641b0ac3d001800034070810a09c00600004008070201e001800010170541f03c0e600004050280202700180001020054d30f40060000405c1f0fc000398001e80405c1507c0060004101c4c020270018000101708109054006
  | 6, 2, 2 => 0x44581b09c0f0398000ec0405c0c0540060000405c070200010180005c071301b4540060000405c2034c3f00180005c0501c1b0003e60011400807080080018000105501c2006cbb6000170801b44c2709580000807080081c00060005501c2006c251598001a804104070200060000405c070802744980005c2006c27444186000174402006c270958000101743c20054006
  | 6, 2, 3 => 0x170a42006c5f061800010960801509c1860000405c20054181598000101746c190540060000429c070641b00180005c200541d00089600017144200541d0018004680405c2005400601017054270941a039c00010550801507c0060000405c2006c27465800011180f01906c0060000201c0809c5e0018000100745c0809c0060007e01c2006c0f15980001017064150ac006
  | 6, 2, 4 => 0x1c19c2006c2706980005c1c0801b07c1a60100d01c0809c00205c00010170b81507c0060000405c07065200018001f80716c1b09c0f60000402807020000f98000101701c2047c2760003b01017080150018000101747820054006000040800809c2b00d800010170801507c1860000201cde06c2700d80001017080114740060011c010070202703980005c1c0801b068566
  | 6, 2, 5 => 0x405c2005427061800010070f01b0780360000405c2e02c1f00180001017490200540060000405c07064d60018000b004050070200060001701c2048c270018000bc0401c1906c3d60000401d220e4270018000ec0405c2002c0060000401c0803c0e15980001017080112080060012105c07064af00180005c1507c1d0000e6000040f01b07c0f039800010140201e0ac006
  | 6, 2, 6 => 0x12805c2049c1f001800010140c00b09c006000040801b09d260018000081701c080780060000405c074941b00180005c070647f0740060000401cb406c3d001800010170808e07c0060000405c2002c2706180005c1c0801b09c1a60000405c51080ad00180005c20044080740060000405c153301f0018000bc170801507c1d60001701c1b0781d00d800010070201f03c0e6
  | 6, 2, 7 => 0x405c070641b1d1800008070800809c0360000405c0706c2300d8000104101c08160006000170641b0ac1d0018000bc0405c070641560000405c200441b00180001017080274a80060000405c3c0301b00180005c20054d30740060000401c0809c0f0398004a4170801509c25600017070f806c27069800010170804f138006000042d8200e427001800010171c41507c006
  | 6, 2, 8 => 0x12e0101701c1b039800010414b4070200060000401c2009c3500d800010170982006cbb6000044b0200541f001800010170545f0000e60000401c200c8270018000101401c3402000600014008070201e001800010170812b07c006000170982006c251598002a40405c200540060000405c07030080018000101401c080cc006000040d8de06c2700d80005c07080af2b8566
  | 6, 2, 9 => 0x2f010170801517d8000101701c194c80060000401c65020270398000bc0405c074c41b6000000101703015001400430170a41906c0060000405c07080622ed8000101401c1e0d40060000405c07064ec00180005c0708062094566000170982006c1f095800010070202700c0e60000405c072d0150018000100706d300f40060000405c0706c274bd800010172b01906c006
  | 6, 2, 10 => 0x10070803900025159c0001017080154200060002c05c07130080018000101701c7f0004060000405c07064080018000101701c2006c5d6000044d017080150018000bc04050070201e6000170982006c27095800010202501f0f400600004154070641b001800010a70809309c0060000401c0809c00291800010170813307c006000040809107c3d001800010070e427178006
  | 6, 2, 11 => 0x960a42006c2706180005c290801b0605660000405c204d81f001800010170812b09c1a6000040500706408001804034200540b07c0070001701c2006c274d5800010140d8080780060000401c1b3383d00180001060054270f4006000170807c0541f001800010360800809c0360000405c1b0ac001018000101401c080480060000401c200e4f00018000101701c1906c186
  | 6, 2, 12 => 0x1701c7c330271ed800010070200f0383e6000040541f1783d00180001017080154e800600000008070201e001400010073788b09c0360002f010170801504980001041020270ac006000170702006d390698000100708008078036000170a42006c1f0618040342002c270001a70002f05c070641b075800010070dc0803c0e60001701d3806c7c00180001017080154dc006
  | 6, 2, 13 => 0x14005c070641b00180001407020270000e60006a05c1c0801b0698001f8070801b4fc0f60002a0081701c1b00180001017080154f8006000170a42006c270618000101701c15338006000170801b09d3d00180001017180270fc0060006a010170801506180005d3c0801b09c2560000419cf806c2706980005c072d01b074006000044ec2006c270018041540706c270940e7
  | 6, 2, 14 => 0xef0340706c1e0018000081706c1e0ac0060000405c1f0fc5e00180001017144200540060000405c510641500180001017080152340060000401d430202700d8001a80401c0803c0e60000405c0c06c1500180030c0405c0706c006000044d03c0801b00180d01c1b09c2503c0e7000170702006c270618000081701c1e1fc00600004080155081f001800010170801f504006
  | 6, 2, 15 => 0x41040709c350018005180405c20054006000045140708008001800010170981906c006000170702002027069800010172601509c0060014405c1c0801b09d8000bc0405c0706c4060000405c2002c002258000101701c0c1fc0060000405c510800b0018000b00205c0706c006000410080702027001800008170801507c0060000405046020270018000101708015328006
  | 6, 3, 0 => 0x401c5b33c2703d8001a8170982006c2560001701c1906c7c00180001c200e4270740060000401c2002c2700d80001017080110200060002f0104101c0809d8000101701c1b0780360000405c0b07c000398000101701c191880060000405c0c06c2b0018000114701c2006c2760000405c07494080018000102007c3f0f40060100d01c20020002edc00154071c41b09c256
  | 6, 3, 1 => 0x405c1906c2b0018000080706c08078006000170982013c27095800010170801509d4860000405c0702031001800010170b81106c0060000405c07064f2001800010172202006cbb60001701c1b3381d001800010170808e09c186000171801509c1d0018003240201c0809c0060002c05c071307f0018000bc0405c2002c1f60000405c070647f0018000101401c0b078006
  | 6, 3, 2 => 0x405020044080018000340713008078006
  | 7, 0, 0 => 0x405c360800809c0070000405c07080be07c0070006a01c2006c3d0740070000405cb60801b09c00700004534070801b09c0070001701c201f0271fc0070001701c2006c9909c0070000405c07080ec0780070000405d030801507c0070000401c205301b0f40070000405c0752c271fc0e70002f0101401c200202770000405c075282005400700059154070801b09c2570000405c07054581780070000405d4901c1b09c007
  | 7, 0, 1 => 0x405c07080b909c0070000405d0306c271781a70000405c0708015000bb70000405c070801e4c80070000405c2006c230ac0070000205c070801b1600070000405c070815209c0070006a010170801b24c0070000405c2006c275440070002f0101701c205401b70010c05c290801b0780070006a0106b01c2006c0f70000405c20188270ac0070101701c2006c002ec2580000405c2007c7f0ac0070000453c2006c27538007
  | 7, 0, 2 => 0x405cab01c201fc0070000401c2006d570f40070000405c070801b5580070000405c070801b2ec0f70006a0101701c2025c0070000405c070815509c007000040343c0801b07c0070002f0101701c1b3302770000405c0706c275500070000405c07080190540070010c010171801509c0070005905c070800809c2570000405c070801b28c0070000405c07208271780071640405c0706c270940e80000405c070801b001537
  | 7, 0, 3 => 0x1701c0809c5e0740070000405c510801b0001a70015c0101701c2006c0070000405c070815b09c0070000405c074182717800700007080ec09c3d0740070000405c20568270ac00700004154070801b078007000170801b1f0270ac0070000403407080080005670000405c0708027564007000042580706c27178007000042f01701c1906c0070000405c07080153f40070000405c070801b5600070000405d4b06c270ac0e7
  | 7, 0, 4 => 0x2f0101701c7106c277000041a4070800809c00700004034070800807c0070000405c070801b0016170000405c2009c7f0ac0070000401c2006d600f40070000405c07080be09c0070000401c6706c271780070015f05c070801b09c0070006a01017080080ac0070001701c2006c5f0740070000405d5e0c0271fc0070000405c070655d06c007000170809c09c2b0740070000405c4606c271780070000401c20054580f4007
  | 7, 0, 5 => 0x405c070814c0540070000405c070802759400700004370170801507c007000041ac070801b4fc0f70000401c20208270f40070000405c070801b5900070000440c2006c270f41a700004050360800809c0070006a0101701c202700070000405cab0801b0ac0070000405c2020c0809c007001630101701c201fc0070000405c510801b054007000044501701c2006c0070000401c20588270f4007000a90bc0405c070801b7
  | 7, 0, 6 => 0x405c070801b5b00070000405c070816b09c0070000405c0d01c1906c0070000405c07080085a80070000405c07080085a40070000405c070816809c0070000405c0706c5e59c0070010c010171442006c0070006a0101701c1b338007000044b41701c1b0000e70000405c070801b0781870000405c07081660540070000405c200541f0000f70000405c070801b2c00070006a05c07080150740070000401c271fc5e0f4007
  | 7, 0, 7 => 0x7a0bc6a0101701c1b70000405c070dc080000e70000405c070b81b0780070000405c070817009c7b70000405cb60801b09c1a7000041ac070800809c0f70000405c070801b2c400700163010170801b0ac007000041182006c270f40070016f010070800809c0070000405c070801b5b80070000405c07080370d4007000070800809c3d0740070000405c1509c5e0001a70000401c2006c275b40070000401c20418270f4007
  | 7, 0, 8 => 0x405007080080780070000405c0706c1e3140070000405c070801b5d0007001730101701c2006c0070002f0101701c1b09d7270000406c271782b0f40070006a0101701c2022c0070000408030054270f4007001210101701c1906c0070000405c07144201fc0070001701c1b0781d0000e70000405c070801555c0070000405c070817109c0070006a05c7e01c2006c00700004034070800809c0070000405c200209309c007
  | 7, 0, 9 => 0x405c070817a06c0070005905c071c41b09c25700004050073788b09c0070000401c2006c3d59c0070002f0101701c200dc0870010c0101705427178007000045e4070817806c007000c90101701c1b09c0370000405c070803909c0070002f0101701c2006d77700000008070800809c0060000405c07080580fc0070000405d760801b07c0070000405c07080085d40070002f0112d05c070801b70000405c1b0541f0000e7
  | 7, 0, 10 => 0x2f010170801b0541f70000401d435f0270f40070000405c360801b1600070000401c2006c270f40070100d01c20054270000f80000405c07080275ec0070000401c1906c270f40070000401c2006cc13f400700004104070f01b09c0070000405c07020000383e70000405d030801509c1a70000405c071fc000385670000405c510801b0ac007000040801509c3d0001a70002f05c070801b0781d70000405c2606c270000e7
  | 7, 0, 11 => 0x45e41701c1906c0070000405c070b97c09c0070000405c070801b0017f7000171f8070801b4fc0070000401c5b06c270f40070000405c07188270000e70000405c070801b3c00070000405c0707c7f0000e70005905c070801b1602570017e0101701c2006c00700004258070801509c0070000405c0706d57000ba7000170801b5f427074007000cd1040d01c1b09c0070004105c0706c270740070000405c200441b020007
  | 7, 0, 12 => 0x401cf806c270f4007000000bc0405c070641b60000401c670801509c0070000405c070641b1fc0070000401c200202760c0070006a0101701c202b40070000205c07080271fc0070002f0101701c201fc5670000405c1b0ac00038567034070801b020270002580006a0101701d8206c0070002f010170982006c2770000405c460801509c0070000405c260801b2280070000405d8106c276000070000405c070805821c007
  | 7, 0, 13 => 0x171f8070800809c0070001701c1b1f0270000e70000405c070801b6280070000405c070818909c0070000405c1509c5e0ac0070007a0bc0405c070202770001701d4a0801b0740070000405c076218709c0070001701c1b1605e0740070000401c203b0276180070000405c070800b0005670000405c1b24ccc09c0070010c01020054270f40070000405c2e020270ac0070000405c2006c276140070000405c0706c27610007
  | 7, 0, 14 => 0x405c0706c270008170002f0101701c2006c23700004638070801b09c0f70000405d8d0801b09c0070006a0101701c200d40070000405c070818c09c0070000405c07080e33f47b70000405c2006c1534c0070002f0101701c201882770002f0101701c2007c7f70000405c1b07c2b0000e70000405c07080622280070000405c200541f0fc0070000405c070802762c00705c0d01c1b09c000940e80000405c200c0270fc007
  | 7, 0, 15 => 0x405c070801559c0070001701c200641b0740070000405c280801b09c0070000405c070801b2b85670000405c0706c00158ba70000205c2006c270ac0070002f010170801b0ac5670000405c0709c7f0000e7000044603c06c27178007010170801509c000941a8001900101701c1b0000e70000405c0706c273400e70001701c2006c1d000bb70000405c070800b07c0070006a0101701c080000e70000405c0763c1906c007
  | 7, 1, 0 => 0x405c070641b6540070000405c070801509c0070001701c2006cfd0740070000405c070801b09d9470000405c2064c270ac0070000405c070801b00c5670000405c070641509c007000000101701cb406c00600004258070819209c0070000405c2009c3f0001a70000405ceb01c2006c0070000405cab01c1b0000e7000044602006c276440070010c05c29080ad09c007000ef034070801b09c007000040500750c0809c007
  | 7, 1, 1 => 0x40801509c2b0f400700004660070801b09c0070000405c0716c1509c007000851641701c2006c2770000429c0706c27178007000070801b1603d0740070000405c07080cf000567000c901c4c06c270f40070000405c07080d70005670000405c2006d970ac0070001701c1b1781d5dc0070000405c0706c1f000ba70002f010170801b07c2b7000041b4070800809c0070002f05c070801b1f02770000405c2006c27658007
  | 7, 1, 2 => 0xc9010170801507c0070000405c070b88b09c0070000405c2006c931600070002f0101701c2009c7f70000405c1b09c2b0000e7010172d81b09c000940e80000405c070801b07c0370000405c07080d31fc0070000405d9b01c1b0780070011c010070800809c0070000405d1b05427178007000041ac070801b1600f70000405c070808a1fc0070002f1a80405c070800870000405c07080276680070006a0101701d9906c007
  | 7, 1, 3 => 0x401c2006c2767c0070000405c2006d9e0ac0070000405c073e01509c0070006a010172cc2006c0070000405c07080cf07c0070000405c07080971600070000405c360801b3840070002f010172ac070801b70000405c070800b09c0070000405c07080d707c0070006a0101701d9d06c007001630101701c1b0000e70005905c260801b09c2570000405d0301c1906c0070000405c0716c1b09c0f70000405c076702006c007
  | 7, 1, 4 => 0x405c2006cd30ac0070005905c070806209c2570000405c200541f0f40070000405c076902006c0070000405c2006c8a0ac0070000405da30801b09c007000046881701c1b09c0070000401c2006da10f40070000405d880c01b09c0070002f010175783006c277001a005c070801b09c0070000437007080080005670000401c2006cc10005670001701c205301b074007000040f02006c1f0000f70010c01017080270fc007
  | 7, 1, 5 => 0x446c20054270f40070000405c260801b0780070000405c07080ad09c1870101701cbe09c000940e80000405c070806f02000700004370070800807c0070000405c070801b09c0370000401c2006cc107c0070002f58c0405c070801b70000405c070819209c0070006a0101701c6006c0070000405c20020580ac007000070801b0f41d5dc0070000401c200200003c5670000405c0706c27000ba70002f010170801b09c2b7
  | 7, 1, 6 => 0x2f0100706c271783d70000405c07080cf09c0070000405c200541f0740070000405c07080d709c0070001701c20021a809c0070000403407080370200070000401c200201f0000f70000401c1b0783d6980070000405c071441b0000e70000401da706c276980070001701c2006d570740070000405c070809c1600070012105c072bc271780070000405c360808c09c0070000405c070801b001a570000405c070dc1b178007
  | 7, 1, 7 => 0x405c0716ccf09c0070006a0101701c202e40070000405c202bc1507c0070000405c07080620780070017e0bc0405c0706c5e700004050070800b09c0070001701c20054580740070000405c07080fb09cfa7000c905c071301509c0070000405c07358271780070000405c36080271fc0070000405c070807f6b0007001ab0101701c2006c0070000405c0706daa1780070001701c2006c276a40070006a010172d82006c007
  | 7, 1, 8 => 0x7a0bc0405c0706c5870002f0101701c510801b70000405c070641b0000f70000405c070b8270d40070003b05c0d01c2006c0070010c05c291801b09c0070000401dae0801b09c007001630101701cb406c0070007a0101701dad06c277000043701701c1906c0070005905c07080271fc2570000405c07080e31ec5670000405c07080c406c0070000405c5c0801b0005670000405c2009c3f0ac0070000429c07080e309c007
  | 7, 1, 9 => 0x405c070808b1600070001701c2006c7c0780070000401c200dc1b0f40070000405c07080e307c7b70000405c5c0801b07c0070000405c3c1801b09c00700121010170809309c0070000405c20054276c0007000041341701c2006c00700004370070800809c0070000401c2006cc109c007000171f8070801b160007000044603c0801509c0070001701c20208270740070000401c2006c276bc0070001740c2006c270741a7
  | 7, 1, 10 => 0x5905c2006c270ac2570000405c07080d509c0070006a010170807f0ac0070006a0101701c202f80070009601c2006c270740070000405c2025c270001a70000d01c201300809c007000cd034070801b0005670000405c07080156840070002f0101701c2006cca70001701c271fc5e0740070000201c2006c0809c0070000401c20020270000f70000405c0706c002ec4070012101c202bc270f40070000405cb30800809c007
  | 7, 1, 11 => 0x719c2006c270740070000405c2020c271fc0070000205c0706c270000e70002f0101701c1b038567000046cc070801b09c0070017e0bc0401c2006c3d70000429c070801509c007000044603c0800b09c0070000405c2009c870ac0070000405c2006cfb09c1a7000171182006c270740070000401c20358270f40070000401db20801b09c0f70000405c07080276c40070001701c200541d5dc0070001701c2041827074007
  | 7, 1, 12 => 0x2f0101701c1b07c0e70000405c07081b709c00700000010070803909c0060001706c271782b0740070001708030054270740070002f0101701c1509c5e70000405db60801b09c0070000401c2006db50f40070000401c2006c490f40070000405c071800809c0070000405c070800827c0070002f0101701c2e0202770000405d1b080270fc007000cd034070801b07c0070000405c0706c276d00070000405c0702157178007
  | 7, 1, 13 => 0x405c070641b1cc0070012e0101701c2006c00700007080271fc3d0740070000401c1509c3d0000e70000405cb60800809c0070010c010170809709c0070000401c2006d390f40070000405c070801b1900070000405c070816a1fc0070000405c07081691fc0070000405c070801b6e40070000405c07080e309c7b70000405c074081509c007000170801b1f09309c0070000405c5c0801b09c0070000405db80801b07c007
  | 7, 1, 14 => 0x170801509c1d0001a70000405c3c06c1f1780070000405c2024c271fc0070006a0100d01c200200070000401c1b09c3d03c0e70000405c5c16c1b09c0070000405c07080086e8007000041ac07080271fc0f70000401c20020270000370001701c2006c1d59c0070101701c1b3c0000940e8000042d8610801b09c0070000405c071801b09c1870006a0101701c1b1780070002f0081701c2006c2770007a0100706c270f4007
  | 7, 1, 15 => 0x405c07081be09c007000000101701c1b3380060000405c2006c276f41a70001701c2006c270740070000405c2006c1f644007000046f0070800809c0070000401c203b03d0005670000405c0706c27060a170000405c202701509c0070001701c1906c270740070002c0101701c1906c00700000010171801509c0060000405c07081bb09c0070007a5f80405c0706c00700004104070800809c0070000405c07080ad160007
  | 7, 2, 0 => 0x405c070550709c0070000405c07081751fc0070000405c2006d6a0ac0070000405c07081c009dbf70000405c07080d76840070000405c2006d690ac0070000405c202702b0005670000401c650800809c0070000401c1b0785e0f40070000405c070205e0005670000405cb60801b09c1870000405c07080370540070000405c074080b09c0070000405c290801507c007000cd034070801b09c0070001701d435f027074007
  | 7, 2, 1 => 0x405c202701f0ac0070000405c070201f1780070010c05c2906c271780070017e0bc0405c070801570000405c070801b7080070000405c07020580000e7000041ac2006c270ac0f70000401c203b01f0f40070000405c073b0271780070002f0101701c1b09c0e70002006c270ac3d0740070001701c5b06c270740070000405c07080580d40070000405c07081c109c0070002f010070801509c3d700004258070801b17c007
  | 7, 2, 2 => 0x405c2006d750ac007000040f02006c1f0f40070001701c2006c277180070000405c07080156d40070000405c07080277140070000405c07080151240070010c05c20054270740070000405c2025c270ac0070006a010070801b0f40070000405c070803702c0070001701cf806c270740070000405c0709d321780070000405c071fc000383e70006a010070641b0f40070000405c07080081c00070000405c077102770c007
  | 7, 2, 3 => 0x3b0101701c1b1780070007a0101701c1509c0070002f0101701c200205870101701c1b09c2503c0e80000401c200203d0005670000405c07080154e4007000041540706c271780070000405c070801b7240070002f0101701c2006cd370000205c360801b09c0070000405c070801b7200070002f0101701c2006c8a70000405c070801b71c0070101701c1509c000940e8000041ac170801507c007000040280706c2703c0e7
  | 7, 2, 4 => 0x405c20270270ac0070010c0a42006c270f40070000405c070b8080780070000401c2006c3d7300070000405c07020271780070000405c0706cf00c40070000401c203b0270f40070001740c1c0801b09c1a70000401c2002027001cb70000405c1b0ac000383e70000405c070542703c0e700000010170541f1780060000405c07080085b0007000040506d01c1b09c0070000405c07080087280070000405c0709c3f0000e7
  | 7, 2, 5 => 0x405007080081c00070000405c07081ce09c0070000401c200202721c0070000405d4b0801507c00700017014070801b09c0070000405c3606c270000e70000405c070541e1780070001701c1c0801b000567000171f807080271fc0070000401c2009d320f4007000c90101701c1906c0070000405c070801b4540070007a0bc0405c0709c7f70006a05c070801b7340070001701c2006d7009c2570000401c200201f0f4007
  | 7, 2, 6 => 0x7070670801b09c0070001701c1c0801b07c0070000205c070801b0780070000405c0706c271781870000405c075f02774c0070000405c07080087480070000405dd10801b09c0070005905c0706c270940e70006a0101701c7f0000e70000401c2006d3f0f40070002f0101701c2009c3f7000170801509c2b074007000043bc1701c1b0780070000405dd00801509c0070000405c07080085d00070000405c07081cf09c007
  | 7, 2, 7 => 0x10200541f0f40060000405c070817a0200070010c010170801517c0070000405d5e0801507c007000f105c070801b09c0070007a0bc0405c1b09c2b7001180f02006c270740070006a0101701c200540070012805c07080af09c0070003b010070801b0f40070000405c070641b0f40070006a0101701c190540070000405c200552707c007000047541701c2006c0070000405c2006c277500070000405c0709c870000e7
  | 7, 2, 8 => 0x5905c070801b2282570000401c200dc080000f70001701c2006da10740070000405c2022c270ac0070101701c20020000945680000401c20020270f40070000405c07081d806c0070000405dd71442006c0070000405cb60801b16000700004034070b80809c0070002f010170d82006c2770000405c3c0801507c007000043700708037020007001d605c070801b09c007000041041701c1b000567000171f82006c270ac007
  | 7, 2, 9 => 0x6a0101701c2002c0070000405c073781b09c0370002f0101701c2009c8770000405c07080083c0007000041e0070801b09c0070001701c2006c2776c007000041041701c1b07c0070000405c07080157680070000405c070641b0740070017e0101701c2002000700004050073781509c0070000405007020271780070000401c200541e0f40070000405c07080277640070002f1a80405c070807f70006a0101706c2b0000e7
  | 7, 2, 10 => 0x405c07081df09c0070000405c0706d690000e70006a0101701c1b000ba70002f1a80405c2006c2b70000405c070801b7780070002f05c0706c271781d70000405c07081dd09c0070010c05c290801509c007000177702006c270740070000401c2006c270f41870001701c1c0801b09c0070000405c070641b2bc0070000405c3c0800b07c0070001746c20054270740070000405c8306c270000e7000a701c2006c27074007
  | 7, 2, 11 => 0x405c1b24c270000e70000405c070202700081700004154070801509c0070002f010170808306c277000041ac0706c2703c0e70000405c07081e206c0070006a0101701c2006c0370000405c201607f0ac0070000706c270f41d0000e70000405c07080154fc0070105501c2006c27000258001e10101701c2006c0070000405c07080be1600070007a0101701c1b7800070000405c0706d6a0000e70000401c2e06c270f4007
  | 7, 2, 12 => 0x10170801f0fc0060000405c2005427001e57000047901701c2006c0070000405c0725c270000e70006a0101701c2033c0070000401c2006c3909c0070000405c202b4270ac0070000405c2006d7d09c0070006a0101701c2035c0070003b0101701c200540070000405c280800809c007000041041701c1b09c0070001701c1c3e01b09c0070000405c200541f00025700004028070800809c007001bc01c2006c2778c007
  | 7, 2, 13 => 0x405c070801b09c8470000405c2006c2b001eb700004364070801b09c0070000401c1b330270f40070002f01c2006c270f41d7000047a8070801b09c007000901a80405c0706c0070000401c2006dc009c0f70002f0101701c2006d6a7001e90101701c2006c007001e80101701c2006c0070002f0101701c2006d69700004050073781b09c0370000405c07081e709c0070001701c200dc1b0740070000405c07081e609c007
  | 7, 2, 14 => 0x6a010070801b3040070000405df00801b09c007000040340708008160007001ef01c2006c277b8007034070801b09c000940f80000405c6006c1509c0070000405c0809c2b0000e70000405c070801b00cf970017e0bc1701c2006c1d70000405c0709c357b40070000405c07081ec09c007000cd03407080d609c0070002f010170801b24c2770001701c20358270740070000405c070801e0fc0070000405c2009c350ac007
  | 7, 2, 15 => 0x405c360801b0780070002f0101701c2006d7570000405cb3080271fc0070000405c070641b000bb70000405c070801b000ea70000405c207c8270ac0070000405c070801b7c40070006a01007080080000f70000405c07270270000e70001701c2006db50740070000405c2e0a01b09c0070000405c07130080780070001701c2006c490740070000405c070801509c1870002f0101701c2025c2770006a010dc01c20020007
  | 7, 3, 0 => 0x1701c2006d390740070000405c070c01b09c0370000405c070801b15c5670006a05dfa01c2006c0070001701c1c0801b09c1a70000401c20020277e40070000405c070b81509c0070000401c7106c270f40070000401c207e0270f4007001f705c070801b09c0070006a0101701df606c0070001701c2006c1d0003e70000405df501c2006c0070000405df40801509c0070000405c070801b000bb70000401df30801b09c007
  | 7, 3, 1 => 0x1fe010171442006c0070002f0101701c1b0383e7000044b41701c1b1780070000405c0702027000ba70002f010170800809c2b70000405c2006c277f40070000405c070a41906c007001fc0bc0405c070801b70007a05c0706c270740070000405c077ec2006c0070000405c07080cf4fc0070005905c070801b0782570001701c1509c1d0000e70000205c070808b09c0070000401c3c06c2703c0e700004754a701c2006c007
  | 7, 3, 2 => 0x405c078081906c0070000405c070b80b09c007000ee0101701c2006c277000171f80706c270000e70006a0101701c201400070000405c070dc081780070000405c070820109c0070002f0101701c202702770000405c070800809c0370000405c07180271fc0070000405c0755c7f178007000044b40d01c200200070001701c1b09c1d03c0e70000405c070801e21c00700004800070801b09c0070000405dff0801b09c007
  | 7, 3, 3 => 0x405c1b55c5e0ac0070000405c070801106c0070000405c07080e509c0070000405c1b0541f1780070000405cb6080271fc0070000405c070820609c0070000405c07054cc09c0070002f05c070801509c1d70001701c2006e05074007000040501701c080780070000405c0722c270000e7002040101701c2038c2770006a0101701c2038c7b70000405c0780c1b09c0070006a010171702006c0070001701c1b0785e074007
  | 7, 3, 4 => 0xcd1a80d01c2006c0070000405c070808e09c007000044b4070801b0f40070006a05c070801b0740070000405c070820809c0070100d01c2006c0003c5680006a05c070641b0740070000401c1b09d720f40070000405c070814c06c0070000405c6006c270ac007000041ac1701c1906c0070000405c07080c40200070000405c0706c273f80070000405d030801b0685670000401c2006c2781c007000900101701c0809c007
  | 7, 3, 5 => 0x2f0101701c2022c2770001701c202f87c09c00700004258070801b0005670010c05c2006c274440070000401c203040809c0070000401c2006c3d5dc0070000405c07080278300070000405c071fc5e000567000170f02006c1f0740070000405c2006c2782c0070002f0101701c208281b70000405c2606c271780070000405e090801b09c007000043f01701c2006c0070002f05c7e01c2006c2770000405c070816606c007
  | 7, 3, 6 => 0x1401cde06c270740070000405c20054270941a700004050070800809c037000070801b0783d0740070001701c200201d0005670100d01c2006c1f0000f80000405c070820f09c0070000405c070801b8380070000405c07081060005670002f1a80405c0706c0e70000405c071c41509c0070000401c200dc080f40070000405c07080080020d70000440c670801b09c1a70000405d030801b07c1a70012805c070812709c007
  | 7, 3, 7 => 0x4258070801b07c0070000405c070811d09c0070000405c2006c930780070000405c070801b2ec1a700004850070801b09c0070000405c07188271780070000401c670801b0005670000405c070821309c0070000405c0707c7f1780070000405e120801b07c007000041ac070801b0780f70000401c20844270f400700004460170801507c0070000405c071607f0000e70000405c0706e101780070000405c460801b000567
  | 7, 3, 8 => 0x401c670801b07c0070001701c2009d320740070000405c460801b07c0070000405c1b1782b0005670001701c200201f074007002170101701c1906c0070000405c072b4270000e70000405c07080970780070000405c070801b8580070000405c070810607c0070000405c070821509c007000040801b0541f0f40070001701c203b0270740070000405c5c0801b4fc0070000405c07080701fc0070000405c0752c1906c007
  | 7, 3, 9 => 0x10070641b0f40060001701c2006d3f0740070000405d5e01c1906c0070002f0101701c201607f70000405c1b1602b0000e70021a05c7e01c2006c0070001701c1b1f0271780070000401c201fc3d000567000040982006c270f40070000405c070816209c007000045e47501c2006c0070000405c076217c09c0070000401c2006e1909c00700004370070b80809c0070015c010170801b0ac0070002f0121805c070801b7
  | 7, 3, 10 => 0x5501c2006c270740070000405c20054000685670000405c200201e0ac0070006a01007080ec0f40070000405c2006c700ac0070000405c070812b09c0070000405c070f01906c0070000405c0709c350000e70000405c2038c1507c0070000405db8080274c80070000405cb60801b2340070000405c202f8270ac0070000405c1b07c5e0ac0070000401c2e020270000f70000405d030801b09c1a70000405c5c0800809c007
  | 7, 3, 11 => 0x405c360808b09c0070000401c20188270f400700004258070801b09c0070000401c2007c7f0f40070101701c2006d77000258000044b41701c200540070000405c0709c7f1780070006a010170809c0ac0070002f0101701c202b42770003b05c070801b0740070000405c070802786c7b70000405ca001c1b09c0070006a0101701c081780070000405c07054275c8007000044b0070801509c0070000405c070800b160007
  | 7, 3, 12 => 0x401c1b304cc09c007000040801b0ac3d0005670000405c460801b09c007000cd034070800809c0070000405c07080278740070000405c200541f0001a70001701c20020270740070002c0101701c200200070000401c2006c230f40070000405cab01c1b1780070000405c07080155dc0070000405c070810609c0070001701c260801b09c2570000405c070809c0780070000405c208701b09c0070000005c200541f074006
  | 7, 3, 13 => 0x405c070801b000f67000070801b1f0270f40070000405e1e01c2006c0070002f0101701c0809c0e70000405c070801b1600370000401d4b06c270f40e70000405c07081d21fc0070002f0101701c2009c3570001701c200541e0740070000401c670801b09c0070000405c20021690ac0070000405d033e01b09c1a70000405c0706c58000ba70002f010170801b1602b70001701c1c0801b4e40070000405d431197c09c007
  | 7, 3, 14 => 0x10c05c290801b17c007001630101701c1b1780070000401c20244270f40070007a0bc0405c0706c1e70000405c07080d71600070001701c2006c270741870000403420020270ac0070010c010960801509c0070000405c2006c1f0fc007000040801b07c2b0f40070010c01017080150005670002f0101701c920801b70000405c070801b09c7270000405c070809c5a40070000405cb62601b09c0070000405c1b09c5e0ac007
  | 7, 3, 15 => 0x1701c2e06c270740070000405c070801b59c0070000405c070808b0780070000401c673e01b09c0070000405c070801b87c0070004105c071301b09c0070000405c070641b0002570000401c20250270f40070000405c070641b59c0070000401c2009c7f0f4007010170982006c270002580006a01007080080f40070000405cb306c270000e7000171f8070801b0780070000405c070813309c0070000405c07080cf160007
  | 7, 4, 0 => 0x17884070801b09c0070000405c07080f01fc0070006a0101701c1b0004070000405c200540b07c007000040081701c1b0780070000405c200c00b09c007000000101701c190540060017e0101701c201fc0070006a0107801c2006c007000042ac070801b0f40070000405c2006e2009c0070000405c20054270001a70000405c2006dd20ac0070000405c3c0801b17c0070010c010170801507c0070000405c260801509c007
  | 7, 4, 1 => 0x405c070801b8940070006b1f8070801b09c0f70000401c20020580000f7000040801b09c2b0f40070000405c0706e241780070002f010172cc2006c2770006a05c070822306c007000043700708008160007000045783006c270f40070000401c2006cc11600070006a05c070702006c0070001401c20020270740070101701c20188270002580000405c070801b2ec7b70000405c0738ccc09c7b700004888070802721c007
  | 7, 4, 2 => 0x4434070801b09c0070002f0101701c1b55c5e70010c010170801509c0070002f8a00405c0706c2770000405c070822709c0070000405c2006cf00ac0070000405c07080278980070001701c1b330270740070017e010170801b0ac0070000405cb606c270000e700163010070801b0f40070000405c200542b0005670000405c070800817c0070000405c2002c270001a70000405c071441b1780070000405c070801508c007
  | 7, 4, 3 => 0x405c07080ad0780070002f010175240706c2770012105c070814c2bc0070003b05c070a42006c0070000405c07080340200070000405c200541f0ac0070000205c070801b1c00070000405e2b0801b09c007000044603c0801b0005670000405c070822a06c007000048a407080271fc0070002f0101701c6006c2770001701c201f01509c0070006a0104105c0706c0070000405c07080080cc0070000405c0752c1509c0e7
  | 7, 4, 4 => 0x405c200541f0007b700000010170801517c0060002f010172d82006c2770000405c5c0801b1600070000405c0706e10000ba70100d01c200540b09c0080000405c20054278c80070000405c2006d8a0ac007000048c42006c278c00070000405c070801b8bc0070001701c208b827074007000044603c0810609c0070000401c1b09e2d0f40e70001701c208b0270740070000405c070801b17c187001140081701c2006c007
  | 7, 4, 5 => 0x405c2006c2b8e00070000405c070823709c0070000401c510801b0f40070000405cab01c20054007000048d8070801b09c0070000405c070813609c0070000401c200202703c0e70000405e350801b09c0070000405e340801b09c0070006a0101701c2006c8470010c010170800b09c0070001701c7106c27074007000044603c0801b07c0070000405c070823309c0070006a010d901c2006c0070000405c07080e31607b7
  | 7, 4, 6 => 0x405d5e0c01509c0070000405c0750c8b09c0070000405c070b81b0cc0070000405c070823e09c0070000405c070201e0000e70000405e3d0801b09c0070001701c2006c278f02570000405c271fc2b0000e70000405e3b01c1b09c0e70000405d1b080150005670000405c072f8270000e7000048e83c0801b09c0070000405c070801e0d40070000405c070801b8e400700000010070800809c0360000429c070801b000567
  | 7, 4, 7 => 0x405d1b0801507c00700017638070801b09c2570001701c1c0800809c0070000405c070801b9080070000429c070801b07c0070000405c209041509c0070000405c070824009c0070000405c20054270ac007000cd034070801b160007000000101401c080780060000405e3f0801b07c0070001701c290801b09c1870000205c0706c271780070002f0101701c1b1785670000405c0745c1b09c0070000405c071301e1fc007
  | 7, 4, 8 => 0x405c0709c7f000ba70002f01017080271fc2b70000401c2e020270f40070002f0101701c202f82770002f0101701c1b07c5e70000405c0706c27918007000048e8070800809c0070000405c070815d1cc0070000405c260801b1380070002f0101701c1b1600e70000405c2006c279140070012101007080c109c0070000401c1b0f4000385670000405c2005427002447001630101701c200540070000401c2006c2790c007
  | 7, 4, 9 => 0x405e4901c2006c0070000405c074102006c0070000405c07081c009c7b70000405c2002c270ac0070000405c07081e20200070000405c4c06c1e0ac0070001701c1b09d720740070000415407081e609c0070000403407080270d40070000401c1509c5e0f40070000405c070801b9200070000401c2006c2791c0070000405c07080372080070002f0101701c200201e70002f0101701c2006c707000044603c0801b09c007
  | 7, 4, 10 => 0x201c2006c270f40070002f010070801b0f45670001701c201f0270007b70024c010170801509c0070000405c2092c270ac0070000401cde06c27314007000044601701c1906c0070000401c209280809c0070012105c07080af000567000041041701c0809c0070000405c3c0801b048007000cd4b40d01c2006c0070000403407020270000e70012d05c070801b0740070000401c1b07c3d0000e70000405c07080271fc037
  | 7, 4, 11 => 0x12105c07080af07c0070000401c207000809c0f70000405c07144200540070000405c2006c274000070000405c07080d60005670000405c1b09c2b000ba70006a0101701c203940070000405d1b0801509c0070000405c20054270024e70000405c5c0801b3a40070002c0101701c4c06c0070001701c200dc080740070000429c070801b09c007000040501701c1e1fc0070005905cb60801b09c25700004934070800809c007
  | 7, 4, 12 => 0x405c07020581780070002f0100d01c200202770002f010070801b07c3d7000170801b0541f074007000049402006c270ac0070000405c2006c270ac0370024f05c070801b09c0070002f0101701c1b09c5e70000401c203b0580f40070000405c07080275040070011c0101701c1b09c0e7000070801b1f0c109c0070000405c070801b3800070016f0bc0401c20020277000900101701c271fc0070000405ddc0801b09c007
  | 7, 4, 13 => 0x401c1b09c3d0000e70000405c2033c270ac0070000405c07081066d40070000401c20304271fc0070000405c07064e306c0070000405c2035c270ac0070000405c07080279440070000405c07080d607c0070000405c074081b09c0070000401c200554209c007000040281701c1b0003e70000405c20270580ac0070000405c07528200200070000405d030801b4e41a70000405d5e0c0d709c0070000405c0708008048007
  | 7, 4, 14 => 0x1701c201fc1d0005670000405e5501c1b09c0070000405c0708008000bb70002f0101701c2006dd270000405c07054000385670000405e5401c2006c007000170982006c270740070000405cb60801b0780070000405c360801b1c00070000405c070801b94c0070000405c070807f0020d70000405c460801b124007000040501706c1e0ac0070000405c2e0a00809c0070000405c070801b09e5270101701c1b00025038568
  | 7, 4, 15 => 0x101701c1b07c000940e80000405e5a0801b09c0070000405c079641b09c00700258010170801509c0070005905c07080be09c2570000405c0706c0f0385670000405c070802795c00700004050170801507c0070000405c0708256020007000170a42006c270941a7000900101706c270ac0070000405c0706cf00000e70000405c07080190200070000005c070641b0740060007a0101701c1b0005670017e0101701c1b0000e7
  | 7, 5, 0 => 0x401c2006c8a0f40070001701c20188270740070001701c2007c7f0740070000405c070541f0000e70000405c070810906c0070000001017080150480060000405c07080083f40070000401c670801b4e40070000405c0709c3f1780070012105c07080af09c0070000405c070803706c0070000405c070801b0025e70002c0101405c0706c0070000405c070641b0001a70025d05c07080279700070000405c070802796c007
  | 7, 5, 1 => 0x405c07080d609c0070000405c071502006c0070000401c20020580f40070001701c2006c230740070000405c070801b6a80070000405c2006c2b0020d70000405c0706c1f03c0e70000405d160801b09c0070000405e600801b09c0070001701c2038c7c09c7b70002f010070801b09c3d70000405e5f0801509c0070000401c2006cd30f40070000437020020270ac007000040801b304270ac0070007a0101701c1b07c007
  | 7, 5, 2 => 0x1701e620801b09c2570000405c3606c271780070000405c5c080271fc0070005501c2006c270002570006a0101701c202080070002f0101701c2006cf070000405db80801f1fc0070006a0101740c2006c1a70000405c0780c0809c0070017e0bc0405c070801b7000170801b0ac1d0005670000405c070641b05400700004984070801b09c0070000205c070801509c0070002f0101701c20054567000040800809c2b0000f7
  | 7, 5, 3 => 0x405e670801b09c0070000405c070826609c0070001701c1c0801b1600070010c0101701c1906c0070006a0109601c2006c007000170801b07c2b0740070000405c079941b09c0070000405c07080110200070002f0101701c200541f70005905c0706c271782570006a0101701c7f1780070000405e640801b09c0070000405c200787f0ac0070001701d4b06c270740e70001701e6306c1e0740070000405c07080be078007
  | 7, 5, 4 => 0x405c20140270ac0070007a0101701c1b09c0070001701c2009c7f0740070002c0101701c201fc0070006a010171182006c0070000401c2009c3f0f40070000405c07054270000e70000405c070826909c0070006a05c07080080740070006a0101701c204180070000405c070814c0200070000405c0709c871780070000405c0743c2006c0070000405d030801b09c1870101701c1b09c000940e80000405c070826809c007
  | 7, 5, 5 => 0x405c07080ec0005670006a0101706c5e0ac0070006a01017080300540070002f0101701c271fc0e70007e01c2006c270000f70016f0123b01c2006c277000172ac070801b0740070000401c20020273140070000405c205a47f0ac0070000405c2038c270ac7b70000405c0706c2703c0e70000405c079ac1b09c0070006a0100719c2006c0070000405c070822a358007000cd03407080271fc0070000405c2006c279a8007
  | 7, 5, 6 => 0x405c8306c271780070000405c07080152280070000205c070801b09c0370000403407080080780070000405c070826e09c0070000405c20270279b40070010c258290801b09c0070000405c200441b09c007000175783006c270740070000405c0702c270000e70010c05c290801b000567000040d82006c270f4007000041041701c1b1600070000405c070800855c0070006a0101701c2006c7270000405c070826c09c007
  | 7, 5, 7 => 0xc90101401c0809c0070000405c07080ec07c0070000401c20020270008f70000405c07080279c0007000cd0342006c270ac0070005901c2006c270f42570006a010070807f0f4007000170801b09c2b0740070000405c5c0809e09c0070002c010170801b0ac0070000405c2006c1517c0070002f0101701c200542770000405c079bc1b09c0070000405c070801b0009a70000405c07081320005670000405c070801534c007
  | 7, 5, 8 => 0x405c0706c272b80e70002f0101706c270ac0e700272034070801b09c0070005905c070801b3c02570006a0101701c1906c007000140081701c1b0780070010c05c290801b07c0070000405c070801b09c7470000401c2006c0809c0370006a01017080150001a70000405c070641b0ac0070000405d100801b09c0070016305c070801b0740070000405c0709c7f9c40070000401c2009c870f40070003b0101701c0c06c007
  | 7, 5, 9 => 0x2f0101701c2002c2770000405c2006d1309c0070002f0101701c4c06c1e70000405c070641b0007b70000706c271783d0740070000405c0706c310002570000405c070801b9cc0070000405d030800809c1a7000041052d05c0706c0070000405c2006dc20ac0070000405c0706d6a1780070006a0101701d435f0007001440101740c2006c2770000405c0706d6917800700004154070801b0005670000405c070801f4c8007
  | 7, 5, 10 => 0x405c0733c270000e700004258070800809c0070000405c0735c270000e700004154070801b07c007000049dc070801b09c0070000405cac0801b09c007000049d8070801b09c0070000405c1b24c271780070000405c070801b9d40070006a0102006c2b0f40070006a0101701c5b06c0070000405c079d01b09c007000041ac0706c271780f70000405c20054270001870000405c0706c2700c0e7000040500706c08078007
  | 7, 5, 11 => 0x1701c510801b0740070010c1a80405c200540070000405c07080ec09c0070006a0101701cf806c0070002f0101701c1b09cba70101701c1b09c250680e80000405c071941b09c0e7000170702006c270001a70000405c2006dc80ac0070002f011a205c0706c277000040808306c270f40070000405e7901c1906c0070000405c0725c271780070000405c070805f1fc007000000101701c1b0004060000405c079e01b09c007
  | 7, 5, 12 => 0x4080ec09c2b0f40070000405c0706c27000a470000405c070804f09c0070000405c070801b0605670000405c07080274c80070000405c360801509c0070000405c070827a09c0070000401c202740809c0070000405d1b01c1906c0070000401c670800809c0070010c05c290801b09c0070001701c2006c1d000897000044603c0801b6d40070006a0110d01c2006c0070000405c460800809c0070012129c07080af09c007
  | 7, 5, 13 => 0x401c2009c350000f70000405c2006c5f0ac007000049f4070801b09c0070005905c070801509c2570002f0101701c2033c2770000437007020270000e70000405c0706c279f00070000401c1b304270000e70002f0101701c2035c2770000405c070827b1fc0070000405c0809c5e0ac0070000401c2006d6a0f40070000437007080270d40070000401c2006d690f400700004258070801b09c187000045e4170808306c007
  | 7, 5, 14 => 0x6a0101701e7f06c0070001701c1b0740003856700004154070801b09c0070000405c070801b07c1870000405c07270271780070000401c0809c0003c0e7000040503c0801b07c0070000405c1c0801b09c1a70000405e7e0801b09c007000040801b24c270f40070000405c07180ad09c0070000405c070b81b0005670002f6ac0405c070801b70000405c2009c3f4c80070000405c0706c0003a0d70002f0101405c0706c1e7
  | 7, 5, 15 => 0x405c070787f0000e7000000104101c0809c0060000405007080080005670000405c070828209c00700004050073501b09c0070000405c07354270000e70000401c2025c270f40070001701c2e0202707400700144010170801509c0070000405c070800859c0070010c05c1c0801b09c007000900bc0405c0706c2770000405c070808b1c00070002f0101701e810801b70000405d1e01c2006c00700004a002006c270f4007
  | 7, 6, 0 => 0x6a01017080150ac0070002f010070801b3042770001701c4c06c27a1c00700004a18070801b09c0070001701c2006c1da140070001701c1b07c1d0000e70002f0101701c2006de070000405c070800809c0070000401c2006d750f400700004a10070800809c007000c91a81701c4c06c0070000405c070640809c0070000405c070b81b07c00700283034070801b09c0070028305c07080af09c0070001701c1509c5e074007
  | 7, 6, 1 => 0x171f80706c271780070000401c1b0f4000383e70000405c07140270000e7000040800809c2b0f40070000405c0716c0809c0070002f05c070801b0745670002f010070800809c0f700004050070800807c0070000405c070828a06c00700004a24070801b09c0070002f0101701c2006e0d70001701c1c080271fc0070000401c610801b09c0070000201c3c0801b09c00700004a20070801b09c0070002f010dc01c20020277
  | 7, 6, 2 => 0x405c0706c27a340070000401c20270270f40070000405c07080356e80070002f0101701c200787f70000405c0722c271780070000405c1b0782b0000e70000405c070801b09c1870000401c2006c27a300070000405c074902006c0070000405c360801b09c0370000405c0738c270387b70000401c20a2c1b09c0070006a011180f02006c0070000405c5c06c270000e7000040501701c1b04800700000010170800b07c006
  | 7, 6, 3 => 0x2c0101701c1b0000e7000070801509c3d074007000040501701c1906c0070000405c070b81b09c007000041041701c271fc007000170702006c270ac0070000405c07080155a800700004050170d81b078007000041a4070800b09c0070000405c07080155a40070000405c070800b0780070000405c0706c1009c0070000401c201a0270f40070002f05c070801b07c1d70000405c07a381b09c0070000405c073e00809c007
  | 7, 6, 4 => 0x12e0bc0405c070801b70000405c0706c1e000ba70002f010170801b0782b70010c010170801509c1870000405d030801b1601a70101701c1b09c250387b800004050070800809c0070000405c1b5a42b0000e70002f010171702006c2770006a0101746c200540070000405c2024c1509c0070006a010a701c2006c007000cd0340706c270000e7000041ac070801509c0f70002f0101701c201402770001701c1b09c1d0000e7
  | 7, 6, 5 => 0x401c2022c270f400700004258070801b1600070000405c07528201fc0070007a5f82f0101701c1b7000041041706c270ac0070000405c071607f1780070000405c07080155d40070000405c070801b0780370000405c070829109c0070001701c202bc27000ae70000405c07020da09c0070028305c070829009c0070000405c0708027a3c0070007e01c2006c270f40070002f1a80405c0706c5e70007a0bc0401c1b09c3d7
  | 7, 6, 6 => 0x405c0708027a4c0070101701c1b000250383e80000405c07080d7078007000170982006c2700025700004034070800b09c0070002f3340d01c2006c2770000405c07081061600070002f05c070801b09c1d70006a0100706c3d0000e70000405c200dc1106c0070002f0b00405c070801b70001701c2006cd30740070000405c070b8080cc0070001701c2006c8a0740070000405c070801b09e9270012905c070801b09c257
  | 7, 6, 7 => 0x405c070822c09c0070001701c2006c27a540070000405c0706c0f0383e7000000081701c1b0780060000405c07080191fc0070000401c670801b1600070000405c070807f000bb70001701c2006c7c3f40070000405c07054000383e70000405c2006e940ac0070000405c072b4271780070002f010170801b5a42b70000405c460801b1600070000405c07080cf0780070001701c2002058074007000c905c071300809c007
  | 7, 6, 8 => 0x48c42006c1f0f4007000a90101701c2006c0070000405c07081f809c0070002f1a80401c2006c3d70000405c2005427a600070000401cec09c3d0000e70000405e970801b09c0070000405c0709c351780070000405c2006e960ac0070000405c07080fd1fc0070000405d4a0801b0ac007000044603c0800809c0070000405c070822e09c0070000405c1b1605e0ac007001211a81701c202bc0070001701c2018827000257
  | 7, 6, 9 => 0x405c0708027a680070000401c200201e0000f7000041ac07080cf09c0f70000405c2006c2b000bb70000401c2009c3521c00700129010170801509c0070001701c2009c3f0740070000405c07080086840070000401c201607f0f40070000405c0708015a640070000405c9c09c2b0000e70006a0101701c203580070000405cb30815d06c0070000437007080080780070000401c2006cc10780070000405c260801b09c257
  | 7, 6, 10 => 0x405c0706c27a7c007000170d82006c270740070029e05c070801b09c0070000405c2024c270007b70000405c2006cfd0ac007000171f8070801509c0070000405c0706e9d1780070007a0bc0405c070542770000405c070829c09c0070000401c202b4270f40070000429c070800809c0070000405c20054580001a70000405c200641b0ac007000170140706c270000e70001701c200201d5dc0070001701c2006c1d0029b7
  | 7, 6, 11 => 0x405c260801b000567000040801b3049309c0070000405c074080809c0070000401c2009c350f40070007a1a80405c0706c0070002f0101701c2006c5f70006a05c070807f0740070006a0101701c150000e7000040801b1602b0f40070000405c07a802006c0070002f010170809c09c2b70000405c070814c1fc007000000101701c0c06c0060002f0101701c0809c5e71a80405c0706c000940e80002f01007080ec09c3d7
  | 7, 6, 12 => 0x405c07081571fc0070000405c070801b002a37000044b41701c2006c0070010c010170801516000700004a883c0801b09c007000044b0070801b09c0070000405c07080e30787b70000405cb6080be09c0070000405c5c0801b0780070000405c07080fb09c7b70000405c0706c27a840070000405cb306c271780070000401c0809c3d0000e70000405c0750c1b09c0370001701c2009c870740070006a0101701c1b03c0e7
  | 7, 6, 13 => 0x1701c1c06c270000e700004050171181b09c00700004a941701c2006c0070000405c07080370200070000405d880801507c007002a40101701c1906c0070000405c3c0801b6d40070006a05c2006c2b0740070002f1a80405c070801570000401c20020277b8007000044d01701c2006c0070000419c2006c270001a70000405c07080620005670000405c205301b0ac0070000405c510801509c0070000405c260801b07c007
  | 7, 6, 14 => 0x2f0101701c1b0780e70017e0bc0405c070800870000405c07082a709c00700004050170c01509c0070000405c2083c270ac007000041ac5c0801b09c0f7000041040706c0809c0070000405c070806207c007000170808306c270740070000405c07082a609c0070006a0101701c2006c7470002f010070800809c3d7000cd034070801b078007000cd010170801507c007000410081701c1b09c0070016305c070801b000257
  | 7, 6, 15 => 0x1017034070801b000bb80000405c07080086d40070000405c07080081240070000401c2006eaa0f4007002a90101701c2006c0070000405c07082a809c007000171f807080cf09c0070000405d03080271fc1a7000042cc2006c270f400705c0d01c2006c00094568000045141701c2006c0070000405cb606c271780070001701c2006c7c0005670000405c070808b09c0370000405c2038c9309c7b70000405c2006d570ac007
  | 7, 7, 0 => 0x101701c0809c000940e80000405c070b83706c0070000405c07080080003e7000040501701c8b0780070006a0101401cde06c0070000405c20054580ac0070010c010670801b09c0070000405c260801b09c0070006a010172b02006c0070000405c2006e160ac0070001701c2006d6a0740070000405c460801baac0070002f05c070702006c277000170a42006c270001870000402807020270000e70001701c2006d69074007
  | 7, 7, 1 => 0x401c6006c270f40070000405c0706d581780070000405c070802106c0070006a0101701c203b0007000000b01701c4c06c0060000405c07080084e40070000401c1b55c5e0f4007000170801b24c27074007000040f02006c27abc007002ae0101701c2006cbb70001701c2006c27ab6ac70000405c2006c0b07c0070006b01c2006c270740f70001701c2006c7c07c007000000101701c1906c0060000425807080271fc007
  | 7, 7, 2 => 0x405c070806209c0070000401c67080271fc0070000405eb201c2006c0070000405c20208270ac0070000405c2006c93ac40070000405c070202703c0e70001701c2025c270740070000405007080370200070000405c079ac0809c0070010c1a8170a42006c007000044603c0801b1600070000405c070801b8400070000405c07082b009c0070000405c46080271fc0070007a0bc0405c0706de070007a0101701c0809c007
  | 7, 7, 3 => 0x405c07082b609c0070000405c070201e178007000042582006c270ac0070000405c070801bad4007010172d82006c000945680000405c271fc5e0ac007000042d82006c270f40070000405c070801bad00070000405c072f8271780070000401c203b01e0f40070000405c07082b309c0070000405c290801b09c1870001701c2006d750740070002f0104105c0706c277000043bc070800809c0070006a0101701c204c8007
  | 7, 7, 4 => 0x405c070815a09c0070000405d430801507c0070001701c2006c7c09c0070000405d1b080151600070001701c1b074000383e70000405c0706c002ec0e70000405cb60801b3c00070000429c070801b160007000170800809c2b0740070000405c0798c1b0780070006a0105501c2006c0070000405c07080080009a70000405c20418270ac0070000405c200440809c0070000405c202701e0ac0070000405c2006eb709c007
  | 7, 7, 5 => 0x6a0101701c200200070000405c07064271fc0070002f0101701d4a0801b7000c90081701c1b09c0070000405dd701c1906c0070002f0101701c1b1605e70006a0101701c190200070000405c070809109c0070000405cb30801509c0070000401c1b1783d0005670001701c20270270740070000405c07082b909c0070001701c20ae01b09c0070000419c2006c270ac0070000405c070807f59c0070000405c070808c09c007
  | 7, 7, 6 => 0x101701c202f8000945680000401c202f8270f40070000401c1b07c5e0f40070000405c070801b4e80070000405cab01c2006c0070000401c1b1603d0000e70000405d030801b06889700004ae8070800809c0070000405c3c0800807c007000171f85c0801b09c00700128010170801507c0070000405c07080272540070000405c070809409c0070100d01c2006c0b09c0080000405c20271690ac0070000405c07080271fc007
  | 7, 7, 7 => 0x17034071301b0780070000405c2006c2b59c00700004050073780809c0070000405c07080f209c0070000405ebc0801509c0070000401c200201e0f40070002f0101701c200641b70000405c2006c27aee4470000401da70800809c0070000405c07055571780070000401c2006c700f400700004080271fc2b0f40070000405c0716c271fc0070000403407020271780070002f010177d4070801b70002f0101701c2006cbb7
  | 7, 7, 8 => 0x12105c07080af1600070000405d435f0270ac0070000405ec00801b09c0070000405c2006c270ac0070000405c073e0271fc0070002f0101701c2006cfd70000401c1b09ebf0f40070000405c1906c270ac0070000405c070801b09ebe70000405c07080be3c00070007a0bc1701c1b09c1d70006a0101701c2006c1870000405c20054276000070000401c2002c270000f70000405c07082bd09c0070000405c071801509c007
  | 7, 7, 9 => 0x405c0706c2715c0e7000041041701c1b1200070000405c07080d61600070000405ec20801b09c0070000405c5b06c270ac0070006a05c0706c1d0000e70001701c1c0801b0780070002f010070801b1603d70000405cb60801509c007002c105c070801b09c0070000405c075301b0000e70001701c2022c270740070001701c200549909c0070006a0101701c2e06c0070010c05c290800809c0070003b010170f02006c007
  | 7, 7, 10 => 0x3b0101701c20020007002c505c070801b09c0070017e0101701c1b1780070000405c0706c278b40e70000405c070545e0005670000405cf806c270ac00700004154070800809c0070000405e35080271fc0070010c05c290801b09c1870025801017b102006c2770000405c070809e09c0070000405c070b8080005670000401c1b09c5e0f40070000405c07080084fc0070006a0101401c200200070000405ec301c2006c007
  | 7, 7, 11 => 0x405c070b80807c0070000405c070801b89000700283034070800809c0070006a0101701c1b3300070002f1a81701c2006c1d7000041041701c1b0780070000405c3c0801b09c1870000405c0706c5e0017f7000040f02006c27000d070002f0101701c205301b70000405c0706cf01780070002f010170801507c0070000405c0706c1e0000370000405c07082391fc0070001701c2006c2711c0070000401c2033c270000f7
  | 7, 7, 12 => 0x405c0706c5803c0e70000405c071941b0780070000405c07080151c00070001701c1b09c1db18007000040503c0c01b09c0070000405c070541f1780070007a0101701c1b1600070000401c0809c5e60c0070000205c070801b0005670000405c071442006c0070001701c201607f074007000c905c07130271fc0070000405c07054580000e70000401c2006dd20f40070000405c071441906c0070000405c2005400068897
  | 7, 7, 13 => 0x2f0101701c208542770001701c2006eca0740070000405c070800809c1870100d01c1b09c0003c0e8000044603c080271fc007000000ec0405c200540060000205c070801b07c0070000405c07208270000e70000405d0306c270680e70000401c2006d4209c00700017b24070801b09c0070002f0101701c2006d5770001701c202b427074007002c80101701c1906c0070001701c1c0809709c0070000405c070801bb1c007
  | 7, 7, 14 => 0x405c07081a11fc007002ce010170801509c0070000401c2006cf00f4007000042580706c270000e70000405c070400809c007002170101701c201cc007000170801b1602b0740070017e010070801b0f4007000c905c4c06c270ac0070002f0101701c200545870000405c2005427b340070000401c200543d0005670000405c07082cc09c0070000405c0702027a340070006a0101701c7106c0070000405ecb0801b09c007
  | 7, 7, 15 => 0x405c4606c270000e70007a0101701c1b09c0e70000405c07054271780070000405c070801bb480070001701c2006c27b440070001701c0809c1d0000e70001701c201fc1d5dc0070000405c07418270000e70000405c070b80809c0070000401c2002027b400070012905c290801b09c0070001701c2009c35074007001fe0101701c1906c00700004050070c00809c0070101703420054270001a80000405c3006c27b3c007
  | 7, 8, 0 => 0x405c070801b1c0037000041702006c270000f70000205c070801b09c0070002f0101701c271fc5e700017b5c070801b09c0070001701ed60801b09c0070000405c070801bb5400700000010170801509c1860000405c20b501509c0070000405c070801bb4c0070006a5001701c2006c007000cd0101701c1906c0070000401c6706c270000e70002f0101701c202082770000429c07080271fc0070000401c200541f0f4007
  | 7, 8, 1 => 0x2dc010170801509c0070000005c1c0801b09c1a60006a0101701c1ba840070000405c070819309c0070000405c07020cc09c0070002f05c070800809c1d70000405c200dc110200070001701c2006edb074007000170801b0ac1d5dc0070000405c0702c271780070002f0101701c204182770000405c07080157480070001701c20b6827b640070000405c070801bb600070000405c2006da10ac0070002f0109601c2006c277
  | 7, 8, 2 => 0x172cc2006c270740070000405c07080ad17c0070000401c67082dd09c0070010c05c290801b1600070000405c1b880270000e70000405c1509c000680e70000405c070801b65c0070000405c070817a0540070002f0100719c2006c2770000405c0706d670000e70000429c2006c270ac0070000405c07080ec1600070006a0101701c1b5c8007000040501701c1b1240070000401c271fc3d0000e70002f010171182006c277
  | 7, 8, 3 => 0x405c0706c271780370000405c07080153c00070000405c070803f00056700004b78070800809c0070017e0101701c200540070000405c07080371fc0070101701c2006c2503c5680000405c2006c933f40070002f0101706c271782b70002f010170803005427700004050070b80809c0070000405c07080584c80070101701c20054000945680000401c20054270f400700004154071c41b09c0070006a0101714420054007
  | 7, 8, 4 => 0x405c0733c271780070000401c4c06c1e0f40070001701c6006c270740070000405c0735c271780070000405c070801bb7c0070002f0101701c2006d67700004154070801b1600070004b0101701c2006c2770001701c1b55c5e0740070000405d0101c2006c0070000405c070817a02c0070000405c070801b6780070002f01007080271fc3d700000010070202703c0e60000405c071c40809c0070000406c270ac3d0000e7
  | 7, 8, 5 => 0x405c070801b09d4870002f0101701d435f02770010c01017054270000e70002f0101701c2006c2770000405c07b8c1b09c0070000405c360801b000567002e205c070801b09c0070002f0101701c1906c2770000405c070801f0fc0070000d01c2006c270005770000405c070801bb840070017e0bc0405c070807f70000405c070801b09ee0700000010170801106c0060000401c2002c270f40070002f010170801509c1a7
  | 7, 8, 6 => 0x590101701c2006cbb70000405c07080870005670000401c1b09c3d000ba70002f0102006c270ac3d70002f0101701c5b06c27700004b90070801b09c0070005905c070801b094567000172d82006c270740070006a010170982006c0070000405c0750c1906c0070012105c202bc270ac0070000405c200dc1b0ac0070000405c07082dd09c0070000405c7d0801b09c0070000405c07081b51fc0070000405c07080491fc007
  | 7, 8, 7 => 0x6a0101701c201880070000405c0706c5e0020d700004028070801b09c0f70000405c201801509c0070000401c2006c270f40370000405c070801bb980070007a0101701c271fc0070017e0bc0405c2006c2b70000437007020271780070000401c1b304271780070000405c070805206c0070000405c07082e506c0070000405c20358270ac007002ae0101701c1906c0070000405c07081391fc0070000405c360801b07c007
  | 7, 8, 8 => 0x405c070801f21c0070000405c2006db50ac0070000401c2035c270f40070000405c07020275c80070000405c2006c490ac0070001701c1b1781d000567000000101701c1b0c40060000405c203ec1507c0070000405d030801b0781a70002f4300405c200542770000405c070801b09ee770000401c0809c5e0000f70002f0101701cf806c2770000405c0709c7f03c0e70005905c070801b07c2570000405c070801b160187
  | 7, 8, 9 => 0x1701c1b1601d0000e700004258070801b0780070000405c07080085dc0070000405c070787f1780070000405c070b81b1600070000405eec01c2006c0070000405c07080e309cae70000405c2006c27bac007000040500706c1e0f4007000040281701c1b0780070000405c07082ea09c0070000405c07080270fc007000044b41701c200200070000401c2033c270f40070000405ee90801509c00700004ba0070801b09c007
  | 7, 8, 10 => 0x405c070801b09eed70000405c7501c1906c0070007a0101706c270ac0070006a05c070801b1f00070001701c2006c7007400700017080271fc2b0740070000405c07081060780070001701c202f8270740070000405c1509c2b0000e70001701c1b07c5e0740070006a0101701d4b06c0e7000900100706c270f4007000048681701c2006c0070011c0106b01c2006c2770000405c260804f09c0070000405c2006d390ac007
  | 7, 8, 11 => 0x41d4070800809c0070000405c200201507c0070006a0101701c191fc0070001701c202f8af09c0070000405c07140271780070000401c670801b0780070000405ee90800b09c0070000405c1b09c2bbc00070000405c07130150780070000405c360801b09c0070000405c1b09c2b03c0e70000401eef06c270f40070000405c460801b0780070000405007080081600070000405c07082ee09c0070001701c200201e074007
  | 7, 8, 12 => 0x100d0f02006c270001a80000405c1b0785e0ac0070000405e620801b09c1a70000405c0706c6417800700004008070800809c0070002f0101701c208f82770000405c20054274c80070000401c2006c3d0020d70005905c070801b09c25700059010170801507c0070000405c0738c271787b70006a0101701c201fc007002f1034070801b09c007000044603c06c270000e70000405c5c06c2717800700004154260801b09c007
  | 7, 8, 13 => 0x405c0705427000ba70002f010170801509c2b70000405e6f06c270ac007000041ac070801b03c5670000405d030809709c1a7002f40101701c2006c007002a90101701c200200070000005c260801b09c2560002f05c070801b1601d700004bcc3c0801b09c0070002f3241701c4c06c2770000405c070802721c007000070801b0f41d0005670000405c2006c27bc80070000405c3c0801f1fc0070000405d880c01509c007
  | 7, 8, 14 => 0x1701c1b09c5e0740070000405c070801509c0370002c0101701c1b1780070000405c200200b07c007000000101701c190200060000405c070b8370200070000405c880801b09c0070000405007378271fc00700004154070806209c0070000401c200787f0f40070001701c1b075770000e70002f0101701c1906c0070006a0101701c203c80070000405c260800809c0070000405c2006c930005670000405c0708027bd4007
  | 7, 8, 15 => 0x405c1b5a45e0ac007000041ac070801b07c0f70006a010170801b0ac0070002f011180f02006c2770000405c200541e0001a70000405c0706c27bd80e70000405c07080210200070000d01c20020270740070000405d1b054270000e70006a010170641b0ac0070003b010170801b054007000070801b07c3d074007000cd0340706c271780070000429c0706c270000e70000405c07080970005670006a010175783006c007
  | 7, 9, 0 => 0x1701c2006dd20740070010c05cab0a42006c0070000401c2038c270f47b70000405c070800808c007000041702006c270f40070000401c670809709c0070000405c070809707c007000172d8290801b09c0070002f0101701c2006da170000405ef70801b09c0070000401c20140270f4007000040501701c150780070010c05c29080271fc0070100d01c20020270001a80000405c2006c9307c0070000405db20801b09c1a7
  | 7, 9, 1 => 0x405c0706c2723c0e70000405c070813f1fc0070000401c2006efe0f40070006a0100706c5e0f40070000405c20022b709c0070000405c070801b09efd70000405efc0801509c00700004050de06c270ac007000040801b0782b0f4007000900101701c1509c0070000405c200202b0005670002f05c070801b07577700004bec070800809c0070000405c070801bbe80070000405c07082f909c0070000405c0708027be0007
  | 7, 9, 2 => 0x405c070801bc040070000405c2006c1509c1870000405c070801b5a40070000405c070809c0005670000415407080271fc0070000405c0752c0809c0e70000405c203b0270ac0070002f0101746c200542770000405c2006c1f5380070000405d1b0801534c0070000405c070801bc00007000900101701c1b09c0f73000405c070800b09c0080002f010a701c2006c2770000405c07bfc1b09c0070100d01c200201509c008
  | 7, 9, 3 => 0x1701e6306c27c0c0070001701c20a281b1f0007000041ac070801b09c0f70000405c2009d320ac007000172d81c0801b09c0070000405c209e8270ac00700302034070801b09c0070000405c07080150020d7000070801b09c3d0740070002c010070801b0f40070000405c200201f0ac0070003b0101701c201fc0070010c0101708015078007010070800809c000940f80000401c203041509c0070001701c201f00809c007
  | 7, 9, 4 => 0x405c2006d3f0ac0070000401cec09c5e0f40070002f0100706c270f40e70000405c07083071fc0070100d01c200200b09c0080001701c2006cf00740070000405c070809c07c0070000405e800801b09c0070017e05c070801b0740070001701c202bc27c18007003050101701c20c102770012105c072bc270000e70001701c200541d0005670000405c2006c9309c007000040801b5a42b0f40070000405c070dc1b0000e7
  | 7, 9, 5 => 0x2580bc0405c200542770003b010170801b0ac0070000401c2006c27c20007000040501701c1b078037000171f8070801b0005670001701c200541f0740070007a0bc0405c0706c5670017e0bc0405c0706c0e7000041542006c270ac0070000405c9c09c5e0ac0070000405c07358270000e70000405c203ec1509c1a70000405cab01c20020007000041ac0716c1b09c0f70000405d1606c270000e70000405c070809709c007
  | 7, 9, 6 => 0x170a42006c27b340070000405c5c0801509c00700004c30170801509c0070000405c20020270ac0070000405c072741b09c0e7001fc0101701c2006c0070000405c07c2c0809c0070000405c070801bc280070002f4841701c202bc2770002f0101701c200dc1b70000405c070808b0005670000405d5e0c00809c0070000405c070801b0607970000405c2006c27c240070000405c07080271fc1870000401c200e427000257
  | 7, 9, 7 => 0x1701c271fc1d0000e70006a0101701c151780070000401c2006c27c380f70000405c070809c09c0070000405c070801bc340070000405c079a4270000e70002f0101701c20358277001630101701c200200070000405c070b8271fc0070000405c200541e0ac0070006a0101701c2e020007000171f8070801b07c0070000405c073e09709c0070000405c07020277b40070000401c1b0202703c0e70007a0bc0405c0706c1f7
  | 7, 9, 8 => 0x1701c20054270740070002c0101701c20054007000040809c09c2b0f4007000044603c0801b0780070002f0101701c2006db570000405c0708027c440070000405c2006c270ac1870000401c0809c5e0f40070002f0101701c2006c4970000405c0706c27c400e70000405c070806809c0070000405c510f02006c007000cd01c2006c27b400070000405c261c41b09c0070000405c070808b07c0070030f05c07080af09c007
  | 7, 9, 9 => 0x41a4170801507c0070002f0101701c2006d3970000405c2e06c270ac0070000401c1b09c3dc500070000405c260801b1600070000405c071c46209c0070000405c20055690ac0070002f0101701e6506c2770000005c290801b09c186000042881701c1b09c0070006a0081701c2006c007000cd034070801509c0070000401c2006c5f0f40070000405c0708027c4c0070001701c1b1f0cc09c0070000405f120801509c007
  | 7, 9, 10 => 0x429c070801b0780070000405c2006c27c5c0070000405c070831609c0070000405c070820a06c00700014008073781b09c0070000405c0714420020007000171f8070801b09c0070001701c1c06c271780070007a0bc0405c0706c2770000405c07330271fc0070002f05c07080271fc1d70001706c270ac1d0000e70002f0101701c1509c0e70000401c202f83909c0070000405c070bb1509c0070000401c20304270007b7
  | 7, 9, 11 => 0x6a0101701c1b0000e70000405c20c681509c0070006a01007080150f40070000405c07080621600070000405c070808b09c007003190101701c2006c2770000405c200541f000fa70000401c2006c27c600070000405d1b080150780070000425807080ad09c007010170340706c27000a480000405020020270ac0070001701c2002c270740070000405d9b0c01b09c0070001701c4c06c1e0740070000405c07080ad000567
  | 7, 9, 12 => 0x405c1b330270ac0070001701c1b09c1d000ba70000401c2006c27c780070002f05c2006c270ac1d70000401c203b00809c0070000405c0708027c740070000405c07080350005670000405c5c080cf09c0070031c05c070801b09c0070000405c07080ad07c0070001701c2006f1b0740070000405c3c06c1f0000e7002a40107501c2006c0070002f0101701c1b0785e70000405c20a44270ac007000171f80716c1b09c007
  | 7, 9, 13 => 0x2f1a80405c070641b70000001017080150008960001701c2006c270740370000405cb30811d09c007000000101714420054006000041040d01c0809c0070001701c2006c7c1600070000405c0d0801507c0070000405f220801b09c0070000401c1b0783d0000e70001701c2006c1dc84007002dc05c2006c27c800070000405c07020000385670000405c0708027c7c0070000405c071c4271fc0070000401c3c0801b09c037
  | 7, 9, 14 => 0x10c05c2906c270000e70000405c070801517c0070000405c2006c27c940070000405c2006c27c900070000405c070832309c0070006a010171f42006c0070001701c2035c270740070000405e310801b07c0070000429c07080af09c007000070702006c270f40070000205c070c01b09c00700004050070f01b0780070000405c070801f0d40070002f1a80405c070801b7000048601701c2006c0070000405c073b0270000e7
  | 7, 9, 15 => 0x205c070800809c0070002f0101701c200205670000405f270801b09c0070000405c7106c270ac0070000405c070832609c0070000401c2038cc109c7b70012105c07080af0780070000405c0709d320000e700121010170801507c0070000405cb60808e09c0070001405c0706c1e0740070001701ce20801b09c0070000405c076081b59c0070000405c070201f0000e70001701c2033c270740070002f010170f02006c1f7
  | 7, 10, 0 => 0x405c0709d721fc0070000405c0706c5e000bb70000405f290801b09c007000041040706c270f4007000041540706c270000e70002f0101701c203b02770000405c07080d6078007000590101701c1906c0070000405c07080ad09c0070000405cb30808209c0070009005c0706c270740070002f0101401cde06c2770000405c070641b0200070000405c070832809c0070000405c076081b09c0070002f010070801b0783d7
  | 7, 10, 1 => 0x405c07080270d400700004cac070800809c0070002f0101701c2009d3270001701c2006c1d0020d700000010170541f0000e6000044b41701c201fc0070000405c070801b001eb70006a0101701c200fc007000170801509c1d6c00070001701c2006c2739c0070002f0101701c200201f7000dc01c20020270740070002f430170a42006c2770003b0101701c1b0000e7000070801b304270740070000401c20020270032a7
  | 7, 10, 2 => 0x4cc01701c2006c27700004154070801b2280070001701c200787f0740070000405c0708027cbf2e70000405c070541e0000e70002f0101701c2006d3f70000405c072482006c0070001701c2006da809c0070101701c1b078000940e80000405c07020270000e70000405c070807f5dc0070000405c260806209c0070000405c0706c1ecb40070012105c0708027cb00070000405c070801b1bc007000070800809c1d0000f7
  | 7, 10, 3 => 0x403407080d609c0070002f0ec0405c070801b70000405c070810a09c00700017cc42006c276c00070000405c1b09d720ac007000173ac070702006c00700004288a701c1b09c0070000405c0706c1e03c0e70000401d4a0801b0f40070000405c07081f209c0070000401c1b1605e0f40070002f0105501c2006c27700004258071801b09c0070000405c070801b654bb70006a010170d82006c0070007a0101701c1b078007
  | 7, 10, 4 => 0x405c2006f330ac0070000405c070801b0010e70000405c070801bcc80070000405c0706c270600e700004c303c0801b09c00700000010170801102000600014008070800809c007000000bc0405c200541f6000000101701c1b0780360006a1641701c2006c257000044b4170801b0ac0070001701c1c0801509c0070000405c200541f1fc0070000405c070801ba74007000040501701c1b08c0070006a0107501c20020007
  | 7, 10, 5 => 0x405c070801bcd40070000405c200dc080ac0070001701c2038c270747b70000401c200641b0f4007000171702006c270740070001701c2006c27cd000700004050363781b09c0070000401c2006c3d000bb70002f0101701c200202770000405c070800834c0070001701c20140270740070000405c2006c2b5dc0070006a0101701c2021c0070000405c07080082280070012105c070807c09c0070000405cb60801b000567
  | 7, 10, 6 => 0x339ce01701c2006c2770000405c070801baa80070000405c2006c1f9b40070000d01c2006c27cdc0070000405007080270d40070000405cb60801b07c0070000401c2006cfd0f4007000000101701c191fc0060006a05c0706c5e0740070000d01c20020270002570000405c070801bcd80070006a010172202006c0070000405c075301b1780070000405c26080271fc007000170801b0782b0740070002f0101701c200541e7
  | 7, 10, 7 => 0x2f0101701c2e06c2770000405c07080231fc007000170801b5a42b074007002280101701c1b09c00700000010170801534c0060000405c070801b09cb570006a010170808306c0070000405c070833a09c0070000401c2006c278b5cb70002c05c070801b074007001bc01c2002027074007000040340706c2703c0e70000405c070815d2080070000405c07080974e40070000405007020270000e7000041041701c1509c007
  | 7, 10, 8 => 0x10170641b0ac0060000405c070b8081600070002f05c0706c270740e70000405c201fc2b0005670000405c07080be0005670000401c20818270f40070000401c2002027cf00070000405c2006c27cec007
  | 8, 0, 0 => 0x405c070801b09c002ee00001017cf8070801b09c0080000405c070801b09df90020000106b05c070801b000568001210101701c2006c580020000101701c2006e9009c0080000405d0301c20020270020000101701c20b681b09c0080000401c2006f3d09c3d0020000000405cb60801b09c0070006a0101701c2006c0003e0000101701c2006c27ab40080001701c2006c1509c1d0020001a8043701701c2006c0080000405c0d01c2006c58002000010170801b09c5e0ac008
  | 8, 0, 1 => 0x101701c200201e001c000101701c2006f4009c0080000001017080271fc2b001c000bc0405c070801b078008000000101701c202f827001c000101701d4b0801b000568000000101701c1b07c5e001c000000405c0706c580000e70000405c070a42006c270020000106b05c070801b07c0080000405c070801b22c270020000000405c0706c5e000567000040501701c20054270020000112d05c0d01c2006c0080010c05c070801b09c1d0020000101701f3f06c270000e8
  | 8, 0, 2 => 0x41ac1701c2006c270020000002f0101701c2006c58700000010070801b0f400159c000101701c2006c581fc0080000405c070814c06c2700200001017578070801b0005680001701c2006c270ac1d0020000101701dd00801b09c0080000405c070822306c270020000101701d4b0801b07c0080000405c070801b09f200020001a80405c070801b1cc0080000405c070702006c270020000101701c2006c27b640080000405db801c2009c7f002000a0c0405c070800809c008
  | 8, 0, 3 => 0x10070801b07c3d001c004300405c070801b17c0080000405d5e01c2006c1f00200001017d08070801b09c008000000101701c1b09c5e001c000106b05c0716c1b09c0080000405c070801b2b42700200005c070801b09c1d0007b8000040501701c2006c2700e0000101701c20020270000f80000401c2006c270f5ee0020000101701c3c0801b0005680006a05c070801b09c1d002000010dc05c070800809c0080000405c070801b3042700200001007d042006c270f4008
  | 8, 0, 4 => 0x405c07d0c2006c27002000c140405c070801b09c0080000405c070801b49c270020004301701c290801b09c0080000405c070801b09f0e00200005d1b01c2006c27074008000590101701c1b09c0003a00085c0405c070801b09c0080000405c0706c0809c0003a0000101701c2006f0409c0080000405c0752c2006c270020000101701c2006c270d40080000405c070815d09c7f0020000101701c2006d7009c0080000405c070f02006c1f00200000004034070800809c007
  | 8, 0, 5 => 0x590101701c2006c8a0020000bc0405c070801b0202780000405c0706d9509d720020000017e0101701c2006c0070000405c07d0420054270020000101775c0706c27178008000000101701c2005400159c000101703407080271fc0080000405c070f02006c270020000101740c070801b1600080000405c070801b0002515a0000000401c2006c270f400700004d101701c2006c270020000101701c2009f2f1fc0080000405d5e01c2006c27002000010170815d06c270ac008
  | 8, 0, 6 => 0x405c070801b09c0015e0000101701c2006f4609c0080006a0101701c2006c3d002000010170342006c270ac0080002f0101701c2006c2717a0000101701c2006c27001e58000000101701c200541f001c004840405c07080271fc0080000405c070801b09e870020000101701c2006c1f000258000c91a80405c070801b00200005c070804c06c270740080002f1640405c070801b09e00033417034070801b09c0080000405c070801b09f450020000000405c070801b3c0007
  | 8, 0, 7 => 0x101701c2005427001c00010177d0070801b09c0080000405c070801b09c00d1e0001a80405c070801b0740080001405c070801b09c1d0020000101701c2006c270002580000401da70801b09c3d0020000101701c2006c2759c00800004050070f02006c270020000101701d810801b09c0080000405c070801b09e2d0020000000405c0709c7f0000e700121010170801b09c2b0020000101701c2038c1b3f40080000475c070801b09c3d002000010070801b09c3d0000e8
  | 8, 0, 8 => 0x45e4170801b09c2b0020000101701ec40801b09c0080000405c070801b09f2d0020003240405c070800809c0080006a0101701c2006d7c0020000000405c070800b09c007000000101701c4c06c1e001c000101740c2006c270001a80000405c070801b09ecf0020000002f0101701c2009c7f7000000101706c270ac00039c001a80405c070801b2bc0080000405c070801b1600003e0000117905c07080271fc0080000405c07080ec09c3d002000010dc05c070801b160008
  | 8, 0, 9 => 0x405c070800809c3d0020000101775c070801509c0080000405c070801b09c0f03a0001640405c070801b078008002f10101701c2006c270020000101701c2006c080780080000405c070801b09e5c0020000000405c0706c27000ba70007a0101701c2006c270020000002f010170801b09c2b70000405c2006c271fc2b0020000101701c20054270000e80000405c07080be06c2700200001017578070801b6840080101701c2006c270002503a4000101701c2006f4809c008
  | 8, 0, 10 => 0x44601701c2006c1f0020000101740c07080271fc0080000405c070801b09c2506a0000101701c2002027074008000cd0101701c1b09c5e002000000040501701c1b078007000000101701c2033c27001c000111805c070810609c0080000405c070801b09ebb0020000101701d5d06c270000e8000000101701c2035c27001c000122205c07080271fc008000044601701c2006c0015a0004300405d030801b09c0080000405c070819509c7f0020000000405c070801b09c037
  | 8, 0, 11 => 0x405c0d01c1b09c0003a0000000405c070801b0020d70006a0101701c290801b00200000004370070800809c00700000010070801b30427001c000bc0405c070815d06c2780000405c07080e306c0015a0000100d01c2006c0809c0080006a0101701c200641b0020000101701c202bc0809c008000048e81701c2006c27002000010170801b654270ac0080000405c070801bd24270020000bc04ce01701c2006c2780006a0101701c2006c002ee000000900101701c1b09c007
  | 8, 0, 12 => 0x44601701c2006c270020000000405c070801e1fc0070000405c070834a06c27002000c080405c070801b09c008000cd010070801b09c3d0020000101701c2006c00068568000049341701c2006c270020000123101c2006c270f40080000405c07080e306c1f00200005c07d042006c270740080000005c070801b07400159c000101740c2006c270ac0080000405c070824a06c270020000101701cd40801b09c00800000010070800809c0003dc000101701c200217c09c008
  | 8, 0, 13 => 0x10171702006c27001c00010dc05c07080271fc0080006a0106b05c070801b0020000000405c070805009c0070000405c070801b0540015a0000101701c2006c1f0001a80002f01017034070801b09e0000101701c2002027001bf80000405f4e01c2006c270020000134d05c070801b09c0080000405c070801b09c00d320005bc2f0101701c2006c2780000005c070801b07c1d001c000101701c2006c27c18008001210101701c1b09c0003a0000134b05c070801b09c008
  | 8, 0, 14 => 0x30f0101701c2006c270020000001701c2006c27074007000000b00405c070801b001c0043004258070801b09c0080000405c0708008a40270020004300405c070801b0005680000405c07080e306c270020000006a0101701c1b178007000c90101701c2006c580020000101701c2006c1507c0080002f4840405c070801b09e0000101701c2009c7f0000f800000010170801b0782b001c000101701d4306c27178008003390101701c2006c270020000000405c07080e309c7b7
  | 8, 0, 15 => 0x405c0706c271fc0003a00085c6a0101701c2006c0080000405c2006c270ac0003e0000101701d880801509c0080000405c070801b1603d0020000101701c290800809c0080000405f4f01c2006c270020000101701c2006c270001a800000010170801b5a42b001c000101701c200dc1b09c00800004370170801b09c2b0020004300405c070801b07c0080006a0101701d4b0801b0020000101701c260801b09c008000045e41701c1b09c0003a000000cd034070801b09c007
  | 8, 1, 0 => 0x405c205748306c270020000101701c2006c2b0005680006a0101701c3c0801b0020000bc045e41701c2006c2780000405c070801b1601d0020003240405c071301b09c008000001a80401c2006c3d001c001a80405d5e01c2006c0080000405c070801b054270020000100750c2006c270f40080017e0bc0405c070801b09e0000106b05c070801b4fc0080000405dd701c20140270020000bc0405e3b01c2006c278000cd0101701c20054270020000002f0101701c1b09c0e7
  | 8, 1, 1 => 0x2f0101701c1b09c5e0020000000401c203b0270f40070000405c0706d9509c0003a0000101701c2006c1f0ac0080000405c070801b09cc50020000101701c2006c0b09c0080001775c070801b09c1d0020000101701c2006c001ec5680000405c070801b09ef60020000106b05c070800809c0080010c0101701c2006c270020000101701c2006caf1600080001701c2006c270740003a0000bc0405c070801b09c7f80002f0101701c206b41b09e0000101701c2e0801b09c008
  | 8, 1, 2 => 0x405c0752c20020270020000101701c20020270d400800004d481701c2006c270020000101746c070801b000568000c90101405c0706c2700200001017d44070801b09c0080000405d0301c1b09c0003a0000101701c2006c270008f80000405c070801b0757700200001017034070801b0780080000405c070801b07c001ee0000000405c20270270ac0070000405c070801b09e3200200005c070801b09c1d78c0080000405f5001c2006c270020000000405c0702027178007
  | 8, 1, 3 => 0x405c070801b09c009120000bc0401c2006c270f40080000405d1b01c2006c1f0020001a80405c070641b09c008000001a80405c0708015001c000101701c2006ccf09c0080000405c070801b09c2b0020000101701c2006cd709c008000c90101701c2006c230020000101701d430801509c0080000405d5e01c3006c270020001a80405c070801b000258001210101701c2006c1e0020001a80405c070801b59c0080000405c070801b09f530020000bc0405c070801b654278
  | 8, 1, 4 => 0xc90101701c2009c7f0020000101701c670801b09c0080000405c070801b09e3c002000010dc01c2006c0809c008003550101701c2006c270020000101701c2009c7f21c008000000101701c1b07800039c005f82f0101701c2006c0080000405f5401c2006c270020000101701c3c0800809c0080000405c9601c2006c270020004a00405c070801509c0080000405c070801b09c001ee0000000401c20020270f40070000405d5e01c20020270020000bc0405d0301c2006c278
  | 8, 1, 5 => 0x405c07080271fc3d0020000101701c2006c270031080000405c0706c270000f03a0000002f0101701c2006c1e70000405c070801b0787f002000010dc05c0706c270000e80000405d1b01c2006c2700200001017638070801b09c0080000405c070a42006c580020000101701c205e01b09c0080000405c070835605427002000010070801b020270000f80024c0101701c2006c270020000001701c1c0801b09c0070000405c070809d06c270020004840405c07080af09c008
  | 8, 1, 6 => 0x405c07080e306c271ee0000bc0405c070801509c0080002f010dc05c070801b09e0000101701c1b09c5ed680080000405c070800809c000960000128405c070801b09c0080000405c070801b140270020000101701c2006f5909c0080000405d9b01c2006c270020000101701f580801b09c008000000104105c0706c27001c000101405c070801b000568000c9010170801b09c2b0020000101701f570801b09c0080006a0101701c203781b0020000111805c070801b6d4008
  | 8, 1, 7 => 0x405c0752c2006c580020000000405c070801b000bb70000405c2006c270ac1d0020000101701c205f0271fc0080000405e5f01c2006c270020000000405c075282006c007000000101701c1b1605e001c000101701c202bc271fc008000cd05c070801b09c1d002000010170801b09c2b0f4008002580101701c2006c270020000bc0405c070801b09c0f8000040501701c2006c1f0020000106b05c070801b1600080000405c07080271fc1d0020000101701c2006c27cdc008
  | 8, 1, 8 => 0x35e0101701c2006c270020000101701c3c0801b1600080000405c2006d7c09c2b0020000101701c203780809c00800000010070801b1603d001c0001017578070801b1600080035d0101701c2006c270020000101405c070801b09c0080000405c07d702006c27002000010170a42006c270001a80006a0111805c070801b002000010170801b2bc270ac0080000401c2006c270f5a60020000000405c070801906c0070000405d0301c2006c1e0020000101701f5b0801b09c008
  | 8, 1, 9 => 0x43701701c2006c1e0020001a80405c070801b0001a80000405c070801bcf4270020000111805c3c0801b09c008000001a81701c2006c1d001c001640405c0706c271780080000405c202701b09c2b0020000000405c070814c06c0070001701d430801b09c1d0020000101701c1b020271780080000405d0301c2025c270020004300405c290801b09c0080000401c203b01b09c3d0020000101701e620801b09c0080006a0101701c2038c1b0020001a80405c070803006c008
  | 8, 1, 10 => 0x59010070801b09c3d002000010070801b020270f4008000000101701c2005458001c00010170f0200c01b09c008000044601701c20020270020003240405c0706c270000e80000405c070801b160000960000101701c20d00271fc0080006a0101701c2006c150020000101729c070801b09c0080000405c070801b09c00062000010172ac070a42006c008000000101701c2006d57001c000101701c2006c1e0000f80000405c076c82006c270020000101701c29080271fc008
  | 8, 1, 11 => 0x109601c2006c27001c000000405c0709c7f1780070000405c07080e3020270020000101701c200c00809c0080002f3240405c070801b09e0000100d01c2006c270000f80000401c2006c271783d0020000101701c360801b09c0080000405c3c0801b09c0006a0000000405c070808209c007000000101740c2006c27069c000101701c1b09c3d0000e8000041ac1701c2009c7f002000d7c0405c0706c270000e80010c1a80405c070801b002000010170a42006c270ac008
  | 8, 1, 12 => 0x405c0752c2009c7f0020000101701c200dc0809c0080002f0101701c2006c270f60000106b05c2006c270ac008001440101701c2006c270020000101701c2006c2774c00800000010171182006c27001c000001701c20020270740070000405c0706c270740003a0000000405c070810609c0070002f05c070801b09c1d0020000101701c2006c2786c0080000405c070801b09dee002000010170801b09c2bc80008000044b41701c2006c270020000101701c203ec1509c008
  | 8, 1, 13 => 0x40281701c1b09c0003a0000101701c200201509c008003610101701c2006c270020590101701c2006c270002590101701c2006c0809c000964002140405c070801b09c008000000101706c271782b001c001a80405c070801b0ac00800000010170803005427001c004300405c3c0801b09c0080000405c07d802006c270020000101701c1b2bc270000e80000405ea201c2006c27002000a900405c070801b09c0080000405c070800809c0006a0000000401c670801b09c007
  | 8, 1, 14 => 0x405c070801509c5e0020000000405c070641b09c00700000010170801509c00069c000bc0405c070801b2bc2780000405c070b820020270020000101752c2006c270ac008000000101701c2006d67001c000101701c3c080271fc008002040101701c2006c270020000000401c2009c7f0f40070006a0101701c2006c001ee0000101757807080271fc0080000405c070836206c270020001640405c070801509c0080000405c070808306c270020000bc0405c070801b09c1d8
  | 8, 1, 15 => 0x405c075741b09c5e00200005c070801b09c1d002ac80000405c3c0801b09c2b0020001a80405d1b01c2006c0080000405c070801b24c27002000000040801b09c2b0f4007000000101701c5b06c27001c00010175782006c270ac0080000453c1701c2006c270020000101701ce306ccc09c0080002f0101701c2006d7c09e000010ef05c070801b09c0080000405c070800802c270020000000405c0750d7c09c007000045e4172cc2006c270020004300405c070800809c008
  | 8, 2, 0 => 0x405c070a41b09c0003a000012ba05c070801b09c0080006a0101701c20020270020000101701c20020270ac0080006a0101701c201301b002000010070801b09c3d8c00080000405c07080271fc000960000101701c1b09c5e000ba8000045001701c2006c270020000101701c2006c27538008000c90101701c2006c1e0020000010c010170801509c007000044601701c2006c580020000000405c073e01b09c0070000405c070801b09eaf0020004300405c070801b09c188
  | 8, 2, 1 => 0x1290101701c2006c27002000000c905c071301b09c0070000405c070801b09c00d92000010170801b09c2b0002580000405d810801b09c2b0020000101701c2006c27a600080000405c070801b09de30020000101701f630801b09c0080000401c205741b09c3d0020000101701c2038c1b1600080000405cab01c2006c270020000101701c20020270007b8000040501701cde06c270020000101701c2006c1e0f40080000405c0769c2006c27002000010170340706c27178008
  | 8, 2, 2 => 0x4034070801b09c3d0020000101701c2009c7f97000800000011180f02006c27001c000101701c2006caf0780080006a0101405c070801b00200001017d94070801b09c0080000405d1b01c20020270020000106b05c0706c270000e80000405c070801561c270020000101701c2006c580001a80000405c070801b0781d0020000bc0405c070a42006c278000045e41701c205741b0020000000405c20054270ac0070000005c070801b1601d001c004840405c0706c27178008
  | 8, 2, 3 => 0x101746c2005427001c000117905c0706c271780080000405c0752c1b09c0003a0000101701c201300809c008000cd0101701c2006c0015a0000101701c2006c8209c0080010c0101701c2006c580020000000429c070801b09c0070002f0106b05c070801b09e0000101701c1b09c5e60c00800121010070801b09c3d0020000001701c2006c1d5dc0070000405c070801b700270020000101701c20378271fc0080000405c070801b0545800200001017154070801b09c008
  | 8, 2, 4 => 0x1210101701c2038c27002000b200405c070801b09c0080001701c2006c0809c1d0020000101701c2006d0609c008000cd0101701c2006c1f0020000101701c2005427000fa80000405c070801b09c0034200001017080de06c270ac008000000bc0405c0706c27179c0001017d98070801b09c0080000405c0706c271fc5e0020000101701c2006c270032e80000405c071442006c270020000101701c205741509c0080000405c070801b09f2c0020000106905c070801509c008
  | 8, 2, 5 => 0x44601701c2009c7f0020000117901c2006c270f4008001fe0101701c2006c2700200001017034070801509c0080001701c2006c271781d002000010170803006c1509c0080000405c070801b1f0270020000bc0405c070801bc102780000405c070801b09ed00020000bc0405c0752c2006c278000040501701c3006c270020000101701c3c06c270000e8000000100706c270f400039c00010175780706c270000e80005905c070801b09c1d002000010170801b09ebb0ac008
  | 8, 2, 6 => 0x405c070a42006c1e00200001017da0070801b09c008000cd0101701c2006c270020000bc0405c070f02006c2780000405c070801b09f67002000010178c4070801b09c008000000bc0401c2006c270f5c000101701d880801b09c0080002f01017578070801b09e000010070801b09c7f0f40080000405c0706d9509c5e002000c142f0101701c2006c278000004841701c202bc27001c000101701c2006c580ac008000040501701c20020270020000000405c070803706c007
  | 8, 2, 7 => 0x405c0706c270002503a0001a80405c07d042006c0080000405c07080e309c7f0020000101701c200c0271fc0080000405c07da82006c270020000111805c2006c270ac0080000405c070836906c270020000101701d430801b0005680000405d0301c1b09c5e0020000101701d4306d7c09c008000005f82f0101701c2006dc0005c07080e306c7c09c0080000405c2006c1509c0006a0004840405c070801509c0080000405c070801b160001ee0000000405c07080d609c007
  | 8, 2, 8 => 0x405c072cc2006c270020000101701c2009c7f0001a8000041ac1701c2006c1e002000a906a0101701c2006c0080010c010170801b054270020000000405c0706c2703c0e70000401c2006c270f586002000010070801b654270f4008000001e80405c0706c27001c000101701d430801b07c0080000005c07080271fc1d001c00012de05c070801b09c0080000405d1b01c2006c580020000000405c07054270000e70000405d431182006c2700200005f3101c2006c27074008
  | 8, 2, 9 => 0x10c0101701c2009c7f002000010dc05c0706c27178008000001a80405c070641b001c000101701d430801b09c0080000405c0752c2006c1e002000010170801b09c2b0001a80000405ebc01c2006c27002000000170801b09c2b074007000000bc0405c070801509dc000101701c20054271fc0080000440c070801b09c3d0020000000405c0706c1e1780070002f0101701c2006c270960000117905c070801509c0080000405c2038c1b09c2b002000010170803006c270ac008
  | 8, 2, 10 => 0x405c07d04200202700200000004050073781b09c00700000010070801b0783d001c000000405c07080080005670000405d5e01c2006c1e0020000bc0405c07b102006c2780002f0101701c2006c0015a0004a00405c070801b09c0080000405c2006c1509c2b002000ab80405c070801b09c0080000405c070801b09e6d0020000000405c3c0801b07c0070000405c0706c271780003e000010172d8070801b09c00800004dac1701c2006c270020000006a0101701c2006c007
  | 8, 2, 11 => 0x4370070801b09c3d0020000000405c07080274c80070002f0101701c203781b09e0000101701c20d581b09c008000000101701c200201f001c000010c05c290801b09c0070001701c205741b09c1d0020000bc0405c070801b07c008000040501701c2006c5800200001017db4070801b09c0080010c010170801b09c2b0020000000405c07080ec09c0070007a0bc0405c070801b09e0000101701c200559509c0080000405c070f02006c1e0020000136c05c070801b09c008
  | 8, 2, 12 => 0x405c070801b09f6f0020000003b0101701c2006c0070000405c07080271fc001ee0000100d01c3c0801b09c008000000105501c2006c27001c000101746c2006c1509c0080006a0101701c2009c7f0020000101701f6e0801b09c0080006a0101775c070801b0020000101701c2009c7f0ac0080000401c2006c270f40003e0000100205c070801b09c0080000405d0301c20054270020001a80405c070801b0000e80000405c070801b0001a226000010171d4070801b09c008
  | 8, 2, 13 => 0x4bec1701c2006c270020004841701c2006c270740080000405c2006c270ac009120000000405c07080150780070006a010170801b09c2b002000012f305c070801b09c0080006b05c7e01c2006c2700200405c0d01c2006c270001a90000405c070801b07800096000b380405c070801b09c008000000101701c2002027001c000bc0405c070801b09c0080000405c070801b09ecd0020000111805c0706c270000e800017034070801b09c1d00200000000010170801507c006
  | 8, 2, 14 => 0x2dc0101701c2006c270020000101701c20054270000f80000405c070801b358270020000000405c070b81b09c0070000405c070801b5a42700200405c070801b09c000940f9000043701701c20054270020000101701ce306c270000e8000cd0101701c20358270020000bc044601701c2006c2780012105c070801b2bc270020000000405c070801b09c1870000405c07082d406c2700200405c0d01c2006c1509c0090000405d1b01c2009c7f002000010170801b09c2b0007b8
  | 8, 2, 15 => 0x2c81a80405c070801b0020000101701c2006c27002ac80005905c070801b09c000960005e41701c2006c270740080002f0101701c2038c1b09e0000bc0405c070803006c2780006a0101701c510801b00200000004050070800809c0070000405dd701c2002027002000ce42f0101701c2006c2780000405c0706c270001a03a000dc00405c070801b09c0080000405c070804c09c7f0020000101746c2006c270ac0080000405c070800809c0003a0000001701c1b09c1d0000e7
  | 8, 3, 0 => 0x405c0706c271783d0020000101405c07080271fc008001fe1a80405c070801b002000010070801b09c3d001cb80010c0101701c1b09c0003a0000101701c2006f7309c0080002f0101701c2006c2706a000010170804c06c270ac008003720101701c2006c270020000101701d760801b09c008000c90101701c1b09c5e0020000000405c0706ccc09c007000000bc1701c2006c27075c0001017dc4070801b09c0080001701c2006c271fc1d0020000101701c1b054270000e8
  | 8, 3, 1 => 0x405ee901c2006c270020000101701c1b09c5e0740080002f4300405c070801b09e0000101701d430801b124008000c9010070801b09c3d0020000101701c207000809c0080001701c2006d9509c1d0020000101701c2006c27d68008000cd1a80405c070801b0020000101701c2006c27003748000000101701c7106c27001c000101701c20cfc1b09c0080002f0101701c2006c1509e0009740405c070801b09c0080001701c2006c27077030020001640405c070801b09c258
  | 8, 3, 2 => 0x101701c1b09d72001c000101701c2006c0807c0080000405c0706c270000e1ee0000101701c203b01b09c0080000405c077102006c270020001a80405c0706c270000e800004dd41701c2006c270020001640405c070801b0005680000405c0706c270ac0003a0000106b01c2006c270000f80000405c070801509c3f0020000101701c2006c080005680001740c070801b09c1d0020000101701c1b2bc27178008000044601701c2006c1e0020000101405c2006c270ac008
  | 8, 3, 3 => 0x6a0101701d430801b0020000bc0405c070801b09c7b80000401c2006caf09c3d0020000001701c2006c1e0740070001701e630801b09c1d0020000bc6a0101701c2006c278000000101701c200dc08001c000bc0405c070801b09c2b80000401c2006c270f41d0020000101701c2038c1b0780080000405c070801b3ec270020000101701c2006c274c8008000000112d05c070801b001c001640405c070801b07c0080000405f5401c1b09c0003a0000104105c0d01c1b09c008
  | 8, 3, 4 => 0x4cac1701c2006c270020000101701c2006c150780080000405c2038c1b24c270020003701701c2006c270740080000401c3c0801b09c0003e0000101701c2006c270032a8000590101701c2006c27002000ab86a0101701c2006c0080000405c070801b02027002000010070801b5f0270f4008001ef010070801b09c3d0020000000405c2006c1507c0070000405c070801b0780006a0003340405c070800809c008000c90101701c20054270020000101746c0706c270000e8
  | 8, 3, 5 => 0x101701c2007c7f001c000101701f760801b09c0080101701c2006c27074000964000101701c2906c271780080010c0101701c2006c1e0020001e82f0101701c1b09c0080002f0101746c070801b09e0000101746c070801b34c008000000000405c070641b0018000101701f41080271fc0080000405c070801509c3d0020000000405c070807f0005670000405c070801b09dbd00200005c070801b09c1d0000f800000010170982006c27001c000101701efc0801b09c008
  | 8, 3, 6 => 0x10170801b07c2b001c0005c0d01c2006c27000258002580bc0405c070801b09e0000001701c2006c7c09c0070000405c7e01c2006c270020000000405c0752c1b09c0e700004050070801b020270020000bc0405c070804c06c2780000405c07080af0542700200001017d042006c270ac00800000010170801b0ac00159c000101701c2006c27ddc008000140081701c2006c270020000101701c20054270740080006a010171d4070801b0020000000405c070806209c007
  | 8, 3, 7 => 0x405c070801b09f3c0020000000405cab01c2006c0070000405c070801b0782b0020006f01701c2006c27074008000000101701c2009c7f001c00010070a42006c270f40080000405c071702006c2700200005d0301c1c0801b09c008000001a80405c0708008001c000130c05c070801b09c008000040501701c1b09c0003a0000106b05c0706c271780080002f1a80405c070801b0020000101701d430800809c0080000405c07080155f02700200001017cc4070801b09c008
  | 8, 3, 8 => 0x405d1b01c2006c1e0020000101701c2009c7f0000e8000cd0101701c2006c580020000114f05c2006c270ac008000041ac070801b09c3d002000001630101701c2006c0070000405db801c2006c270020000137805c070801b09c0080000405c070801b5a42b0020000000405c2006c270ac0070000405cb60801b09c000960000101701d4b06c271780080002f0101405c070801b09e0000000405d5e0c01b09c0070000405f1201c2006c270020000101701c2006c1e0007b8
  | 8, 3, 9 => 0x2f0101701c20020270020000101701c202f8270002580000401d4b0801b09c3d0020000133805c070801b09c0080000405c2006c270ad4e0020000101701c290801509c0080000405c070801b09d910020000101701c2006c278c00080000405c07080af09c001ee00001017034070801b0005680000405c070f01b09c5e0020000101701c20c681b09c008000000100706c271783d001c00010175780706c271780080000405dd701c2009c7f0020000101701d4b0801b748008
  | 8, 3, 10 => 0x41ac1701c20054270020000101701c2006c27000ba80000401c3c0801b09c3d0020000101701c200dc1b02000800004578070801b09c3d0020004840405c070801b07c0080000405c070801b09c003ea0000101701c20270270ac00800004050170d82006c270020003241701c2006c270740080000405dd70801b09c2b0020000106905c070801b09c008000000101701c510801b001c004840405c070801b0005680000405c0d01c2006c1f002000010170801b09c2b0000e8
  | 8, 3, 11 => 0x37a0101701c2006c270020000101405c070801b078008000000101701c1b07c00039c0005c070801b09c1d6c000800004de41701c2006c270020000000405c07054271780070000405c0750c2006c5800200001017034070801b09c008000045e41701c20208270020000000405c070b80809c007000041ac1701c2006c2703e0000101701c1b09c5e0002580000405c070801b09f2f0020005bc0405c070801b09c0080001701c2006c270f41d0020000000405c0706c00038567
  | 8, 3, 12 => 0x401c2006c270f4000960000002f0101701c2006c1f70000405c070801b188270020000101701c2006c1f1fc0080000405c0706c2717b2d0020000137b05c070801b09c0080000401c2006c278b43d00200005c070801b2bc270740080000405c0752c20054270020000bc0405c07d042006c2780010c0101701c202b4270020000000205c070801b09c007000000bc0405c070801b159c004840405c070801b09c0080000405c070801b1fc0015a0000101701c2009c7f0032e8
  | 8, 3, 13 => 0xcd0101701c2009c7f0020000101701c2006c2760c0080000405c070801b3c0270020005f80405c070801b09c0080000405f7e01c2006c270020000106b05c07080cf09c0080000405e3b01c2006c270020000101701c2006cf00002580000405c070f020054270020000101701c20df41b09c008000000101701c1b09c00039c000101701c2006c270037c800000010070801509c3d001c0001017578070801509c0080001701c2006d7c09c1d0020000101701c200552709c008
  | 8, 3, 14 => 0xcd010170801b09c2b0020000101405c0750c1b09c0080006a0101701c2006c5e00200005c07082da06c270740080000405c070801b09d1100200005c070801b09ead074008000000101701c2002058001c0001017ba4070800809c0080000405d0301c2006c0015a0000bc0405c070801b160008000000bc0405c070801b09dc001a8590101701c2006c0080000405c070801b09c7f0020000101701c3c0800b09c0080006a0101701c2006c080020000101701c2006c27dfc008
  | 8, 3, 15 => 0x405c070801be00270020000111805c0706c271780080002f0101701c2006c2703a0004700405c070801b09c0080000405c070801b09d860020000000405c07080270fc0070001701c290801b09c1d0020004300405c071801b09c0080000405d5e01c2035c27002000010171b4070801b09c008000049c81701c2006c270020000101701c20054270002580000401c203781b09c3d0020000101775c0706c270000e80000440c0719c2006c270020000101740c070801b07c008
  | 8, 4, 0 => 0x405c070801b0000f15a0000005905c070801b09c257000001a80405c070807f001c00010dc05c070801b0005680000405c0750c2009c7f0020004840429c070801b09c0080001701c2006c27076d90020000101740c070801b09c008000040501701c2022c2700200016404154070801b09c00800000010170d82006c27001c000101701c2006c270038280000405c07e042006c270020000106b05c5c0801b09c0080002f0101775c070801b09e0000122205c070801b09c008
  | 8, 4, 1 => 0x405c0706c271780006a0000006a010170801b0ac0070000405d430801b09c2b0020000101701c203781509c0080000405c070801b07c0003e0000101701c20020271780080000005c0706c271781d001c000101740c073e01b09c00800004460070801b09c3d002000010170801b09c2b600008000043701701c2006c1f0020000101701ce306c271780080006b05c070801b09c1d0020001640405c070800809c008003830101701c2006c270020000000405c070802721c007
  | 8, 4, 2 => 0x405c070801b09c0003e0000000405c070801b5a80070000405c070801b09dcd0020000000405c070801b5a4007000043701701c2006c270020000101701c20e141b09c0080000405c070801b09c00e1200001007080e306c270f40080000401c200c01b09c3d0020000101701c1b054271780080000405c070b81b0202700200005c0752c2006c2707400800000010170808306c27001c00010170801b09c2b9b4008002830101701c2006c270020000101701e630801b09c008
  | 8, 4, 3 => 0x44601701c20054270020003340405c0706c270000e8000000101701c2025c27001c001a80405c070815d06c0080000405d0301c2006c2706a0000bc0405c07080271fc0080000401c2006c270f40006a0000000405c2006c9309c0070000405c070801b09c00e1e000000041ac070801b09c0f70001701c3c0801b09c1d00200005c0d01c201301b09c0080010c0101701c1b09c5e00200001017e18070801b09c0080000001c2006c270f41d001c0005d5e01c2006c27074008
  | 8, 4, 4 => 0x405c0706c271782b0020000101701c200c01509c0080006a01017034070801b0020000101701c2006c270000380002f3340405c070801b09e0001640405c071c41b09c0080010c010070801b09c3d0020000000405c0706c000383e70000405c0706c2717b530020000000405c20020270ac0070000405c070801b09c002ba0000bc0405c2006c270ac0080000405c071182006c27002000010070801b054270f4008000000101701c2006d75001c000101701e120801b09c008
  | 8, 4, 5 => 0x405c070814c06caf00200005c070801b2bc27000258001211a80405c070801b00200405c070801b09c000941a9000590101701c2006c580020000001701c20054270740070000405c071942006c270020000101701c1b09c5e0007b80000405c070801b02058002000011bc05c070801b09c0080001701c2006c27074000960000101701c2006c7309c0080006a0101701c1b09c5e0020000104105c070801b09c0080000405c07080e3054270020000000405c070809c09c007
  | 8, 4, 6 => 0x6a010070801b09c3d0020000006a0101701c1b0000e70000405d1b01c1b09c5e0020000101701c2006c270fc0080000401c2006c270ac3d0020000000405c070808b09c0070000405c0750c1b09c0003a0000101701c205740809c0080000005c7e01c2006c27001c000007a0bc0405c0706c277000c90101701c2006c0015a00001017e24070801b09c008002dc010170801b09c2b00200001017e20070801b09c0080000405c2006d6909c2b0020000101701c20054270001a8
  | 8, 4, 7 => 0x405c0d01c20020270020001a80405c070801b1fc0080038b0101701c2006c270020000101701c2006c1f0f40080001701c203781b09c1d0020000bc0405c0750c2006c2780000405f8a01c2006c270020000101701c200540b09c0080006a0117905c070801b0020000101701c2006c27001cb80010c0101701c2005427002000010070801b09c3d0007b80025d0101701c2009c7f0020000101701c2006c3d000568000c90101701c2006c1f00200005c070801bd2027074008
  | 8, 4, 8 => 0x401c2038c1b304270020000000405c07080ad09c0070000405c070801b07c1d0020004840405c070800809c00800059010170982006c270020000101701c2006caf000568000c90101701c2006c270020000101740c070801b4e40080000405dfa01c2006c270020000111b01c2006c270f4008000040501701c2006c700020000101701c2038c270007b8000000101701c201607f001c000101701c2006c2721c0080000405c070801b0740015a0000002f1a80405c070801b7
  | 8, 4, 9 => 0x401c201301b09c3d0020000000405c07080270d40070006a0101701c2006d9500200405c070801b09c000947b90000405c07080271fd320020000101701c2006c270f4008000590101701c20188270020001a80405c070801509c00800000010170801b1602b001c00d7c0405c070801b09c0080000405c070801509c2b0020000101701c2006caf07c0080001701c290801b09c000960000101701dc4080271fc0080038c0101701c2006c270020003340405c070801b078008
  | 8, 4, 10 => 0xbc0405c070800809dc000101701c20020271fc0080000405c070801b2bc270020000101701e3f0801b09c008000045e41701c200202700200033404034070801b09c0080006a0101740c070801b0020000101701c2006c270740080011805c070801b09c1d0020000101701c2006c276c000800004460070f02006c270020000000405c07020270000e70000405c070801509c001ee0000101405c0706c2717800800004e341701c2006c270020000bc0405c0706c270000e8
  | 8, 4, 11 => 0x405c0708008c54270020000101701c2009c7f70c0080000405c2006c0809c2b0020000101701c290801b0005680038e0101701c2006c270020000101701d430801b0780080000405c07080271fc5e0020000000405cb30801b09c0070001701c2038c1b09c1d0020000101401c2006c270f4008000040281701c2006c2700200005c070803006c27074008001ef0101701c2006c270020000101701c2006c9709c008000590101701c2009c7f0020000101746c070801509c008
  | 8, 4, 12 => 0x405c070a42006c1f0020000101701c200219509c0080000405c070801b09c006fe0000101701c202701b09c008000000101701c6006c27001c0005c070801b09c1d0001a8000000101701c1b55c5e001c000101701c201301509c00800059010170801b09c2b0020000101701c2006f8f09c008
  | 9, 0, 0 => 0x101701c2006c1509c0080101701c2006c270001a80001701c2006c270740070101701c2038c1b09c0080101701c200c01b09c0080111805c070801b09c0080101701c203781b09c0080000405c070801509c0070101701c2006c270002580101701c3c0801b09c0080000401c2006c270f400701017578070801b09c0080101701d4b0801b09c0080000405c0706c271780070106b05c070801b09c0080101701c290801b09c008
  | 9, 0, 1 => 0x6a0101701c2006c0070101701d430801b09c0083340405c070801b09c0080101775c070801b09c0080101701c2006c270000e80000405c070801b09c0070000405c070801b07c0070101701f410801b09c0080000405c070801b0005670101405c070801b09c0080101701c201301b09c0080101746c070801b09c0080101701c2006c270007b81a80405c070801b09c0080101701c2006c270ac0084300405c070801b09c008
  | 9, 0, 2 => 0x101701c2006d9509c0080002f0101701c2006c2770101701c2006c271fc0080117905c070801b09c0080000405c0706c270000e74840405c070801b09c00801017034070801b09c0080101701c205741b09c0080000405c2006c270ac0070000405c07080271fc0070101701c2006c271780081640405c070801b09c0080101701c2006c0809c0080000405c070801b1600070000405c070800809c0070bc0405c070801b09c008
  | 9, 0, 3 => 0x101701c2006d7c09c0080101701c2006caf09c0080101701c2006c270740080101701c2006c270f40083240405c070801b09c0080101701c2006c270000f8010dc05c070801b09c0080000405c070801b0780070101740c070801b09c008
  | 10, 0, 0 => 0x405c070801b09c007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 94
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0007fc0ff000ff0ffe000001fbc006c01e78001ef00000000000003ffffc000007fff8000000007fffffff8000000ffffffc3f000000000000000000000001ffffff9e000000000000000000000003de7ffffffffffff80000000000
  | 0, 1 => 0xfffff8000000000000000001c1fc0f87e000000000000000000000003ffffc000000000000000000787e07e7e43000000000000000000000f780001ffffff87fffffe001ff0000000000000300003203ff80000078f00000079e0007bc
  | 0, 2 => 0xfffff8000fffff000ff80000018000061e1f81f9f90fc00000001ce0000003cc3df00007fffffe1fffffffe7fff000000fde003600f3c000f7800000000000018000190190f3000700000d0330003283ff8000707ff3e1f8079e0007bc
  | 0, 3 => 0xcc001c0000340cc000ca0ce6000001980006d8190191590c0003ffffffffc00000003ffffff8000000007f8007f8000f0f000f1e73b800f3cf3cf7dfe01fe000ff800000000000000000330000dbc3f03f3f21ffffff8003fe000000000000
  | 0, 4 => 0xcccc1ccd90376cccb2caace7fe01fe000ff81fe001fe0003fffc00000000000000000000000000000000787e07e7800cccc00cc00036cccb2caac87fffe000000001fffffffe000000003f7800db03ef322bff8000707f03e1ff87e07e7fc3
  | 0, 5 => 0xffffffffffe0001c1ffcf87fe1ff9f9ffff3000700000d0000000003de7fff80660001b7fffffffe4300ff00fff803f00fff00f000000001980006dffffff9f90ffc00000000003fc003fc0000000700003e00780007e07ff
  | 0, 6 => 0xcccc1cfdf0376ccfbecaaffe0001fe000f801fe001f81ffffffffc387fffffc30fffc218000007e0001b607c06457c3000000cd80036c0cb0c8ace6000000000000000000001ef000000330000db0320322b218000700003e00780007e07c3
  | 0, 7 => 0xffffffff8c7ffffff0cf082000001980006c00000000003fffc00001fffc00003ffc0180007f80000007f8000007fcffff1c0000340ffffffffce7980038000068198001941ffc000003c78000003cf0003de0000707ff3e1f80000000000
  | 0, 8 => 0xfffffffffffff00000030fffe001c0000ff01e0001fe1ffffffc000000000000000000000007ffffc01b00000000000000000cc00036f0c80fcac8600000000000018000190190c000383f81f0ffffffff3fe1800000660001b00000000000
  | 0, 9 => 0xf00000000738000000f3000198003800006819800194000000000330000dbfffff22b218000000000000787e07e7800ffff0000003c0ffffffffffe0000000000000000000000030300033600cdb032c32ab39800000660001b66659645643
  | 0, 10 => 0xfffffffff8000000000000019998399b206ec000000000000003ffffe0003ffffc000007fff8e66c81bb7f8007f8673ccc01cc18037000000000001f9e038000068199e79f799cffc00700000d03fc003fc339f8600060c39d80061879c7be
  | 0, 11 => 0xcccc1c0000340cccb2caace7fffe3e03f07801e07e0600f3fffc73f7c0dd800000000007f807f8003fe07f8000007fc0000e0fe07c3ff0fc0000f81e01e001c3e70e00187e67efbffffffffffffffffffffc001999f19937e44999a69aa98c
  | 0, 12 => 0xfffff8000ff000000ff81e1e01e3ce771fe186187ef80003ffffff0ffc3f03f3fe1ff800f80001e06780065867f000000cd80036f0ffcfcfce7e1e001e3ce77001e79e780000003fc0000003fc000003fe0000700003e00787e07e7fc3
  | 0, 13 => 0xcccc1cfdf037600f3c000f79999838000068199965954000000383f800003ffffc003e066600e00001a066618654673ffffffffffffffffff000ff9fffe399b206edffffffff9cfc003fffffce03fffffcc3ff7f80000003fe0000007f87bf
  | 0, 14 => 0xffff1ffff83ff0f03f0300780001c1e00f871e1f81f9ff0c0000733640003ffffc003387ffffffffc1bb00000000000f0f000c18033000f3cf3cc65fffe39fbee7fc00000000000000383f81f0ffc3f03f3c0000000e66c801b66659645673
  | 0, 15 => 0xf0fff0e18c47ff0c30c3083fffe000000001ffffe000003fc03fc0000d03fc003fc3ffffff8000000000079e79e000f0f000f1e73b8000000000000001c1fc0f87ffffffffffff3330700000d00000000000000007fe6c80007ffff8007fc
  | 1, 0 => 0xff0e18000ff0c3000080000001fc0007fe1f81f9f90c0003fffffffffffffffffffffffffe6cbffb00000000000fc001c00073c0cc000fb0fff818001e3c066001e79851ef8000383ff9f0fc00000000007f80007ffc01fff8007f8000
  | 1, 1 => 0xf0f0ffffff3b800000000001e1e000000e70000001e61efb3330700000d0330003283398000000003800000007807be000000f1e703800f3cf0cf7d9998399b206ed999659540033000700000d0000000000007f807f8003fe07f8007f8673
  | 1, 2 => 0xf0f000f1e73b800000f30f7c0001fe0000001ffffe001ff00003ffffe0003ffffc0002078780000039dc0000079e7beff00ff0007fc000000f30f7d9800380000681fe001fe1ffffffc00001fffc00003fffdfffff8f80fc1e07ffffffffff
  | 1, 3 => 0xcc001cc180340ccc30ca0ce7e00000000e70000000001ef00003ffffe0003c3f00003e0787f807fff9df807fff9ffbef0f0ff0e1f3b8ff0c3f3c085999839fbe06ec00000000003fffc00000000000003cc0000000700003e00780007e07c3
  | 1, 4 => 0xf1e0000fffff000f799800380000681999659419cf3000700000d03fc003283ff8000707f03e1f80000000000ff001c0000340cc000ca0ce60001c1ffcf87fffffff9fffc000380001f00000000000000000707f03e1ffffff800000
  | 1, 5 => 0xf0f000000000000f3cf3c001fffe01e3ce77000000000003c3c000001ce0003cf3cf3df7f800e00039e07f8007f87ffffcc1ccd90376ffcb2fface6000001980006dffffffff9cf3000700000d03ffffffffff80007ffffc000000007ff803
  | 1, 6 => 0x1f01f83c0f0fc0fcf079fffffe000ff81fe001fe1fffc3c3ffffffefc0000000000000000660001b787e07e7800cc00ff0000340ff000ca0ffffe00380000681fe001fe1ffffffc700000d033000328339807ff1ffffe5f807ff80798c
  | 1, 7 => 0xcccc1cc180370cccb2caace7fffe01e3ce77001e79e79efbf000700000d0330003ec3ff80007ffffc01b7fffffe7fffffff1ccd9037600000000001fffe3e03f078000000000003c3c003c780cc003cf3cf3df007f807ffc01fff8007f87ff
  | 1, 8 => 0xffe001ffc00f003ffc0f86000001f80006de1f81f9ff0ffffc000000f00000000c00066000e78f01a06679e6507ff000000cc00036ffffffffffffffffe67fff92000000000000003ffffe000003cf0003de7fff8000000007ffffffffbc
  | 1, 9 => 0xf0f000f1e73b800f3c000f79fffffe67fff921e07e0606f3ffffffffe0003fffffffffe0000707f03e1f80780786782cc00000000000cc000ca0c879800380000681999659559cfffff83f81f0ffffffffffe180007ffffffffffffffff800
  | 1, 10 => 0xf00000f0073b800f00f3cf7de1e001e3c000001e79e79ef0000003c79c0e003cf0003de0000707ff0000787fe0007fcccc01cc180370ccc30ca8ce6000001980006de1f8191590c000000000000003cf0000007f807ffffffe000000000000
  | 1, 11 => 0xff0000000ff000fc0ffe0001c1fc00001e1f80001f03ffffffffe000000003ffffe78787fffff9dc7fffff9e7fef000000007380f0000ff0ffe0001c1fc0f87e01e00001e000003ffffe0003ffffc0033819fff1ffffe5f99fff9af800
  | 1, 12 => 0xfffffffff00fff00fffe1e1e01e3c188e01e78187ef7c3c003c79cee003cf3cf3190000700003e00787e07e7800fffffffffffff00f3cf3cf7dfffe000000001fe00000000000007000000033000320339ffff8e66c81bb0079e79e632
  | 1, 13 => 0xfffff8000ffffffcfff8000001fff007ffffffffffffc00003001cec003c03cf3df7fff8078f3fff8079e7fffbfffff1ccd90376ffcb2fface7fffe380000680000000000033000700000d033000000338000000000000000000000000
  | 1, 14 => 0xffff000000000ffffffffc87fe0038000068000000000003ffff83f800f03c3f000c3e00000000003ffffffff8000030000000000000c0c80c8ac87e1e001830e76001e79e79efbc3c0000000003fffffffc007fff8e66c81bb66659655673
  | 1, 15 => 0xffffff0e1ffffff0c3fff087fffe3e03f0780000000600f33330733640dd8030c30a3197f800e66c81a07ffffff8673fffffffffffff00000f30f7de00000000e7000000000000000007336400d800000000000000707f03e1ff80007e07c3
  | 2, 0 => 0xe0fe07c3f00000f00f05e00001e3ce70001e79e61efb333073f7c0ddb33efb2abffff800e00001a07f8007f8000fffffffffffffff000ff0ffe0001c1fc0f87fe1f81f9fffffffc733640ddbffffc00338007f807ffc01f807ff807fff
  | 2, 1 => 0xcc001c0000340ff000ca0ce7fffe01980006c00000000000000073f7c0003ffffc003fe7fffff8003fe07ffffffffff0f0f1ff01f0780ff03f0cf05fffe01e3c000001e78001ef3f000700000d0330003ec33980000e00001a000000000673
  | 2, 2 => 0xe0fe07c3ff0fc0fcff860001fe000f801fe000001ff00003fccffff2400000000de66660e66c81bb7ffffff7e73ff00ff0007fc000000f30001e1e001e3ce771fe18618610403ffffffffffc03ffc03fffff807f8003fe07f800000000
  | 2, 3 => 0xf0fff0e18c4700f3cf3cf7dffe03983006e1ffe79ff99cf0000000000c0000003083df7fff800003fffffffffffffffff0fff1e7ff8fff3cffcffffffe3983006e1ffffffff9cffc03fc001ff0003ffc03c007f807ffffffe07ffffff87ff
  | 2, 4 => 0xf00000000000000000f30001fe0001fffff8001ffffe000c000003f7800dbc3ff3f3fffff800000000007f8007f8643f0f0ff0e18c4700f3cf3c0820001c1ffcf87fe1ff9f9fffffffc03c79cee3ffffffffdf00000078f00180079e7867be
  | 2, 5 => 0xe0fe07c3f0f03f030078000001980006dfffffffffff3330733640ddbfffff2ab3980000000000007ffff8007bcffff00000738000000f30f7c1fe1ffe3c18f1ffe78198107fffffc001ff03fffffffc007fff8000039c07ffffffffbe
  | 2, 6 => 0xccc01cc180370cc000ca0ce7e00000000000000001e61ef3fffc00000000000000003ffe6000e00001a07ffffe50673ff0000000738000000f30f7c1e01fe0001881fe00018010400000330000dbc3f03f3fe1800000660001b606407e7e43
  | 2, 7 => 0xcccc1ccd90376cccb2000ce199803983006e0018618518c803fffc001ff0003ffc03fffffffff8003fe07f8007f800000ffff000003fff00000fff80001c7ffff97e000000006333330733640ddb3000328339800000660001b607c07c7643
  | 2, 8 => 0xffff000007ffffffff000ff9fffe380000681fffffffe00000007336400dbffffff3f39807f807ffc01fffffffffffff0f0e0ffe7fbff0ffcfffffe0001fffff000000000001ef3ffffffffffffffffffffc21e6660000000007ffffe55000
  | 2, 9 => 0xfffffff803ffffff00fff8000001fff000001ffe000000000003c780003ffffc000007e7e0e66c81bb667df7df673ffffffffffffff0fc0fcff879998399b206edf9fe5fdf9cc000383f81f0fffff03ffffffffffff8f3ffc00000000000
  | 2, 10 => 0xffff1fcdf83f6cfcbfcbacfe0001c6000f90000000000633c3c003c79cee003cf0000007fff8f80fc1e0060190100303300e30007c8000000000001e1e001e3ce77001e79e61ef80fff8fffe30fccfffc13c00000000660001b787e07e7fc3
  | 2, 11 => 0xffff000000000ffffffff007fe01fffc0fffffff81fffffff3f073f7dcffb33efbefbffffff8e7ffc1bfffffffffe73f0c000f1873b800f30f3cf7c000001fff000001ffe001ef03c3ffc386311fffffc33c20ffe60fe6c81fb67e5965d67f
  | 2, 12 => 0xe3326fc8900000000319f998399b206ed99965f759cc3c3ffc3860003fc30c30c2066660fe6fc1fb6665965567fffff1ccd90376ffffffff001ffe001e3cfff001e79ff9efff3f0733640dd8000000000066660066001bb60640655643
  | 2, 13 => 0xfffff8000ffffffffffe6601c6640f912666806aa633fffc00001cee000003ffc011999f18107e44998209aa800f0f000f1e73b800f3cf3cffe6601c6000f900660006a063333fc73ffe0dff33fff2bf39f8780078f39dc000000007bc
  | 2, 14 => 0x1ccd9037600000000ce7fe0000000e701fe001fe1ef8000380c81f024c0d00d14c066660e7ef81bb666596556730000e3326fc89ffffffffffe0001c1fc0f87f8190191590f0300030600cc0030c30a3df7ffffffffffff8079e79e000
  | 2, 15 => 0xffff1fcdf83f6000000000019998399b206edfffffffffffc003fc001ff0000003cc3ff800000780381c007807867820f0fff0e18c47ff0c30c3fff9998399b206ed99965955fff3333ffffe0ddbfffff2abff80000e7ef8000667df0007fc
  | 3, 0 => 0x700000000f00f05e1e000000e77000001e7800803fc03ffe00fc03fffffc01ffff8f80fc1e00781f81800000001f01f80000f03f0000780001c7fcdf97fe1f81f9ff3c03ff83ffff0ffc3ffff3fe18000007f0001f807e0007800
  | 3, 1 => 0xffffffffffffff0fc0fcfc87fffffffffffffffffe000003fffffc001ff03fc003fc3fff8000078039c0007807987be0000ff0000000ff00000008199f839fbe06fd99f7d95d9cfc3c003c79cee003cf30a3df7800707f03fdff87e07fffff
  | 3, 2 => 0xccff1cfff837fcccb2caace7fffe01fff07fe01ffe07e003fffffffffffff332cb2ab39ffffffffffe1f8000000000000f000f1e003800f3c00cf78000000000000001e78001ef3fffc03ffffffc03fffffc01ffff80660001b7fffffff800
  | 3, 3 => 0xffff00fffffff00000fff00799fe39fff06fe01ffe01e000000383f81f0ffc3f03f3f21f8780066c019b787fe7ffe730000fffe07c3ffffc0fcfffe1e1ffe1c3188ffe187ffe10c000383f8000dbc3f03f3fe180007ffffc01ffffff8007fc
  | 3, 4 => 0xffffe0fe07ffff0fc0ffff86000000000f87e00001f9e00f3330733640dd800000000007fe60e66c81bb7f8007f8000ff00ff0007fc0ff000f30ffc0001c1fc0f87fffffff9ffff3000733000ddb332032ab39ffff8000000007ffffff8000
  | 3, 5 => 0xffff000007fc000000fff0060001fffff0001fe0000000000000000000003c3f03f3fe1e6660e66c81bb66041041041cccc1ccd90376ffffffffce799983f9bf06ed9f97f9559fc0003ffffffffc00000003df7fff8000000000079e000000
  | 3, 6 => 0xf0f000f1e73b800f00f3cf7df801f8000ff81f8001fe1fff3000733640d03332cb28339ffff8f80fc1e00781f80003c0000fffff8000fffc0000ff9ffffffffffffffe000001ff00003fc386301ffc30c30c2080007f8003fe0000000007ff
  | 3, 7 => 0xf1e000000000000001e1e001e3ce77000001e60000000000000000003ffc03c0000007fffffffffffff8007fff00000f1e73b800f3cf3cf7d99983818206ed9810595410ccccf80c81f024ccd34d54c07f87ff870ffe3ff861ff9fff
  | 3, 8 => 0x3333e30007c803334d3553180001ffffffffe00001fffffffffffc386311ffc30c30c208787ffff0fe3ffffe1fe7fc30000e00e00c07f00c00c3083999839fff06ed99fff9559cfc3c003c79cee003cf3cf3c17ffffffffffff8079e0007bc
  | 3, 9 => 0xf0f000f1e73b800f3cffff7e000001e3ce00001e79e01efbfffc000000003332cb2a80066660e66c81bb00000655003ffff000007fff000000000019998399b206ec018600018c0cccf8cc9bf224cc000d40c6667f8e66c81bb667ffe57e73
  | 3, 10 => 0xffccffcd97ff6ffcb2ffafff9998000000001ffffffde003333073f7c0ddbfffff2abff8000007ffc01f807ff8078000f0f1f00180400f0030000019998399b206ed8190191590f3003fc001fd03fc003f83fff8787078f3fdc7879e7fe7ff
  | 3, 11 => 0xf0f000f1e703800f3cf3cf7d9998399b206ed99fff95f9cfffc003c79cee003cf3cf3df00007f8003fe07f8000007ff0000fffffffff00000000ff9800001980066d819019559cc3c3fffffe31fffc30c30c20ffff8e66c81bb787e07e7e43
  | 3, 12 => 0xffff00f1e73f800f3cf3cf7c000001e3c000001e78000003ffc3ffc79ffe000000000007fe60e66c81bb7ffffffd6730000fffff800000000000ff99998399b206ed99f7d9559cfffff80c81f027fffffffcc0000000660001b66659655673
  | 3, 13 => 0xffff000007fffffffffff007fffe00000000000001ffe000000380381f0ffc0303f3c21f878007fff9df8079e79e7beccff1cfff837f000000000000001fffc00001ffffe001ff333fc73ffe0dfffffffffffffffff18003e407fffffff98c
  | 3, 14 => 0xff00000000000ffffffff000000001f80e07de1f81f9ff0f3330733640ddbff2cbfebfffff87f8003fe07ff9e7fe7ff0000fffff8000f0ffc000ff9e1fe01fffe77e01e79e79ef800038cc9bf224ccd34d54c600007f8003fe07f8007f87ff
  | 3, 15 => 0xff00ff0007c00ff000ff0fffffffff9b2ffedffffffffffc000003ffe00fc03ffc03c007fff8e66c81bb7ffffffffffffff1ccd90376fcff2fefce7ff98000000001ff965ff40003c3c00000311c0000030c00ffff8078f3fff8079e79e7be
  | 4, 0 => 0xffff000007fffff0c3fff087fffe01e3ce77001e79fffef80000733640ddb0320322b398787ff870c623fffffffffff0000e0fe07c3ff0ffcfcff87e1e001fbce77de1ff9ffffffc3c003c79cee0030c3ce3df00007ffffc0007ffff8007c0
  | 4, 1 => 0xf0ff00f1e73b800ffff3ff7dfffe399b207ed999659759cccccf8cc9bf224000000000007807f870c6207f86186004100f000ffe003f00ffc00f0019998399b206ed99f7df7dffffc0380001fe03fc003fc3ff80000060c0000006180007bc
  | 4, 2 => 0xffff1cfdf73feffffffffffe01fe01fff007f81fff91f90fc00000001ce0003cf3cf3df00007ffffc0007ffff8007bcffff00fffffff00fffffff7ffe01fe0000001fe001fe1ff3c3c003c79fefc03cf3fffdfffff8fe6fc1fb66659655673
  | 4, 3 => 0xffcc1ccd90376cccb2caace7fff8399b206edfff7dffd9cc3c3ffc387fffffc30c30c21ff807f8003fe0660007d87ff0000000000000ff0c30c3083fffe399b206edfffff9559cc0003ffffe000003cf00000066660e66c81bb7ffffe557ff
  | 4, 4 => 0xf0f000f1e738000f3cf3cf7dfe01fe000ff81fe001fe010ccccf8cc9bf22400c30c50c67fff8e66c81bb67e5fe5d673fcfc000000000ccfbefbe0001e1ffffff188fffffe187ff7fffc000000003ffcf3ff0007800700003fc0000007987be
  | 4, 5 => 0xffff00cc00036c0c80c8ac87e00001e3ce77000001e61efbffffffffffffc00003ffc0180000078f39dc0079e0007beff03ff020ffc1ff041ff1ffff9f839fbe06ed99f7df7dffc0003ffffe301fffffc30ffe8000707f03e1ffffffffffc3
  | 4, 6 => 0xf00000f1e000000f3cf30f780001fffff0001ffffe001ff3fc3ffc001ff03fc30ffcfffff99ff8003fe4ff8007faffff0f000f1e73b800ffff3ff7dfe01fe000ff81980019419cffffffc001fffffc003fffffff80000003fe0000007f8003
  | 4, 7 => 0xf000ff0007380ff000f30ffc000001e3c000001e79e79efbfc03fc001ff03fc003283ff8000000000000000000007ff0000000000000fffff000ff80001ffffff801ffffff81fff3f3c733640ddbff3cf3af39e6660e66c81bb00659005000
  | 4, 8 => 0xffffff0e1ffff00000fff087fffe3e03f07801e0000600f0033003ffe00d803ffc02800007f807ffc01f80000000000ffff000007fff00000ff00079998399b206ed99965fff9cc000383c01f0e3c3c03f33e1f87f8078f39df8079e79ffbe
  | 4, 9 => 0xffff000000000fffffcaa0000001c0000f80000000000003c3c003c79cee3fffffcf3df7ffffff8f3ffc7fffffffffff0f000ffe73bf00ffcf3ff7de1e1fffffe77001e79e79efb3330733640ddbffffc00000667f8e66c81bfe6659657e73
  | 4, 10 => 0xc0cff0e18046ff0c3082083999839fb206ed99f65955fcc000383f81f0fffff03f3fe1ffe60e66c81bb7fff97ffe730303e3326fc8933041041319ffffffffffffe000000000003c3ffc386311ffc30c0002000007ffffc01ffffff807ffc
  | 4, 11 => 0xff00fff007ff8fff00ffcfffff98399b206ec00000000003fffffc386311ffffffffc2087878000000007f8618618000f0fff0e18c47ff0000c0083fe01fe000ff81e0001fe1ffc000383ffff0ffc3f03f3fe1ff807f8003fe07ffffffffff
  | 4, 12 => 0xfff0ff0007fc0ff000ff0fffe1e001e3ce77001e79e79ef8000383f81f0ffc3ff3fffffff807f8003fe07f861ff9fff0000ffffffffff0fc0fcffffffffffffffffffe001fe00000003ffffe311fffffc003fefe007f80039e07f8007d87ff
  | 4, 13 => 0xe0ffffc3ff0ffffcff87818001e3ce67001e79e59ef803c003c7800e003cf00300078000000039c00079e7987be0000e0ffe7c3ff0fc0fcff87fffe01fff007e01ffe01e003c00003c01cee000003cc3df78780078f00000079e0007bc
  | 4, 14 => 0xfffff8000fffff00fff80001fe0000001ffffe00000333fc7337e0ddb332ff2ab398000707f03e1ff87fffe7fc3fcfc1ccd90376cccb2caace7fffffffff0001ffffe001ff0000383f81f0ffc030030c2087867f86086237f841061041
  | 4, 15 => 0xe0cc07c36f0fc0fcff87e001fe000ff01fe001fe1ffc0003ffffe0003ff2c8003fe7fff8f80001e00781f81803ccc0c1c0c10346cc082ca2ce7e1e001fffe77001fffe79efbfc03ff301ffdbfff03fffff8000707f03e1ffffe1fe7fc3
  | 5, 0 => 0x1f01f83c0000000000780001fffff0001ffffe187ff400000330000d80000000321f8787fffff9dc7ffff8007fcffff00f1e0000fffffffff79e00001e3ce70001e78001ef33330733640ddbf3fcbfbff9ffffff8003fe07f8007fffff
  | 5, 1 => 0x3f3fff0e1fccfff0c33d70820001c1fc0f87fe7f9bfbff3ffffc7c0060f003c00c0c0007fff800003fff800007fffff0000fffff8000ccfbe000ff9fffe399b206ed99f7df7d9cc0003ffffe0003ffffc003ff8000707ff00007ffff8007fc
  | 5, 2 => 0xff00ff0007fc0ff000ff0f7c0198019b2006d8196591590c0003ffffffffc00000003ff8000007f0001fe07e0647e430f0fff0000c40ff0c30c3083fffffffc0fffe0000000000003fc03ffe00fc03ffc03fde00000000000000079e000000
  | 5, 3 => 0xffff1f01f83c00003c030079fffe000000001ffffff9e003f3f07337c0fdb332fb2eb3ff8600078f39d80079e79c7be00001ccd90376000000000001e7ffe7cf189ffe79e18e1073330733640dd80000308319000780070c00380061801800
  | 5, 4 => 0xf0f000f1e000000f3cf3c001e1e001e00e77001e79e79efbf3f0733640ddbfffffefb39fffffffffc1bb7ffffffffff0000e3326fc8900000000001fe01fffffff81fe001fe1ffffffc700640d003c0fc0c0187e7e0e66c81bb7e7ff7ffe73
  | 5, 5 => 0xff00000003f0000000f001fffffffffffffffffffff9cfffffffffffffc00000003ff80007ffffffff80000000000c000000000300c0000ca0ce7fffe399b206ed99965fff9cffffc73f7c0ddbffffffffff80000078f39dc0079e79e7be
  | 5, 6 => 0xff00ff0007fc000000000f78000001e00e07001e01e19ef8ccc38cc19f220ccc30d50c61999f19937e44981a01a2980f3f300f1e7fb900f3cf7df7dfe0001980006dff901ff590f3000700000d00000030831978780000000000079e79e7bc
  | 5, 7 => 0xcc07c3fc0c80fcfc87fe01ffffffffe00000000000000003c78000003cf3c33de7ff87ff8f3ffc7f8007f87fffffffffffffff00fff00f001e1e1fffffff7ffffffffffffc00003c79ce0000003cc3df7fff800000000667df7df000
  | 5, 8 => 0xfcfc1ccd9037600f3cf3c0000001c1fc0f87e00000001f0ffffc000000003fffffcf00000000000000007f8007f87ffff001ccc00376fffc0fffce7fe01fe000ff81fe001fffffffffc000000003fffffffc007f807f8003fe07f8007e07ff
  | 5, 9 => 0xff0001f80000003f000001ffffc0000f801fffffffff0c000003ffe00fc000000000078780078f39dc0079e7867beff00ff0007fc0ff000ff0fff8180399b206ec018618519cffffc000000003ff2cbfe8007ffffe7fcbfbfffffffffff3
  | 5, 10 => 0xffff000000000fffc0fff001fffe000000001e1ff9ffe0033330733640ddb332cb2ab39fff87ff8f3ffc0079e79e7be3333e3326fc89000003553199998399b206edff9e79d79cc0003ffffffffffc30c30ffffffffffffffff800007fffff
  | 5, 11 => 0x33e3326fc890034d005319e1e0000000001fffffe78000000003c78000000000003de7fff807ffc01fffffffff80000001ccd90376cccb2000ce7e1e1ffffffffe01e79e79ffc000003c79cee000000003df0000719937e44800000007ff
  | 5, 12 => 0xffffe0ffe7fbf00000000001999e399f306ef999e79579cfc3c00330000db03ef3efb2180007ffffc0007ff9e0007fc0000e0fe07c3ff0fc0fcfffffffe000000781fffffffe000cccf8cc9bf224ccd34d54007ffffffffffff80000018000
  | 5, 13 => 0xe00007c3ff0000fcff87e1e601e7de77201efbe7befbfffffffffff00000000000066660e66c81bb7fe5965567300ff00fff803f00fff000001e1e001e3cfffe01e79e79efffc03ffc79ff03ffcf3fc3ff80007ff8f00007ffff8007fc
  | 5, 14 => 0xff00ff0007fc0ff000ff0ff800000000000001e07e0600f3fffffc3863f1ffc30c3cc20fffff19937e44ffffffff800ff00fffffffc0fffff000ff801fe01fff007e01e78018003fffffc0000003fffffffffe0000707f03e1f807e0007800
  | 5, 15 => 0xe0fe07c3ff0fc0ffff8799983800006ed980019559cf3333ffffffdfc00000000007f80700003e007f8007f87c30000ffffff038ffffff0cffc6061c064cf912606986aa633c3c000001ce0003cf3cf0000787ff870c623ff861861800
  | 6, 0 => 0xc0c1ccc10076ccc82c8ac860001fe1c3188e00000000107c3c003c79cee3ffffffffff80000000000000079e79e7be0000e0fe07c3f00000000f87fffffffff0001fffffffe0033330733640ddb332cb2abff8000719937e04999a69a298c
  | 6, 1 => 0xffff00f1e73b8ffffffff000000000000000000001ffe00f3330733640ddb3f2ff2eb3fff807f8003fe07ffffff87ffffff1ff1f83c00ff3f030f799f9e3f9b306ed9f9679559cc03f003f7c00f803ef8038007fff800003fff807fffff803
  | 6, 2 => 0xff00fff803f00fff00f001e1e001e3ce77001e79e79ef0000003c00000003c00003c00000707f03e1f800007e78030000ff0e18c47ff0c30c3083fe01fe000ff81fff81fffffc3ffffc38631fffc30c33c20e6667ffffc1bb00000000000
  | 6, 3 => 0xfffff0ff8c47ff0ff0c3083fffe00000fffe00001e780083c03fc380311ffc30030c20ffff8000000007fffffff841cc001ccd90376cc000ca0ce7fe01fe000ff81e0001f81f0c0000000000003ffffffffffffff800003fff800007ff800
  | 6, 4 => 0xff00ff0007fc0ff000ff0fffe1fe01e3fe77001e7fe79ef83ffc7fffe01fc3fffc03c0019ff807fffe5f807ff9af800000000f00000000f00000f79fe01fe000ff81fe001fe1f0f3330733640dd80000000339807f800000000007ff807800
  | 6, 5 => 0xfffffffffffffff0c30c30821e1ffe1c3188e00000000003fffc0000000003c0fc0c0000787fffffffffff861861ffff0f0fffff8000ffffff3cff8000000000000000000000003fc3ffc007ff03fc00ffc3fff8780078f39dc0079e79e7be
  | 6, 6 => 0x7fff000000000066667c664df9126669a000630cc038cc9bf200ccd34d40c600007fffffe1f800000007ffcccc1cff9037fccff2cafce7999839fff06ff999659559cffc03ffffffffffc003fc3ff80000000000007fffffe7fff
  | 6, 7 => 0xf0f0e0ffe7fbf00f3cf3cf7d9999ff9b206edff965955ffffffc73365ffff332cbfff3980007ffffc0006665900067000ff00fff803ffffff0cf083e00000000e70001e01e79efbfffc000000003ffffffffff80000000000007fffffff800
  | 6, 8 => 0xffccffcd97ff600000000001e1e001e00e07001e79e79e080000000000000ccd34d54c67ff87fffffffc7ffffffe7fff0f0e0ffe7fbff0fc0fcff87ffe1ffffcffffffff9ffffff3333f3fe5fdfff3fcbfbff9e7e7ffe7cc7bbffe79e75e73
  | 6, 9 => 0xffcd90000ffcb2000ff9e1e1ffe3ce771ffe79e79ffbff33fffffffdbffffffebff80007f800000000000000000ffffffffffffffffffcaaffffffffffffffff99f7df7dfffffffffffffffc03c03c33c166667ffffffffe66596557ff
  | 6, 10 => 0xffffe0fe07c3ff0fc0fcff87f998399b2e7ed99965f75ffffffffff81ffffffffffffffff807fff03fffff8007f87ffff001f00003c00f000030079fe01fffff0001ffffffe1ff3fff3fff7dfffbffefbffbffff80707f03e1ffffe07fffc3
  | 6, 11 => 0xffffe0fe07c3fffffffff001ffffffffffffffffffffff0ffffffffffffffffffffffff80000000000007f800000000fcfcfcfff7ffffcffeffffffe1e00003c0700000780600f3f3f073f7dcffb332cb2ab39ffffffffffffffe7f97f7ff3
  | 6, 12 => 0x330032680090034d005001fffffffffffffff965ff5ffffc00000000003fff03ffc007e7e0e7efb9ff00000000000f0f0e0ffe73b8f0ffcf3cffdfffe000000001e1f81f9e003fffffffffcee3ffffffffff78780078f39dc787fe7fffbe
  | 6, 13 => 0x3333000007c8900000355001e1e0000000001e1ff9ffe0000003fff800003fff00003fe66667ffffffbffffffff7ffffffffffffffffffffff3cffdfffffffffffffe1ff9fffffffffffffffffffc3f00003e07ff80000000007ff9e7fe000
  | 6, 14 => 0x303e30208c0133041041001fe01fffc0ffffe1f81f9ff0ffc03fffffffffffffffffffff807fff03fff80000000000f0f000f1e73b800f00f0cf05ffffc1fc00001fffffffff03fffffffffffffffcf3ff3fffffffffffffe07ffffffffff
  | 6, 15 => 0xf0f000f1e73b800c30c28c65ffffffffffffffff81fffffffffffffffffffc3f03f3c007ffff07f03e1f80000000000ff00000000000fffffff0001fffffffffffffffffffffff3f3f3fffffcffbfffffefbfffffffffffffffffffffe7fff
  | 7, 0 => 0xff0000000000000000000001ffe001e3ce771ffe79ff9efbfffffffffffffc0003f03e1f87800000000000000000000ffffe0ffe7fbffffffffffffe1e1c1ffcff7e00000000003c3c383f81f0ffc3ff3fffe1ffe67fe6cbffb66659655673
  | 7, 1 => 0xccccfffff8376cccb2caace7fffffffffffffffffffffefbfffffffffffffffffffc3ffffffffffffe1ffffffffffffffff00f007038fffffffff05fe01fffc0ff81fff81fe1ffc0003ffc780003ffcf0003fe7fe67fffcbfffffff97fffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff00ff54a7fd2ff514ff0fffc9c8dbfbc6fedabf79b75ffffffe4aad720b7fffffffd4a7fffc955ae416ffffffffa94fffffffffffffaaaebacfad7ffff2556b905bfffffffea539001b5528df4b554536c3fffffffffffffffd5575d67d6b
  | 0, 1 => 0xaaaafffffa280aaaeb000ad0aaabd1fc0faff4158159f50eaaaa4aad60003ffffd4c14a2aaad47702ebff87e07e7ec3a0004550a228055514530f79ffffffffffffffffffffffff9001b5528df4b554536c3ffd05022f8f11402af9e2987bc
  | 0, 2 => 0xaaaafffffa280fffff530ff8aaab51dc0baffe1f81f9fb0fc00115429ce4155453cc3df7ffffffffffffffffffffffff5f5edffe7ffff5ffcfffffe8800508802aa58080190190fb001f5528df4b754536c3fffafaf6fff3ffffaffe7fffff
  | 0, 3 => 0xcc003c4481752cc410ca0ce68888519802aed8190191590c0001b5528df4800000002b5ffffc955ae416ffffffffa94f0f045f1e73b855f3cf3cf7dfe01fea94ffa5540015815ad5556a3b8175ffc3f03f3f61fffffffffffffd5575d67d6b
  | 0, 4 => 0xcccc3ccd91776cccb2caace7fe01fea94ffa5fea29fe1ffffffe4aad720b6aabaeb3c002aaad47702ebff87e07e7ec3cccc38cd11576cccb2caaca7ffff75debbaffffffffffb5f9391b7f78dfdb57ef36ebffaaaaf47f03ebff87e07e7fc3
  | 0, 5 => 0x55514530529ebebdbffcffffebff9ffffffb001f5528df4b754536c3ffffffdd77aeebfffffffffed700ff00ab5802d00aeb00f001ffff75debbaffffffffffb5ffc02480012003fd453fc14a7a8076aa53fe97aa8a7f87ff
  | 0, 6 => 0xecec7dfdf37f6ddfbedbaffffe01fea94ffa5fea29fe1ffd7d7ee838775fea830eb3c21a222347e01abb687c06c57c3c4c42ccd81776c4cb0caace75555aff7f4501ffffea61ef15556a3b8175ff83b03b3f21aa80742a03ea9782807e07c3
  | 0, 7 => 0xfffbaaf58c6faaaeb0cf0828888519802aed0110111510d55540000175fc00002b3c01d5007faa511407fa8a2987fcffffbeefddf7fffffffffdefdc01fea946fa5fea29b61ffeaaab5fefe8a03ffffd4c3de7ffffffffffffd5575d67d6b
  | 0, 8 => 0x6d54a37d200000000ad7ea01daa94ffa5eaa29fe1ffffffeebbd775feaabaeb3e21fffffffffffffd5575d67d6b5555a8ee05d7ff0fc0fcfd86aaab51dc0baffc1d81d9f90fffffebfd7f5ffffffffffebaaaad47702ebfd0560567c43
  | 0, 9 => 0xf0004550a739055514f30f7d9800788902ea5988219419cfbbbaebbd655dbfffff6eb6baaaac05502416f87e07e7a80000000000000055514530528aaab51dc0baff4158159f10f1310b33605ddb132c32ab39e6661c6688abb66659655653
  | 0, 10 => 0xfffffffffeaadaaaebacfad19998799b22eed1114511518eaaabffffe8a03ffffd4c3fe7fffdf77eefbfffffffffef7ccc03cc581772888208888c7f9e079cb8aef5bbe79f79bdffc02f91217d4bfd453fc37bf86022e8d39d82ae9a79c7be
  | 0, 11 => 0xcccc3ccd91776cccb2caace755542e03f05001e07e0600f3ffffffffffffeaabaeb3eb5ff807faa53fe97fa8a7f87ff5555e8fe07d7ff0fc0fcff87e01e8ab57e72aaabafe67efbfffffffffffffffffffffff9999e19937444999a69aa98c
  | 0, 12 => 0xaaaafffffa280fffff530ff81e1faeb57772b541861874abfffffffffffffebfaff3ff5f7001fa250be967a0a65867ff5f5acefc5f7ff5ffcfffdefe1e08be3ce770abe79e79efaaaabffffe8a03ffffd4c3fe2aaaf47f03ebff87e07e7fc3
  | 0, 13 => 0xecec7dfdf37f6ddfbedbafff9998799b22eed999659559ceaaabebfd68003ffffd4c3ea66601e62c0bb966618654673ffffffffffffffffffffffffffff7ddfbbeffffffffffbdfeaabfffffce43fffffcc3ff7a8022a853fe92aa8a7f87bf
  | 0, 14 => 0xaaaa1701f82800f03f030078aaabd1fc0faffe1f81f9ff0eaaaafbbf60803ffffd4c37a7ffffffffffffd5575d67d6bf0f004e1c533855f3cf3cd6dfffffffffffff555d759f5ad5557a3f81f5ffc3f03f3fe1e6661e66c8bbb66659655673
  | 0, 15 => 0xf0fba0e18c47aa0c30c3083ffff2556b905bfffffffea53fc03fd529ff4bfd453fc3ffffffc955ae416ffffffffa94f0f045f1e73b800a28a0ca54aaabd1fc0faffebfa9ffff5f3330f33645dda2228a22a31d5557ffffd1407ffffa987fc
  | 1, 0 => 0xa0aba0e18000aa0c3000080aaab51dc0baffe1f81f9fb0c0001b5528df49554514c3fffffffffffffffd5575d67d6bfc007d54a77d2dd514fb0fffc1c08be3c6760abe79a71efbd7d7b7ff9fffe82ba2b3eb5ff804900024007fa8a7f8294
  | 1, 1 => 0xfafaffffff3b8aaaeba0cad5e1e08be3ce770abe79e79efb3330f33645ddb332cb2ab39f80022a8539c82aa8a7987bef0f045f1e73b855f3cf3cf7d9998799b22eed999659559cf3000f11205d4a2000220231ff807faa53fe97fa8a7f87ff
  | 1, 2 => 0xf0f045f1e73b855f3cf3cf7d5555fffff4501ffffea61ff02aaaeabd60002aabac00020782822a8539dc2aa8a79e7beff00ff54a7fd2ff514ff0fff9800788902ea5baa29b61bdfd55515429fffd55453fffdfd5550b80fc1402fa9fa982bc
  | 1, 3 => 0xcc803cc581752ccc30ca0ce7e0008aa14e720aaa29e61efaaaabffffe8a03ebfad403f4787fa2fdff9deaaffff9ffbe5a5aba0e1d138aa0c3a0c085d9d8fbfbe6fed115551155affffe4aad720b7fffffffd4a2aaaf47f03ebff87e07e7fc3
  | 1, 4 => 0xaaaad7fbfa280fffff530f799910799b22ea5999659419cfb803fd528df4bfd4536c3fffffffd7fafebfd5575d67d43ff00be4485f52ee410ee0ce7fffffffffffffffffffffffd5557a3f81f5fe82b02b3ea1fffffd7fafebffffffffffd7
  | 1, 5 => 0xf0f000a14402855f3cf3c529ffffaff7ff77b555d759f4abc3c117c79cee157cf3cf3df7f807faa53fe97fa8a7f87ffffccbecd95f76ffdb6ffadeeaaab51dc0baffebfa9fffb5f3000f11205d4b754536c37bd5557ffffd14055575800568
  | 1, 6 => 0x555585aaa4aadf0fc0fcf551ffffffffffffffffffffffffffffffffffffeaabaeb3eb5aaaad47702ebff87e07e7ec3ee00ff54a37d2ff514db0ffffe01fea94ffa5fea29fe1ffffffefbbf77dffbbbefbbf39807fa0ddbd05680575807908
  | 1, 7 => 0xcccc3ccd91776cccb2caace7ffffaff7ff77bffffffffefbf001f5529df4b75453ec3ffffffffffffffffffffffffffffffbeefddf7faaaebacf8c755542e03f0500140560000a3c3c117c79cee157cf3cf3df007f8055ac016aafffa9fa94
  | 1, 8 => 0x55aae8555fd52f052bfc0f86aaabd1fc0faffe1f81f9ff0c0000000000000000000000076503efaf1be96ef9e6d87ff5555a8ee05d7ff5fd4fffdaf5554ae23f4500140560004a2aaabffffe8a03ffffd4c3fe7fffebfdff556fffffffffbc
  | 1, 9 => 0xf0f045f1e73b855f3cf3cf7d5554ae23f45001e07e0604f3fffffffffaab7fffffffffe2aaaf47f03ebff87e07e7fc3cc00384401552cc410ca0ca79800788902ea5988219419cfffffebfd7f5ffffffffffeb800036aa51be92aa8a2987ff
  | 1, 10 => 0xf05045f0a73b855f14f3cf7de1e08be3cc550abe79e79ef3c3c117c79cee157cf3cf3df505076fff11407affe2987fcccc03cc581772ccc30ca8ce6aaab51dc0baffe1f81f9fb0eaaaa4aad60003ffffd4c14a7fd57ffffffe955575d6056b
  | 1, 11 => 0xff00ff54a7fd2ff514ff0ffe0001d1fc04001e1f80a01f015555b5529aab400002b3eb47d7d7fffff9dc7fffff9e7fef500ed54a7fd2f5514ff0ffeaaabd1fc0faffe1f81f9ff0eaaabffffe8a03ffffd4c3fe09ffc155ae41691575927800
  | 1, 12 => 0x6d54a37d200000000ad74b4a8be3c5d8eabe78be7ef7c3c117c79cee157cf3cf3df2aaaf47f03ebff87e07e7fc3ffffffffffffffffffffffffffff2556b905bfffffffea533000f11205d4b3104328339ffffdf77eefbfffffffffef7
  | 1, 13 => 0xfffffffffeaadffffffffff80000000000000aaa28a60a53c14117c29cee157c53cf3df7afaa2f8f3fffaaf9e7fffbfffffbeefddf7fffffffffdefffff7ddfbbeff555d759f18f3000f11205d4b3104328339a200142200aa940000440443
  | 1, 14 => 0xffffbaef5dd7fffffffffdaffe017c890bea55400158118c0003a3f808003c3f01403e055554955acaa97ffffa98297444428cc01576c0c80c8ac87e1e08be3ce770abe79e79efbfffe4aad720b7fffffffd4a7fffdf77eefbff777df77e73
  | 1, 15 => 0x5555280405d7f00000acf08600000a0140500000000000a33330f33645ddb332cb2ab39ffd55f77eefa97ffffff86f7ffffffffffffffffffffffffe0008aa14e720000014014ab3330f33645dda2228a22a31aaaaf47f03ebff87e07e7fc3
  | 2, 0 => 0x5555e8fe07d7ff0fc0fcff87e1408be3ce720abe79e61efbbbbbffffedfdbfffff6ebffff805f2242fa97fa8a7f86f7ffffffffffffffffffffffffeaabdbfd4ffffebfa9fffffffffefbbf77dffffffffff7b807f8055ac01680575807800
  | 2, 1 => 0xee00be4481752ff514db0defffff75debbaff555d759f10eaaabffffe8a03ffffd4c3fe7fffffffffffffffffffffff5a5a52f01f1385af03f0cf05ffffaff7fd55bffffffffef3f000f11215d4b75453ec37b8000162240ba900000000463
  | 2, 2 => 0xfffffaff5fd7ffafebfcff87fe01fea94ffa5fea29fe1ffc0001144288a0000000000947fffdf77eefbfffffffffef7ff00ff54a7fd2ff514ff0fffe1e08be3ce770014514194a803fdb7ffedffc02bac03eb5ff807faa53fe97fa8a7f87ff
  | 2, 3 => 0xf0fba0e18c47ff5d75f35abffe17dcb8bef5ffe79ff9bdf800115428ce41554534c3df2aaa800002ebfaaa8a7ffa97fff0fff5e7ffafff3cffcfffffff7ddfbbeffffffffffbdffc03fd529ff4aa8002b02b5ffd57ffffffe97ffffff87ff
  | 2, 4 => 0xf00000000400055514f30528ab540156bbaa4015d758000fd7d7b7ff9ffffd7ff3fffffff805d2202ea97fa8a7f86d7f0f028a54446a55f3cf3c5abffffffffffffffffffffffffffff5feffeef7ffffffffdf787822f8f39dc2af9e79e7be
  | 2, 5 => 0x5555e8fe07d7fa5ad4affaae8888519802aedabb29b75b5fbbbafbbf65ddbfffff6eb7bd5556bfdfd1407ffffa987bcffffd7fbffbbdfffffffff7c1fe1754a818d555450198107fffffffffffffffffffffffffffebfdffddefffffffffbe
  | 2, 6 => 0xccc03cc581772ccc30ca8ce7e0008aa14c500aaa29e61ef3fffe4aad720b6aabaeb3c0077555f77ecba97ffffed86f7ff00d750a7b90ff514ff0f7c1e01740801885540001801055556a3b8175ffc3f03f3f61aaaa946602ebfe0640767e43
  | 2, 7 => 0xcccc3ccd91776cccb2caace79980798b02ee5998619519cc03fdb7ffedffc02bac03eb5ffffffffffffffffffffffffaa55ff54a22adff51453fff80000822044100000000004233330f33645ddb332cb2ab39aaaad47702ebff87e07e7ec3
  | 2, 8 => 0x5555000005d7f55514fff52fffff7ddfbbeffffffffffbdffffefbbf77dffffffffff7b807f8055ac016aafffa9fa94f5f5edffe7ffff5ffcffffff5555fffff4501ffffea61ff17ffeeabd775feaabaeb3c21f7774955ac0127ffffedd294
  | 2, 9 => 0xaafffffffa2adfffff53fff801540156b0000015d6000002aaab5fefe8a03ffffd4c3de7e7e1e76eabbf6efdf7df6f7ffffffffffffffafebfcffd7bbbb79df2befff9fe5fdfbcd5557a3f81f5ffd7f53fffebfffffffffffffd5575d67d6b
  | 2, 10 => 0xeeee3fcdf97f6cfcbfcbacfe000082204410000000000423c3c117c79cee157cf3cf3df55550b80fc1400701d8100383300c3102688022000240211e1e08be3ce770abe79e79ef80ffe0aad620b48abac13c002222146600abb686c06c56c3
  | 2, 11 => 0xffff92ab5c82dffffffff529feabfffd4fffffffa9fffffff3f1f7f7ddffb77efbefbffffffdf77eefbfffffffffef7f0d045f1a73b855f34f3cf7d41548bf7f4500abffea61ef03c3ee8386311ea830c30c20f7661fe6d8bfb67e5b65d67f
  | 2, 12 => 0x41102208000000000211f998799b2aeedbbb6df75bdc3c3ee83862016a830c30c2066661ee6d8bfb6665965567bffffbeefddf7fffffffffdefebe08be3cfff4abe79ff9efff3f0f3b755dfa22aaaa3a31a222146600abb60640645643
  | 2, 13 => 0xaaaafffffa280fffff530ff8662386644d112666886aa63155540000164f400002b3c010989c1010640491020922800f0f045f1e73b855f3cf3cf7c660186204d100662086a063333fcf3bf65dff33bef2bf39f87822f8f39dc2af9e79e7be
  | 2, 14 => 0x2c4481752000000008c7fe01aea14f721fea29fe1ef8444700c81a024c0d00d14c076763efef9bfb6675d65577b000041102208055514530738aaabd1fc0faffc1d81d9fd0f830117468cec1574d34e3df7fffffffffffffffffffffff
  | 2, 15 => 0xeeee3fcdf97f68a8ab88a8d79998799b22eedbbb6db75bdfc001b5529df4955453cc3ffa82820780389c287807867820f0fba0e18c47aa0c30c3083d998fbbb66fedbbb6db75fffbbbbffffedfdbfffff6ebffd4543efef91406efdf2987fc
  | 3, 0 => 0x500040500711050500f00f04a0a000000a2700000141800803fc02ad600b402bac03c0055550b80fc1400781f81803caaaa1701f82800f03f030078aaabd3fc4fbffe1f81f9ff2d57ffa3fd7f5ffc3faff3fe1802a80550001680560007800
  | 3, 1 => 0xffffffffffffffafebfcffd7fffffffffffffffffffffffffc03fd529ff4bfd453fc3fff80022f8539c82af8a7987be0a00ba0400000aa00000008199f879dba2efd99d7595d9cfc3c117c79cee157cf3cf3df7aaaf6ff53ffffafea7fffff
  | 3, 2 => 0xccff3cefd977fccefbcafce601fe0156b005a015d601e003fffffffffffffbbbefbbfbdfffffffffffffd5575d67d6ba0f045f1e22a855f3c53cf7941408be3c4500abe78a61ef157fc02ad775fc02baeb3c01ffffdd77aeebfffffffffed7
  | 3, 3 => 0x5555000005d7f00000acf00799fe79dfb2eff115d711f18d5557a3f81f5ffc3f03f3fe1fafad677e2fbffaffe7ffef7ff55fffea7ffffffd4fffffe1e1f741c3188f541861861055557a3f81f5ffc3f03f3fe1d5557ffffd1407ffffa987fc
  | 3, 4 => 0x5555e8fe07d7ff0fc0fcff86aaaa00000bafe0000159e00fbbbafbbf65ddaaabae22a31ffe65f66cafbb7fedb7fd6f7ff00ff54a7fd2ff514ff0ffeaaabd1fc0faffebfa9ffff5f3110f33205ddb332432ab39ffffc955ae416ffffffffa94
  | 3, 5 => 0x5555000005d7f00000acf0075555fffff4501ffffea61ff00000000000001414014014066661e66c8bbb44451445463cccc3ccd91776dddb6dbadefdddc7f9bf2fed9f97f9759fc0001b5528df4800000002b5ffffc955ae416ffffffffa94
  | 3, 6 => 0xf0f045f1e73b855f3cf3cf7dfa01faa94ffa5faa29fe1fff3220f33645d4b332cb28339d5550b80fc1400781f81803caaaafffffa280fffff530ff9fffffffffffffffffffffffc3c3ee8386311ea830c30c20800036aa51be90000000056b
  | 3, 7 => 0xa0a045f1e228000a28000a51e1e08be3ce770abe79e79ef80000000000000000000000055557ffffdbe97ffffa987fff0f045f1e73b855f3cf3cf7c9898701822aed1010511410ccccf08c93a024ccd34d54c27f87ffaf5ffebffaebff9fff
  | 3, 8 => 0x3333c3326e8893334d3553180000daa946fa4000000015affffeeabd731beaabaeb3c20afaffd7f0febffd7e1fe7fc30505a80e00c47a00c00c308399dc79dfb2eed99df79559cfc3c117c79cee157cf3cf3df7fffffffffffffffffffffff
  | 3, 9 => 0xf0f045f1e73b855f3cf3cf7de1408be3ce720abe79e61efbfffe4aad720b7bbbefbbd0866661e66c8bbb444514454635555000005d7f00000acf0079998799b22eed999659559cccccf0cc9ba224ccd34d54c6667f9e77ecbbfe677de57e73
  | 3, 10 => 0xffccffddb7ff6ffdb6ffafffffff2556b905bfffffffea53bbbbffffedfdbfffff6ebff807f8055ac016805758078000a0a1200180000a0030000019998799b22eed9194591598ffc03fd529ff4bfd453fc3fffaf876faf3ffd7af9e7fe7ff
  | 3, 11 => 0xf0f045f1e73b855f3cf3cf7d9998799b22eed999659559cfffc35fc79eee3ffcf3ff3df55007faa51be97fa8a2987ff00006d54a37d200000000ad78888599902eed899219559cc3c3ee8386311ea830c30c20ffffdf77eefbffd7f5fe7ee3
  | 3, 12 => 0xf0f045f1e73b855f3cf3cf7d41408be3c4500abe78a61ef3ffc3ffd79ffeaaa8a2b32b5fff75f77eefbb7ffffffd6f700006d54a228000000000ad1d9d879dba2eedbbf7db75bdfffff4aed7a0b7fffffffdca2222146600abb62648655653
  | 3, 13 => 0xffff92ab5dd7fffffffff52eaaaa00000905a0000159e0015556a038175fe80302b3c21f87822f8f39dc2af9e79e7beccff3cefd977f88aeb88f8c75555fffff4501ffffea61ff333fcf3bf65dff77fff6ff7bffffe9ddbf456ffffffffb9c
  | 3, 14 => 0xffff92ab5c82dffffffff528aaabd1fc0faffe1f81f9ff0f3330f33645ddb776db6eb7bfff87ffaf3ffd7ff9e7fe7ffaaaafffffa280fffff530ff9e1fe8bf7fe77aabfffe7fef8000104408820044410440c6000036aa51be92aa8a2987ff
  | 3, 15 => 0xff00ff54a7fd2ff514ff0ffffffffffffffffffffffffffc000000000000000000000007fffdf77eefbfffffffffef7ffffbeefddf7ffeffbfefde7ff99251229049ffb6dff4a50141400000311c0000030c00fafaa2f8f3fffaaf9e7fffbf
  | 4, 0 => 0x5555000005d7f00000acf007ebea8be3cf77aabe79fffef91110b33205ddb0320322b318787dd070c623ffaebaf9ad5f5f5e8ff47d7ff5ffcffffafebebdbffcffffebff9ffffffc3c117c79cee157cf3cf3df55557ffffd1407ffffa987fc
  | 4, 1 => 0xf0ff45fbff3bd55ffff3ff7d9998799b22eed999659559cccccf0cc9ba224889249148407855d070c6215506186004100f500ab4002d00ae800f0019998799b22eedbbb6db75bdffc03fd529ff4bfd453fc3ffd04022e8d11402ae9a2987bc
  | 4, 2 => 0xfffffffffffffffffffffffe89fe51deb2aff81dd791f90fc00115429ce4155453cc3df55557ffffd1407ffffa987fcf5ff45fbfffff55fffffff7ffe01fea94d501fea29fe1ff3d7d517c79fffd57cf3fffdff7771fe6fcbfb6765de5567b
  | 4, 3 => 0xffccbecd95f76eecb2eeace7fff97ddbabefdfff7dffdbdc3c3ee8386755ea830c30c21ff807faa53fe97fa8a7f87ff000000000000000000000001ffff7ddfbbeffffffffffbdeaaabffffe8a03ffffd4c3fe66661e66c8bbb6eedb6dd6f7
  | 4, 4 => 0xf0f045f1e73b855f3cf3cf7cbe0174080baa55400158010ccccf0cc9ba224ccd34d54c677771f66ecbbb67e5fe5d677fcfc10a95402cddfbefbe5295f5ffffff5d8fffffebe7ff7fffe4aad720b7fffffffd4a7a8076aa53fe97aa8a7f87ff
  | 4, 5 => 0xffffbaef5dd7feaeebecfc87e0008aa14e720aaa29e61efbffffffffffffeaabaeb3eb5d05022f8f19c82af9e2987beff03ff56affd3ff555ff1ffff9f8fbfbeeffdbbf7df7dffebebfffffebb1fffffd7cffeaaaaf47f03ebffafea7fffd7
  | 4, 6 => 0xf0a045f1e628055f3cf30f795555fffff4501ffffea61ff3fc3ffd7afff5ffd75ffcfffff88ffaa53fedffa8a7faffff0f045f1e73b855f3cf3cf7dfe01fea94ffa5dc821dc1deffd57fd529fffffd453fffffaa80000002ea900000560003
  | 4, 7 => 0xfa00ff54a7390ff514f30ffd41408be3c4500abe78a61ef3fc03fd529ff4bfd453fc3ff800000000000000000000000000000000000055514530529ff55fffffffa5ffffffe1fff3f3efb3e67ddfbb3cf3af39e6661e66c8bbb44451445463
  | 4, 8 => 0x5555280405d7f00000acf08755542e03f05001e07e0600f003b802ad6009002bac02800007f8055ac016805758078005555000005d7f00000acf0079998799b22eed999659559cd5543a3d01f5ebc3c03f33e1f87aa2f8f39deaaf9e79ffbe
  | 4, 9 => 0xffff92ab5c82dffffffff528aa01d0a80faa54000158150febeb5feffcee3fffffcf3df7ffffffffffffffffffffffff0f545fbe73bd55ffcf3ff7df5f5fffffe771fffffe79ffbbbbafbbf65ddbfffff6eb7be66e9e66c8bbfe6659657e73
  | 4, 10 => 0xe0eba0e18446aa0c30820839998f9fb26eedb9f65b55fcffd57ebf81f5fffff53fffebffeedf77cafbfffffb7ffef70303c3122a88122041041211fffffffffffff555d759f5ac3c3ee8386311ea830c30c20d57ffffffd156fffffa9fffc
  | 4, 11 => 0xff50fff4a7ffafff14ffcfffff997d9b2beed5514559518ffffeeabd731bffffffffd6a8787c9050c402d50618618000f0fba0e18c47aa0c30c3083fe01fea94ffa5fea29fe1ffd5557a3f81f5ffc3f03f3fe1ff807faa53fe97fa8a7f87ff
  | 4, 12 => 0xfff0fff5e7ffafff3cffcfffe1e08be3ce770abe79e79ef95557a3f81f5ffd7f53fffebff807faa53fe97fa8a7f87ff5555edfea7ffff0fc0fcffd7fffffffffffffffffffffffeaaabffffe9b0bffffd4c3feff007faa53be97fa8a7d87ff
  | 4, 13 => 0x55ffe8ff5fd7ff0febfcff87e1e08be3ce770abe79e79ef803c00285000a0028a003000785022f8f39c82af9e7987bef5f5edffe7ffff0fe8fcffd7ffff2556b905b555d759e003c14117c29cee157c53cf3df787822f8f31542af9e79e7bc
  | 4, 14 => 0xaaaafffffa280fffff530ff95555fffff4501ffffea61ff333b8f33765ddb332ef2ab39aaaaf47f03ebff87e07e7fc3fcfc3cedd577eccebaeaece7fffffffffd55bffffffffff15557a3f81f5fe82b02b3ea187865d060862355041061041
  | 4, 15 => 0x5555e8fe07d7ff0fc0fcff87fe01fea94ffa5fea29fe1ffeaaabffffe8a03ffffd4c3fe55550b80fc1400781f81803ccc0c3c4c91756cc492ca2ce7e1f48bf7fe770abfffe79efbfd57fffa9fffffff53fffffaaaaf47f03ebff87e07e7fc3
  | 5, 0 => 0x500a0280000000000515555fffff4501ffffea61ff00000a110055480000000221fd7d7fffff9dc7fffff9e7feffffd7fbfeaadfffffffff79e1408be3ce720abe79e61efb3330f33645ddb736cb6ab79ffaaffaa53fffffa8a7fffff
  | 5, 1 => 0x1f1fba0e1cc4faa0c32c7082aaabd1fc0faffe3f89fbff1c28284800600002800c000002aaa800002ebf80000567803aaaafffffa280fffff530ff9ffff7ddfbbeffffffffffbdeaaabffffe8a03ffffd4c3fe55557ffffd1407ffffa987fc
  | 5, 2 => 0xff00ff54a7fd2ff514ff0ffe8998519a22aed8194591590c0001b5528df4800000002b5a22a947700abfe0760647e430f0fba0e18c47aa0c30c3083fffffffffffff555d759f5ae83fd17efe8ab557ffd4ffde50500050a00002af9e298294
  | 5, 3 => 0xaaaa1701f82800f03f030079ffff2556b905bfffffffea53b3b0f737c5fdb372fb2eb3ff87022f8f39d82af9e79c7be00002c4481752000000008c61e7f745cb189f5459618e1073330f33645ddb332cb2ab39800780050c00280061801800
  | 5, 4 => 0xf0f045f1e62a855f3cf3cf79e1e08be3ce770abe79e79efbfbfafbbf75dfbfffffefb7bffffffffffffffffffffffff000041102208000000000211ff55fffffffa5ffffffe1ffeaaa85807608003c0fc0c01a7efede77eafbffefff7ffef7
  | 5, 5 => 0x5500000002d0000000f001ffffffffffffffffffffffffffffffffffffeaabaeb3eb5800036aa51be90000000056bc4002c4481752c4410ca0ce7bbba799b2beff99965ddf9cffffffffffffffffffffffff800022a8519c82aa8a2987be
  | 5, 6 => 0xff00ff54a7fd2ff514ff0fffe0a08be14e770abe29e79ef8ccc30cc19a220ccc30d50c61999e19937444991a49a2988f1f145f1e7bb955f3cf7df7dfe8975980baedffb29ff5b5f3000f11205d4b3104328339f87822f8f31542af9e79e7bc
  | 5, 7 => 0x555528cc05d7fc0c80ecfc87fffffffffffff555d759f5afc3c117c798aa157cf3cf3de7ff87ffaf3ffd7ff9e7fe7fffffffffffffffaaaebacfad7ffffffffffffffffffffffffc28117c79ce4157cf3cc3df7fffc955ae416ffffffffa94
  | 5, 8 => 0xfcfc3cedd577eddfbefbedeeaaabd1fc0faff4158159f50ffffe4aad720b7fffffffd4a00000000000002aa8a298294ff55beee85f7ffffd4fffdeffe01fea94ffa5fea29fe1ffffffe4aad720b7fffffffd4a7f807faa53fe97fa8a7f87ff
  | 5, 9 => 0xaa0001580000002b000001fffff5febfafffffffffff5c00000000000000000000000787822f8f39dc2af9e79e7beff00ff54a7fd2ff514ff0fff8180598b02ee4898618519cffffe4aad720b7fffffffd4a7fffff7feffbfffffffffff7
  | 5, 10 => 0xffff92ab5c82dffffffff529ffff2556b905bfffffffea53bbbafbbf65ddbbbbef2ab39fff87ffaf3ffd7ff9e7fe7ff1111411026889000002452119998799b22eed999659559cc0001b5528df4800000002b5aaaab6aa53fff80000567d6b
  | 5, 11 => 0x3341326a08900249005211f5f52556b8051fffffe78a52828117c788a0157cf14c3de7fffc955ae416ffffffffa9488883ccd91752cccb2420ce7e1e0dbebceff4abe79e79ffc000115428ce400000000295000020881104000000000108
  | 5, 12 => 0xfffffffffffffaaaebacfad7999e799f32eef999e79579cfd3d0a3b5155fb57ef3efb6bd5557ffffd1407ffffa987fc5555e8fe07d7ff0fc0fcff87ffff2556b905bfffffffea50cccf0cc9ba224ccd34d54c67ffffffffffffd5575d67d6b
  | 5, 13 => 0x5555e85407d7ff0500fcff87e1e68be7de772abefbe7befbffffffffffffeaabaeb3eb5f7665f66c8bbb7fedb6dd6f700ff00ab5802d00aeb00f001e1e08be3ceff4abe79e79efffe83ffd79ff4bffcf3fc3ffd5557ffffd1407ffffa987fc
  | 5, 14 => 0xff00ff54a7fd2ff514ff0ffe00000000000000a0280600503c3ee8386311ea830c30c20ffffe9ddbf456ffffffffb9cffaafffffffd2fffffff0ffe01fe0156b005a015d601e003fffffffffaab7fffffffffe2aaaf47f03ebfd0560567d43
  | 5, 15 => 0x5555e8fe07d7ff0fc0fcff879888788902eed988219559cfffffffffffffeaabaeb3eb5ff807d2a03ea97fa8a7f87d7fafaffffff3b8ffffff3cffc62638264cd112626986aa633c3c117c79cee157cf3cf3df0787dd070c623d5061861841
  | 6, 0 => 0x4c4c38cc11576c8c82c8ac86000050080088400000000107c3c117c79cee157cf3cf3df00000000000002aa8a298294000068540355200000000a87fffffffffd55bffffffffff33330f33645ddb332cb2ab399999e19937444999a69aa98c
  | 6, 1 => 0xffffd7fbffbbdfffffffff7c0000000000000000000000033330f33645ddb372db2eb3bffd57ffffffe97ffffff87ffaaaa57f1fa2805ff3f530f799d9c7d9b32eed9d9679559cc03f002a5400b002aa8038002aaa800002ebf80000567803
  | 6, 2 => 0xff00ab5802d00aeb00f001e1e08be3ce770abe79e79ef8000103c00800143c01403c02aaaf47f03ebfd0560567d43000028040044200000000083feabfffd4fffffffa9fffffc3d7ee838631bea830c33c20f7777ffffdbfb55575c4556b
  | 6, 3 => 0xfafba0f58c47aa0eb0c3082aaaa00000bafe0000159e00c3c16e8380311ea830030c20ffffc955ae416ffffffffa94cc003c4481752cc410ca0ce7fe01fea94ffa5f4a01f81fac0000000000001554514c14a2aaa800002ebf80000567803
  | 6, 4 => 0xffaafffffffd2fffffff0fffe1f48be3fe770abe7fe79ef82bfc4aad600b42abac03c0008ff8055ae41680575927800a00045f0a228055f14530f79fe01fea94ffa5fea29fe1fff3330f33645dda2228a22a31807f8055ac01680575807800
  | 6, 5 => 0xfffffffffffffaaaebacfad61e1f741c3188f54186186106aaa84805600003c0fc0c00a0787ffaf5dfebd5061861d6bfafafffffe2a8ffffff3cff955552556b0001555d6000003fc2bfd52fff4bfd45ffc3fffd7d6bfdff9dc7fffff9e7be
  | 6, 6 => 0x15520000000000666678664dd1126669a6aa630cc8b0cc9ba200ccd34d40c6000036aa51be90000000056bccdd3cef9177fccef2cafce79998799b22eed999659559cffc03fd529ff4bfd453fc3ff80000000000002aa8a298294
  | 6, 7 => 0xf5f5edffe7ffff5ffcffffffdd99ffbb66fedffb6db75fff7774f33657dff332cbbbf39d5557ffffd1407777da1077800ff00ab5802d00aeb00f001e0a08be14e770abe29e79efbfffe4aad720b7fffffffd4a00000000000002aa8a298294
  | 6, 8 => 0xffccffddb7ff6aa8a2acaad7e1e081e28e270abe79e79e58000000000000044410440427ffd7fffffffd7ffffffe7fff5f5edffe7ffff0fe8fcffd7ffebffffcffffffff9ffffff7777f3fe5fdfff3fcbfbff9e7e7df67ccfbbf7679e75e73
  | 6, 9 => 0xaa88ffddb2280ffdb6530ff9f5e1ffebce771ffe79e79ffbffbbfffffffdbffffffebffd5007faa5114055000000568fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffebfaff3ff5e6663eeed9bfb6665965577b
  | 6, 10 => 0xfffffaff5fd7ffafebfcff87f998fbbb6efedbbb6df75ffffffffffffffffffffffffffffaaffff53ffffffea7fffffaa001700a02800f014030079ff55fffffd501ffffffe1ff3fff3fff7dfffbffefbffbffffaafd7f03ebffffea7fffd7
  | 6, 11 => 0xfffffaff5fd7ffffffffffaffffffffffffffffffffffffffffffffffffffffffffffffd5004900000007fa8a298294fdfdfdfff7ffffdffeffffff41400a03c05000a0780600f3f3f1f7f7ddffb33aebabbbdfffffffffffffff7fdff7ffb
  | 6, 12 => 0x3300224800900249005001fffffffffffffffffffffffffd564aa8120b7fff53ffd4a7e7e3efefbbff4455554756bf0f0edffe73b8f5ffcf3cffdffff2556b905bf5fd7f9ea03fffffffffeef7ffffffffff7afae2fdf3ddefaffe7fffbe
  | 6, 13 => 0x111100000480900000245001ebeb01568905bebff9ffea52a803fffa88a03fff514c3fe7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffebfaff3ff5fff84950a24147ff9e7fe294
  | 6, 14 => 0x30382020880122041041001feabfffd4fffff5f81f9ffaffffffffffffffffffffffffffaaffff53fffd5560567d6bf0f045f1e73b850f28f0cf55fffff5febd05bfffffffff53fffffffffffffffffffffffffffffffffffffffffffffff
  | 6, 15 => 0xf0f045f1e73b844e38e2ce75fffffffffffffffffffffffffffffffffffffebfaff3ff5fffffd7fafebfd5575d67d43ffaa92ab5c800fffffff0529fffffffffffffffffffffffffbfbfffffdffbfffffefbffffffffffffffffffffffffff
  | 7, 0 => 0xff00920004800aa000ac0001ffe1afe3cf771ffe79ff9efbfffffffffffffebfaff3ff5f8780050a201400514506000ffffffffffffffffffffffffebebdbffcffff415d159f5afd7d7a3fd1f5ffd7ff3fffebffe67feedbffb7765977577b
  | 7, 1 => 0xeeeefffffb7f6eeefbcaaef7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd2fb5f93dfffffffff2dfe01fffd4ffa5fffa9fe1ffeaa83ffd788a03ffcf14c3fe7feeffffdbfffffffb7fffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 95 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 95 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 912 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 912 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 912 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 912 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 114
  | 7 => 667
  | 8 => 353
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x5c77f7ee
  | 5, 0 => 0xe48f4b36e48b89a7c716c70d6a4d497654cba2ad50df388c0e0bae33
  | 6, 0 => 0x8f9c8d7d8f7142e38f34ffe18b6f5a7b89553a8881ce7d7880a79a677ee3e3a57e7eda977d2d211d7b687da873e4d84270565f5b6eadc2756e1d8ae46d78f8a06c2899c06a8b06d968223d0b6324eb3c5c7a160f5c091ef45959503758b8397f54bdbfda53cfd658514e6ec24ffc6e7e4a41502945fbb10c40d04a8c3ed470ff3df386f93dc8c218380da3c3358bcbd432d034233201a9e730c9ea01304a38dc2d8027b62b6f263f26ba059f2595c211231ca1942301648c2063a3861ec59b391de669d11d1aefd01a5c3e8614f3f42814ab12dc146de57c126f33e7100e58180f70282d0b2cbf290808b1a80743aceb06e46e1a024d935301f2ba4a01294fc5
  | 6, 1 => 0xfe445f51fa2ec12bf8f912c3f5100085f260db2ff0c19b62ef4a4cd2e4c9a588e3b4a3f1e3080233e270dbf5e01efe56dff0da72de5eda3edce73d50db8943b5d92db466d8f2ca45d63abd46d15c95a3d0aae6b0d07810f2ce61779bcbb3b3b1ca3ad4e9c816bf8fc417d33bc3390253c214bec5bf4ff015be2bac87bdea0347b96e262eb65fc1a6b4c423b5b37c28afb36d0671acd048b6ac1e029ea80e7f00a787d178a4709bf1a2842a319d65439499855f43984daa0f97e61c739418329793cc176892a0a652
  | 7, 0 => 0x18c6294d18780cfb1666cf1b15f78b8c1566e6f2153e33c315383566148bcc9213d5607813a9910b1306919e12f79db512344f22122445001212504611d5331b11bef2391137c7761105c6a50f3ad1d20ddfc2d80db22c3a0d69f8b30d3721ed0cd142340ca67d530c51f0e90c3bfefa0bab3c220b20270b0aacf1fd0a6e173a0a4627ff0a448bfe098bc15f0975d7d209380fd40901a06208c240fe08ba34af08426d4b080d9ecc078e7200077c0398076ca8b5074f518406eb5efe069a9c1e068504fc05754716052e909a04f27c6e04bc7839048b09aa0469870f045d2b9c04597f0c03ccfee402df34f90286d2bd00fe0bba00ab292d0075e4c30013caee
  | 7, 1 => 0x2e5e87332e51cea52e44bd4a2df7d7e62dc2b55f2d9f33e42d457aa52d0125432ca043cc2c8b66352c76e7bc2c6000622be875e42b6264c42b57d14a2b46e2812a9d14172a7f57d229a144a82993a3d429689b07292c163828f77bf628727a44283e128928370b7228124cda27b0a806279a93582795f4ba278a8ea8278a5c5027848d53276c2f1927658a0526cf67d326bde4b62699e792268b58172650a4c82592bbe82578d54d253a3e04249f76b32433e4f423bd7fd6239b7b15223317b1218e6eda21811b9d2170420620e552502095c482202c29fd202c095d1dd37b561dcbd4a91daf3f791ba3207c1aa030a619a37236195e111b193520121931313f
  | 7, 2 => 0x4a1cc89e49d14abc4982a83a4969bd20495b22a548eba98648d1af4748a074f047cdac8a47c0b28a46f7d7e646a5bd27468b8dc14579c2eb452fd3f844e89d09449cab7f4424224d43eda43a42c2937d42158be1420439e541665d3f40cb274f40b084f14062af313f341a963e76e4f93da1925e3d0d0d823c799cf33c74cccf3c58ab683b7ba0d23abf5c353a13611739b588833926d0fb39170b0e390fc9263757743e375409f43743386c37235dc336e9b4de3605e44435d2ac5935ab76f53511a2ec348bc674347febe2336af7b63347d5dc330fd5ca32958d94326985013206d5b7320592b63202a67731e4291430ba657c2fb9dcdc2f2ce4cc2eecde95
  | 7, 3 => 0x66991e536602c52a65a07173640b0b2163e0daa3638280e962ccf2c462c373396248593a62369c916039df885fe2f2035fd6aac35fd6473d5fd157055fc5e48b5fc444005fbe7b1f5ea479365e7a48b85e12bb1c5dd98a345d81b6995d2738d75c8581a55c4423e25c19f3645bb265c85b72c7095b5bdba75ae670115a85d80d5a6ac51a59dc7d0d592b844c58ff5b2158b8397f58abd5f6580a6fc657fe302e57896fd0577cac465627727b551f4622545cc9b3543f07e953ba1c82537b9da452bef0ce527c346051a7b9e05188b3fd51664bac50705f924f3dc68f4ea8df604e350ad14ddd2f934d5c95d24d0eb2024c7a7c9d4c5c6bea4a48bd5b4a4638e3
  | 7, 4 => 0x82c7909582af60f1817ed1338141899c8114bdd5800163fe7fefb15a7f7740317ed72b9e7e36f1407e1a41d17e09bf007ddf8e827c23b9497bfd909a7b3c6fc47b35cfc17b2cdee67aaba86e78273e6277dab3ce774daf8576ec3a3b76689af476658cb3760eb67b75fda0f1759330d27567283f7514a6477513904c74ae44da742064ef734c64ea73196ec2731551ac72c5d439722f1a60722a6edb7228215c719afeef705096566def1a866dc9ac696d3864836cd6c8606cc2c48c6c543ca86c15e9156bdbbe3f6bc734426ab67ff26a9dabb86a31dc946991849b6920dddf6889e0736880bd9d68631a7e679e9220679d2e7c67690736672b654a66c3d7ae
  | 7, 5 => 0x9ad50d409a9a9c9d9a1f04419941015498f0df7498c5d583988348d297b68f5e97acbdb197457b0a96a2bc8f96908a209661c83b954e69d194b87256941b732b92f18f69928f37499282103692581d0291b43b419114064c90f27a00905fae468ff1716e8f9c8d7d8f9ae3e38f212ce38f1c361b8f1371988f0716dc8e2cdb3d8df2c8258da15e9c8d6196138d1b7e4b8d0967c28cc7be828bd1c24b8b4205528b411db18afb01f28abe55c88a6c67b389a815928955c375890870db88f3d1a288e0c85d88b7e00c880affe887e640478754b39086a6bff6868e9052867a875885325e8684e422e8846045eb8422344c841b593183bdb7d783bda70983a1def0
  | 7, 6 => 0xaffadb47aff01394afc067caafb0dd90af44bdc4af18598aaefcb991aef18a41aece95adaec2a81dae320383ad3c9579ac6b4aeeac52b293abd1ae2fabc4f88baafa63baaa66fef0a9de97f6a964a337a920185fa90c755aa8ed981ba89574a1a877353fa7a52599a728727da6b3d68ea6a5973ba637c91aa5b70c88a4cde5cda48c7509a454e127a3e7e7a7a30fcefea2d128c4a249654ba20951b7a1d039e3a1cdfa4aa13f0550a13bc272a11191f4a0b572eaa0aa04589f55cc2d9f28fb8b9ee8402f9edeaffc9e57715f9d8adec59d693aad9d577f529d3f32d69d2030b59d020e569cf576d99c797e4c9c6c5b109c60dd669c542b6c9c4501d19b69b2ca
  | 7, 7 => 0xc8858df7c8844109c8677298c7d6cdfec639282cc62dc337c57678aac544ca0dc537b708c506b13dc47e605ac46b04dbc45af3f8c412c2bac403b7dac3edbbc0c3d239f0c25b691bc257be03c18d666cc16ce0f6c07bc497c03691f8bfc0ef26bf9f569dbf9eb5febf2d29afbeb18fb5be28080dbd0f724abc9c0c5fbb9ae583bb8b5491bb4021c0ba9aa7d2ba28122bb9042b79b9012b50b88be143b80f6085b7abe818b7a087e6b7599c14b7551651b7006928b6b87180b69bac16b678c9cab5f12616b59fa9bab40f1e9bb3a760c3b350a29bb2e5cbcfb2de4f3db2a1d77eb21132e4b1cfdef2b151df95b14e9730b12b8a76b0545d2cb0451b3bb03607c1
  | 7, 8 => 0xe123dac1e102f5a9e0c3e70ddfcc4edcdfa6d682dedfcd84de83f0e0de8292f4de6f68a2de635fcdde4dcd44dc8733d7dc3ecb7bdc31a644dc1e7956db9571fcdb89aee9db8828b0db80ec10db640746db4e918ddb126aabdb125583daf1cd85dac79d07da600f6bda208f12d9963291d8faaf55d84c0d0fd7c9d0fdd7a28d68d74fbb92d6b81969d69e9c4fd6377cd4d62ee011d5c22955d4fca1f7d4f9c91cd4d75b0cd4a27a0dd40fa247d3ce8abdd2f411f7d2b03036d24a3b68d16c9a71d1516c83d108534dd0a0c5b1d0070b00cffe75a4cf1008b0ced100d5cdf784aecdd866edcd88a925cd221a8cccf611f9cc63f5ddca3cff01c9544dabc952a32e
  | 7, 9 => 0xf905cab7f882ce78f7b57b24f77e567bf7610cd8f6934b7bf6819ca5f6787feaf64e45d9f55246cef5240c81f4eb92e3f4e6690cf4cd8230f4a87c20f4737d4cf4182a96f3e928d1f3cf99bdf2d5091bf256d183f2426102f1fa5ccff1cc1a80f1558e16f0efa983f0c94cbff0af8180ef68ee2ceefdf988ee5c41c7ec3446d8ebaf91d4eb5b6847eb57e23beaeedd06eaa7c69dea86bbdde9fc7404e9e44460e9cf2f0be8d49d57e875cb50e825346ae804970ae70272e5e5ba54d6e574d706e53c10bfe4cb9d88e4b06ecde4951a20e48cb912e43165f4e42b15fce3d1af63e38db4d9e353018ae2e37376e2e25028e24d3f82e2269ec9e1ed1569e13c0a65
  | 7, 10 => 0xffef333fffed5e5cffdf9f6affd52eb8ffa51c9eff27f417fef5b678fe9888c1fe4ead68fe4df67ffd0dbf9cfcef2995fcd4e632fc868856fbdf11d5fbb3eaeffb7b65c8fb762a92fb48ea22fb303ff5fabe59a7faae52e8fa98be21f9ff19d6f9fde3c6f9c1622cf9b23920
  | 8, 0 => 0x2a709c1529c1469029bd37e2298a64c9294880552946da27281f54352795f4ba26e82b01254a64ef24ebbc022406283b23771c9922a83ace227957f721bca9591f3737ef1dedaf2f1d12c60c1cca14431cb620801c4f9d401b5837d81b23c1681aea0a4d1ab270b818668b02165c071915d593211583786214577e2613753dcd1203cd3d0fccaf800fc3b1df0f597a970f3ad1d20f0eb80d0e0815b50dd52f760d82bce40c773f860bb5404509d68ccf09cffd8208f35af2088e2d4807db97c807c4f17b074f5184069910f8068a0226060e483705dedabf053879fc04c063540449746d03b7b65302aad2c502259117012c952500e490f200e34df100ddf2a3
  | 8, 1 => 0x582c6ced56f6dacc56e8bb23563eb45255ca6f1f548865cf547a381d53a138d55169f3c25146eedb4ea4dd984ddd2f934b8bd086498946894979bcf2490f85aa48729a87475dbbe846f7d7e6455186bb4518904744fac76444bce07c43007ac442a96605429c681a41f729fd41082a1641063c8740fbaa51404f1c0b403c12c63ff68f7c3f96d4a93ef803273eaffdf93e95daab3dd5d1c13dd234a33d5b38783c5a87423b7a38d33a93fdb63a5d6d8d39b5888338e13390386f3fd6375cae6736749073360eea8235758c3a353ad8eb351a71ab34fa3e95330fd5ca32f7a6263281b02f31cd2cc22eaf12402eada9342e4d59812dbc729b2d4e2c012b44983c
  | 8, 2 => 0x800163fe7fd0a08c7f3218677f19460a7e1a41d17df89e587ddf8e827cd1c3137ba151157b9511f57b4906297b0689127a73dcc578e8b0d577cb535675835276757c98e972973ea3722f1a6071ed8a3971df654070c409cc701cc08b6ff842d26fe334a96fdeeb236ecbe70b6dbc6b376bdfc9916aa6156169dfb6346992b6f7696c7d4d687be4eb686b79bd6820446d67fd978d670c27f96673a3f3658d4dec653f837664fe0ced642c250c63e0daa3632cf89862df2e2261cbcfb86123ef47611f4c9560e2837260b4fdac606bdc576067bfc35faa0f485f0aed525f0070025efc72495e7a48b85d9313835c4f4d0e5c19f3645b642e405a07587a586cdc5d
  | 8, 3 => 0xb8d96746b8acea46b893fc46b873dd03b64c94f2b5f3d32ab4bc9425b2f317fab1c03c6daf18598aaec60e88ae13f666ad5b52d7ad2b887facd12ef0ac905a35ac03c689a873edcca85be6eea854886da8249728a7d86a90a7d6ccb2a787170ba729c84aa6c36e48a641cd3da637c91aa595d4a4a4c972f6a4219285a31aba40a11191f4a02f27be9f665d639ed6f20d9e6b37349e2ebeaa9be8037b9980045f99601a5b988a940b96d0746a9676bde995cf9faa9501a0859422854892e93b1e92271bc39222e77090bdf7528e6174548d6196138d4cfa1f8c564a1f87eccaff86ca8c498533b15685096e7584cb225e848e7339847d64f584515c6281c436db
  | 8, 4 => 0xdfb9ecf3df752a01dbe4cf51db8f2f5ddac79d07da3e4308d9ce1a0cd98aad38d8a178c2d85ec19bd7202886d70629ebd6d9413cd58cc4afd5785759d5615f69d33ae6d7d3360f72d2ef6187d292fa8ed20732cdd12c9509d0a04b2ccfe18f39cf2bfc21cdf784aecd2c68a3cd221a8cccf611f9ccc2315bccaea0ebcbc2a3a1cb644391cb4cccc0caea6e3dcad798a1cacc134fca61dc07c96d9aafc6961c3bc65c11b6c5d12534c5b466f5c57106b6c401c7bcc3fbbc62c3c94e1ec28895cfc2838668c1c961a3c1c2c016c1a17268bffa6377bf203be4bf043721bee9bc69beaa9bedbe46a967be447e4cbe28080dbe137c31bde04f65bc493651bbe65413
  | 8, 5 => 0xff1600c5fbb07c3ffb7f6cb6fb7dff07fb692170fb443382fad91c3ef7965a78f6b1a46cf649ea54f4d53b27f3f7ad9df3e99500f3b5d1abf2d2750bf2721ab8f110d2ecf0fd7c3cf0cb414aefced22eea52f08fe9c11186e79942e3e6c5ad87e5b9d19ce4f1973be2b31bb3e2a438f4e1daa23be18cd7c5e10884fde079795be052c65f
  | 9, 0 => 0xb2f317faa31aba409222e7707b9511f5586cdc5d15d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x37118200c5400
  | 5, 0 => 0x401010037080314c000194300c530000460c0314c000118300c530000460c8314c00000000040101
  | 6, 0 => 0x10040400002000e200000008001880000000004010100000000000040000068802000000000000004000000040101000000000000400000000000100000800488000000200122000000000100404000000000001000011831480000000000000100000000000040000200942000000000000004000000040101000011831480000000688020000000c03148000000068802000000000000004000020016200000008003880000001508020000000800388000000200062000000098300800000020006200
  | 6, 1 => 0x81200800000000000001000010420080000000004010100000000000040000600c8200000001a20080000000000000100000001004040000650c52000000000100404000000040101000008015480000002001220000000c53008000000000000010000000000004000000000001000008042480000006548020000000800488000000600c8200000008045480000002000a2000000054200800000020084200000000010040400002000e20000000800188000000000000010000000000004000000040101
  | 6, 2 => 0x4000000000001000000000000400001508020000000812008000000600c82000000000000004000036080200000008031480000002001620000000800588000000200542000000054200800000000040101000000000000400000000000100000001004040000650c520000000000000040000000000010000000000004000000040101000000010040400000000000100000000000040118300c5300000000010040400000004010100000001004040000260c02000000000000004000020480200
  | 6, 3 => 0x812008000194300c5300000008005880000002005420000000c031480000002010920000000802508000000424802000000000000004000000000001000000010040400000004010100000542008000000200c520000000001004040000200d520000000000000040000320c5200
  | 7, 0 => 0x3840000000000a1000000000200400000000000001000000004840000000000000100000003204000000000801000000000100404000000000000000000030040000000000610000000000000040000000000000000000018400000000040101000000015040000000000000100000000000040000000000000000000000000000000006100000000000000000000008010000000000000040000000c0100000000000000000000000000000000000000000000000000010000000200400000000080100
  | 7, 1 => 0x2004000000000000000000000048400000000080100000000020040000000000000100000000000040000000000010000080048800000000002100000000020040000000000000000000000000000000000000010000000450400000000054100000000002840000000008010000000000000040000000000000000000008400000000000000000000000000400000000e100000000000000400000000e10000000000000040000000c010000000000000040000000000000000000200400000000016100
  | 7, 2 => 0x5840000000004010100000000000000000000000000000000008400000000000001000000000000400000000000100000000000040000300c520000000002004000000000000000000000314400000000000000000000015040000002010920000000000284000000000000000000000200400000000000000000000000000400000000000100000000000000000000000000000000000004000000002100000000015040000000000000100000000000040000000000010000000018400000000000001
  | 7, 3 => 0x28400000000000000000000000000400000000210000000000000000000000000010000000038400000000080100000000020040000000008010000000000000040000000000010000000048400000000016100000000004840000000000000100000000284000000000021000000000000000000000000001000000000000400000000000100000000484000000000000010000000000000000000000000000000000000400000008010000000002004000000000000000000000000000000000006100
  | 7, 4 => 0x40000000000000000000000004000000000000000000000000000000000000000000000000040000000c8100000000000000000000001610000000000000040000000000010000000000000000000080100000000000000400000000000100000004504000000000c0100000000003840000000005410000000002004000000000000000000000000004000000000001000008021080000002000a200000000000000000000000000000000000000000000000000010000000008400000000000000
  | 7, 5 => 0x1000000001840000000000000100000000000000000000161000000000058400000000054100000000000000400000000000100000002004000000000801000000000000004000000040101000000000000400000005410000000000000000000000161000000000000004000000000001000000030040000000000000100000003204000000000000010000000000004000000016100000000000000000000000000100000000484000000000000000000000150400000000000001
  | 7, 6 => 0x100404000000080100000000020040000000000000000000002004000000000000010000000100404000000080100000000000000400000000210000000000000040000000c0100000000030040000000000000000000000000040000460c52000000000300400000000080100000000000000400000005410000000003004000000000c810000000000384000000000000010000000100404000000000000000000000000400000000000100000001004040000000000010000180320800000000000000
  | 7, 7 => 0x1840000000000000100000000000040000000000010000000000000000000000001000000000000000000000000100000000000040000000000010000000000004000000000001000000030040000000000000100000001004040000000c510000000000000000000000c010000000000000040000000000000000000410400000000000001000000000000400000000000000000000000040000000000010000000000000000000104100000000000000400000000a10000000000000040000000c0100
  | 7, 8 => 0x450400000000080100000000010040400000001210000000003204000000000000000000000200400000000080100000000000000400000000000100000000484000000000000010000000150400000000000000000000000000400000000e10000000000000040000000000010000000000004000000000001000000000000000000008010000000002004000000000c01000000000000000000000040101000000000000400000000000100000000000040000000c01000000000000004000000000001
  | 7, 9 => 0x840000000000210000000000000040000000000010000000000000000000000000000000000000400000000610000000000000000000000000010000000000000000000000001000000000000000000000e1000000000000004000000000000000000000000400000000a1000000000000004000000000001000000032040000000000210000000000000040000000061000000000000004000000000001000000004840000000000000100000000000040000000801000000000000004000000000001
  | 7, 10 => 0x20040000000000e100000000000000000000008010000000001504000000001041000000000300400000000000000000000030040000000000000000000000000040000000000000000000000000000000000000000000000000400000000e10000000003004000000000000010000000200400000000006100000000032040000000000a10000000000284000000000000000000000038400000000080100000000000000000000000000000000000000040000000000010000000320400000000000001
  | 7, 11 => 0x484000000000121000000000000004000000002100000000000000400000000000100000001504000000000c0100000000000000000000000000100000000000040000000000010000000200400000000040101000000000000400000008010000000000000040000000000010000000200400000000000001000000020040000000000000000000000584000000000000000000000028400000000080100000000000000400000000000100000000000040000000000000000000000004000000000000
  | 7, 12 => 0x40000000000010000000200400000000040101000000000000400000010410000000000000040000000801000000000150400000000080100000000000000400000000000000000000000000000001041000000000150400000000000001000000000000000000008010000000000000040000000c01000000000000000000000000001000000000000000000000a1000000000100404000000054100000000000000400000001610000000000000040000000161000000000000004000000000001
  | 7, 13 => 0xc0100000000000000400000000a1000000000000004000000000000000000015040000000000000100000001504000000000021000000000008400000000000000000005420080000000001210000000000084000000000000010000000000004000000000000000000000000400000000000100000000000000000000801000000000200400000000080100000000031440000000001210000000000000000000000c810000000802508000000000000000000000058400000000000001
  | 7, 14 => 0x4000000080100000000000000400000000000000000000000000000000000010000000000000000000000001000000000000400000000000000000000000000000000000010000000200400000000000001000000000000400000000e100000000003840000002048020000000002004000000000000000000000000004000000016100000000004840000000000a1000000000028400000000000001000000000000400000000000000000000000040000200162000000194314800000000006100
  | 7, 15 => 0x314400000000000001000000005840000000001610000000000000040000000000000000000058400000000040101000000000000400000000000100000001504000000000000010000000028400000000000000000000000000000000005410000000004104000000000000010000000410400000000054100000000000000400000000210000000000000000000000000010000000000000000000000000000000000000400000008010000000000000000000000000000000000048400000000000001
  | 7, 16 => 0x40000000401010000000410400000000054100000000020040000000000e100000000000000400000000000000000000000000000000121000000000000000000000080100000000000000000000000a10000000000000040000000c010000000001004040000000000010000000000004000000006100000000000000000000000000100000000084000000000000000000000300400000000000001000000000000000000000000000000000000040000000000010000000000004000000000001
  | 7, 17 => 0x38400000000000001000000000000000000000000000000002004000000000000010000000000004000000080100000000000000400000000000000000002004000000000000010000000000000000000040101000000000000000000008010000000000000000000000000010000000018400000000000000000000000000000000000000000000004104000000000000010000000000000000000104100000000005840000000004010100000002004000000000401010000000000000000000000001
  | 7, 18 => 0x400000000000000000004104000000000c0100000000015040000000000e10000000002004000000000801000000000200400000000000001000000005840000000000000100000000000000000000c810000000000000040000000000010000000000004000000006100000000000000400000004010100000001504000000000000010000000018400000000000000000000000000400000000000100000000000040000000000010000000000000000000000001000000015040000000000e100
  | 7, 19 => 0x40000000000010000000038400000000080100000000000000400000008010000000000000040000000c8100000000000000400000000a100000000e2008000000000401010000000000004000000000001000000002840000000001210000000003204000000000000010000000000000000000000001000000000000400000000000100000000184000000000000010000000000004000000000000000000000840000000000a10000000800188000000000000010000000000004000000000000
  | 7, 20 => 0x10000000048400000000016100000000004840000000000000000000000000040000000000000000000000004000000080100000001a200800000000000000000000000000000000000000000000002004000000000c81000000000000004000000000001000000000000000000000000000000004104000000000c0100000000000000400000005410000000000000040000000000000000000000004000000000001
  | 8, 0 => 0x40000000000010000000000000000000080100000000000000000000000e100000000000000400000000000000000000000040000000161000000000000004000000000001000000000000000000000000000000001504000000000000010000000000000000000000000000000003840000000000a100000000000000000000000000100000000000000000000000010000000000004000000000001000000000840000000000000000000000000040000000000000000000000000000000006100
  | 8, 1 => 0x4840000000000e100000000000000400000000000000000000000040000000000010000000000000000000000000000000000000400000001210000000000000000000000061000000000000004000000000001000000000000400000000000100000000000000000000000010000000000004000000000000000000000000400000001610000000000000040000000000010000000000000000000000001000000015040000000000000100000000000000000000000000000000000004000000000000
  | 8, 2 => 0x400000000000100000000000000000000c810000000000000040000000000000000000000004000000000001000000000000000000000000100000000184000000000000010000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200400000000000000000000000000400000000000000000000000000000000000000000000000004000000000001
  | 8, 3 => 0x1000000000000000000000000100000000000000000000000000000000028400000000000000000000000000400000000e100000000000000400000000000000000000184000000000000000000000000000000000080100000000004840000000000000100000002004000000000000010000000000000000000000001000000000000000000000000100000000000000000000c01000000000000004000000000000000000000000000000000000100000000384000000000c0100
  | 8, 4 => 0x284000000000000000000000000004000000000000000000000000400000000a1000000000000000000000002100000000000000000000000000000000000000040000000000000000000008400000000000000000000000000400000000000100000000384000000000000000000000000000000000000000000000020040000000000000100000000000000000000121000000000000000000000000000000000000000000000000000000000000000000000000061000000000200400000000000000
  | 8, 5 => 0x12100000000005840000000000000000000000000000000000000000000000000000000000016100000000000000400000000000000000001504000000000000000000000000004000000054100000000000000000000000000000000000000040000000000010000000000000000000000001000000030040000000000000000000000000000000000121000000000000004000000000000000000000000400000000000000000000000040000000000000000000200400000000000001
  | 8, 6 => 0x10000000000004000000000001000000000000400000000000000000001504000000000000000000000000004000000000001000000000000000000000000000000000000000000000000000000000000004000000000000000000000000400000000000000000000084000000000000000000000000000000000000000000000000000000000000000100000000000000000000c0100000000000000400000000000100000000000040000000000000000000000000000000080100
  | 8, 7 => 0x4000000000000000000000000000000000000100000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000400000000000100000000284000000000000010000000300400000000016100000000000840000000000000000000000000000000000000010000000000004000000000001000000000000400000000000000000000000040000000000010000000000004000000000000
  | 8, 8 => 0x210000000000000040000000000000000000000000000000080100000000045040000000000000000000000000000000000000010000000000000000000000000000000003840000000000000000000000000040000000000010000000000000000000016100000000000000400000000e100000000000000400000000000000000000000040000000c01000000000000000000000006100000000000000400000000000000000000000000000000541000000000000004000000006100
  | 8, 9 => 0x30040000000000000000000000000000000000c510000000000000000000000061000000000000000000000000000000000000000000000000000100000000000040000000000000000000000000000000000000000000000000400000010410000000000000000000000000000000000000000000000000000000000000000000000000000100000000000040000000c01000000000028400000000000000000000000000000000000000000000000000000000000801000000000000004000000000000
  | 8, 10 => 0x400000001610000000000000000000000000000000000000000000000000001000000015040000000000a1000000000000004000000000000000000000000000000000000100000000000000000000021000000000000000000000000000000000000000400000000000100000000000040000000000000000000000004000000000000000000000000000000000a1000000000058400000000012100000000000000000000000210000000000000000000000541000000000000004000000012100
  | 8, 11 => 0x1
  | 9, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 50 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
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
private theorem z5 : ∀ i, 0 ≤ i → i < 96 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_800 : ∀ i, 800 ≤ i → i < 802 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 800 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 802 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384))))) (range_split (range_split (range_split (range_split z6_400 (range_split z6_416 z6_432)) (range_split z6_448 (range_split z6_464 z6_480))) (range_split (range_split z6_496 (range_split z6_512 z6_528)) (range_split (range_split z6_544 z6_560) (range_split z6_576 z6_592)))) (range_split (range_split (range_split z6_608 (range_split z6_624 z6_640)) (range_split z6_656 (range_split z6_672 z6_688))) (range_split (range_split z6_704 (range_split z6_720 z6_736)) (range_split (range_split z6_752 z6_768) (range_split z6_784 z6_800))))))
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
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2208 : ∀ i, 2208 ≤ i → i < 2224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2224 : ∀ i, 2224 ≤ i → i < 2240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2240 : ∀ i, 2240 ≤ i → i < 2256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2256 : ∀ i, 2256 ≤ i → i < 2272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2272 : ∀ i, 2272 ≤ i → i < 2288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2288 : ∀ i, 2288 ≤ i → i < 2304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2304 : ∀ i, 2304 ≤ i → i < 2320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2320 : ∀ i, 2320 ≤ i → i < 2336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2336 : ∀ i, 2336 ≤ i → i < 2352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2352 : ∀ i, 2352 ≤ i → i < 2368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2368 : ∀ i, 2368 ≤ i → i < 2384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2384 : ∀ i, 2384 ≤ i → i < 2400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2400 : ∀ i, 2400 ≤ i → i < 2416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2416 : ∀ i, 2416 ≤ i → i < 2432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2432 : ∀ i, 2432 ≤ i → i < 2448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2448 : ∀ i, 2448 ≤ i → i < 2464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2464 : ∀ i, 2464 ≤ i → i < 2480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2480 : ∀ i, 2480 ≤ i → i < 2496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2496 : ∀ i, 2496 ≤ i → i < 2512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2512 : ∀ i, 2512 ≤ i → i < 2528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2528 : ∀ i, 2528 ≤ i → i < 2544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2544 : ∀ i, 2544 ≤ i → i < 2560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2560 : ∀ i, 2560 ≤ i → i < 2576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2576 : ∀ i, 2576 ≤ i → i < 2592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2592 : ∀ i, 2592 ≤ i → i < 2608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2608 : ∀ i, 2608 ≤ i → i < 2624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2624 : ∀ i, 2624 ≤ i → i < 2640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2640 : ∀ i, 2640 ≤ i → i < 2656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2656 : ∀ i, 2656 ≤ i → i < 2672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2672 : ∀ i, 2672 ≤ i → i < 2688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2688 : ∀ i, 2688 ≤ i → i < 2696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 2688 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2696 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320))))) (range_split (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400))) (range_split (range_split z7_416 z7_432) (range_split z7_448 (range_split z7_464 z7_480)))) (range_split (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))) (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656)))))) (range_split (range_split (range_split (range_split (range_split z7_672 z7_688) (range_split z7_704 (range_split z7_720 z7_736))) (range_split (range_split z7_752 z7_768) (range_split z7_784 (range_split z7_800 z7_816)))) (range_split (range_split (range_split z7_832 z7_848) (range_split z7_864 (range_split z7_880 z7_896))) (range_split (range_split z7_912 (range_split z7_928 z7_944)) (range_split z7_960 (range_split z7_976 z7_992))))) (range_split (range_split (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 (range_split z7_1056 z7_1072))) (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 (range_split z7_1136 z7_1152)))) (range_split (range_split (range_split z7_1168 z7_1184) (range_split z7_1200 (range_split z7_1216 z7_1232))) (range_split (range_split z7_1248 (range_split z7_1264 z7_1280)) (range_split z7_1296 (range_split z7_1312 z7_1328))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1344 z7_1360) (range_split z7_1376 (range_split z7_1392 z7_1408))) (range_split (range_split z7_1424 z7_1440) (range_split z7_1456 (range_split z7_1472 z7_1488)))) (range_split (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 (range_split z7_1552 z7_1568))) (range_split (range_split z7_1584 (range_split z7_1600 z7_1616)) (range_split z7_1632 (range_split z7_1648 z7_1664))))) (range_split (range_split (range_split (range_split z7_1680 z7_1696) (range_split z7_1712 (range_split z7_1728 z7_1744))) (range_split (range_split z7_1760 z7_1776) (range_split z7_1792 (range_split z7_1808 z7_1824)))) (range_split (range_split (range_split z7_1840 z7_1856) (range_split z7_1872 (range_split z7_1888 z7_1904))) (range_split (range_split z7_1920 (range_split z7_1936 z7_1952)) (range_split z7_1968 (range_split z7_1984 z7_2000)))))) (range_split (range_split (range_split (range_split (range_split z7_2016 z7_2032) (range_split z7_2048 (range_split z7_2064 z7_2080))) (range_split (range_split z7_2096 z7_2112) (range_split z7_2128 (range_split z7_2144 z7_2160)))) (range_split (range_split (range_split z7_2176 z7_2192) (range_split z7_2208 (range_split z7_2224 z7_2240))) (range_split (range_split z7_2256 (range_split z7_2272 z7_2288)) (range_split z7_2304 (range_split z7_2320 z7_2336))))) (range_split (range_split (range_split (range_split z7_2352 z7_2368) (range_split z7_2384 (range_split z7_2400 z7_2416))) (range_split (range_split z7_2432 (range_split z7_2448 z7_2464)) (range_split z7_2480 (range_split z7_2496 z7_2512)))) (range_split (range_split (range_split z7_2528 z7_2544) (range_split z7_2560 (range_split z7_2576 z7_2592))) (range_split (range_split z7_2608 (range_split z7_2624 z7_2640)) (range_split z7_2656 (range_split z7_2672 z7_2688))))))))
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
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_528 : ∀ i, 528 ≤ i → i < 544 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_544 : ∀ i, 544 ≤ i → i < 560 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_560 : ∀ i, 560 ≤ i → i < 576 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_576 : ∀ i, 576 ≤ i → i < 592 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_608 : ∀ i, 608 ≤ i → i < 624 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_624 : ∀ i, 624 ≤ i → i < 640 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_640 : ∀ i, 640 ≤ i → i < 656 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_656 : ∀ i, 656 ≤ i → i < 672 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_672 : ∀ i, 672 ≤ i → i < 688 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_688 : ∀ i, 688 ≤ i → i < 704 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_976 : ∀ i, 976 ≤ i → i < 992 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_992 : ∀ i, 992 ≤ i → i < 1008 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1216 : ∀ i, 1216 ≤ i → i < 1226 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 1216 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1226 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 (range_split z8_192 z8_208))) (range_split (range_split z8_224 z8_240) (range_split z8_256 (range_split z8_272 z8_288))))) (range_split (range_split (range_split (range_split z8_304 z8_320) (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 (range_split z8_416 z8_432)))) (range_split (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512))) (range_split (range_split z8_528 z8_544) (range_split z8_560 (range_split z8_576 z8_592)))))) (range_split (range_split (range_split (range_split (range_split z8_608 z8_624) (range_split z8_640 z8_656)) (range_split (range_split z8_672 z8_688) (range_split z8_704 (range_split z8_720 z8_736)))) (range_split (range_split (range_split z8_752 z8_768) (range_split z8_784 (range_split z8_800 z8_816))) (range_split (range_split z8_832 z8_848) (range_split z8_864 (range_split z8_880 z8_896))))) (range_split (range_split (range_split (range_split z8_912 z8_928) (range_split z8_944 (range_split z8_960 z8_976))) (range_split (range_split z8_992 z8_1008) (range_split z8_1024 (range_split z8_1040 z8_1056)))) (range_split (range_split (range_split z8_1072 z8_1088) (range_split z8_1104 (range_split z8_1120 z8_1136))) (range_split (range_split z8_1152 z8_1168) (range_split z8_1184 (range_split z8_1200 z8_1216)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_48 : ∀ i, 48 ≤ i → i < 57 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 9 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 57 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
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

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340282061490183026371263291272315535360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [4, 13]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_100559__k11_aux

theorem PEqualNP.Outside.V_meta_100559__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282061490183026371263291272315535360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282061490183026371263291272315535360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100559__k11_aux.upper, PEqualNP.Outside.V_meta_100559__k11_aux.lower⟩
