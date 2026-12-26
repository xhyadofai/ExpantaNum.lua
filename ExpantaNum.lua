--[[
ExpantaNum.lua
https://github.com/Naruyoko/ExpantaNum.js
https://github.com/cloudytheconqueror/letter-notation-format
Includes adaptations credited upstream to Decimal.js, break_eternity.js,
The Communitree, The Modding Tree, and The Prestige Tree.

MIT License

Copyright (c) 2020 Naruyoko
Copyright (c) 2021 Bo-gyu Jeong

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

]]
-- 用法：local E = require("ExpantaNum"); print(E("10^^5"):format())
-- array 是从 1 开始的 Lua 表，每项为 {运算符高度, 数值}。
local Infinity, NaN = math.huge, 0/0
local MAX_SAFE_INTEGER = 9007199254740991.0
local Math = setmetatable({
    E = math.exp(1), PI = math.pi, LN2 = math.log(2), LN10 = math.log(10),
    LOG2E = 1/math.log(2), LOG10E = 1/math.log(10),
    SQRT2 = math.sqrt(2), SQRT1_2 = math.sqrt(0.5),
    pow = function(x,y) return x^y end,
    round = function(x) return math.floor(x) + (x-math.floor(x)>=0.5 and 1 or 0) end,
    trunc = function(x) return x<0 and math.ceil(x) or math.floor(x) end,
    log10 = math.log10 or function(x) return math.log(x,10) end,
}, {__index=math})
local MAX_E = Math.log10(MAX_SAFE_INTEGER)
local expantaNumError = "[ExpantaNumError] "
local invalidArgument = expantaNumError .. "Invalid argument: "
local function identity(x) return x end
local function kind(x)
    local k=type(x)
    return k=="nil" and "undefined" or k=="table" and "object" or k
end
local function truth(x)
    return x~=nil and x~=false and x~=0 and x~="" and x==x
end
local function number(x)
    if type(x)=="table" and x.toNumber then return x:toNumber() end
    if x=="" then return 0 end
    return tonumber(x) or NaN
end
local function isNaN(x) local n=number(x); return n~=n end
local function isFinite(x) return math.abs(number(x))<Infinity end
local Num = {MAX_SAFE_INTEGER=MAX_SAFE_INTEGER,MIN_SAFE_INTEGER=-MAX_SAFE_INTEGER,
    MAX_VALUE=1.7976931348623157e308, NaN=NaN, POSITIVE_INFINITY=Infinity,
    NEGATIVE_INFINITY=-Infinity, isFinite=isFinite, isNaN=isNaN,
    isInteger=function(x) return type(x)=="number" and isFinite(x) and math.floor(x)==x end}
local function str(x)
    if type(x)~="number" then return tostring(x) end
    if x~=x then return "NaN" end
    if x==Infinity then return "Infinity" end
    if x==-Infinity then return "-Infinity" end
    if x==0 then return "0" end
    -- Find the shortest decimal precision that round-trips to the same double.
    local s
    for p=1,17 do
        s=string.format("%."..p.."g",x)
        if tonumber(s)==x then break end
    end
    local mantissa, exponent=s:match("^(.-)e([+-]?%d+)$")
    if not exponent then return s end
    local n=tonumber(exponent)
    if n < -6 or n >= 21 then return mantissa.."e"..(n>=0 and "+" or "")..n end
    local sign, digits=mantissa:match("^(-?)(.*)$")
    digits=digits:gsub("%.","")
    if n<0 then return sign.."0."..string.rep("0",-n-1)..digits end
    if n+1>=#digits then return sign..digits..string.rep("0",n+1-#digits) end
    return sign..digits:sub(1,n+1).."."..digits:sub(n+2)
end
local function add(x,y)
    if type(x)=="number" and type(y)=="number" then return x+y end
    return str(x)..str(y)
end
-- Convert the binary significand into exact decimal digits before rounding.
-- Lua's printf can round halfway cases to even; ECMAScript rounds ties up.
local function decimalDigits(x)
    if x==0 then return "0",1 end
    local mantissa,exponent=x,0
    while mantissa>=2^32 do mantissa=mantissa/2^32; exponent=exponent+32 end
    while mantissa<2^-32 do mantissa=mantissa*2^32; exponent=exponent-32 end
    while mantissa>=1 do mantissa=mantissa/2; exponent=exponent+1 end
    while mantissa<0.5 do mantissa=mantissa*2; exponent=exponent-1 end
    local bits=mantissa*2^53
    exponent=exponent-53
    while bits%2==0 do bits=bits/2; exponent=exponent+1 end
    local base=10000000
    local limbs={}
    while bits>0 do
        limbs[#limbs+1]=bits%base
        bits=math.floor(bits/base)
    end
    local multiplier=exponent<0 and 5 or 2
    for _=1,math.abs(exponent) do
        local carry=0
        for i=1,#limbs do
            local v=limbs[i]*multiplier+carry
            limbs[i]=v%base
            carry=math.floor(v/base)
        end
        if carry>0 then limbs[#limbs+1]=carry end
    end
    local parts={string.format("%d",limbs[#limbs])}
    for i=#limbs-1,1,-1 do parts[#parts+1]=string.format("%07d",limbs[i]) end
    local digits=table.concat(parts)
    return digits,#digits+math.min(exponent,0)
end
local function roundedDigits(digits,keep)
    if keep<0 then return "0" end
    if keep>=#digits then return digits..string.rep("0",keep-#digits) end
    local head=digits:sub(1,keep)
    if digits:byte(keep+1)>=53 then
        local rest,nines=head:match("^(.-)(9*)$")
        if rest=="" then return "1"..string.rep("0",#nines) end
        return rest:sub(1,-2)..string.char(rest:byte(-1)+1)..string.rep("0",#nines)
    end
    return head=="" and "0" or head
end
local function places(p)
    p=Math.trunc(p or 0)
    assert(p>=0 and p<=100,"Decimal places out of range")
    return p
end
local function fixed(x,p)
    p=places(p)
    if math.abs(x)>=1e21 or not isFinite(x) then return str(x) end
    local digits,point=decimalDigits(math.abs(x))
    local s=roundedDigits(digits,point+p)
    if #s<=p then s=string.rep("0",p+1-#s)..s end
    if p>0 then s=s:sub(1,#s-p).."."..s:sub(#s-p+1) end
    return (x<0 and "-" or "")..s
end
local function exponential(x,p)
    if not isFinite(x) then return str(x) end
    local digits,point
    if p==nil then
        local s=str(math.abs(x))
        local m,e=s:match("^(.-)e([+-]?%d+)$")
        s=m or s
        point=(s:find("%.") or #s+1)-1+(tonumber(e) or 0)
        digits=s:gsub("%.","")
        local z=digits:match("^0*")
        digits=digits:sub(#z+1):gsub("0+$","")
        point=point-#z
        if digits=="" then digits,point="0",1 end
    else
        p=places(p)
        digits,point=decimalDigits(math.abs(x))
        digits=roundedDigits(digits,p+1)
        if #digits>p+1 then point=point+1; digits=digits:sub(1,p+1) end
    end
    local m=digits:sub(1,1)
    if #digits>1 then m=m.."."..digits:sub(2) end
    local exponent=point-1
    return (x<0 and "-" or "")..m.."e"..(exponent>=0 and "+" or "")..exponent
end


local function commaFormat(num,precision)
    if num==nil then return "NaN" end
    local n=type(num)=="table" and num.array[1][2] or num
    if n<0.001 then return fixed(0,precision) end
    local s=str(num):match("^[^.]+")
    return (s:reverse():gsub("(%d%d%d)", "%1,"):reverse():gsub("^,", ""))
end
local function regularFormat(num,precision)
    if isNaN(num) then return "NaN" end
    precision=precision or 0
    local n=type(num)=="table" and num.array[1][2] or num
    if n<0.001 then return fixed(0,precision) end
    if precision==0 then return commaFormat(type(num)=="table" and num:floor() or math.floor(num)) end
    local whole,frac=str(num):match("^([^%.]+)%.?(.*)$")
    return whole.."."..(frac..string.rep("0",precision)):sub(1,precision)
end
local function at(s,i) return s:sub(i+1,i+1) end
local function substring(s,i,j) return s:sub(i+1,j) end
local function indexOf(s,p) return (s:find(p,1,true) or 0)-1 end
local function search(s,p) return (s:find(p) or 0)-1 end
local function minusCount(s) local _,n=s:gsub("-",""); return n end
local function split(s,p)
    local r,start={},1
    while true do
        local i,j=s:find(p,start)
        if not i then r[#r+1]=s:sub(start); return r end
        r[#r+1]=s:sub(start,i-1)
        start=j+1
    end
end
local function sortArray(t,cmp) table.sort(t,function(a,b) return cmp(a,b)<0 end) end
local function unshift(t,v) table.insert(t,1,v) end
local function splice(t,i,n,v)
    for _=1,math.min(n,#t-i) do table.remove(t,i+1) end
    if v~=nil then table.insert(t,i+1,v) end
end
local function describe(a)
    local t={}
    for i,v in ipairs(a) do t[i]="["..str(v[1])..","..str(v[2]).."]" end
    return "["..table.concat(t,",").."]"
end
local function operatorPrefix(s) return s:match("^%(?10[%^{]")~=nil end
local function decimal(s)
    return s:match("^%d+%.?%d*$") or s:match("^%.%d+$")
end
local function validNumeral(s)
    s=s:gsub("^[+%-]+","")
    if s=="Infinity" or s=="NaN" then return true end
    s=s:gsub("^J%^%d+ ","",1):gsub("^J+","",1)
    while operatorPrefix(s) do
        local op=s:match("^%(10%^+%)%^[1-9]%d* ") or s:match("^%(10{[1-9]%d*}%)%^[1-9]%d* ")
            or s:match("^10%^+") or s:match("^10{[1-9]%d*}")
        if not op then return false end
        s=s:sub(#op+1)
    end
    local parts=split(s,"[Ee]")
    for i,v in ipairs(parts) do
        if i>1 then v=v:gsub("^[+%-]*","") end
        if not decimal(v) and not (i<#parts and v=="") then return false end
    end
    return true
end
local function validHyper(s)
    s=s:gsub("^[+%-]*","")
    if s=="Infinity" or s=="NaN" or s=="0" then return true end
    if s:sub(1,1)~="E" then return s:match("^[1-9]%d*%.?%d*$")~=nil end
    local a=split(s:sub(2),"#")
    if not a[1]:match("^[1-9]%d*%.?%d*$") then return false end
    for i=2,#a do if not a[i]:match("^[1-9]%d*$") then return false end end
    return true
end
local FORMAT_DEBUG,MAX_LOGP1_REPEATS,LOG5E=0,48,0.6213349345596119
-- An integer J rank expands into consecutive operator heights. Construct the
-- retained suffix directly to avoid sorting after every individual expansion.
local function diagonal(rank,limit)
    local first=math.max(0,rank-limit)
    local ops={{first,first==0 and 1e10 or 10}}
    for i=2,math.min(rank,limit) do ops[i]={first+(i-1),8} end
    return ops
end
local function library(settings)
local E,P,R={}, {}, {}
local Q=E
local function isInstance(x) return type(x)=="table" and getmetatable(x)==P end
local function isArray(x) return type(x)=="table" and not x.array and not getmetatable(x) end


local debugMessageSent, f_gamma, OMEGA, f_lambertw, d_lambertw, standardizeMessageSent, decimalPlaces, LONG_STRING_MIN_LENGTH, log10LongString, polarize, arraySearch, setToZero, format, formatWhole, formatSmall

R.ZERO = 0

R.ONE = 1

R.E = Math.E

R.LN2 = Math.LN2

R.LN10 = Math.LN10

R.LOG2E = Math.LOG2E

R.LOG10E = Math.LOG10E

R.PI = Math.PI

R.SQRT1_2 = Math.SQRT1_2

R.SQRT2 = Math.SQRT2

R.MAX_SAFE_INTEGER = MAX_SAFE_INTEGER

R.MIN_SAFE_INTEGER = Num.MIN_SAFE_INTEGER

R.NaN = Num.NaN

R.NEGATIVE_INFINITY = Num.NEGATIVE_INFINITY

R.POSITIVE_INFINITY = Num.POSITIVE_INFINITY

R.E_MAX_SAFE_INTEGER = add("e", MAX_SAFE_INTEGER)

R.EE_MAX_SAFE_INTEGER = add("ee", MAX_SAFE_INTEGER)

R.TETRATED_MAX_SAFE_INTEGER = add("10^^", MAX_SAFE_INTEGER)

R.GRAHAMS_NUMBER = "J^63 10^^^(10^)^7625597484984 3638334640023.7783"

-- 符号与比较
P.abs = function(self)
    local x
    x = self:clone()
    x.sign = 1
    return x
end
P.absoluteValue = P.abs

Q.abs = function(x)
    return E(x):abs()
end
Q.absoluteValue = Q.abs

P.neg = function(self)
    local x
    x = self:clone()
    x.sign = (x.sign * (-1))
    return x
end
P.negate = P.neg

Q.neg = function(x)
    return E(x):neg()
end
Q.negate = Q.neg

P.cmp = function(self, other)
    local m, r, e, f, i, l
    if (not isInstance(other)) then
        other = E(other)
    end
    if (isNaN(self.array[1][2]) or isNaN(other.array[1][2])) then
        return NaN
    end
    if ((self.array[1][2] == Infinity) and (other.array[1][2] ~= Infinity)) then
        return self.sign
    end
    if ((self.array[1][2] ~= Infinity) and (other.array[1][2] == Infinity)) then
        return (-other.sign)
    end
    if (((((#self.array) == 1) and (self.array[1][2] == 0)) and ((#other.array) == 1)) and (other.array[1][2] == 0)) then
        return 0
    end
    if (self.sign ~= other.sign) then
        return self.sign
    end
    m = self.sign
    if (self.layer > other.layer) then
        r = 1
    elseif (self.layer < other.layer) then
        r = (-1)
    else
        i = 0
        l = Math.min((#self.array), (#other.array))
        while (i < l) do
            e = self.array[(((#self.array) - 1) - i) + 1]
            f = other.array[(((#other.array) - 1) - i) + 1]
            if ((e[1] > f[1]) or ((e[1] == f[1]) and (e[2] > f[2]))) then
                r = 1
                break
            elseif ((e[1] < f[1]) or ((e[1] == f[1]) and (e[2] < f[2]))) then
                r = (-1)
                break
            end
            i = i + 1
        end
        if (r == nil) then
            if ((#self.array) == (#other.array)) then
                r = 0
            elseif ((#self.array) > (#other.array)) then
                e = self.array[((#self.array) - l) + 1]
                if ((e[1] >= 1) or (e[2] > 10)) then
                    r = 1
                else
                    r = (-1)
                end
            else
                e = other.array[((#other.array) - l) + 1]
                if ((e[1] >= 1) or (e[2] > 10)) then
                    r = (-1)
                else
                    r = 1
                end
            end
        end
    end
    return (r * m)
end
P.compareTo = P.cmp

Q.cmp = function(x, y)
    return E(x):cmp(y)
end
Q.compare = Q.cmp

P.gt = function(self, other)
    return (self:cmp(other) > 0)
end
P.greaterThan = P.gt

Q.gt = function(x, y)
    return E(x):gt(y)
end
Q.greaterThan = Q.gt

P.gte = function(self, other)
    return (self:cmp(other) >= 0)
end
P.greaterThanOrEqualTo = P.gte

Q.gte = function(x, y)
    return E(x):gte(y)
end
Q.greaterThanOrEqualTo = Q.gte

P.lt = function(self, other)
    return (self:cmp(other) < 0)
end
P.lessThan = P.lt

Q.lt = function(x, y)
    return E(x):lt(y)
end
Q.lessThan = Q.lt

P.lte = function(self, other)
    return (self:cmp(other) <= 0)
end
P.lessThanOrEqualTo = P.lte

Q.lte = function(x, y)
    return E(x):lte(y)
end
Q.lessThanOrEqualTo = Q.lte

P.eq = function(self, other)
    return (self:cmp(other) == 0)
end
P.equal = P.eq
P.equalsTo = P.equal

Q.eq = function(x, y)
    return E(x):eq(y)
end
Q.equal = Q.eq
Q.equalsTo = Q.equal

P.neq = function(self, other)
    return (self:cmp(other) ~= 0)
end
P.notEqual = P.neq
P.notEqualsTo = P.notEqual

Q.neq = function(x, y)
    return E(x):neq(y)
end
Q.notEqual = Q.neq
Q.notEqualsTo = Q.notEqual

P.min = function(self, other)
    return (function() if self:lt(other) then return self:clone() else return E(other) end end)()
end
P.minimum = P.min

Q.min = function(x, y)
    return E(x):min(y)
end
Q.minimum = Q.min

P.max = function(self, other)
    return (function() if self:gt(other) then return self:clone() else return E(other) end end)()
end
P.maximum = P.max

Q.max = function(x, y)
    return E(x):max(y)
end
Q.maximum = Q.max

P.cmp_tolerance = function(self, other, tolerance)
    if (not isInstance(other)) then
        other = E(other)
    end
    return (self:eq_tolerance(other, tolerance) and 0 or self:cmp(other))
end
P.compareTo_tolerance = P.cmp_tolerance

Q.cmp_tolerance = function(x, y, tolerance)
    return E(x):cmp_tolerance(y, tolerance)
end
Q.compare_tolerance = Q.cmp_tolerance

P.gt_tolerance = function(self, other, tolerance)
    if (not isInstance(other)) then
        other = E(other)
    end
    return ((not self:eq_tolerance(other, tolerance)) and self:gt(other))
end
P.greaterThan_tolerance = P.gt_tolerance

Q.gt_tolerance = function(x, y, tolerance)
    return E(x):gt_tolerance(y, tolerance)
end
Q.greaterThan_tolerance = Q.gt_tolerance

P.gte_tolerance = function(self, other, tolerance)
    if (not isInstance(other)) then
        other = E(other)
    end
    return (truth(self:eq_tolerance(other, tolerance)) and self:eq_tolerance(other, tolerance) or self:gt(other))
end
P.greaterThanOrEqualTo_tolerance = P.gte_tolerance

Q.gte_tolerance = function(x, y, tolerance)
    return E(x):gte_tolerance(y, tolerance)
end
Q.greaterThanOrEqualTo_tolerance = Q.gte_tolerance

P.lt_tolerance = function(self, other, tolerance)
    if (not isInstance(other)) then
        other = E(other)
    end
    return ((not self:eq_tolerance(other, tolerance)) and self:lt(other))
end
P.lessThan_tolerance = P.lt_tolerance

Q.lt_tolerance = function(x, y, tolerance)
    return E(x):lt_tolerance(y, tolerance)
end
Q.lessThan_tolerance = Q.lt_tolerance

P.lte_tolerance = function(self, other, tolerance)
    if (not isInstance(other)) then
        other = E(other)
    end
    return (truth(self:eq_tolerance(other, tolerance)) and self:eq_tolerance(other, tolerance) or self:lt(other))
end
P.lessThanOrEqualTo_tolerance = P.lte_tolerance

Q.lte_tolerance = function(x, y, tolerance)
    return E(x):lte_tolerance(y, tolerance)
end
Q.lessThanOrEqualTo_tolerance = Q.lte_tolerance

P.eq_tolerance = function(self, other, tolerance)
    local a, b, x, y, i, c, d, e, f
    if (not isInstance(other)) then
        other = E(other)
    end
    if (tolerance == nil) then
        tolerance = 1e-07
    end
    if ((self:isNaN() or other:isNaN()) or (self:isFinite() ~= other:isFinite())) then
        return false
    end
    if (self.sign ~= other.sign) then
        return false
    end
    if (Math.abs((self.layer - other.layer)) > 1) then
        return false
    end
    if (self.layer ~= other.layer) then
        if (self.layer > other.layer) then
            x = self
            y = other
        else
            x = other
            y = self
        end
        if (not (((((#x.array) == 2) and (x.array[1][1] == 0)) and (x.array[2][1] == 1)) and (x.array[2][2] == 1))) then
            return false
        end
        a = x.array[1][2]
        if (y.array[((#y.array) - 1) + 1][2] >= 10) then
            b = Math.log10(add(y.array[((#y.array) - 1) + 1][1], 1))
        else
            b = Math.log10(y.array[((#y.array) - 1) + 1][1])
        end
    else
        if (Math.abs((self.array[((#self.array) - 1) + 1][1] - other.array[((#other.array) - 1) + 1][1])) > 1) then
            return false
        end
        i = 1
        while ((Math.max((#self.array), (#other.array)) - i) >= 0) do
            c = self.array[((#self.array) - i) + 1][1]
            d = other.array[((#other.array) - i) + 1][1]
            if (c ~= d) then
                if (c > d) then
                    x = self
                    y = other
                else
                    x = other
                    y = self
                    c = d
                end
                e = x.array[((#x.array) - i) + 1][2]
                f = 0
            else
                x = self
                y = other
                e = x.array[((#x.array) - i) + 1][2]
                f = y.array[((#y.array) - i) + 1][2]
                if (((#x.array) - i) == 0) then
                    a = e
                    b = f
                    break
                end
            end
            if (Math.abs((e - f)) > 1) then
                return false
            end
            if (e ~= f) then
                if (not ((((#x.array) - i) < 2) or ((((((#x.array) - i) == 2) and (x.array[1][1] == 0)) and (x.array[2][1] == 1)) and (x.array[2][2] == 1)))) then
                    return false
                end
                a = x.array[1][2]
                if (c == 1) then
                    b = Math.log10(y:operator(0))
                elseif ((c == 2) and (y:operator(0) >= 10000000000)) then
                    b = Math.log10(add(y:operator(1), 2))
                elseif (y:operator((c - 2)) >= 10) then
                    b = Math.log10(add(y:operator((c - 1)), 1))
                else
                    b = Math.log10(y:operator((c - 1)))
                end
                break
            end
            i = i + 1
        end
    end
    return (Math.abs((a - b)) <= (tolerance * Math.max(Math.abs(a), Math.abs(b))))
end
P.equal_tolerance = P.eq_tolerance
P.equalsTo_tolerance = P.equal_tolerance

Q.eq_tolerance = function(x, y, tolerance)
    return E(x):eq_tolerance(y, tolerance)
end
Q.equal_tolerance = Q.eq_tolerance
Q.equalsTo_tolerance = Q.equal_tolerance

P.neq_tolerance = function(self, other, tolerance)
    return (not self:eq_tolerance(other, tolerance))
end
P.notEqual_tolerance = P.neq_tolerance
P.notEqualsTo_tolerance = P.notEqual_tolerance

Q.neq_tolerance = function(x, y, tolerance)
    return E(x):neq_tolerance(y, tolerance)
end
Q.notEqual_tolerance = Q.neq_tolerance
Q.notEqualsTo_tolerance = Q.notEqual_tolerance

P.ispos = function(self)
    return self:gt(E.ZERO)
end
P.isPositive = P.ispos

Q.ispos = function(x)
    return E(x):ispos()
end
Q.isPositive = Q.ispos

P.isneg = function(self)
    return self:lt(E.ZERO)
end
P.isNegative = P.isneg

Q.isneg = function(x)
    return E(x):isneg()
end
Q.isNegative = Q.isneg

P.isNaN = function(self)
    return isNaN(self.array[1][2])
end

Q.isNaN = function(x)
    return E(x):isNaN()
end

P.isFinite = function(self)
    return isFinite(self.array[1][2])
end

Q.isFinite = function(x)
    return E(x):isFinite()
end

P.isInfinite = function(self)
    return (self.array[1][2] == Infinity)
end

Q.isInfinite = function(x)
    return E(x):isInfinite()
end

P.isint = function(self)
    if (self.sign == (-1)) then
        return self:abs():isint()
    end
    if self:gt(E.MAX_SAFE_INTEGER) then
        return true
    end
    return Num.isInteger(self:toNumber())
end
P.isInteger = P.isint

Q.isint = function(x)
    return E(x):isint()
end
Q.isInteger = Q.isint

P.floor = function(self)
    if self:isInteger() then
        return self:clone()
    end
    return E(Math.floor(self:toNumber()))
end

Q.floor = function(x)
    return E(x):floor()
end

P.ceil = function(self)
    if self:isInteger() then
        return self:clone()
    end
    return E(Math.ceil(self:toNumber()))
end
P.ceiling = P.ceil

Q.ceil = function(x)
    return E(x):ceil()
end
Q.ceiling = Q.ceil

P.round = function(self)
    if self:isInteger() then
        return self:clone()
    end
    return E(Math.round(self:toNumber()))
end

Q.round = function(x)
    return E(x):round()
end

debugMessageSent = false

-- 算术运算
P.add = function(self, other)
    local x, p, q, op0, op1, t, a
    x = self:clone()
    other = E(other)
    if (E.debug >= E.NORMAL) then
        print(add(add(self, "+"), other))
        if (not truth(debugMessageSent)) then
            print(add(expantaNumError, "Debug output via 'debug' is being deprecated and will be removed in the future!"))
            debugMessageSent = true
        end
    end
    if (x.sign == (-1)) then
        return x:neg():add(other:neg()):neg()
    end
    if (other.sign == (-1)) then
        return x:sub(other:neg())
    end
    if x:eq(E.ZERO) then
        return other
    end
    if other:eq(E.ZERO) then
        return x
    end
    if ((x:isNaN() or other:isNaN()) or ((x:isInfinite() and other:isInfinite()) and x:eq(other:neg()))) then
        return E.NaN:clone()
    end
    if x:isInfinite() then
        return x
    end
    if other:isInfinite() then
        return other
    end
    p = x:min(other)
    q = x:max(other)
    op0 = q:operator(0)
    op1 = q:operator(1)
    if (q:gt(E.E_MAX_SAFE_INTEGER) or q:div(p):gt(E.MAX_SAFE_INTEGER)) then
        t = q
    elseif (not truth(op1)) then
        t = E(add(x:toNumber(), other:toNumber()))
    elseif (op1 == 1) then
        a = (function() if truth(p:operator(1)) then return p:operator(0) else return Math.log10(p:operator(0)) end end)()
        t = E({add(a, Math.log10(add(Math.pow(10, (op0 - a)), 1))), 1})
    end
    q = nil
    p = q
    return t
end
P.plus = P.add

Q.add = function(x, y)
    return E(x):add(y)
end
Q.plus = Q.add

P.sub = function(self, other)
    local x, p, q, n, op0, op1, t, a
    x = self:clone()
    other = E(other)
    if (E.debug >= E.NORMAL) then
        print(add(add(x, "-"), other))
    end
    if (x.sign == (-1)) then
        return x:neg():sub(other:neg()):neg()
    end
    if (other.sign == (-1)) then
        return x:add(other:neg())
    end
    if x:eq(other) then
        return E.ZERO:clone()
    end
    if other:eq(E.ZERO) then
        return x
    end
    if ((x:isNaN() or other:isNaN()) or (x:isInfinite() and other:isInfinite())) then
        return E.NaN:clone()
    end
    if x:isInfinite() then
        return x
    end
    if other:isInfinite() then
        return other:neg()
    end
    p = x:min(other)
    q = x:max(other)
    n = other:gt(x)
    op0 = q:operator(0)
    op1 = q:operator(1)
    if (q:gt(E.E_MAX_SAFE_INTEGER) or q:div(p):gt(E.MAX_SAFE_INTEGER)) then
        t = q
        t = (function() if truth(n) then return t:neg() else return t end end)()
    elseif (not truth(op1)) then
        t = E((x:toNumber() - other:toNumber()))
    elseif (op1 == 1) then
        a = (function() if truth(p:operator(1)) then return p:operator(0) else return Math.log10(p:operator(0)) end end)()
        t = E({add(a, Math.log10((Math.pow(10, (op0 - a)) - 1))), 1})
        t = (function() if truth(n) then return t:neg() else return t end end)()
    end
    q = nil
    p = q
    return t
end
P.minus = P.sub

Q.sub = function(x, y)
    return E(x):sub(y)
end
Q.minus = Q.sub

P.mul = function(self, other)
    local x, n
    x = self:clone()
    other = E(other)
    if (E.debug >= E.NORMAL) then
        print(add(add(x, "*"), other))
    end
    if ((x.sign * other.sign) == (-1)) then
        return x:abs():mul(other:abs()):neg()
    end
    if (x.sign == (-1)) then
        return x:abs():mul(other:abs())
    end
    if (((x:isNaN() or other:isNaN()) or (x:eq(E.ZERO) and other:isInfinite())) or (x:isInfinite() and other:abs():eq(E.ZERO))) then
        return E.NaN:clone()
    end
    if other:eq(E.ZERO) then
        return E.ZERO:clone()
    end
    if other:eq(E.ONE) then
        return x:clone()
    end
    if x:isInfinite() then
        return x
    end
    if other:isInfinite() then
        return other
    end
    if x:max(other):gt(E.EE_MAX_SAFE_INTEGER) then
        return x:max(other)
    end
    n = (x:toNumber() * other:toNumber())
    if (n <= MAX_SAFE_INTEGER) then
        return E(n)
    end
    return E.pow(10, x:log10():add(other:log10()))
end
P.times = P.mul

Q.mul = function(x, y)
    return E(x):mul(y)
end
Q.times = Q.mul

P.div = function(self, other)
    local x, n, pw, fp
    x = self:clone()
    other = E(other)
    if (E.debug >= E.NORMAL) then
        print(add(add(x, "/"), other))
    end
    if ((x.sign * other.sign) == (-1)) then
        return x:abs():div(other:abs()):neg()
    end
    if (x.sign == (-1)) then
        return x:abs():div(other:abs())
    end
    if (((x:isNaN() or other:isNaN()) or (x:isInfinite() and other:isInfinite())) or (x:eq(E.ZERO) and other:eq(E.ZERO))) then
        return E.NaN:clone()
    end
    if other:eq(E.ZERO) then
        return E.POSITIVE_INFINITY:clone()
    end
    if other:eq(E.ONE) then
        return x:clone()
    end
    if x:eq(other) then
        return E.ONE:clone()
    end
    if x:isInfinite() then
        return x
    end
    if other:isInfinite() then
        return E.ZERO:clone()
    end
    if x:max(other):gt(E.EE_MAX_SAFE_INTEGER) then
        return (function() if x:gt(other) then return x:clone() else return E.ZERO:clone() end end)()
    end
    n = (x:toNumber() / other:toNumber())
    if (n <= MAX_SAFE_INTEGER) then
        return E(n)
    end
    pw = E.pow(10, x:log10():sub(other:log10()))
    fp = pw:floor()
    if pw:sub(fp):lt(E(1e-09)) then
        return fp
    end
    return pw
end
P.divide = P.div

Q.div = function(x, y)
    return E(x):div(y)
end
Q.divide = Q.div

P.rec = function(self)
    if (E.debug >= E.NORMAL) then
        print(add(self, "^-1"))
    end
    if (self:isNaN() or self:eq(E.ZERO)) then
        return E.NaN:clone()
    end
    if self:abs():gt("2e323") then
        return E.ZERO:clone()
    end
    return E((1 / self))
end
P.reciprocate = P.rec

Q.rec = function(x)
    return E(x):rec()
end
Q.reciprocate = Q.rec

P.mod = function(self, other)
    other = E(other)
    if other:eq(E.ZERO) then
        return E.ZERO:clone()
    end
    if ((self.sign * other.sign) == (-1)) then
        return self:abs():mod(other:abs()):neg()
    end
    if (self.sign == (-1)) then
        return self:abs():mod(other:abs())
    end
    return self:sub(self:div(other):floor():mul(other))
end
P.modular = P.mod

Q.mod = function(x, y)
    return E(x):mod(y)
end
Q.modular = Q.mod

-- Gamma 函数与阶乘
f_gamma = function(n)
    local scal1, l, n2, np
    if (not isFinite(n)) then
        return n
    end
    if (n < (-50)) then
        if (n == Math.trunc(n)) then
            return Num.NEGATIVE_INFINITY
        end
        return 0
    end
    scal1 = 1
    while (n < 10) do
        scal1 = (scal1 * n)
        n = n + 1
    end
    n = n - 1
    l = 0.9189385332046727
    l = add(l, (add(n, 0.5) * Math.log(n)))
    l = l - n
    n2 = (n * n)
    np = n
    l = add(l, (1 / (12 * np)))
    np = np * n2
    l = l - (1 / (360 * np))
    np = np * n2
    l = add(l, (1 / (1260 * np)))
    np = np * n2
    l = l - (1 / (1680 * np))
    np = np * n2
    l = add(l, (1 / (1188 * np)))
    np = np * n2
    l = l - (691 / (360360 * np))
    np = np * n2
    l = add(l, (7 / (1092 * np)))
    np = np * n2
    l = l - (3617 / (122400 * np))
    return (Math.exp(l) / scal1)
end

P.gamma = function(self)
    local x, n, t, l, n2, np, lm, adj, l2, lt
    x = self:clone()
    if x:gt(E.TETRATED_MAX_SAFE_INTEGER) then
        return x
    end
    if x:gt(E.E_MAX_SAFE_INTEGER) then
        return E.exp(x)
    end
    if x:gt(E.MAX_SAFE_INTEGER) then
        return E.exp(E.mul(x, E.ln(x):sub(1)))
    end
    n = x:operator(0)
    if (n > 1) then
        if (n < 24) then
            return E(f_gamma((x.sign * n)))
        end
        t = (n - 1)
        l = 0.9189385332046727
        l = add(l, (add(t, 0.5) * Math.log(t)))
        l = l - t
        n2 = (t * t)
        np = t
        lm = (12 * np)
        adj = (1 / lm)
        l2 = add(l, adj)
        if (l2 == l) then
            return E.exp(l)
        end
        l = l2
        np = np * n2
        lm = (360 * np)
        adj = (1 / lm)
        l2 = (l - adj)
        if (l2 == l) then
            return E.exp(l)
        end
        l = l2
        np = np * n2
        lm = (1260 * np)
        lt = (1 / lm)
        l = add(l, lt)
        np = np * n2
        lm = (1680 * np)
        lt = (1 / lm)
        l = l - lt
        return E.exp(l)
    else
        return self:rec()
    end
end

Q.gamma = function(x)
    return E(x):gamma()
end

Q.factorials = {
    1, 1, 2, 6, 24,
    120, 720, 5040, 40320, 362880,
    3628800, 39916800, 479001600, 6227020800, 87178291200,
    1307674368000, 20922789888000, 355687428096000, 6402373705728000, 121645100408832000,
    2432902008176640000, 51090942171709440000, 1.1240007277776077e+21, 2.585201673888498e+22, 6.204484017332394e+23,
    1.5511210043330986e+25, 4.0329146112660565e+26, 1.0888869450418352e+28, 3.0488834461171387e+29, 8.841761993739702e+30,
    2.6525285981219107e+32, 8.222838654177922e+33, 2.631308369336935e+35, 8.683317618811886e+36, 2.9523279903960416e+38,
    1.0333147966386145e+40, 3.7199332678990125e+41, 1.3763753091226346e+43, 5.230226174666011e+44, 2.0397882081197444e+46,
    8.159152832478977e+47, 3.345252661316381e+49, 1.40500611775288e+51, 6.041526306337383e+52, 2.658271574788449e+54,
    1.1962222086548019e+56, 5.502622159812089e+57, 2.5862324151116818e+59, 1.2413915592536073e+61, 6.082818640342675e+62,
    3.0414093201713376e+64, 1.5511187532873822e+66, 8.065817517094388e+67, 4.2748832840600255e+69, 2.308436973392414e+71,
    1.2696403353658276e+73, 7.109985878048635e+74, 4.0526919504877214e+76, 2.3505613312828785e+78, 1.3868311854568984e+80,
    8.32098711274139e+81, 5.075802138772248e+83, 3.146997326038794e+85, 1.98260831540444e+87, 1.2688693218588417e+89,
    8.247650592082472e+90, 5.443449390774431e+92, 3.647111091818868e+94, 2.4800355424368305e+96, 1.711224524281413e+98,
    1.1978571669969892e+100, 8.504785885678623e+101, 6.1234458376886085e+103, 4.4701154615126844e+105, 3.307885441519386e+107,
    2.48091408113954e+109, 1.8854947016660504e+111, 1.4518309202828587e+113, 1.1324281178206297e+115, 8.946182130782976e+116,
    7.156945704626381e+118, 5.797126020747368e+120, 4.753643337012842e+122, 3.945523969720659e+124, 3.314240134565353e+126,
    2.81710411438055e+128, 2.4227095383672734e+130, 2.107757298379528e+132, 1.8548264225739844e+134, 1.650795516090846e+136,
    1.4857159644817615e+138, 1.352001527678403e+140, 1.2438414054641308e+142, 1.1567725070816416e+144, 1.087366156656743e+146,
    1.032997848823906e+148, 9.916779348709496e+149, 9.619275968248212e+151, 9.426890448883248e+153, 9.332621544394415e+155,
    9.332621544394415e+157, 9.42594775983836e+159, 9.614466715035127e+161, 9.90290071648618e+163, 1.0299016745145628e+166,
    1.081396758240291e+168, 1.1462805637347084e+170, 1.226520203196138e+172, 1.324641819451829e+174, 1.4438595832024937e+176,
    1.588245541522743e+178, 1.7629525510902446e+180, 1.974506857221074e+182, 2.2311927486598138e+184, 2.5435597334721877e+186,
    2.925093693493016e+188, 3.393108684451898e+190, 3.969937160808721e+192, 4.684525849754291e+194, 5.574585761207606e+196,
    6.689502913449127e+198, 8.094298525273444e+200, 9.875044200833601e+202, 1.214630436702533e+205, 1.506141741511141e+207,
    1.882677176888926e+209, 2.372173242880047e+211, 3.0126600184576594e+213, 3.856204823625804e+215, 4.974504222477287e+217,
    6.466855489220474e+219, 8.47158069087882e+221, 1.1182486511960043e+224, 1.4872707060906857e+226, 1.9929427461615188e+228,
    2.6904727073180504e+230, 3.659042881952549e+232, 5.012888748274992e+234, 6.917786472619489e+236, 9.615723196941089e+238,
    1.3462012475717526e+241, 1.898143759076171e+243, 2.695364137888163e+245, 3.854370717180073e+247, 5.5502938327393044e+249,
    8.047926057471992e+251, 1.1749972043909107e+254, 1.727245890454639e+256, 2.5563239178728654e+258, 3.80892263763057e+260,
    5.713383956445855e+262, 8.62720977423324e+264, 1.3113358856834524e+267, 2.0063439050956823e+269, 3.0897696138473508e+271,
    4.789142901463394e+273, 7.471062926282894e+275, 1.1729568794264145e+278, 1.853271869493735e+280, 2.9467022724950384e+282,
    4.7147236359920616e+284, 7.590705053947219e+286, 1.2296942187394494e+289, 2.0044015765453026e+291, 3.287218585534296e+293,
    5.423910666131589e+295, 9.003691705778438e+297, 1.503616514864999e+300, 2.5260757449731984e+302, 4.269068009004705e+304,
    7.257415615307999e+306
}

P.fact = function(self)
    local x, f, errorFixer, e
    x = self:clone()
    f = E.factorials
    if (x:lt(E.ZERO) or (not x:isint())) then
        return x:add(1):gamma()
    end
    if x:lte(170) then
        return E(f[number(x) + 1])
    end
    errorFixer = 1
    e = number(x)
    if (e < 500) then
        e = add(e, ((163879 / 209018880) * Math.pow(e, 5)))
    end
    if (e < 1000) then
        e = add(e, (((-571) / 2488320) * Math.pow(e, 4)))
    end
    if (e < 50000) then
        e = add(e, (((-139) / 51840) * Math.pow(e, 3)))
    end
    if (e < 10000000) then
        e = add(e, ((1 / 288) * Math.pow(e, 2)))
    end
    if (e < 100000000000000000000) then
        e = add(e, ((1 / 12) * e))
    end
    return x:div(E.E):pow(x):mul(x:mul(E.PI):mul(2):sqrt()):times(errorFixer)
end
P.factorial = P.fact

Q.fact = function(x)
    return E(x):fact()
end
Q.factorial = Q.fact

-- 幂、根与对数
P.pow = function(self, other)
    local n
    other = E(other)
    if (E.debug >= E.NORMAL) then
        print(add(add(self, "^"), other))
    end
    if other:eq(E.ZERO) then
        return E.ONE:clone()
    end
    if other:eq(E.ONE) then
        return self:clone()
    end
    if other:lt(E.ZERO) then
        return self:pow(other:neg()):rec()
    end
    if (self:lt(E.ZERO) and other:isint()) then
        if other:mod(2):lt(E.ONE) then
            return self:abs():pow(other)
        end
        return self:abs():pow(other):neg()
    end
    if self:lt(E.ZERO) then
        return E.NaN:clone()
    end
    if self:eq(E.ONE) then
        return E.ONE:clone()
    end
    if self:eq(E.ZERO) then
        return E.ZERO:clone()
    end
    if self:max(other):gt(E.TETRATED_MAX_SAFE_INTEGER) then
        return self:max(other)
    end
    if self:eq(10) then
        if other:gt(E.ZERO) then
            other:operator(1, (truth(add(other:operator(1), 1)) and add(other:operator(1), 1) or 1))
            other:normalize()
            return other
        else
            return E(Math.pow(10, other:toNumber()))
        end
    end
    if other:lt(E.ONE) then
        return self:root(other:rec())
    end
    n = Math.pow(self:toNumber(), other:toNumber())
    if (n <= MAX_SAFE_INTEGER) then
        return E(n)
    end
    return E.pow(10, self:log10():mul(other))
end
P.toPower = P.pow

Q.pow = function(x, y)
    return E(x):pow(y)
end
Q.toPower = Q.pow

P.exp = function(self)
    return E.pow(Math.E, self)
end
P.exponential = P.exp

Q.exp = function(x)
    return E.pow(Math.E, x)
end
Q.exponential = Q.exp

P.sqrt = function(self)
    return self:root(2)
end
P.squareRoot = P.sqrt

Q.sqrt = function(x)
    return E(x):root(2)
end
Q.squareRoot = Q.sqrt

P.cbrt = function(self)
    return self:root(3)
end
P.cubeRoot = P.cbrt

Q.cbrt = function(x)
    return E(x):root(3)
end
Q.cubeRoot = Q.cbrt

P.root = function(self, other)
    other = E(other)
    if (E.debug >= E.NORMAL) then
        print(add(add(self, "root"), other))
    end
    if other:eq(E.ONE) then
        return self:clone()
    end
    if other:lt(E.ZERO) then
        return self:root(other:neg()):rec()
    end
    if other:lt(E.ONE) then
        return self:pow(other:rec())
    end
    if ((self:lt(E.ZERO) and other:isint()) and other:mod(2):eq(E.ONE)) then
        return self:neg():root(other):neg()
    end
    if self:lt(E.ZERO) then
        return E.NaN:clone()
    end
    if self:eq(E.ONE) then
        return E.ONE:clone()
    end
    if self:eq(E.ZERO) then
        return E.ZERO:clone()
    end
    if self:max(other):gt(E.TETRATED_MAX_SAFE_INTEGER) then
        return (function() if self:gt(other) then return self:clone() else return E.ZERO:clone() end end)()
    end
    return E.pow(10, self:log10():div(other))
end

Q.root = function(x, y)
    return E(x):root(y)
end

P.log10 = function(self)
    local x
    x = self:clone()
    if (E.debug >= E.NORMAL) then
        print(add("log", self))
    end
    if x:lt(E.ZERO) then
        return E.NaN:clone()
    end
    if x:eq(E.ZERO) then
        return E.NEGATIVE_INFINITY:clone()
    end
    if x:lte(E.MAX_SAFE_INTEGER) then
        return E(Math.log10(x:toNumber()))
    end
    if (not x:isFinite()) then
        return x
    end
    if x:gt(E.TETRATED_MAX_SAFE_INTEGER) then
        return x
    end
    x:operator(1, (x:operator(1) - 1))
    return x:normalize()
end
P.generalLogarithm = P.log10

Q.log10 = function(x)
    return E(x):log10()
end
Q.generalLogarithm = Q.log10

P.logBase = function(self, base)
    if (base == nil) then
        base = Math.E
    end
    return self:log10():div(E.log10(base))
end
P.logarithm = P.logBase

Q.logBase = function(x, base)
    return E(x):logBase(base)
end
Q.logarithm = Q.logBase

P.ln = function(self)
    return self:logBase(Math.E)
end
P.log = P.ln
P.naturalLogarithm = P.log

Q.ln = function(x)
    return E(x):ln()
end
Q.log = Q.ln
Q.naturalLogarithm = Q.log

OMEGA = 0.5671432904097838

f_lambertw = function(z, tol, principal)
    local w, i, wn
    if (tol == nil) then
        tol = 1e-10
    end
    if (principal == nil) then
        principal = true
    end
    if (not Num.isFinite(z)) then
        return z
    end
    if truth(principal) then
        if (z == 0) then
            return z
        end
        if (z == 1) then
            return OMEGA
        end
        if (z < 10) then
            w = 0
        else
            w = (Math.log(z) - Math.log(Math.log(z)))
        end
    else
        if (z == 0) then
            return (-Infinity)
        end
        if (z <= (-0.1)) then
            w = (-2)
        else
            w = (Math.log((-z)) - Math.log((-Math.log((-z)))))
        end
    end
    i = 0
    while (i < 100) do
        wn = (add((z * Math.exp((-w))), (w * w)) / add(w, 1))
        if (Math.abs((wn - w)) < (tol * Math.abs(wn))) then
            return wn
        end
        w = wn
        i = i + 1
    end
    error(identity(add("Iteration failed to converge: ", z)))
end

d_lambertw = function(z, tol, principal)
    local w, i, ew, wewz, dd, wn
    if (tol == nil) then
        tol = 1e-10
    end
    if (principal == nil) then
        principal = true
    end
    z = E(z)
    if (not z:isFinite()) then
        return z
    end
    if truth(principal) then
        if z:eq(E.ZERO) then
            return z
        end
        if z:eq(E.ONE) then
            return E(OMEGA)
        end
        w = E.ln(z)
    else
        if z:eq(E.ZERO) then
            return E.NEGATIVE_INFINITY:clone()
        end
        w = E.ln(z:neg())
    end
    i = 0
    while (i < 100) do
        ew = w:neg():exp()
        wewz = w:sub(z:mul(ew))
        dd = w:add(E.ONE):sub(w:add(2):mul(wewz):div(E.mul(2, w):add(2)))
        if dd:eq(E.ZERO) then
            return w
        end
        wn = w:sub(wewz:div(dd))
        if E.abs(wn:sub(w)):lt(E.abs(wn):mul(tol)) then
            return wn
        end
        w = wn
        i = i + 1
    end
    error(identity(add("Iteration failed to converge: ", z)))
end

P.lambertw = function(self, principal)
    local x
    if (principal == nil) then
        principal = true
    end
    x = self:clone()
    if x:isNaN() then
        return x
    end
    if x:lt((-0.3678794411710499)) then
        return E.NaN:clone()
    end
    if truth(principal) then
        if x:gt(E.TETRATED_MAX_SAFE_INTEGER) then
            return x
        end
        if x:gt(E.EE_MAX_SAFE_INTEGER) then
            x:operator(1, (x:operator(1) - 1))
            return x
        end
        if x:gt(E.MAX_SAFE_INTEGER) then
            return d_lambertw(x)
        else
            return E(f_lambertw((x.sign * x:operator(0))))
        end
    else
        if x:ispos() then
            return E.NaN:clone()
        end
        if x:abs():gt(E.EE_MAX_SAFE_INTEGER) then
            return x:neg():rec():lambertw():neg()
        end
        if x:abs():gt(E.MAX_SAFE_INTEGER) then
            return d_lambertw(x, 1e-10, false)
        else
            return E(f_lambertw((x.sign * x:operator(0)), 1e-10, false))
        end
    end
end

Q.lambertw = function(x, principal)
    return E(x):lambertw(principal)
end

-- 幂塔与迭代运算
P.tetr = function(self, other, payload)
    local t, negln, m, j, y, f, r, l, i, w
    if (payload == nil) then
        payload = E.ONE
    end
    t = self:clone()
    other = E(other)
    payload = E(payload)
    if ((t:isNaN() or other:isNaN()) or payload:isNaN()) then
        return E.NaN:clone()
    end
    if payload:neq(E.ONE) then
        other = other:add(payload:slog(t))
    end
    if (E.debug >= E.NORMAL) then
        print(add(add(t, "^^"), other))
    end
    if (other:isInfinite() and (other.sign > 0)) then
        if t:gte(Math.exp((1 / Math.E))) then
            return E.POSITIVE_INFINITY:clone()
        end
        negln = t:ln():neg()
        return negln:lambertw():div(negln)
    end
    if other:lte((-2)) then
        return E.NaN:clone()
    end
    if t:eq(E.ZERO) then
        if other:eq(E.ZERO) then
            return E.NaN:clone()
        end
        if other:mod(2):eq(E.ZERO) then
            return E.ZERO:clone()
        end
        return E.ONE:clone()
    end
    if t:eq(E.ONE) then
        if other:eq(E.ONE:neg()) then
            return E.NaN:clone()
        end
        return E.ONE:clone()
    end
    if other:eq(E.ONE:neg()) then
        return E.ZERO:clone()
    end
    if other:eq(E.ZERO) then
        return E.ONE:clone()
    end
    if other:eq(E.ONE) then
        return t
    end
    if other:eq(2) then
        return t:pow(t)
    end
    if t:eq(2) then
        if other:eq(3) then
            return E(16)
        end
        if other:eq(4) then
            return E(65536)
        end
    end
    m = t:max(other)
    if m:gt(add("10^^^", MAX_SAFE_INTEGER)) then
        return m
    end
    if (m:gt(E.TETRATED_MAX_SAFE_INTEGER) or other:gt(E.MAX_SAFE_INTEGER)) then
        if self:lt(Math.exp((1 / Math.E))) then
            negln = t:ln():neg()
            return negln:lambertw():div(negln)
        end
        j = t:slog(10):add(other)
        j:operator(2, add((j:operator(2) or 0), 1))
        j:normalize()
        return j
    end
    y = other:toNumber()
    f = Math.floor(y)
    r = t:pow((y - f))
    l = E.NaN
    i = 0
    w = E(E.E_MAX_SAFE_INTEGER)
    while (((f ~= 0) and r:lt(w)) and (i < 100)) do
        if (f > 0) then
            r = t:pow(r)
            if l:eq(r) then
                f = 0
                break
            end
            l = r
            f = f - 1
        else
            r = r:logBase(t)
            if l:eq(r) then
                f = 0
                break
            end
            l = r
            f = f + 1
        end
        i = i + 1
    end
    if ((i == 100) or self:lt(Math.exp((1 / Math.E)))) then
        f = 0
    end
    r:operator(1, (truth(add(r:operator(1), f)) and add(r:operator(1), f) or f))
    r:normalize()
    return r
end
P.tetrate = P.tetr

Q.tetr = function(x, y, payload)
    return E(x):tetr(y, payload)
end
Q.tetrate = Q.tetr

P.iteratedexp = function(self, other, payload)
    return self:tetr(other, payload)
end

Q.iteratedexp = function(x, y, payload)
    return E(x):iteratedexp(y, payload)
end

P.iteratedlog = function(self, base, other)
    local t
    if (base == nil) then
        base = 10
    end
    if (other == nil) then
        other = E.ONE:clone()
    end
    t = self:clone()
    base = E(base)
    other = E(other)
    if other:eq(E.ZERO) then
        return t
    end
    if other:eq(E.ONE) then
        return t:logBase(base)
    end
    return base:tetr(t:slog(base):sub(other))
end

Q.iteratedlog = function(x, y, z)
    return E(x):iteratedlog(y, z)
end

P.layeradd = function(self, other, base)
    local t
    if (base == nil) then
        base = 10
    end
    if (other == nil) then
        other = E.ONE:clone()
    end
    t = self:clone()
    base = E(base)
    other = E(other)
    return base:tetr(t:slog(base):add(other))
end

Q.layeradd = function(x, y, z)
    return E(x):layeradd(y, z)
end

P.layeradd10 = function(self, other)
    return self:layeradd(other)
end

Q.layeradd10 = function(x, y)
    return E(x):layeradd10(y)
end

P.ssrt = function(self)
    local x, l
    x = self:clone()
    if x:lt(Math.exp(((-1) / Math.E))) then
        return E.NaN:clone()
    end
    if (not x:isFinite()) then
        return x
    end
    if x:gt(E.TETRATED_MAX_SAFE_INTEGER) then
        return x
    end
    if x:gt(E.EE_MAX_SAFE_INTEGER) then
        x:operator(1, (x:operator(1) - 1))
        return x
    end
    l = x:ln()
    return l:div(l:lambertw())
end
P.ssqrt = P.ssrt

Q.ssrt = function(x)
    return E(x):ssqrt()
end
Q.ssqrt = Q.ssrt

P.linear_sroot = function(self, degree)
    local x, degreeNum, xNum, nh, upperBound, lower, layer, upper, guess, newguess, BIG, stage, minimum, maximum, prevspan, difference, distance, prevPoint, nextPoint, evenDegree, range, lastValid, infLoopDetector, previousUpper, decreasingFound, up10r, up10rtd, ubtd, pptd, nptd, newDifference, previous, loopGoing
    x = E(self)
    degree = E(degree)
    if degree:isNaN() then
        return E.NaN:clone()
    end
    degreeNum = number(degree)
    if (degreeNum == 1) then
        return x
    end
    if x:eq(E.POSITIVE_INFINITY) then
        return E.POSITIVE_INFINITY:clone()
    end
    if (not x:isFinite()) then
        return E.NaN:clone()
    end
    if ((degreeNum > 0) and (degreeNum < 1)) then
        return x:root(degree)
    end
    if ((degreeNum > (-2)) and (degreeNum < (-1))) then
        return degree:add(2):pow(x:rec())
    end
    if (degreeNum <= 0) then
        return E.NaN:clone()
    end
    if degree:gt(E.MAX_SAFE_INTEGER) then
        xNum = number(x)
        if ((xNum < Math.E) and (xNum > (1 / Math.E))) then
            return x:pow(x:rec())
        end
        if x:gt(E.TETRATED_MAX_SAFE_INTEGER) then
            nh = x:slog(10):sub(degree)
            if nh:lte(E.ZERO) then
                return E(Math.exp((1 / Math.E)))
            end
            return E.tetr(10, nh)
        end
        return E.NaN:clone()
    end
    if x:eq(E.ONE) then
        return E.ONE:clone()
    end
    if x:lt(E.ZERO) then
        return E.NaN:clone()
    end
    if x:eq(E.ZERO) then
        return E.ZERO:clone()
    end
    if x:gt(E.ONE) then
        if (degreeNum <= 1) then
            upperBound = x:root(degree)
        elseif x:gte(E.tetr(10, degree)) then
            upperBound = x:iteratedlog(10, (degreeNum - 1))
        else
            upperBound = E(10)
        end
        lower = E.ZERO
        layer = (upperBound.array[3] or 0)
        upper = upperBound:iteratedlog(10, layer)
        guess = upper:div(2)
        while true do
            if E.iteratedexp(10, layer, guess):tetr(degree):gt(x) then
                upper = guess
            else
                lower = guess
            end
            newguess = lower:add(upper):div(2)
            if newguess:eq(guess) then
                break
            end
            guess = newguess
        end
        return E.iteratedexp(10, layer, guess)
    else
        BIG = E("10^^10")
        stage = 1
        minimum = BIG
        maximum = BIG
        lower = BIG
        upper = E(1e-16)
        prevspan = E.ZERO
        difference = BIG
        upperBound = E.pow(10, upper):rec()
        distance = E.ZERO
        prevPoint = upperBound
        nextPoint = upperBound
        evenDegree = (math.fmod(Math.ceil(degreeNum), 2) == 0)
        range = 0
        lastValid = BIG
        infLoopDetector = false
        previousUpper = E.ZERO
        decreasingFound = false
        while (stage < 4) do
            if (stage == 2) then
                if truth(evenDegree) then
                    break
                end
                lower = BIG
                upper = minimum
                stage = 3
                difference = BIG
                lastValid = BIG
            end
            infLoopDetector = false
            while upper:neq(lower) do
                previousUpper = upper
                up10r = E.pow(10, upper):rec()
                up10rtd = up10r:tetr(degree)
                if (up10rtd:eq(E.ONE) and up10r:lt(0.4)) then
                    upperBound = up10r
                    prevPoint = up10r
                    nextPoint = up10r
                    distance = E.ZERO
                    range = (-1)
                    if (stage == 3) then
                        lastValid = upper
                    end
                elseif ((up10rtd:eq(up10r) and (not truth(evenDegree))) and up10r:lt(0.4)) then
                    upperBound = up10r
                    prevPoint = up10r
                    nextPoint = up10r
                    distance = E.ZERO
                    range = 0
                elseif up10rtd:eq(up10r:mul(2):tetr(degree)) then
                    upperBound = up10r
                    prevPoint = E.ZERO
                    nextPoint = upperBound:mul(2)
                    distance = upperBound
                    if truth(evenDegree) then
                        range = (-1)
                    else
                        range = 0
                    end
                else
                    prevspan = upper:mul(1.2e-16)
                    upperBound = up10r
                    prevPoint = E.pow(10, upper:add(prevspan)):rec()
                    distance = upperBound:sub(prevPoint)
                    nextPoint = upperBound:add(distance)
                    ubtd = upperBound:tetr(degree)
                    while (((prevPoint:gte(upperBound) or nextPoint:lte(upperBound)) or (function() pptd = prevPoint:tetr(degree) return pptd end)():eq(ubtd)) or (function() nptd = nextPoint:tetr(degree) return nptd end)():eq(ubtd)) do
                        prevspan = prevspan:mul(2)
                        prevPoint = E.pow(10, upper:add(prevspan)):rec()
                        distance = upperBound:sub(prevPoint)
                        nextPoint = upperBound:add(distance)
                    end
                    if ((((stage == 1) and nptd:gt(ubtd)) and pptd:gt(ubtd)) or (((stage == 3) and nptd:lt(ubtd)) and pptd:lt(ubtd))) then
                        lastValid = upper
                    end
                    if nptd:lt(ubtd) then
                        range = (-1)
                    elseif truth(evenDegree) then
                        range = 1
                    elseif ((stage == 3) and upper:gt_tolerance(minimum, 1e-08)) then
                        range = 0
                    else
                        while (((prevPoint:gte(upperBound) or nextPoint:lte(upperBound)) or (function() pptd = prevPoint:tetr(degree) return pptd end)():eq_tolerance(ubtd, 1e-08)) or (function() nptd = nextPoint:tetr(degree) return nptd end)():eq_tolerance(ubtd, 1e-08)) do
                            prevspan = prevspan:mul(2)
                            prevPoint = E.pow(10, upper:add(prevspan)):rec()
                            distance = upperBound:sub(prevPoint)
                            nextPoint = upperBound:add(distance)
                        end
                        if nptd:sub(ubtd):lt(ubtd:sub(pptd)) then
                            range = 0
                        else
                            range = 1
                        end
                    end
                end
                if (range == (-1)) then
                    decreasingFound = true
                end
                if (((stage == 1) and (range == 1)) or ((stage == 3) and (range ~= 0))) then
                    if lower:eq(BIG) then
                        upper = upper:mul(2)
                    else
                        upper = upper:add(lower):div(2)
                        if (truth(infLoopDetector) and (((range == 1) and (stage == 1)) or ((range == (-1)) and (stage == 3)))) then
                            break
                        end
                    end
                else
                    if lower:eq(BIG) then
                        lower = upper
                        upper = upper:div(2)
                    else
                        lower = lower:sub(difference)
                        upper = upper:sub(difference)
                        if (truth(infLoopDetector) and (((range == 1) and (stage == 1)) or ((range == (-1)) and (stage == 3)))) then
                            break
                        end
                    end
                end
                newDifference = lower:sub(upper):div(2):abs()
                if newDifference:gt(difference:mul(1.5)) then
                    infLoopDetector = true
                end
                difference = newDifference
                if (upper:gt(1000000000000000000) or upper:eq(previousUpper)) then
                    break
                end
            end
            if upper:gt(1000000000000000000) then
                break
            end
            if (not truth(decreasingFound)) then
                break
            end
            if lastValid:eq(BIG) then
                break
            end
            if (stage == 1) then
                minimum = lastValid
            elseif (stage == 3) then
                maximum = lastValid
            end
            stage = stage + 1
        end
        lower = minimum
        upper = E(1e-18)
        previous = upper
        guess = E.ZERO
        loopGoing = true
        while truth(loopGoing) do
            if lower:eq(BIG) then
                guess = upper:mul(2)
            else
                guess = lower:add(upper):div(2)
            end
            if E.pow(10, guess):rec():tetr(degree):gt(x) then
                upper = guess
            else
                lower = guess
            end
            if guess:eq(previous) then
                loopGoing = false
            else
                previous = guess
            end
            if upper:gt(1000000000000000000) then
                return E.NaN:clone()
            end
        end
        if truth(guess:neq_tolerance(minimum, 1e-15)) then
            return E.pow(10, guess):rec()
        else
            if maximum:eq(BIG) then
                return E.NaN:clone()
            end
            lower = BIG
            upper = maximum
            previous = upper
            guess = E.ZERO
            loopGoing = true
            while truth(loopGoing) do
                if lower:eq(BIG) then
                    guess = upper:mul(2)
                else
                    guess = lower:add(upper):div(2)
                end
                if E.pow(10, guess):rec():tetr(degree):gt(x) then
                    upper = guess
                else
                    lower = guess
                end
                if guess:eq(previous) then
                    loopGoing = false
                else
                    previous = guess
                end
                if upper:gt(1000000000000000000) then
                    return E.NaN:clone()
                end
            end
            return E.pow(10, guess):rec()
        end
    end
end

Q.linear_sroot = function(x, y)
    return E(x):linear_sroot(y)
end

P.slog = function(self, base)
    local x, a, r, t, l, i
    if (base == nil) then
        base = 10
    end
    x = self:clone()
    base = E(base)
    if ((x:isNaN() or base:isNaN()) or (x:isInfinite() and base:isInfinite())) then
        return E.NaN:clone()
    end
    if x:isInfinite() then
        return x
    end
    if base:isInfinite() then
        return E.ZERO:clone()
    end
    if x:eq(E.ZERO) then
        return E.ONE:neg()
    end
    if x:eq(E.ONE) then
        return E.ZERO:clone()
    end
    if x:eq(base) then
        return E.ONE:clone()
    end
    if base:lt(Math.exp((1 / Math.E))) then
        a = E.tetr(base, Infinity)
        if x:eq(a) then
            return E.POSITIVE_INFINITY:clone()
        end
        if x:gt(a) then
            return E.NaN:clone()
        end
    end
    if x:max(base):gt(add("10^^^", MAX_SAFE_INTEGER)) then
        if x:gt(base) then
            return x
        end
        return E.ZERO:clone()
    end
    if x:max(base):gt(E.TETRATED_MAX_SAFE_INTEGER) then
        if x:gt(base) then
            x:operator(2, (x:operator(2) - 1))
            x:normalize()
            return x:sub(x:operator(1))
        end
        return E.ZERO:clone()
    end
    if x:lt(E.ZERO) then
        return base:pow(x):sub(2)
    end
    r = 0
    t = ((x:operator(1) or 0) - (base:operator(1) or 0))
    if (t > 3) then
        l = (t - 3)
        r = add(r, l)
        x:operator(1, (x:operator(1) - l))
    end
    i = 0
    while (i < 100) do
        if x:lte(E.ONE) then
            return E((add(r, x:toNumber()) - 1))
        end
        r = r + 1
        x = E.logBase(x, base)
        i = i + 1
    end
    return E.NaN:clone()
end

Q.slog = function(x, y)
    return E(x):slog(y)
end

P.pent = function(self, other)
    return self:arrow(3)(other)
end
P.pentate = P.pent

Q.pent = function(x, y)
    return E.arrow(x, 3, y)
end
Q.pentate = Q.pent

P.penta_log = function(self, other)
    return self:arrow_height_inverse(3)(other)
end

Q.penta_log = function(x, y)
    return E.arrow_height_inverse(x, 3, y)
end

P.arrow = function(self, arrows)
    local t
    t = self:clone()
    arrows = E(arrows)
    if ((not arrows:isint()) or arrows:lt(E.ZERO)) then
        return function(other)
            return E.NaN:clone()
        end
    end
    if arrows:eq(E.ZERO) then
        return function(other)
            return t:mul(other)
        end
    end
    if arrows:eq(E.ONE) then
        return function(other)
            return t:pow(other)
        end
    end
    if arrows:eq(2) then
        return function(other, payload)
            return t:tetr(other, payload)
        end
    end
    return function(other, payload, depth)
        local r, arrowsNum, j, y, f, arrows_m1, l, i, m
        if (payload == nil) then
            payload = E.ONE
        end
        if (depth == nil) then
            depth = 0
        end
        other = E(other)
        payload = E(payload)
        if ((t:isNaN() or other:isNaN()) or payload:isNaN()) then
            return E.NaN:clone()
        end
        if payload:neq(E.ONE) then
            other = other:add(payload:arrow_height_inverse(arrows)(t))
        end
        if (E.debug >= E.NORMAL) then
            print(add(add(add(add(t, "{"), arrows), "}"), other))
        end
        if t:eq(E.ZERO) then
            if other:eq(E.ONE) then
                return E.ZERO:clone()
            end
            return E.NaN:clone()
        end
        if t:eq(E.ONE) then
            return E.ONE:clone()
        end
        if other:eq(E.ZERO) then
            return E.ONE:clone()
        end
        if other:eq(E.ONE) then
            return t:clone()
        end
        if (other:gt(E.ZERO) and other:lt(E.ONE)) then
            return t:pow(other)
        end
        if (other:gt(E.ONE) and arrows:gt(E.MAX_SAFE_INTEGER)) then
            r = arrows:clone()
            r.layer = r.layer + 1
            return r
        end
        arrowsNum = arrows:toNumber()
        if other:eq(2) then
            return t:arrow((arrowsNum - 1))(t, E.ONE, add(depth, 1))
        end
        if t:max(other):gt(add(add(add("10{", add(arrowsNum, 1)), "}"), MAX_SAFE_INTEGER)) then
            return t:max(other)
        end
        if (t:gt(add(add(add("10{", arrowsNum), "}"), MAX_SAFE_INTEGER)) or other:gt(E.MAX_SAFE_INTEGER)) then
            if t:gt(add(add(add("10{", arrowsNum), "}"), MAX_SAFE_INTEGER)) then
                r = t:clone()
                r:operator(arrowsNum, (r:operator(arrowsNum) - 1))
                r:normalize()
            elseif t:gt(add(add(add("10{", (arrowsNum - 1)), "}"), MAX_SAFE_INTEGER)) then
                r = E(t:operator((arrowsNum - 1)))
            else
                r = E.ZERO
            end
            j = r:add(other)
            j:operator(arrowsNum, add((j:operator(arrowsNum) or 0), 1))
            j:normalize()
            return j
        end
        if (depth >= add(E.maxOps, 10)) then
            return E({{0, 10}, {arrowsNum, 1}})
        end
        y = other:toNumber()
        f = Math.floor(y)
        arrows_m1 = arrows:sub(E.ONE)
        r = t:arrow(arrows_m1)((y - f), E.ONE, add(depth, 1))
        l = E.NaN
        i = 0
        m = E(add(add(add("10{", (arrowsNum - 1)), "}"), MAX_SAFE_INTEGER))
        while (((f ~= 0) and r:lt(m)) and (i < 100)) do
            if (f > 0) then
                r = t:arrow(arrows_m1)(r, E.ONE, add(depth, 1))
                if l:eq(r) then
                    f = 0
                    break
                end
                l = r
                f = f - 1
            else
                r = r:arrow_height_inverse(arrows_m1)(t)
                if l:eq(r) then
                    f = 0
                    break
                end
                l = r
                f = f + 1
            end
            i = i + 1
        end
        if (i == 100) then
            f = 0
        end
        r:operator((arrowsNum - 1), (truth(add(r:operator((arrowsNum - 1)), f)) and add(r:operator((arrowsNum - 1)), f) or f))
        r:normalize()
        return r
    end
end

P.chain = function(self, other, arrows)
    return self:arrow(arrows)(other)
end

Q.arrow = function(x, z, y, payload)
    return E(x):arrow(z)(y, payload)
end

Q.chain = function(x, y, z)
    return E(x):arrow(z)(y)
end

Q.hyper = function(z)
    z = E(z)
    if z:eq(E.ZERO) then
        return function(x, y)
            return (E(y):eq(E.ZERO) and E(x) or E(x):add(E.ONE))
        end
    end
    if z:eq(E.ONE) then
        return function(x, y)
            return E.add(x, y)
        end
    end
    return function(x, y, payload)
        return E(x):arrow(z:sub(2))(y, payload)
    end
end

P.arrow_height_inverse = function(self, arrows)
    local x
    x = self:clone()
    arrows = E(arrows)
    if ((not arrows:isint()) or arrows:lt(E.ONE)) then
        return function(other)
            return E.NaN:clone()
        end
    end
    if arrows:eq(E.ONE) then
        return function(base)
            return x:logBase(base)
        end
    end
    if arrows:eq(2) then
        return function(base)
            return x:slog(base)
        end
    end
    return function(base, depth)
        local twocmp, arrowsNum, infrcmp, r, t, l, arrows_m1, i
        if (base == nil) then
            base = 10
        end
        if (depth == nil) then
            depth = 0
        end
        base = E(base)
        if ((x:isNaN() or base:isNaN()) or (x:isInfinite() and base:isInfinite())) then
            return E.NaN:clone()
        end
        if base:lte(E.ONE) then
            return E.NaN:clone()
        end
        if x:isInfinite() then
            return x
        end
        if base:isInfinite() then
            return E.ZERO:clone()
        end
        if x:eq(E.ZERO) then
            return E.ONE:neg()
        end
        if x:eq(E.ONE) then
            return E.ZERO:clone()
        end
        if x:eq(base) then
            return E.ONE:clone()
        end
        if (x:gt(E.ONE) and x:lt(base)) then
            return x:logBase(base)
        end
        if (x:gt(E.ONE) and arrows:gt(E.MAX_SAFE_INTEGER)) then
            twocmp = x:cmp(base:arrow(arrows)(base))
            if (twocmp == 0) then
                return E(2)
            end
            if (twocmp > 0) then
                return x
            end
            return E.ONE:clone()
        end
        arrowsNum = arrows:toNumber()
        if ((arrowsNum == 2) and x:lt(E.ONE:neg())) then
            if x:lt((-2)) then
                return E.NaN:clone()
            end
            infrcmp = x:cmp(base:arrow(arrows:sub(E.ONE))(x))
            if (infrcmp == 0) then
                return E.NEGATIVE_INFINITY:clone()
            end
            if (infrcmp > 0) then
                return E.NaN:clone()
            end
        end
        if x:max(base):gt(add(add(add("10{", add(arrowsNum, 1)), "}"), MAX_SAFE_INTEGER)) then
            if x:gt(base) then
                return x
            end
            return E.ZERO:clone()
        end
        if x:max(base):gt(add(add(add("10{", arrowsNum), "}"), MAX_SAFE_INTEGER)) then
            if x:gt(base) then
                x:operator(arrowsNum, (x:operator(arrowsNum) - 1))
                x:normalize()
                return x:sub(x:operator((arrowsNum - 1)))
            end
            return E.ZERO:clone()
        end
        r = 0
        t = ((x:operator((arrowsNum - 1)) or 0) - (base:operator((arrowsNum - 1)) or 0))
        if (depth >= add(E.maxOps, 10)) then
            return E(t)
        end
        if (t > 3) then
            l = (t - 3)
            r = add(r, l)
            x:operator((arrowsNum - 1), (x:operator((arrowsNum - 1)) - l))
        end
        arrows_m1 = arrows:sub(E.ONE)
        i = 0
        while (i < 100) do
            if x:lt(E.ZERO) then
                x = base:arrow(arrows_m1)(x)
                r = r - 1
            elseif x:lte(E.ONE) then
                return E((add(r, x:toNumber()) - 1))
            else
                r = r + 1
                x = x:arrow_height_inverse(arrows_m1)(base, add(depth, 1))
            end
            i = i + 1
        end
        return E.NaN:clone()
    end
end

Q.arrow_height_inverse = function(x, z, y)
    return E(x):arrow_height_inverse(z)(y)
end

P.expansion = function(self, other)
    local t, r, f, i
    t = self:clone()
    other = E(other)
    if (E.debug >= E.NORMAL) then
        print(add(add(add(add("{", t), ","), other), ",1,2}"))
    end
    if (other:lte(E.ZERO) or (not other:isint())) then
        return E.NaN:clone()
    end
    if other:eq(E.ONE) then
        return t:clone()
    end
    if (not t:isint()) then
        return E.NaN:clone()
    end
    if t:eq(2) then
        return E(4)
    end
    if other:gt(E.MAX_SAFE_INTEGER) then
        return E.POSITIVE_INFINITY:clone()
    end
    f = (other:toNumber() - 1)
    r = t
    i = 0
    while (((f ~= 0) and r:lt(E.MAX_SAFE_INTEGER)) and (i < 100)) do
        if (f > 0) then
            r = t:arrow(r)(t)
            f = f - 1
        end
        i = i + 1
    end
    if (i == 100) then
        f = 0
    end
    r.layer = add(r.layer, f)
    r:normalize()
    return r
end

Q.expansion = function(x, y)
    return E(x):expansion(y)
end

Q.affordGeometricSeries = function(resourcesAvailable, priceStart, priceRatio, currentOwned)
    local actualStart
    resourcesAvailable = E(resourcesAvailable)
    priceStart = E(priceStart)
    priceRatio = E(priceRatio)
    actualStart = priceStart:mul(priceRatio:pow(currentOwned))
    return E.floor(resourcesAvailable:div(actualStart):mul(priceRatio:sub(E.ONE)):add(E.ONE):log10():div(priceRatio:log10()))
end

Q.affordArithmeticSeries = function(resourcesAvailable, priceStart, priceAdd, currentOwned)
    local actualStart, b, b2
    resourcesAvailable = E(resourcesAvailable)
    priceStart = E(priceStart)
    priceAdd = E(priceAdd)
    currentOwned = E(currentOwned)
    actualStart = priceStart:add(currentOwned:mul(priceAdd))
    b = actualStart:sub(priceAdd:div(2))
    b2 = b:pow(2)
    return b:neg():add(b2:add(priceAdd:mul(resourcesAvailable):mul(2)):sqrt()):div(priceAdd):floor()
end

Q.sumGeometricSeries = function(numItems, priceStart, priceRatio, currentOwned)
    priceStart = E(priceStart)
    priceRatio = E(priceRatio)
    return priceStart:mul(priceRatio:pow(currentOwned)):mul(E.sub(E.ONE, priceRatio:pow(numItems))):div(E.sub(E.ONE, priceRatio))
end

Q.sumArithmeticSeries = function(numItems, priceStart, priceAdd, currentOwned)
    local actualStart
    numItems = E(numItems)
    priceStart = E(priceStart)
    currentOwned = E(currentOwned)
    actualStart = priceStart:add(currentOwned:mul(priceAdd))
    return numItems:div(2):mul(actualStart:mul(2):plus(numItems:sub(E.ONE):mul(priceAdd)))
end

Q.choose = function(n, k)
    return E(n):factorial():div(E(k):factorial():mul(E(n):sub(E(k)):factorial()))
end

P.choose = function(self, other)
    return E.choose(self, other)
end

-- 运算符数组规范化
P.normalize = function(self)
    local b, x, i, e, p
    x = self
    if (E.debug >= E.ALL) then
        print(x:toString())
    end
    if ((not truth(x.array)) or (not truth((#x.array)))) then
        x.array = {{0, 0}}
    end
    if ((x.sign ~= 1) and (x.sign ~= (-1))) then
        if (kind(x.sign) ~= "number") then
            x.sign = number(x.sign)
        end
        x.sign = (function() if (x.sign < 0) then return (-1) else return 1 end end)()
    end
    if (x.layer > MAX_SAFE_INTEGER) then
        x.array = {{0, Infinity}}
        x.layer = 0
        return x
    end
    if Num.isInteger(x.layer) then
        x.layer = Math.floor(x.layer)
    end
    i = 0
    while (i < (#x.array)) do
        e = x.array[i + 1]
        if ((e[1] == nil) or (e[1] == nil)) then
            e[1] = 0
        end
        if ((e[1] ~= 0) and (((e[2] == 0) or (e[2] == nil)) or (e[2] == nil))) then
            splice(x.array, i, 1)
            i = i - 1
        else
            if (isNaN(e[1]) or isNaN(e[2])) then
                x.array = {{0, NaN}}
                return x
            end
            if ((not isFinite(e[1])) or (not isFinite(e[2]))) then
                x.array = {{0, Infinity}}
                return x
            end
            if (not Num.isInteger(e[1])) then
                e[1] = Math.floor(e[1])
            end
            if ((e[1] ~= 0) and (not Num.isInteger(e[2]))) then
                e[2] = Math.floor(e[2])
            end
        end
        i = i + 1
    end
    repeat
        if (E.debug >= E.ALL) then
            print(x:toString())
        end
        b = false
        sortArray(x.array, function(a, b)
            return ((a[1] > b[1]) and 1 or (function() if (a[1] < b[1]) then return (-1) else return 0 end end)())
        end)
        if ((#x.array) > E.maxOps) then
            splice(x.array, 0, ((#x.array) - E.maxOps))
        end
        if (not truth((#x.array))) then
            x.array = {{0, 0}}
        end
        if (x.array[((#x.array) - 1) + 1][1] > MAX_SAFE_INTEGER) then
            x.layer = x.layer + 1
            x.array = {{0, x.array[((#x.array) - 1) + 1][1]}}
            b = true
        elseif ((truth(x.layer) and ((#x.array) == 1)) and (x.array[1][1] == 0)) then
            x.layer = x.layer - 1
            if (x.array[1][2] == 0) then
                x.array = {{0, 10}}
            elseif ((x.array[1][2] >= 1) and (x.array[1][2] <= MAX_SAFE_INTEGER)) then
                x.array = diagonal(Math.round(x.array[1][2]), E.maxOps)
            else
                x.array = {{0, 10}, {Math.round(x.array[1][2]), 1}}
            end
            b = true
        end
        if (((#x.array) < E.maxOps) and (x.array[1][1] ~= 0)) then
            unshift(x.array, {0, 10})
        end
        i = 0
        while (i < ((#x.array) - 1)) do
            if (x.array[i + 1][1] == x.array[add(i, 1) + 1][1]) then
                x.array[i + 1][2] = add(x.array[i + 1][2], x.array[add(i, 1) + 1][2])
                splice(x.array, add(i, 1), 1)
                i = i - 1
                b = true
            end
            i = i + 1
        end
        if ((x.array[1][1] == 0) and (x.array[1][2] > MAX_SAFE_INTEGER)) then
            if (((#x.array) >= 2) and (x.array[2][1] == 1)) then
                x.array[2][2] = x.array[2][2] + 1
            else
                splice(x.array, 1, 0, {1, 1})
            end
            x.array[1][2] = Math.log10(x.array[1][2])
            b = true
        end
        while ((((((#x.array) >= 2) and (x.array[1][1] == 0)) and (x.array[1][2] < MAX_E)) and (x.array[2][1] == 1)) and truth(x.array[2][2])) do
            x.array[1][2] = Math.pow(10, x.array[1][2])
            if (x.array[2][2] > 1) then
                x.array[2][2] = x.array[2][2] - 1
            else
                splice(x.array, 1, 1)
            end
            b = true
        end
        while (((((#x.array) >= 2) and (x.array[1][1] == 0)) and (x.array[1][2] == 1)) and truth(x.array[2][2])) do
            if (x.array[2][2] > 1) then
                x.array[2][2] = x.array[2][2] - 1
            else
                splice(x.array, 1, 1)
            end
            x.array[1][2] = 10
        end
        if ((((#x.array) >= 2) and (x.array[1][1] == 0)) and (x.array[2][1] ~= 1)) then
            p = 1
            if truth(Math.floor(x.array[1][2])) then
                splice(x.array, 1, 0, {(x.array[2][1] - 1), Math.floor(x.array[1][2])})
                p = p + 1
            end
            x.array[1][2] = Math.pow(10, (x.array[1][2] - Math.floor(x.array[1][2])))
            if (x.array[p + 1][2] > 1) then
                x.array[p + 1][2] = x.array[p + 1][2] - 1
            else
                splice(x.array, p, 1)
            end
            b = true
        end
        i = 0
        while (i < (#x.array)) do
            if (x.array[i + 1][2] > MAX_SAFE_INTEGER) then
                if ((i ~= ((#x.array) - 1)) and (x.array[add(i, 1) + 1][1] == add(x.array[i + 1][1], 1))) then
                    x.array[add(i, 1) + 1][2] = x.array[add(i, 1) + 1][2] + 1
                else
                    splice(x.array, add(i, 1), 0, {add(x.array[i + 1][1], 1), 1})
                end
                splice(x.array, 0, add(i, 1), {0, add(x.array[i + 1][2], 1)})
                b = true
            end
            i = i + 1
        end
    until not truth(b)
    if (not truth((#x.array))) then
        x.array = {{0, 0}}
    end
    return x
end

standardizeMessageSent = false

P.standardize = function(self)
    if (not truth(standardizeMessageSent)) then
        print(add(expantaNumError, "'standardize' method is being deprecated in favor of 'normalize' and will be removed in the future!"))
        standardizeMessageSent = true
    end
    return self:normalize()
end

-- 数值转换与序列化
P.toNumber = function(self)
    if (self.sign == (-1)) then
        return (-self:abs():toNumber())
    end
    if ((self.layer > 0) or (((#self.array) >= 2) and (((self.array[2][1] >= 2) or (self.array[2][2] >= 2)) or ((self.array[2][2] == 1) and (self.array[1][2] > Math.log10(Num.MAX_VALUE)))))) then
        return Infinity
    end
    if (((#self.array) >= 2) and (self.array[2][2] == 1)) then
        return Math.pow(10, self.array[1][2])
    end
    return self.array[1][2]
end

P.toString = function(self)
    local s, i, e, q, op0, op1
    if (self.sign == (-1)) then
        return add("-", self:abs())
    end
    if isNaN(self.array[1][2]) then
        return "NaN"
    end
    if (not isFinite(self.array[1][2])) then
        return "Infinity"
    end
    s = ""
    if (not truth(self.layer)) then
        s = add(s, "")
    elseif (self.layer < 3) then
        s = add(s, string.rep("J", self.layer))
    else
        s = add(s, add(add("J^", self.layer), " "))
    end
    if (((#self.array) >= 3) or (((#self.array) == 2) and (self.array[2][1] >= 2))) then
        i = ((#self.array) - 1)
        while (i >= 2) do
            e = self.array[i + 1]
            q = (function() if (e[1] >= 5) then return add(add("{", e[1]), "}") else return string.rep("^", e[1]) end end)()
            if (e[2] > 1) then
                s = add(s, add(add(add(add("(10", q), ")^"), e[2]), " "))
            elseif (e[2] == 1) then
                s = add(s, add("10", q))
            end
            i = i - 1
        end
    end
    op0 = self:operator(0)
    op1 = self:operator(1)
    if (not truth(op1)) then
        s = add(s, str(op0))
    elseif (op1 < 3) then
        s = add(s, add(add(add(string.rep("e", (op1 - 1)), Math.pow(10, (op0 - Math.floor(op0)))), "e"), Math.floor(op0)))
    elseif (op1 < 8) then
        s = add(s, add(string.rep("e", op1), op0))
    else
        s = add(s, add(add(add("(10^)^", op1), " "), op0))
    end
    return s
end

decimalPlaces = function(value, places)
    local len, numDigits, rounded
    len = add(places, 1)
    numDigits = Math.ceil(Math.log10(Math.abs(value)))
    if (numDigits < 100) then
        numDigits = 0
    end
    rounded = (Math.round((value * Math.pow(10, (len - numDigits)))) * Math.pow(10, (numDigits - len)))
    return number(fixed(rounded, Math.max((len - numDigits), 0)))
end

P.toStringWithDecimalPlaces = function(self, places, applyToOpNums)
    local b, s, m, i, e, w, x, q, k, l
    if (self.sign == (-1)) then
        return add("-", self:abs())
    end
    if isNaN(self.array[1][2]) then
        return "NaN"
    end
    if (not isFinite(self.array[1][2])) then
        return "Infinity"
    end
    b = 0
    s = ""
    m = Math.pow(10, places)
    if (not truth(self.layer)) then
        s = add(s, "")
    elseif (self.layer < 3) then
        s = add(s, string.rep("J", self.layer))
    else
        s = add(s, add(add("J^", self.layer), " "))
    end
    if (((#self.array) >= 3) or (((#self.array) == 2) and (self.array[2][1] >= 2))) then
        i = ((#self.array) - 1)
        while ((not truth(b)) and (i >= 2)) do
            e = self.array[i + 1]
            w = e[1]
            x = e[2]
            if (truth(applyToOpNums) and (x >= m)) then
                w = w + 1
                b = x
                x = 1
            elseif ((truth(applyToOpNums) and (self.array[(i - 1) + 1][1] == (w - 1))) and (self.array[(i - 1) + 1][2] >= m)) then
                x = x + 1
                b = self.array[(i - 1) + 1][2]
            end
            q = (function() if (w >= 5) then return add(add("{", w), "}") else return string.rep("^", w) end end)()
            if (x > 1) then
                s = add(s, add(add(add(add("(10", q), ")^"), x), " "))
            elseif (x == 1) then
                s = add(s, add("10", q))
            end
            i = i - 1
        end
    end
    k = self:operator(0)
    l = self:operator(1)
    if (k > m) then
        k = Math.log10(k)
        l = l + 1
    end
    if truth(b) then
        s = add(s, decimalPlaces(b, places))
    elseif (not truth(l)) then
        s = add(s, str(decimalPlaces(k, places)))
    elseif (l < 3) then
        s = add(s, add(add(add(string.rep("e", (l - 1)), decimalPlaces(Math.pow(10, (k - Math.floor(k))), places)), "e"), decimalPlaces(Math.floor(k), places)))
    elseif (l < 8) then
        s = add(s, add(string.rep("e", l), decimalPlaces(k, places)))
    elseif truth(applyToOpNums) then
        s = add(s, add(add(add("(10^)^", decimalPlaces(l, places)), " "), decimalPlaces(k, places)))
    else
        s = add(s, add(add(add("(10^)^", l), " "), decimalPlaces(k, places)))
    end
    return s
end

P.toExponential = function(self, places, applyToOpNums)
    if ((#self.array) == 1) then
        return exponential((self.sign * self.array[1][2]), places)
    end
    return self:toStringWithDecimalPlaces(places, applyToOpNums)
end

P.toFixed = function(self, places, applyToOpNums)
    if ((#self.array) == 1) then
        return fixed((self.sign * self.array[1][2]), places)
    end
    return self:toStringWithDecimalPlaces(places, applyToOpNums)
end

P.toPrecision = function(self, places, applyToOpNums)
    if (self.array[1][2] == 0) then
        return fixed((self.sign * self.array[1][2]), (places - 1), applyToOpNums)
    end
    if (((#self.array) == 1) and (self.array[1][2] < 1e-06)) then
        return self:toExponential((places - 1), applyToOpNums)
    end
    if (((#self.array) == 1) and (places > Math.log10(self.array[1][2]))) then
        return self:toFixed(((places - Math.floor(Math.log10(self.array[1][2]))) - 1), applyToOpNums)
    end
    return self:toExponential((places - 1), applyToOpNums)
end

P.valueOf = function(self)
    return self:toString()
end

P.toJSON = function(self)
    local a, i
    if (E.serializeMode == E.JSON) then
        a = {}
        i = 0
        while (i < (#self.array)) do
            table.insert(a, {self.array[i + 1][1], self.array[i + 1][2]})
            i = i + 1
        end
        return {array = a, layer = self.layer, sign = self.sign}
    elseif (E.serializeMode == E.STRING) then
        return self:toString()
    end
end

P.toHyperE = function(self)
    local r, l, i
    if truth(self.layer) then
        error(identity(add(expantaNumError, "Sorry, but this prototype doesn't support correct Hyper-E notation for numbers larger than 10{MSI}10")))
    end
    if (self.sign == (-1)) then
        return add("-", self:abs():toHyperE())
    end
    if isNaN(self.array[1][2]) then
        return "NaN"
    end
    if (not isFinite(self.array[1][2])) then
        return "Infinity"
    end
    if self:lt(E.MAX_SAFE_INTEGER) then
        return str(self.array[1][2])
    end
    if self:lt(E.E_MAX_SAFE_INTEGER) then
        return add("E", self.array[1][2])
    end
    r = add(add(add("E", self:operator(0)), "#"), self:operator(1))
    l = 1
    i = Math.ceil(self:getOperatorIndex(2))
    while (i < (#self.array)) do
        if (add(l, 1) < self.array[i + 1][1]) then
            r = add(r, string.rep("#1", ((self.array[i + 1][1] - l) - 1)))
        end
        l = self.array[i + 1][1]
        r = add(r, add("#", add(self.array[i + 1][2], 1)))
        i = i + 1
    end
    if (not truth(self.layer)) then
        r = add("", r)
    elseif (self.layer < 3) then
        r = add(string.rep("J", self.layer), r)
    else
        r = add(add(add("J^", self.layer), " "), r)
    end
    return r
end

-- 输入解析
Q.fromNumber = function(input)
    local x
    if (kind(input) ~= "number") then
        error(identity(add(invalidArgument, "Expected Number")))
    end
    x = E()
    x.array[1][2] = Math.abs(input)
    x.sign = (function() if (input < 0) then return (-1) else return 1 end end)()
    x:normalize()
    return x
end

LONG_STRING_MIN_LENGTH = 17

log10LongString = function(str)
    return add(Math.log10(number(substring(str, 0, LONG_STRING_MIN_LENGTH))), ((#str) - LONG_STRING_MIN_LENGTH))
end

Q.fromString = function(input)
    local x, negateIt, numSigns, signs, a, b, c, d, i, arrows, decimalPointPos, intPartLen
    if (kind(input) ~= "string") then
        error(identity(add(invalidArgument, "Expected String")))
    end
    if ((at(input, 0) == "[") or (at(input, 0) == "{")) then
        return E.fromJSON(input)
    end
    x = E()
    x.array = {{0, 0}}
    if (not validNumeral(input)) then
        print(add(add(expantaNumError, "Malformed input: "), input))
        x.array = {{0, NaN}}
        return x
    end
    negateIt = false
    if ((at(input, 0) == "-") or (at(input, 0) == "+")) then
        numSigns = search(input, "[^+%-]")
        signs = substring(input, 0, numSigns)
        negateIt = (math.fmod(minusCount(signs), 2) == 1)
        input = substring(input, numSigns)
    end
    if (input == "NaN") then
        x.array = {{0, NaN}}
    elseif (input == "Infinity") then
        x.array = {{0, Infinity}}
    else
        if (at(input, 0) == "J") then
            if (at(input, 1) == "^") then
                a = add(search(substring(input, 2), "[^0-9]"), 2)
                x.layer = number(substring(input, 2, a))
                input = substring(input, add(a, 1))
            else
                a = search(input, "[^J]")
                x.layer = a
                input = substring(input, a)
            end
        end
        while truth(input) do
            if operatorPrefix(input) then
                if (at(input, 0) == "(") then
                    input = substring(input, 1)
                end
                if (at(input, 2) == "^") then
                    a = search(substring(input, 2), "[^^]")
                    arrows = a
                    b = add(a, 2)
                else
                    a = indexOf(input, "}")
                    arrows = number(substring(input, 3, a))
                    b = add(a, 1)
                end
                input = substring(input, b)
                if (at(input, 0) == ")") then
                    a = indexOf(input, " ")
                    c = number(substring(input, 2, a))
                    input = substring(input, add(a, 1))
                else
                    c = 1
                end
                if (arrows == 1) then
                    if (((#x.array) >= 2) and (x.array[2][1] == 1)) then
                        x.array[2][2] = add(x.array[2][2], c)
                    else
                        splice(x.array, 1, 0, {1, c})
                    end
                elseif (arrows == 2) then
                    a = (function() if (((#x.array) >= 2) and (x.array[2][1] == 1)) then return x.array[2][2] else return 0 end end)()
                    b = x.array[1][2]
                    if (b >= 10000000000) then
                        a = a + 1
                    end
                    if (b >= 10) then
                        a = a + 1
                    end
                    x.array[1][2] = a
                    if (((#x.array) >= 2) and (x.array[2][1] == 1)) then
                        splice(x.array, 1, 1)
                    end
                    d = x:getOperatorIndex(2)
                    if Num.isInteger(d) then
                        x.array[d + 1][2] = add(x.array[d + 1][2], c)
                    else
                        splice(x.array, Math.ceil(d), 0, {2, c})
                    end
                else
                    a = x:operator((arrows - 1))
                    b = x:operator((arrows - 2))
                    if (b >= 10) then
                        a = a + 1
                    end
                    d = x:getOperatorIndex(arrows)
                    splice(x.array, 1, (Math.ceil(d) - 1))
                    x.array[1][2] = a
                    if Num.isInteger(d) then
                        x.array[2][2] = add(x.array[2][2], c)
                    else
                        splice(x.array, 1, 0, {arrows, c})
                    end
                end
            else
                break
            end
        end
        a = split(input, "[Ee]")
        b = {x.array[1][2], 0}
        c = 1
        i = ((#a) - 1)
        while (i >= 0) do
            if ((b[1] < MAX_E) and (b[2] == 0)) then
                b[1] = Math.pow(10, (c * b[1]))
            elseif (c == (-1)) then
                if (b[2] == 0) then
                    b[1] = Math.pow(10, (c * b[1]))
                elseif ((b[2] == 1) and (b[1] <= Math.log10(Num.MAX_VALUE))) then
                    b[1] = Math.pow(10, (c * Math.pow(10, b[1])))
                else
                    b[1] = 0
                end
                b[2] = 0
            else
                b[2] = b[2] + 1
            end
            decimalPointPos = indexOf(a[i + 1], ".")
            intPartLen = (function() if (decimalPointPos == (-1)) then return (#a[i + 1]) else return decimalPointPos end end)()
            if (b[2] == 0) then
                if (intPartLen >= LONG_STRING_MIN_LENGTH) then
                    b[1] = add(Math.log10(b[1]), log10LongString(substring(a[i + 1], 0, intPartLen)))
                    b[2] = 1
                elseif truth(a[i + 1]) then
                    b[1] = b[1] * number(a[i + 1])
                end
            else
                d = (function() if (intPartLen >= LONG_STRING_MIN_LENGTH) then return log10LongString(substring(a[i + 1], 0, intPartLen)) else return (function() if truth(a[i + 1]) then return Math.log10(number(a[i + 1])) else return 0 end end)() end end)()
                if (b[2] == 1) then
                    b[1] = add(b[1], d)
                elseif ((b[2] == 2) and (b[1] < add(MAX_E, Math.log10(d)))) then
                    b[1] = add(b[1], Math.log10(add(1, Math.pow(10, (Math.log10(d) - b[1])))))
                end
            end
            if ((b[1] < MAX_E) and truth(b[2])) then
                b[1] = Math.pow(10, b[1])
                b[2] = b[2] - 1
            elseif (b[1] > MAX_SAFE_INTEGER) then
                b[1] = Math.log10(b[1])
                b[2] = b[2] + 1
            end
            i = i - 1
        end
        x.array[1][2] = b[1]
        if truth(b[2]) then
            if (((#x.array) >= 2) and (x.array[2][1] == 1)) then
                x.array[2][2] = add(x.array[2][2], b[2])
            else
                splice(x.array, 1, 0, {1, b[2]})
            end
        end
    end
    if truth(negateIt) then
        x.sign = x.sign * (-1)
    end
    x:normalize()
    return x
end

Q.fromArray = function(input1, input2, input3)
    local array, layer, sign, x, i
    if ((isArray(input1) and ((input2 == nil) or (kind(input2) == "number"))) and ((input3 == nil) or (kind(input3) == "number"))) then
        array = input1
        sign = input2
        layer = (input3 or 0)
    elseif (((kind(input1) == "number") and isArray(input2)) and ((input3 == nil) or (kind(input3) == "number"))) then
        array = input2
        sign = input1
        layer = (input3 or 0)
    elseif (((kind(input1) == "number") and (kind(input2) == "number")) and isArray(input3)) then
        array = input3
        sign = input1
        layer = input2
    else
        error(identity(add(invalidArgument, "Expected an Array [and 1 or 2 Number]")))
    end
    x = E()
    if (not truth((#array))) then
        x.array = {{0, 0}}
    elseif (kind(array[1]) == "number") then
        x.array = {}
        i = 0
        while (i < (#array)) do
            if (kind(array[i + 1]) ~= "number") then
                error(identity(add(invalidArgument, "Expected Array of Number")))
            end
            table.insert(x.array, {i, array[i + 1]})
            i = i + 1
        end
    elseif isArray(array[1]) then
        x.array = {}
        i = 0
        while (i < (#array)) do
            if (((not isArray(array[i + 1])) or (kind(array[i + 1][1]) ~= "number")) or (kind(array[i + 1][2]) ~= "number")) then
                error(identity(add(invalidArgument, "Expected Array of pair of Number")))
            end
            table.insert(x.array, {array[i + 1][1], array[i + 1][2]})
            i = i + 1
        end
    else
        error(identity(add(invalidArgument, "Expected Array of Number or Array of pair of Number")))
    end
    x.layer = layer
    if truth(sign) then
        x.sign = number(sign)
    else
        x.sign = 1
    end
    x:normalize()
    return x
end

Q.fromObject = function(input)
    if (kind(input) ~= "object") then
        error(identity(add(invalidArgument, "Expected Object")))
    end
    if (input == nil) then
        return E.ZERO:clone()
    end
    if isArray(input) then
        return E.fromArray(input)
    end
    if isInstance(input) then
        return E(input)
    end
    if (not isArray(input.array)) then
        error(identity(add(invalidArgument, "Expected that property 'array' exists")))
    end
    if ((input.sign ~= nil) and (kind(input.sign) ~= "number")) then
        error(identity(add(invalidArgument, "Expected that property 'sign' is Number")))
    end
    if ((input.layer ~= nil) and (kind(input.layer) ~= "number")) then
        error(identity(add(invalidArgument, "Expected that property 'layer' is Number")))
    end
    return E.fromArray(input.array, input.sign, input.layer)
end

Q.fromHyperE = function(input)
    local x, negateIt, numSigns, signs, array, i, t
    if (kind(input) ~= "string") then
        error(identity(add(invalidArgument, "Expected String")))
    end
    x = E()
    x.array = {{0, 0}}
    if (not validHyper(input)) then
        print(add(add(expantaNumError, "Malformed input: "), input))
        x.array = {{0, NaN}}
        return x
    end
    negateIt = false
    if ((at(input, 0) == "-") or (at(input, 0) == "+")) then
        numSigns = search(input, "[^+%-]")
        signs = substring(input, 0, numSigns)
        negateIt = (math.fmod(minusCount(signs), 2) == 1)
        input = substring(input, numSigns)
    end
    if (input == "NaN") then
        x.array = {{0, NaN}}
    elseif (input == "Infinity") then
        x.array = {{0, Infinity}}
    elseif (at(input, 0) ~= "E") then
        x.array[1][2] = number(input)
    elseif (indexOf(input, "#") == (-1)) then
        x.array[1][2] = number(substring(input, 1))
        x.array[2] = {1, 1}
    else
        array = split(substring(input, 1), "#")
        i = 0
        while (i < (#array)) do
            t = number(array[i + 1])
            if (i >= 2) then
                t = t - 1
            end
            x.array[i + 1] = {i, t}
            i = i + 1
        end
    end
    if truth(negateIt) then
        x.sign = x.sign * (-1)
    end
    x:normalize()
    return x
end

P.getOperatorIndex = function(self, i)
    local a, min, max, mid
    if (kind(i) ~= "number") then
        i = number(i)
    end
    if (not isFinite(i)) then
        error(identity(add(invalidArgument, "Index out of range.")))
    end
    a = self.array
    min = 0
    max = ((#a) - 1)
    if (a[max + 1][1] < i) then
        return add(max, 0.5)
    end
    if (a[min + 1][1] > i) then
        return (-0.5)
    end
    while (min ~= max) do
        if (a[min + 1][1] == i) then
            return min
        end
        if (a[max + 1][1] == i) then
            return max
        end
        mid = Math.floor((add(min, max) / 2))
        if ((min == mid) or (a[mid + 1][1] == i)) then
            min = mid
            break
        end
        if (a[mid + 1][1] < i) then
            min = mid
        end
        if (a[mid + 1][1] > i) then
            max = mid
        end
    end
    return (function() if (a[min + 1][1] == i) then return min else return add(min, 0.5) end end)()
end

P.getOperator = function(self, i)
    local ai
    if (kind(i) ~= "number") then
        i = number(i)
    end
    if (not isFinite(i)) then
        error(identity(add(invalidArgument, "Index out of range.")))
    end
    ai = self:getOperatorIndex(i)
    if Num.isInteger(ai) then
        return self.array[ai + 1][2]
    else
        return ((i == 0) and 10 or 0)
    end
end

P.setOperator = function(self, i, value)
    local ai
    if (kind(i) ~= "number") then
        i = number(i)
    end
    if (not isFinite(i)) then
        error(identity(add(invalidArgument, "Index out of range.")))
    end
    ai = self:getOperatorIndex(i)
    if Num.isInteger(ai) then
        self.array[ai + 1][2] = value
    else
        ai = Math.ceil(ai)
        splice(self.array, ai, 0, {i, value})
    end
    self:normalize()
end

P.operator = function(self, i, value)
    if (value == nil) then
        return self:getOperator(i)
    else
        self:setOperator(i, value)
    end
end

P.clone = function(self)
    local temp, array, i
    temp = E()
    array = {}
    i = 0
    while (i < (#self.array)) do
        table.insert(array, {self.array[i + 1][1], self.array[i + 1][2]})
        i = i + 1
    end
    temp.array = array
    temp.sign = self.sign
    temp.layer = self.layer
    return temp
end

-- 字母记数法格式化
polarize = function(array, smallTop)
    local bottom, top, height, elem, i, diff
    if smallTop == nil then smallTop = false end
    if (FORMAT_DEBUG >= 1) then
        print(add(add(add("Begin polarize: ", describe(array)), ", smallTop "), smallTop))
    end
    if ((#array) == 0) then
        array = {{0, 0}}
    end
    bottom = (function() if (array[1][1] == 0) then return array[1][2] else return 10 end end)()
    top = 0
    height = 0
    if (not Num.isFinite(bottom)) then

    elseif (((#array) <= 1) and (array[1][1] == 0)) then
        while (truth(smallTop) and (bottom >= 10)) do
            bottom = Math.log10(bottom)
            top = add(top, 1)
            height = 1
        end
    else
        elem = ((array[1][1] == 0) and 1 or 0)
        top = array[elem + 1][2]
        height = array[elem + 1][1]
        while (((bottom >= 10) or (elem < (#array))) or (truth(smallTop) and (top >= 10))) do
            if (bottom >= 10) then
                if (height == 1) then
                    bottom = Math.log10(bottom)
                    if (bottom >= 10) then
                        bottom = Math.log10(bottom)
                        top = add(top, 1)
                    end
                elseif (height < MAX_LOGP1_REPEATS) then
                    if (bottom >= 10000000000) then
                        bottom = add(Math.log10(Math.log10(Math.log10(bottom))), 2)
                    else
                        bottom = add(Math.log10(Math.log10(bottom)), 1)
                    end
                    i = 2
                    while (i < height) do
                        bottom = add(Math.log10(bottom), 1)
                        i = i + 1
                    end
                else
                    bottom = 1
                end
                top = add(top, 1)
                if (FORMAT_DEBUG >= 1) then
                    print(add(add(add(add(add(add(add("Bottom mode: bottom ", bottom), ", top "), top), ", height "), height), ", elem "), elem))
                end
            else
                if (((elem == ((#array) - 1)) and (array[elem + 1][1] == height)) and (not (truth(smallTop) and (top >= 10)))) then
                    break
                end
                bottom = add(Math.log10(bottom), top)
                height = add(height, 1)
                if ((elem < (#array)) and (height > array[elem + 1][1])) then
                    elem = add(elem, 1)
                end
                if (elem < (#array)) then
                    if (height == array[elem + 1][1]) then
                        top = add(array[elem + 1][2], 1)
                    elseif (bottom < 10) then
                        diff = (array[elem + 1][1] - height)
                        if (diff < MAX_LOGP1_REPEATS) then
                            i = 0
                            while (i < diff) do
                                bottom = add(Math.log10(bottom), 1)
                                i = i + 1
                            end
                        else
                            bottom = 1
                        end
                        height = array[elem + 1][1]
                        top = add(array[elem + 1][2], 1)
                    else
                        top = 1
                    end
                else
                    top = 1
                end
                if (FORMAT_DEBUG >= 1) then
                    print(add(add(add(add(add(add(add("Top mode: bottom ", bottom), ", top "), top), ", height "), height), ", elem "), elem))
                end
            end
        end
    end
    if (FORMAT_DEBUG >= 1) then
        print(add(add(add(add(add("Polarize result: bottom ", bottom), ", top "), top), ", height "), height))
    end
    return {bottom = bottom, top = top, height = height}
end

arraySearch = function(array, height)
    local i
    i = 0
    while (i < (#array)) do
        if (array[i + 1][1] == height) then
            return array[i + 1][2]
        elseif (array[i + 1][1] > height) then
            break
        end
        i = i + 1
    end
    return ((height > 0) and 0 or 10)
end

setToZero = function(array, height)
    local i
    i = 0
    while (i < (#array)) do
        if (array[i + 1][1] == height) then
            break
        end
        i = i + 1
    end
    if (i < (#array)) then
        array[i + 1][2] = 0
    end
end

format = function(num, precision, small)
    local precision2, precision3, precision4, array, bottom, rep, m, e, p, pol, n, layerLess, layer, topJ, nextToTopJ, top
    if precision == nil then precision = 2 end
    if small == nil then small = false end
    if E.isNaN(num) then
        return "NaN"
    end
    precision2 = Math.max(3, precision)
    precision3 = Math.max(4, precision)
    precision4 = Math.max(6, precision)
    num = E(num)
    array = num.array
    if num:abs():lt(1e-308) then
        return fixed(0, precision)
    end
    if (num.sign < 0) then
        return add("-", format(num:neg(), precision))
    end
    if num:isInfinite() then
        return "Infinity"
    end
    if num:lt("0.0001") then
        return add(format(num:rec(), precision), "⁻¹")
    elseif num:lt(1) then
        return regularFormat(num, add(precision, (truth(small) and 2 or 0)))
    elseif num:lt(1000) then
        return regularFormat(num, precision)
    elseif num:lt(1000000000) then
        return commaFormat(num)
    elseif num:lt("10^^5") then
        bottom = arraySearch(array, 0)
        rep = (arraySearch(array, 1) - 1)
        if (bottom >= 1000000000) then
            bottom = Math.log10(bottom)
            rep = add(rep, 1)
        end
        m = (10 ^ (bottom - Math.floor(bottom)))
        e = Math.floor(bottom)
        p = (function() if (bottom < 1000) then return precision2 else return 0 end end)()
        return add(add(add(string.rep("e", rep), regularFormat(m, p)), "e"), commaFormat(e))
    elseif num:lt("10^^1000000") then
        pol = polarize(array)
        return add(add(regularFormat(pol.bottom, precision3), "F"), commaFormat(pol.top))
    elseif num:lt("10^^^5") then
        rep = arraySearch(array, 2)
        if (rep >= 1) then
            setToZero(array, 2)
            return add(string.rep("F", rep), format(array, precision))
        end
        n = add(arraySearch(array, 1), 1)
        if num:gte(add("10^^", add(n, 1))) then
            n = add(n, 1)
        end
        return add("F", format(n, precision))
    elseif num:lt("10^^^1000000") then
        pol = polarize(array)
        return add(add(regularFormat(pol.bottom, precision3), "G"), commaFormat(pol.top))
    elseif num:lt("10^^^^5") then
        rep = arraySearch(array, 3)
        if (rep >= 1) then
            setToZero(array, 3)
            return add(string.rep("G", rep), format(array, precision))
        end
        n = add(arraySearch(array, 2), 1)
        if num:gte(add("10^^^", add(n, 1))) then
            n = add(n, 1)
        end
        return add("G", format(n, precision))
    elseif num:lt("10^^^^1000000") then
        pol = polarize(array)
        return add(add(regularFormat(pol.bottom, precision3), "H"), commaFormat(pol.top))
    elseif num:lt("10^^^^^5") then
        rep = arraySearch(array, 4)
        if (rep >= 1) then
            setToZero(array, 4)
            return add(string.rep("H", rep), format(array, precision))
        end
        n = add(arraySearch(array, 3), 1)
        if num:gte(add("10^^^^", add(n, 1))) then
            n = add(n, 1)
        end
        return add("H", format(n, precision))
    elseif num:lt("J1000000") then
        pol = polarize(array, true)
        return add(add(regularFormat(add(Math.log10(pol.bottom), pol.top), precision4), "J"), commaFormat(pol.height))
    elseif num:lt("J^4 10") then
        rep = num.layer
        if (rep >= 1) then
            return add(string.rep("J", rep), format(array, precision))
        end
        n = array[((#array) - 1) + 1][1]
        if num:gte(add("J", add(n, 1))) then
            n = add(n, 1)
        end
        return add("J", format(n, precision))
    elseif num:lt("J^999999 10") then
        pol = polarize(array, true)
        layerLess = E(array)
        layer = num.layer
        if layerLess:lt("10^^10") then
            topJ = add(1, Math.log10(add(Math.log10(pol.bottom), pol.top)))
            layer = add(layer, 1)
        elseif layerLess:lt("10{10}10") then
            topJ = add(pol.height, (Math.log((add(Math.log10(pol.bottom), pol.top) / 2)) * LOG5E))
            layer = add(layer, 1)
        else
            nextToTopJ = add(pol.height, (Math.log((add(Math.log10(pol.bottom), pol.top) / 2)) * LOG5E))
            bottom = (function() if (nextToTopJ >= 10000000000) then return Math.log10(Math.log10(nextToTopJ)) else return Math.log10(nextToTopJ) end end)()
            top = ((nextToTopJ >= 10000000000) and 2 or 1)
            topJ = add(1, Math.log10(add(Math.log10(bottom), top)))
            layer = add(layer, 2)
        end
        return add(add(regularFormat(topJ, precision4), "K"), commaFormat(layer))
    end
    n = add(num.layer, 1)
    if num:gte(add(add("J^", n), " 10")) then
        n = add(n, 1)
    end
    return add("K", format(n, precision))
end

formatWhole = function(num)
    return format(num, 0)
end

formatSmall = function(num, precision)
    if precision == nil then precision = 2 end
    return format(num, precision, true)
end

-- 只解析数据；序列化字符串不会作为 Lua 代码执行。
local function readJSON(source)
    local pos=1
    local function skip() pos=source:find("%S",pos) or #source+1 end
    local function take(c)
        skip()
        if source:sub(pos,pos)==c then pos=pos+1; return true end
    end
    local function readString()
        local start=pos
        while pos<=#source and source:sub(pos,pos)~='"' do pos=pos+1 end
        assert(pos<=#source,"Unterminated JSON string")
        local value=source:sub(start,pos-1)
        pos=pos+1
        return value
    end
    local function value()
        if take("[") then
            local a={}
            if take("]") then return a end
            repeat a[#a+1]=value() until not take(",")
            assert(take("]"),"Expected ]")
            return a
        elseif take("{") then
            local o={}
            if take("}") then return o end
            repeat
                assert(take('"'),"Expected property name")
                local key=readString()
                assert(take(":"),"Expected :")
                o[key]=value()
            until not take(",")
            assert(take("}"),"Expected }")
            return o
        elseif take('"') then return readString()
        else
            local token=source:sub(pos):match("^%-?%d+%.?%d*[eE]?[+%-]?%d*")
            assert(token and tonumber(token),"Expected JSON number")
            pos=pos+#token
            return tonumber(token)+0.0
        end
    end
    local v=value()
    skip()
    assert(pos>#source,"Trailing JSON input")
    return v
end
function E.fromJSON(x)
    if type(x)=="string" then x=readJSON(x) end
    if type(x)=="string" then return E(x) end
    return E.fromObject(x)
end
function E.fromBigInt(x)
    local s=type(x)=="number" and tostring(x) or x
    assert(type(s)=="string" and s:match("^[+%-]?%d+$"),"Expected a decimal integer")
    return E.fromString(s)
end
P.__index=P
function E.new(x,y,z)
    if isInstance(x) then return x:clone() end
    if isArray(x) or isArray(y) or isArray(z) then return E.fromArray(x,y,z) end
    if type(x)=="number" then return E.fromNumber(x+0.0) end
    if type(x)=="string" then
        if x:match("^[%+%-]*E%d") then return E.fromHyperE(x) end
        return E.fromString(x)
    end
    if type(x)=="table" then return E.fromObject(x) end
    return setmetatable({array={{0,NaN}},sign=1,layer=0,constructor=E},P)
end
setmetatable(E,{__call=function(_,...) return E.new(...) end})
function E.config(options)
    assert(type(options)=="table","Expected settings table")
    for k,bounds in pairs({maxOps={1,MAX_SAFE_INTEGER},serializeMode={0,1},debug={0,2}}) do
        local v=options[k]
        if v~=nil then
            assert(Num.isInteger(v) and v>=bounds[1] and v<=bounds[2],invalidArgument..k)
            E[k]=v
        end
    end
    return E
end
E.set=E.config
function E.clone(options)
    local copy={maxOps=E.maxOps,serializeMode=E.serializeMode,debug=E.debug}
    for k,v in pairs(options or {}) do copy[k]=v end
    return library(copy)
end
E.JSON,E.STRING,E.NONE,E.NORMAL,E.ALL=0,1,0,1,2
E.config(settings)
for name,value in pairs(R) do E[name]=E(value) end
E.prototype,E.default,E.ExpantaNum=P,E,E
P.__tostring=P.toString
P.__add,P.__sub,P.__mul,P.__div,P.__mod,P.__pow=E.add,E.sub,E.mul,E.div,E.mod,E.pow
P.__unm,P.__lt,P.__le,P.__eq=P.neg,E.lt,E.lte,E.eq
E.format,E.formatWhole,E.formatSmall=format,formatWhole,formatSmall
P.format,P.formatWhole,P.formatSmall=format,formatWhole,formatSmall
E.commaFormat,E.regularFormat,E.polarize=commaFormat,regularFormat,polarize
E.arraySearch,E.setToZero=arraySearch,setToZero
return E
end
return library({maxOps=1000,serializeMode=0,debug=0})

